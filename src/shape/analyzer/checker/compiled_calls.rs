use super::super::constraints::UnknownStore;
use super::type_helpers::body_has_valued_return;
use super::{Checker, ReturnCtx};
use crate::ast::{Expr, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::ty::Ty;
use crate::visit::{Visitor, walk_stmts};
use std::collections::BTreeMap;

/// Ruling 4's probe: does this statement subtree create a fn literal?
struct FnLiteralProbe {
    found: bool,
}

impl Visitor for FnLiteralProbe {
    type Break = std::convert::Infallible;

    fn visit_function(
        &mut self,
        _params: &[String],
        _body: &[Stmt],
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        self.found = true;
        Ok(())
    }
}

impl Checker {
    /// Card F6a Stage 2 (Ruling 2): the zero-instance compiled-call
    /// route. The call's signature fixes/enforces exactly like the
    /// inline path, the body type-checks ONCE (the `body_checked`
    /// guard) with no instance minting and `env_route` semantics
    /// forced (captures read through the env face), and the call's
    /// type is the callee's own return lattice node — recursion
    /// resolves through the lattice, never through re-expansion. The
    /// `inline_stack` wall stays armed for every nested inline path.
    pub(super) fn expand_compiled_call(
        &mut self,
        lat: &mut UnknownStore,
        expr: &Expr,
        name: &str,
        fn_ptr: NodeId,
        args: &[Expr],
    ) -> Result<Ty, Diagnostic> {
        let def = self.fn_defs.get(&fn_ptr).cloned().expect(
            "'{name}' holds no function body — fn_defs feeds every \
             resolver; the checker records every accepted fn's literal",
        );
        if args.len() != def.params.len() {
            return Err(Diagnostic::ty(format!(
                "'{name}' takes {} argument(s), got {}",
                def.params.len(),
                args.len()
            )));
        }
        let stmt_position = std::mem::take(&mut self.stmt_position_call);
        let mut arg_tys = Vec::with_capacity(args.len());
        for a in args {
            arg_tys.push(self.check_expr(lat, a)?);
        }
        match &def.signature {
            None => {
                if let Some(d) = self.fn_defs.get_mut(&fn_ptr) {
                    d.signature = Some(arg_tys.clone());
                }
            }
            Some(fixed) => super::expand_call::enforce_monomorphic(lat, name, fixed, &arg_tys)?,
        }
        let body = def.body();
        if !stmt_position && !body_has_valued_return(body) {
            return Err(Diagnostic::ty(format!(
                "'{name}' is an expansion with no return — \
                 it produces no value"
            )));
        }

        // The compiled ABI's only capture channel is the env face:
        // stamp it (empty for capture-free fns) before the body check.
        self.ensure_compiled_env_face(lat, fn_ptr, name)?;
        // Ruling 5: the per-SCC union face (memoized per fn).
        self.apply_scc_union_face(lat, fn_ptr, name)?;

        if !self.body_checked.contains(&fn_ptr) {
            self.body_checked.insert(fn_ptr);
            self.check_compiled_body(lat, &def, fn_ptr, name, &arg_tys)?;
        }

        // The call→fn edge: the lowerer's compiled dispatch reads it.
        self.call_fns.entry(expr.id()).or_default().insert(fn_ptr);
        Ok(lat.resolve(&def.ret.clone()))
    }

    /// The once-guard body check: the inline expansion's frame/return
    /// machinery, MINUS the instance minting (no `instances` entry, no
    /// `instance_stack` push, no `children` filing, no event cursor).
    fn check_compiled_body(
        &mut self,
        lat: &mut UnknownStore,
        def: &crate::shape::facts::FnDef,
        fn_ptr: NodeId,
        name: &str,
        arg_tys: &[Ty],
    ) -> Result<(), Diagnostic> {
        let body = def.body();
        // Ruling 4: no fn literals inside a compiled body.
        for stmt in body {
            let mut probe = FnLiteralProbe { found: false };
            let _ = walk_stmts(&mut probe, std::slice::from_ref(stmt));
            if probe.found {
                return Err(Diagnostic::ty(format!(
                    "a fn literal cannot be created inside the compiled \
                     fn '{name}' — inner closures need the fat-closure \
                     ABI (F6b lifts this)"
                )));
            }
        }

        let rep = self.ctx.compiled_scc.get(&fn_ptr).copied();

        // NOTE: `inline_stack` is deliberately NOT pushed here. The
        // inline-chain name-resolution tier reads the TOP of that
        // stack — a fn literal's creation-time chain names its
        // SIBLINGS as non-fn bindings when the sibling's assignment
        // postdates the literal (the `local even, odd; even =
        // function... odd = function...` spelling), so pushing would
        // shadow the root fn home and every sibling call inside the
        // body would refuse. Every call to a marked fn inside the body
        // dispatches through the compiled route anyway (its site is in
        // `compiled_calls`), so no inline re-expansion can reach a
        // recursive fn from here; the lowerer's DAG panic remains the
        // structural backstop for override shapes.
        self.expansion_frame_bases.push(self.frames.len());
        self.expansion_params.push(def.params.clone());
        let break_base = self.expansion_break_bases.last().copied().unwrap_or(0) + self.loop_depth;
        self.expansion_break_bases.push(break_base);
        self.env_overrides.push(BTreeMap::new());
        let face = self.env_faces.get(&fn_ptr).cloned().unwrap_or_default();
        self.expansion_envs.push(Some(face));
        self.begin_scope();
        let param_depth = self.ctx.fn_body_depths.get(&fn_ptr).copied().unwrap_or(0);
        for (p, aty) in def.params.iter().zip(arg_tys.iter()) {
            let pty = lat.fresh();
            let key = super::super::BindingKey {
                depth: param_depth,
                name: p.as_str().into(),
                generation: 0,
            };
            self.declare_var(lat, p.clone(), pty.clone(), Some(key))?;
            lat.unify(&pty, aty)?;
        }
        self.push_return_ctx(def.ret.clone());
        let saved_loop_depth = std::mem::replace(&mut self.loop_depth, 0);
        self.fn_base_frames.push(self.frames.len());
        let saved_checking = self.checking_compiled;
        self.checking_compiled = Some(fn_ptr);
        self.check_block(lat, body);
        self.checking_compiled = saved_checking;
        self.fn_base_frames.pop();
        self.loop_depth = saved_loop_depth;
        let ret = match self.return_ctxs.pop() {
            Some(ReturnCtx::Internal(ty)) => lat.resolve(&ty),
            _ => unreachable!("push_return_ctx just pushed an Internal context"),
        };
        self.end_scope();
        self.expansion_frame_bases.pop();
        self.expansion_params.pop();
        self.expansion_break_bases.pop();
        self.env_overrides.pop();
        self.expansion_envs.pop();

        // Ruling 3: a closure-typed return leaves compiled fns refused.
        if matches!(ret, Ty::Closure(_)) {
            return Err(Diagnostic::ty(format!(
                "'{name}' returns a closure — a compiled fn's return \
                 carries flat cells only (F6b's fat closures lift this)"
            )));
        }
        // Ruling 5: record the member's return type for the
        // finish-time table-cycle check (resolved then).
        if let Some(rep) = rep {
            self.cycle_call_tys
                .entry(rep)
                .or_default()
                .push(ret.clone());
        }
        // Card F6a: the resolved return rides back into the fn's
        // FnDef — the compiled lowerer reads `fn_defs.ret` directly
        // (the inline path reads per-instance rets), and the
        // boundary-seed early return skips the finish-time resolution
        // for programs that never read `arg`. Compiled fns only: the
        // marks stay empty on every sealed compile, so the facts bytes
        // are unchanged there.
        if let Some(d) = self.fn_defs.get_mut(&fn_ptr) {
            d.ret = ret;
        }
        Ok(())
    }

    /// Stamp the env face a compiled body reads its captures through.
    /// The create_closure recipe (captures resolve while alive; depths
    /// and generations stamp from the collection), keyed so a face an
    /// earlier value-read created is kept and merely completed.
    pub(super) fn ensure_compiled_env_face(
        &mut self,
        lat: &mut UnknownStore,
        fn_ptr: NodeId,
        name: &str,
    ) -> Result<(), Diagnostic> {
        if self.env_faces.contains_key(&fn_ptr) {
            return Ok(());
        }
        let caps = self
            .ctx
            .fn_captures
            .get(&fn_ptr)
            .cloned()
            .unwrap_or_default();
        if caps.is_empty() {
            // The empty face must EXIST: the lowerer's compiled call
            // reads it for the null-vs-mint choice (Ruling 1).
            self.env_face_depths.insert(fn_ptr, BTreeMap::new());
            self.env_face_gens.insert(fn_ptr, BTreeMap::new());
            self.env_faces.insert(fn_ptr, BTreeMap::new());
            return Ok(());
        }
        let depths = self
            .ctx
            .fn_capture_depths
            .get(&fn_ptr)
            .cloned()
            .unwrap_or_default();
        let gens = self
            .ctx
            .fn_capture_gens
            .get(&fn_ptr)
            .cloned()
            .unwrap_or_default();
        let mut face: BTreeMap<String, Ty> = BTreeMap::new();
        for cap in &caps {
            let d = depths.get(cap).copied().unwrap_or(0);
            let g = gens.get(cap).copied().unwrap_or(0);
            let key = super::super::BindingKey {
                depth: d,
                name: cap.as_str().into(),
                generation: g,
            };
            let ty = match self.displaced.get(&key) {
                Some(ty) => Ok(ty.clone()),
                None => self.var_type_at_depth(lat, cap, d),
            }?;
            face.insert(cap.clone(), lat.resolve(&ty));
        }
        self.env_face_depths.insert(fn_ptr, depths);
        self.env_face_gens.insert(fn_ptr, gens);
        self.env_faces.insert(fn_ptr, face);
        let _ = name;
        Ok(())
    }

    /// Ruling 5: the per-SCC union face. Every member of a mutual
    /// recursion group carries the SAME env (the one creation mint),
    /// whose key set is the union of the members' faces; a member
    /// declares views only for the names it reads. A union capture not
    /// in scope at a member's creation refuses cleanly.
    pub(super) fn apply_scc_union_face(
        &mut self,
        lat: &mut UnknownStore,
        fn_ptr: NodeId,
        name: &str,
    ) -> Result<(), Diagnostic> {
        if self.scc_faces_applied.contains(&fn_ptr) {
            return Ok(());
        }
        self.scc_faces_applied.insert(fn_ptr);
        let Some(&rep) = self.ctx.compiled_scc.get(&fn_ptr) else {
            return Ok(());
        };
        let members: Vec<NodeId> = self
            .ctx
            .compiled_scc
            .iter()
            .filter(|(_, r)| **r == rep)
            .map(|(f, _)| *f)
            .collect();
        if members.len() < 2 {
            return Ok(());
        }
        for m in &members {
            self.ensure_compiled_env_face(lat, *m, name)?;
        }
        let mut union: BTreeMap<String, Option<Ty>> = BTreeMap::new();
        let mut depths: BTreeMap<String, usize> = BTreeMap::new();
        let mut gens: BTreeMap<String, u64> = BTreeMap::new();
        for m in &members {
            let face = self.env_faces.get(m).cloned().unwrap_or_default();
            let m_depths = self.env_face_depths.get(m).cloned().unwrap_or_default();
            let m_gens = self.env_face_gens.get(m).cloned().unwrap_or_default();
            for (n, t) in face {
                let e = union.entry(n).or_insert(None);
                match e {
                    None => *e = Some(t),
                    Some(prev) => {
                        lat.unify(prev, &t)?;
                    }
                }
            }
            for (n, d) in m_depths {
                depths.entry(n).or_insert(d);
            }
            for (n, g) in m_gens {
                gens.entry(n).or_insert(g);
            }
        }
        // Scope availability (round 2, audit fix 3): every union
        // capture must resolve at EVERY member's CREATION site. The
        // old `t.is_some()` test was a tautology — the union loop
        // above inserts `Some(t)` for every face entry, so the
        // refusal was dead code. Two real checks replace it:
        // (1) the capture's NAME was visible at the member's literal —
        //     the walk's creation chain (`fn_def_sites`) names every
        //     binding alive there (root fn homes are excluded from the
        //     chain, but a name that since became a root home had its
        //     root cell live all along, so the root-home map rescues
        //     it);
        // (2) a member that READS the capture reads THE SAME binding
        //     the union unified — same declaring depth, same
        //     generation (two members reading different generations of
        //     one name would otherwise share one env cell).
        // A member created before `local x = 1` whose sibling captures
        // `x` refuses here, before the lowerer's env mint can reach
        // the uninitialized slot.
        for n in union.keys() {
            let d = depths.get(n).copied().unwrap_or(0);
            let g = gens.get(n).copied().unwrap_or(0);
            for m in &members {
                let at_creation = self
                    .ctx
                    .fn_def_sites
                    .get(m)
                    .is_some_and(|chain| chain.contains_key(n.as_str()))
                    || self.root_fns.get(n).is_some_and(|ptr| ptr.is_some());
                if !at_creation {
                    return Err(Diagnostic::ty(format!(
                        "the recursion group's shared capture '{n}' is not in \
                         scope at every member's creation — mutual recursion \
                         over differing scopes refuses cleanly (Ruling 5)"
                    )));
                }
                let reader_gen = self
                    .ctx
                    .fn_capture_gens
                    .get(m)
                    .and_then(|gens| gens.get(n))
                    .copied();
                if let Some(gm) = reader_gen {
                    let dm = self
                        .ctx
                        .fn_capture_depths
                        .get(m)
                        .and_then(|depths| depths.get(n))
                        .copied()
                        .unwrap_or(0);
                    if dm != d || gm != g {
                        return Err(Diagnostic::ty(format!(
                            "the recursion group's shared capture '{n}' names a \
                             different binding at one member's creation — mutual \
                             recursion over differing scopes refuses cleanly \
                             (Ruling 5)"
                        )));
                    }
                }
            }
        }
        let union_face: BTreeMap<String, Ty> = union
            .into_iter()
            .map(|(n, t)| (n, t.expect("a union face entry carries its type")))
            .collect();
        for m in &members {
            self.env_face_depths.insert(*m, depths.clone());
            self.env_face_gens.insert(*m, gens.clone());
            self.env_faces.insert(*m, union_face.clone());
        }
        Ok(())
    }

    /// Ruling 5's finish-time check: a mutual-recursion cycle whose
    /// intra-cycle flows carry TABLES refuses (the cross-frame row
    /// ownership needs the two-pass summary fixpoint; scalar and
    /// env-read flows compile).
    pub(super) fn refuse_table_cycles(&mut self, lat: &mut UnknownStore) {
        let mut reps: Vec<NodeId> = self.cycle_call_tys.keys().copied().collect();
        reps.sort();
        for rep in reps {
            let members: Vec<NodeId> = self
                .ctx
                .compiled_scc
                .iter()
                .filter(|(_, r)| **r == rep)
                .map(|(f, _)| *f)
                .collect();
            if members.len() < 2 {
                continue;
            }
            // Round 2 (audit fix 4): the table may also ride a
            // PARAMETER across the cycle — inspect every member's
            // fixed signature, so a table-carrying mutual cycle
            // refuses whether the table rides a return value or a
            // parameter.
            for m in &members {
                let sig = self
                    .fn_defs
                    .get(m)
                    .and_then(|d| d.signature.clone())
                    .unwrap_or_default();
                if sig.iter().any(|t| matches!(lat.resolve(t), Ty::Tbl(_))) {
                    self.diagnostics.push(Diagnostic::ty(
                        "a mutual-recursion cycle carries a table across \
                         its frames — the compiled forms of table-carrying \
                         cycles arrive with the two-pass summary fixpoint",
                    ));
                    return;
                }
            }
            let tys = self.cycle_call_tys.get(&rep).cloned().unwrap_or_default();
            for ty in tys {
                if matches!(lat.resolve(&ty), Ty::Tbl(_)) {
                    self.diagnostics.push(Diagnostic::ty(
                        "a mutual-recursion cycle carries a table across \
                         its frames — the compiled forms of table-carrying \
                         cycles arrive with the two-pass summary fixpoint",
                    ));
                    return;
                }
            }
        }
    }
}
