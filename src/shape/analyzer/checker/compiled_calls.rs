use super::super::constraints::UnknownStore;
use super::type_helpers::body_has_valued_return;
use super::{Checker, FnSummary, ParamFate, ReturnCtx};
use crate::ast::{CtorKey, Expr, Loc, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::join_ty;
use crate::shape::ty::Ty;
use crate::visit::{Visitor, walk_expr, walk_stmts};
use std::collections::{BTreeMap, BTreeSet};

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
        self.expand_compiled_call_typed(
            lat,
            expr,
            name,
            fn_ptr,
            args,
            &arg_tys,
            stmt_position,
            false,
        )
    }

    /// Card F6b Stage 2a: the argument-checked body of the compiled
    /// call — the mono route's own machinery, shared verbatim with the
    /// divergent dispatch (which checks the call's arguments ONCE and
    /// runs this per target). The wrapper above is byte-identical to
    /// its old shape. `in_divergent` gates the W1 wall: a dispatch's
    /// targets are walled by the JOINED check in `expand_divergent_call`
    /// (the walk's call-site claim is keyed by the callee home the walk
    /// resolved — one of the targets — so the joined lookup consults
    /// every target's claim entry; the per-target rides must not
    /// double-check with a narrower key set).
    #[allow(clippy::too_many_arguments)]
    fn expand_compiled_call_typed(
        &mut self,
        lat: &mut UnknownStore,
        expr: &Expr,
        name: &str,
        fn_ptr: NodeId,
        args: &[Expr],
        arg_tys: &[Ty],
        stmt_position: bool,
        in_divergent: bool,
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
        match &def.signature {
            None => {
                if let Some(d) = self.fn_defs.get_mut(&fn_ptr) {
                    d.signature = Some(arg_tys.to_vec());
                }
            }
            Some(fixed) => super::expand_call::enforce_monomorphic(lat, name, fixed, arg_tys)?,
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
        // Card F6a hardening (compile-diff S3): the capture-channel
        // walls. A severed capture's poison and the compiled env drain
        // disagree across frames (the drain's contract is
        // per-creation), and a capture shared by two or more compiled
        // fns rides one binding through two env mints — each mint
        // boxes a cell-less binding for itself, and the box's death
        // law is per-inline-instance. Both refuse with the F7
        // citation; fn-valued captures stay exempt (the SCC's shared
        // env is the design). UNGATED on the surface mode: every
        // compiled fn — recursive fns under `--compile=auto`
        // included — rides the same holes.
        let face = self.env_faces.get(&fn_ptr).cloned().unwrap_or_default();
        for (cap, ty) in &face {
            if matches!(lat.resolve(ty), Ty::Closure(_) | Ty::ClosureSet(_)) {
                continue;
            }
            if self.snap.capture_severed.contains(cap) {
                return Err(Diagnostic::ty(format!(
                    "a compiled fn captures the severed binding \
                     '{cap}' — the sever's poison and the compiled \
                     env drain disagree across frames (F7's \
                     interprocedural ownership summaries)"
                )));
            }
            if matches!(lat.resolve(ty), Ty::Tbl(_)) && self.call_result_locals.contains(cap) {
                return Err(Diagnostic::ty(format!(
                    "a compiled fn captures the call-initialized binding \
                     '{cap}' — the capture's cell borrows the call's \
                     return, and the env-drain contract is per-creation \
                     (F7's interprocedural ownership summaries)"
                )));
            }
            let mut sharers = 0;
            for (f, caps) in &self.ctx.fn_captures {
                if caps.contains(cap) && self.ctx.compiled_fns.contains(f) {
                    sharers += 1;
                }
            }
            if sharers >= 2 {
                return Err(Diagnostic::ty(format!(
                    "the capture '{cap}' is shared by {sharers} \
                     compiled fns — each compiled env mints its own \
                     box for the binding, and the box's death law is \
                     per-inline-instance (F7's interprocedural \
                     ownership summaries)"
                )));
            }
        }
        // Ruling 5: the per-SCC union face (memoized per fn).
        self.apply_scc_union_face(lat, fn_ptr, name)?;

        if !self.body_checked.contains(&fn_ptr) {
            self.body_checked.insert(fn_ptr);
            self.check_compiled_body(lat, &def, fn_ptr, name, arg_tys)?;
        }

        // The call→fn edge: the lowerer's compiled dispatch reads it.
        self.call_fns.entry(expr.id()).or_default().insert(fn_ptr);
        // Card F7 Stage 1 (W1): the call-site param-store wall,
        // NARROWED to the per-site borrower claim. The callee's
        // `FnSummary` (checker-internal, position-keyed) names the
        // parameter positions its body — or its transitive compiled
        // callees through pass-through arguments — store rows through,
        // with the displacement keys (`None` = a dynamic key). The
        // wall refuses only when THIS site's argument is:
        //   * not an identifier and not a locally constructed table
        //     (its mint cannot be claimed per-site — `f(id(a))` keeps
        //     the wall), or
        //   * an identifier whose binding a live borrower of this
        //     frame — or any enclosing one — holds a row of at one of
        //     the displaced keys: the walk's own call-site claim
        //     (`call_site_borrows`) plus the transitive claim the
        //     pass-through enrichment derives
        //     (`transitive_call_site_borrows`). The claim's key
        //     predicate is `ghost_borrows_cell`'s: a dynamic displaced
        //     key overlaps every borrower, and a borrower whose own
        //     key is unknown overlaps every displaced key — the same
        //     semantics the default lane's keeps are planned from.
        // A locally constructed table stays exempt (the trap-3 mint
        // flag covers the callee's STORED rows), and a parameter
        // pass-through propagates the callee's fate into the enclosing
        // fn's summary before the same claim test — the enclosing call
        // site owns the verdict when no local claim forms here. The
        // walk's own fixpoint enrichment owns the authoritative
        // transitive records; this merge is the checker-side mirror
        // (monotone unions, so recursion SCCs converge, bounded by
        // `refuse_table_cycles` for table-carrying cycles).
        //
        // A divergent dispatch rides this per target (the dispatch's
        // per-target route), which IS the joined verdict: the site
        // refuses iff ANY target's check fires.
        if !in_divergent {
            let summary = self.fn_summaries.get(&fn_ptr).cloned().expect(
                "a compiled call's summary — the once-guard body check \
                     mints it before the wall reads it",
            );
            for (i, arg) in args.iter().enumerate() {
                let Some(p) = def.params.get(i) else {
                    continue;
                };
                let Some(fate) = summary.params.get(i) else {
                    continue;
                };
                let mut keys = fate.displace_keys.clone();
                keys.extend(fate.may_displace_keys.iter().copied());
                if keys.is_empty() {
                    continue;
                }
                if !fate.table_param {
                    continue;
                }
                if !matches!(lat.resolve(&arg_tys[i]), Ty::Tbl(_)) {
                    continue;
                }
                if matches!(arg, Expr::TableCtor { .. }) {
                    continue;
                }
                if let Some(cfn) = self.checking_compiled
                    && let Expr::Identifier { name: aname, .. } = arg
                    && cfn != fn_ptr
                    && let Some(k) = self
                        .fn_defs
                        .get(&cfn)
                        .and_then(|d| d.params.iter().position(|q| q == aname))
                {
                    self.merge_param_fate(cfn, k, fn_ptr, i);
                }
                let Expr::Identifier { name: aname, .. } = arg else {
                    return Err(w1_refusal(name, p));
                };
                // The capture-channel face: the argument rides the
                // current compiled fn's env — its housing lives
                // outside this frame, so the callee's displacement
                // would cross it. Stage 1 keeps this walled (the
                // env-face keep is Stage 2's).
                if let Some(cfn) = self.checking_compiled
                    && self
                        .ctx
                        .fn_captures
                        .get(&cfn)
                        .is_some_and(|caps| caps.contains(aname))
                {
                    return Err(w1_refusal(name, p));
                }
                let site = expr.id();
                if self.w1_claim_hits(site, i, &[(fn_ptr, p.clone())], &keys) {
                    return Err(w1_refusal(name, p));
                }
            }
        }
        // Card F6a hardening (compile-diff RC-1b): the call's type is
        // the body check's OWN verdict. `def` was cloned before the
        // once-guard body check, whose fn_defs.ret write-back is the
        // only reader the compiled path trusts (the boundary-seed early
        // return skips the finish-time resolution) — returning the
        // stale clone typed every first-dispatch call result with the
        // fresh Unknown seed, and any expression that read the result
        // (an index, a field) refused "cannot index ?" or typed loose.
        let ret = self
            .fn_defs
            .get(&fn_ptr)
            .map(|d| d.ret.clone())
            .unwrap_or_else(|| def.ret.clone());
        Ok(lat.resolve(&ret))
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
        // Card F6b Stage 2b (the Ruling 4 lift): fn literals inside a
        // compiled body are now FULL MEMBERS — an inner closure's
        // creation binds through the same LocalDecl face (FnDef,
        // capture set, the creation-site env face), its calls dispatch
        // through the compiled route (the once-guard body check
        // nests), and its fat-closure joins ride the Stage-2a
        // machinery inside this frame. The S3 walls below (the frame
        // borrow probe, the capture-channel walls, W1, W7) keep every
        // ownership hole armed verbatim.

        // Card F6a hardening (compile-diff S3): the frame-borrow probe.
        // The compiled body is shared by every call site, and the
        // displacement / release / park verdicts over its tables'
        // rows are per-inline-instance solve outputs — for a compiled
        // body they do not exist. The probe classifies each local
        // against the frame's caller-owned tables (table-typed
        // parameters and env-face captures) and their alias chains,
        // and refuses the mutation shapes whose ownership verdict
        // would have to cross the frame (F7's interprocedural
        // ownership summaries). UNGATED on the surface mode: every
        // compiled fn rides this path — a recursive fn's compiled
        // dispatch under `--compile=auto` carries the same holes.
        let mut borrow_probe = FrameBorrowProbe::new(
            &def.params,
            arg_tys,
            &self.env_faces.get(&fn_ptr).cloned().unwrap_or_default(),
        );
        for stmt in body {
            let _ = walk_stmts(&mut borrow_probe, std::slice::from_ref(stmt));
        }
        if !borrow_probe.diags.is_empty() {
            let mut diags = std::mem::take(&mut borrow_probe.diags);
            return Err(diags.remove(0));
        }
        // Card F7 Stage 1: the fn-level summary the call-site wall
        // (W1) reads at every dispatch — per parameter position, the
        // displacement keys the walk recorded for this fn's own
        // stores plus the transitive enrichment (its compiled
        // callees' stores through pass-through arguments), whether
        // any of those stores ride inside a loop, and the parameter's
        // table-typedness. The facts are the same records the
        // call-site claims are computed from, so the summary and the
        // claims can never disagree. Checker-internal (dump-excluded,
        // N1–N4).
        let mut summary = FnSummary {
            params: Vec::with_capacity(def.params.len()),
        };
        for (i, p) in def.params.iter().enumerate() {
            let mut displace_keys = self
                .ctx
                .fn_displace_params
                .get(&fn_ptr)
                .and_then(|m| m.get(p))
                .cloned()
                .unwrap_or_default();
            let mut may_displace_keys = self
                .ctx
                .fn_may_displace_params
                .get(&fn_ptr)
                .and_then(|m| m.get(p))
                .cloned()
                .unwrap_or_default();
            if let Some(tr) = self.ctx.fn_transitive_displace_params.get(&fn_ptr) {
                displace_keys.extend(tr.get(p).cloned().unwrap_or_default());
            }
            if let Some(tr) = self.ctx.fn_transitive_may_displace_params.get(&fn_ptr) {
                may_displace_keys.extend(tr.get(p).cloned().unwrap_or_default());
            }
            summary.params.push(ParamFate {
                table_param: matches!(arg_tys.get(i), Some(Ty::Tbl(_))),
                displace_keys,
                may_displace_keys,
                loop_nested: self.ctx.fn_loop_store_params.contains(&(fn_ptr, p.clone())),
            });
        }
        self.fn_summaries.insert(fn_ptr, summary);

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

        // Ruling 3 (Card F6b Stage 2b, the lift): a compiled fn may
        // return a closure ONLY when every returned target is
        // CAPTURE-FREE — the env word is null for every target, so the
        // single ptr return carries the fn word and the caller pairs
        // it with a null env (zero allocations, the D5 return ABI). A
        // CAPTURING return keeps the Ruling 3 wall (F7): the callee's
        // env housing would cross the frame boundary. The accepted
        // targets join `divergent_targets` — the lowering union's
        // "fns some dispatch may reach" set — so the `@alm_fn_N`
        // define the fn word names exists.
        if matches!(ret, Ty::Closure(_) | Ty::ClosureSet(_)) {
            let targets: Vec<NodeId> = match &ret {
                Ty::Closure(n) => vec![*n],
                Ty::ClosureSet(ts) => ts.clone(),
                _ => unreachable!("the match above narrowed the closure tys"),
            };
            let capturing = targets.iter().any(|t| {
                // Card F6b Stage 2b round 2 (the hardening): the face
                // alone can miss a capturing target whose compiled env
                // face was never ensured (an uncalled target) — the
                // walk's own capture set is complete before any
                // checking, so it answers too.
                self.env_faces.get(t).is_some_and(|f| !f.is_empty())
                    || self.ctx.fn_captures.get(t).is_some_and(|c| !c.is_empty())
            });
            if capturing {
                return Err(Diagnostic::ty(format!(
                    "'{name}' returns a closure — a compiled fn's return \
                     carries flat cells only (F6b's fat closures lift this)"
                )));
            }
            self.divergent_targets.extend(targets.iter().copied());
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
            // Card F6a hardening (compile-diff RC-1): the face types the
            // CREATION-site capture stamp — the same tier order the
            // inline capture declaration reads (capture_tys first,
            // expand_call.rs's declaration tiers) — never the live
            // call-site resolution alone, which a root rebind, a
            // shadow, or the body's own sub-walk records can taint
            // under the bare name. capture_tys already folded the
            // creation-time displaced verdict in (impl_core's stamp
            // prefers displaced), so the displaced lookup below stays
            // the fallback for a capture the stamp never typed.
            let ty = match self.capture_tys.get(&fn_ptr).and_then(|m| m.get(cap)) {
                Some(ty) => Ok(ty.clone()),
                None => match self.displaced.get(&key) {
                    Some(ty) => Ok(ty.clone()),
                    None => self.var_type_at_depth(lat, cap, d),
                },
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

    // ------------------------------------------------------------------
    // Card F6b Stage 1: the multi-target (fat-closure) dispatch
    // helpers — DORMANT under the Stage-1 guards (the mono-callee law
    // still holds at every call site: `lower_compiled_call` demands
    // exactly one callee). Stage 2's divergent-target dispatch invokes
    // these over the call's target set. Every lookup here is
    // TELEMETRY-FREE: the helpers read the checker's own maps
    // (`fn_defs`, `fn_summaries`) and never touch
    // `resolve_fn_binding` — no omni event can move (the F4 census
    // law). The target set is the caller's CALL-SITE-ORDERED slice: no
    // NodeId/PointId ordering participates in any verdict and no new
    // fact family is minted (N1–N4); nothing here writes the shape
    // facts, so the dumps stay byte-identical.
    // ------------------------------------------------------------------

    /// The multi-target signature law: every target's fixed signature
    /// must accept the call's argument types, and the targets' return
    /// types must unify to ONE return type — the `<ret>` the uniform
    /// indirect dispatch binds. A target with no fixed signature
    /// refuses (a compiled body needs its parameter types — the same
    /// law `lower_compiled_fn` enforces). With one target this is the
    /// mono path's own check, verbatim; the return-unify step rides
    /// the lattice's own laws (a divergent pair of closure returns
    /// still refuses until Stage 2 rules their value-level join).
    #[allow(dead_code)] // Card F6b Stage 2 hookup: the divergent-target dispatch
    pub(super) fn targets_signature(
        &mut self,
        lat: &mut UnknownStore,
        name: &str,
        targets: &[NodeId],
        arg_tys: &[Ty],
    ) -> Result<Ty, Diagnostic> {
        let mut ret: Option<Ty> = None;
        for ptr in targets {
            let Some(def) = self.fn_defs.get(ptr).cloned() else {
                return Err(Diagnostic::ty(format!(
                    "'{name}' targets a fn with no recorded body — \
                     fn_defs feeds every resolver"
                )));
            };
            let Some(fixed) = def.signature.clone() else {
                return Err(Diagnostic::ty(format!(
                    "'{name}' targets a fn with no fixed signature — \
                     parameters are typed by their first call"
                )));
            };
            if fixed.len() != arg_tys.len() {
                return Err(Diagnostic::ty(format!(
                    "'{name}' takes {} argument(s), got {}",
                    fixed.len(),
                    arg_tys.len()
                )));
            }
            super::expand_call::enforce_monomorphic(lat, name, &fixed, arg_tys)?;
            let r = lat.resolve(&def.ret);
            match &ret {
                None => ret = Some(r),
                Some(prev) => lat.unify(prev, &r)?,
            }
        }
        Ok(ret.unwrap_or_else(|| lat.fresh()))
    }

    /// Card F7 Stage 1: the checker-side transitive merge — a
    /// pass-through argument makes the callee's param-store fates the
    /// enclosing fn's own. The walk's fixpoint enrichment owns the
    /// authoritative records (the summary mint reads them), so this
    /// union is a defense-in-depth mirror: monotone (set unions, a
    /// boolean or), convergent over recursion SCCs, and inherited
    /// stores always land in the may-displace bucket (the walk's arm
    /// depth owns the precise placement).
    fn merge_param_fate(
        &mut self,
        outer: NodeId,
        outer_pos: usize,
        callee: NodeId,
        callee_pos: usize,
    ) {
        if callee == outer {
            // A self-call's fates are the fn's own summary — the
            // walk's enrichment already carries the self-cycle's
            // propagation, and merging a summary into itself
            // mid-check would read an in-progress map.
            return;
        }
        let Some(fate) = self
            .fn_summaries
            .get(&callee)
            .and_then(|s| s.params.get(callee_pos))
            .cloned()
        else {
            return;
        };
        let Some(summary) = self.fn_summaries.get_mut(&outer) else {
            return;
        };
        let Some(f) = summary.params.get_mut(outer_pos) else {
            return;
        };
        for k in fate.displace_keys {
            f.may_displace_keys.insert(k);
        }
        for k in fate.may_displace_keys {
            f.may_displace_keys.insert(k);
        }
        f.loop_nested |= fate.loop_nested;
    }

    /// Card F6b Stage 2a: the DIVERGENT dispatch — a call whose callee
    /// value holds two or more fn literals (the W6 lift's
    /// `Ty::ClosureSet`). The call's arguments check ONCE; each target
    /// then rides the mono compiled-call route verbatim (signature
    /// fix/enforce, the env face, the capture-channel walls, the
    /// once-guard body check, the W1 wall, the `call_fns` set), so the
    /// dispatch is exactly as sound as its targets. The call's type is
    /// the targets' UNIFIED return (the uniform indirect dispatch
    /// binds one `<ret>`), and the callee name registers as a
    /// compiled-fn alias so the W7' root-stream tracker covers the
    /// dispatch's fresh-table returns. TELEMETRY-FREE: no
    /// `resolve_fn_binding`, no omni events.
    pub(super) fn expand_divergent_call(
        &mut self,
        lat: &mut UnknownStore,
        expr: &Expr,
        name: &str,
        targets: &[NodeId],
        args: &[Expr],
    ) -> Result<Ty, Diagnostic> {
        let stmt_position = std::mem::take(&mut self.stmt_position_call);
        let mut arg_tys = Vec::with_capacity(args.len());
        for a in args {
            arg_tys.push(self.check_expr(lat, a)?);
        }
        // Card F6b Stage 2a (the witness): the dispatch's site and its
        // merge-ordered targets are the fact the lowerer's mark union
        // and routing read. `call_fns` accumulates across inline
        // instances (a site keyed by its AST node is shared), so it can
        // name a multi-entry set for a per-instance MONO site — these
        // two are populated ONLY where the value's type was the set.
        self.divergent_calls.insert(expr.id(), targets.to_vec());
        self.divergent_targets.extend(targets.iter().copied());
        let mut ret: Option<Ty> = None;
        for ptr in targets {
            let r = self.expand_compiled_call_typed(
                lat,
                expr,
                name,
                *ptr,
                args,
                &arg_tys,
                stmt_position,
                true,
            )?;
            match &ret {
                None => ret = Some(r),
                Some(prev) => {
                    if *prev != r {
                        lat.unify(prev, &r)?;
                        // Card F6b Stage 2a (the audit fix): the
                        // unification may MERGE two divergent closures —
                        // the flow type is the JOIN of the RESOLVED
                        // pair, never the raw right operand.
                        let p_res = lat.resolve(prev);
                        let r_res = lat.resolve(&r);
                        let divergent = matches!(&p_res, Ty::Closure(_) | Ty::ClosureSet(_))
                            && matches!(&r_res, Ty::Closure(_) | Ty::ClosureSet(_))
                            && p_res != r_res;
                        ret = Some(if divergent {
                            join_ty(&p_res, &r_res)
                        } else {
                            r_res
                        });
                    }
                }
            }
        }
        // Card F7 Stage 1 (W1): the JOINED wall over the dispatch's
        // target set. The per-target rides above check with their own
        // summaries but skip the wall (the walk's call-site claim is
        // keyed by the callee home the walk resolved — one of the
        // targets — so a per-target lookup can miss). Here the fates
        // join across ALL targets: the site refuses iff ANY target
        // stores a position whose keys this site's argument binding is
        // claimed at, under ANY target's claim entry. The targets'
        // summaries exist (their body checks just ran), so the join is
        // the dispatch's real verdict.
        self.w1_divergent_wall(lat, expr, name, targets, args, &arg_tys)?;

        // The W7' root-stream tracker keys compiled dispatches through
        // the alias set; a divergent dispatch's targets are all
        // compiled (their bodies just checked), so the name joins it.
        self.compiled_fn_aliases.insert(name.to_string());
        Ok(ret.unwrap_or_else(|| lat.fresh()))
    }

    /// Card F7 Stage 1: the divergent dispatch's joined W1 wall — the
    /// mono wall's per-argument logic with the fates and the claim
    /// lookups joined across the target set.
    fn w1_divergent_wall(
        &mut self,
        lat: &mut UnknownStore,
        expr: &Expr,
        name: &str,
        targets: &[NodeId],
        args: &[Expr],
        arg_tys: &[Ty],
    ) -> Result<(), Diagnostic> {
        for (i, arg) in args.iter().enumerate() {
            // Per target: its own param name at this position and its
            // own fate — the claims are keyed by the callee's param
            // NAME, and two targets may spell position i differently
            // (the positional union law).
            let mut per_target: Vec<(NodeId, String, super::ParamFate)> = Vec::new();
            for ptr in targets {
                let Some(fate) = self
                    .fn_summaries
                    .get(ptr)
                    .and_then(|s| s.params.get(i))
                    .cloned()
                else {
                    continue;
                };
                let Some(p) = self.fn_defs.get(ptr).and_then(|d| d.params.get(i)).cloned() else {
                    continue;
                };
                per_target.push((*ptr, p, fate));
            }
            let Some((_, p, _)) = per_target.first() else {
                continue;
            };
            let mut keys: BTreeSet<Option<i64>> = BTreeSet::new();
            let mut table = false;
            for (_, _, fate) in &per_target {
                keys.extend(fate.displace_keys.iter().copied());
                keys.extend(fate.may_displace_keys.iter().copied());
                table |= fate.table_param;
            }
            if keys.is_empty() || !table {
                continue;
            }
            if !matches!(lat.resolve(&arg_tys[i]), Ty::Tbl(_)) {
                continue;
            }
            if matches!(arg, Expr::TableCtor { .. }) {
                continue;
            }
            if let Some(cfn) = self.checking_compiled
                && let Expr::Identifier { name: aname, .. } = arg
                && let Some(k) = self
                    .fn_defs
                    .get(&cfn)
                    .and_then(|d| d.params.iter().position(|q| q == aname))
            {
                for (ptr, _, _) in &per_target {
                    self.merge_param_fate(cfn, k, *ptr, i);
                }
            }
            let Expr::Identifier { name: aname, .. } = arg else {
                return Err(w1_refusal(name, p));
            };
            // The capture-channel face, joined: the argument rides the
            // current compiled fn's env — Stage 1 keeps this walled.
            if let Some(cfn) = self.checking_compiled
                && self
                    .ctx
                    .fn_captures
                    .get(&cfn)
                    .is_some_and(|caps| caps.contains(aname))
            {
                return Err(w1_refusal(name, p));
            }
            let site = expr.id();
            let who: Vec<(NodeId, String)> = per_target
                .iter()
                .map(|(ptr, p, _)| (*ptr, p.clone()))
                .collect();
            if self.w1_claim_hits(site, i, &who, &keys) {
                return Err(w1_refusal(name, p));
            }
        }
        Ok(())
    }

    /// Card F7 Stage 1 Round 2: the shared borrower-claim verdict —
    /// the ONE intersection check both the mono wall and the dispatch's
    /// joined wall run: the walk's per-callee claims and the transitive
    /// claims under each (callee home, param name) pair, plus the site
    /// borrower census with its two wildcard faces (a dynamic displaced
    /// key overlaps every claimed key; a dynamic borrower overlaps
    /// every displaced key). A mono compiled call whose callee the walk
    /// could not resolve to a single fn home (a Ruling-3 capture-free
    /// returned fn bound to a local, among them) has no per-callee
    /// claim entry — the census is its claim source — so sharing this
    /// helper keeps the mono route and the dispatch route equally
    /// walled.
    fn w1_claim_hits(
        &self,
        site: NodeId,
        pos: usize,
        who: &[(NodeId, String)],
        keys: &BTreeSet<Option<i64>>,
    ) -> bool {
        let mut claimed: BTreeSet<Option<i64>> = BTreeSet::new();
        for (ptr, param) in who {
            if let Some(ks) = self
                .ctx
                .call_site_borrows
                .get(&(*ptr, site))
                .and_then(|m| m.get(param))
            {
                claimed.extend(ks.iter().copied());
            }
            if let Some(ks) = self
                .ctx
                .transitive_call_site_borrows
                .get(&(*ptr, site))
                .and_then(|m| m.get(param))
            {
                claimed.extend(ks.iter().copied());
            }
        }
        if claimed.iter().any(|k| keys.contains(k)) {
            return true;
        }
        let Some((census_keys, census_any)) = self.ctx.call_site_borrow_census.get(&(site, pos))
        else {
            return false;
        };
        census_keys.iter().any(|k| keys.contains(k))
            || (keys.contains(&None) && !census_keys.is_empty())
            || (*census_any && !keys.is_empty())
    }
}

// ---------------------------------------------------------------- frame-borrow probe

/// Card F6a hardening (compile-diff S3): how a compiled body's local
/// relates to the frame's caller-owned tables. Table-typed parameters
/// and env-face captures ride the caller's frame; the displacement,
/// release, and park verdicts over their rows are per-inline-instance
/// solve outputs and do not exist for the shared compiled body (F7's
/// interprocedural ownership summaries).
#[derive(Clone, Copy, PartialEq)]
enum FrameOrigin {
    Param,
    Capture,
}

#[derive(Clone, Copy, PartialEq)]
enum FrameKind {
    /// A table whose housing lives in the caller's frame: a table
    /// parameter, a table-typed env capture, or a local alias chain
    /// of one.
    Frame(FrameOrigin),
    /// A local bound to a row read out of a frame table (`local r =
    /// t[0]`) — the borrower lives in this frame, the housing does
    /// not.
    FrameRow,
    /// A local bound to a call result — its ownership contract is
    /// interprocedural.
    CallResult,
    Other,
}

/// The one-pass probe over a compiled body. Collects the refusals
/// (the first one becomes the compile's diagnostic) and the fn-level
/// fact the call-site wall reads at every dispatch: the table-typed
/// parameters the body stores rows into.
struct FrameBorrowProbe {
    scopes: Vec<BTreeMap<String, FrameKind>>,
    /// (base, key-spelling) -> the same-frame locals borrowing the
    /// slot's row; a later store over the slot displaces a borrowed
    /// row (W7). A nil rebind of the borrower retires its claims.
    borrowed: BTreeMap<(String, String), BTreeSet<String>>,
    /// local -> the frame's canonical root binding the local aliases
    /// (a param or capture name; seeds map to themselves). The
    /// stored-param fact records the ROOT's name, so an alias-chain
    /// store credits the parameter the call site bound.
    frame_root: BTreeMap<String, String>,
    cond_depth: usize,
    diags: Vec<Diagnostic>,
}

impl FrameBorrowProbe {
    fn new(params: &[String], arg_tys: &[Ty], face: &BTreeMap<String, Ty>) -> Self {
        let mut seed = BTreeMap::new();
        let mut frame_root = BTreeMap::new();
        for (p, ty) in params.iter().zip(arg_tys.iter()) {
            if matches!(ty, Ty::Tbl(_)) {
                seed.insert(p.clone(), FrameKind::Frame(FrameOrigin::Param));
                frame_root.insert(p.clone(), p.clone());
            }
        }
        for (cap, ty) in face {
            if matches!(ty, Ty::Tbl(_)) {
                seed.insert(cap.clone(), FrameKind::Frame(FrameOrigin::Capture));
                frame_root.insert(cap.clone(), cap.clone());
            }
        }
        Self {
            scopes: vec![seed],
            borrowed: BTreeMap::new(),
            frame_root,
            cond_depth: 0,
            diags: Vec::new(),
        }
    }

    fn kind_of(&self, name: &str) -> FrameKind {
        for scope in self.scopes.iter().rev() {
            if let Some(kind) = scope.get(name) {
                return *kind;
            }
        }
        FrameKind::Other
    }

    fn key_spelling(key: &Expr) -> String {
        match key {
            Expr::Integer { value, .. } => format!("{value}"),
            Expr::String { value, .. } => format!("s:{value}"),
            _ => "?".to_string(),
        }
    }

    fn base_name(obj: &Expr) -> Option<String> {
        match obj {
            Expr::Identifier { name, .. } => Some(name.clone()),
            Expr::Index { obj: inner, .. } | Expr::Field { obj: inner, .. } => {
                Self::base_name(inner)
            }
            _ => None,
        }
    }

    /// A row read out of `obj`'s table: the declared local becomes the
    /// slot's same-frame borrower (W7's subject), and the local's own
    /// kind follows the base.
    fn note_borrow(&mut self, obj: &Expr, kspel: &str, borrower: &str) -> FrameKind {
        let Some(base) = Self::base_name(obj) else {
            return FrameKind::Other;
        };
        match self.kind_of(&base) {
            FrameKind::Frame(_) => {
                self.borrowed
                    .entry((base, kspel.to_string()))
                    .or_default()
                    .insert(borrower.to_string());
                FrameKind::FrameRow
            }
            FrameKind::CallResult => {
                self.borrowed
                    .entry((base, kspel.to_string()))
                    .or_default()
                    .insert(borrower.to_string());
                FrameKind::CallResult
            }
            other => other,
        }
    }

    fn classify_init(&mut self, expr: &Expr, borrower: &str) -> FrameKind {
        match expr {
            Expr::Identifier { name, .. } => self.kind_of(name),
            Expr::Index { obj, key, .. } => {
                self.note_borrow(obj, &Self::key_spelling(key), borrower)
            }
            Expr::Field { obj, name, .. } => self.note_borrow(obj, &format!("s:{name}"), borrower),
            Expr::Call { .. } => FrameKind::CallResult,
            _ => FrameKind::Other,
        }
    }

    fn retire_borrower(&mut self, name: &str) {
        self.borrowed.retain(|_, borrowers| {
            borrowers.remove(name);
            !borrowers.is_empty()
        });
    }
}

impl Visitor for FrameBorrowProbe {
    type Break = std::convert::Infallible;

    fn visit_local_decl(
        &mut self,
        names: &[String],
        exprs: &[Expr],
        _loc: Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        for (i, name) in names.iter().enumerate() {
            let kind = exprs
                .get(i)
                .map(|e| self.classify_init(e, name))
                .unwrap_or(FrameKind::Other);
            if matches!(kind, FrameKind::Frame(_))
                && let Some(Expr::Identifier { name: src, .. }) = exprs.get(i)
            {
                let root = self
                    .frame_root
                    .get(src)
                    .cloned()
                    .unwrap_or_else(|| src.clone());
                self.frame_root.insert(name.clone(), root);
            }
            if let Some(scope) = self.scopes.last_mut() {
                scope.insert(name.clone(), kind);
            }
        }
        for e in exprs {
            walk_expr(self, e)?;
        }
        Ok(())
    }

    fn visit_assignment(
        &mut self,
        name: &str,
        expr: &Expr,
        _loc: Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        match self.kind_of(name) {
            FrameKind::Frame(_) => {
                if matches!(expr, Expr::Nil { .. }) {
                    self.diags.push(Diagnostic::ty(format!(
                        "a compiled fn releases '{name}' — the table's \
                         housing lives in the caller's frame, and the \
                         cross-frame release needs the interprocedural \
                         ownership summaries (F7)"
                    )));
                    return Ok(());
                }
                if self.cond_depth > 0 {
                    self.diags.push(Diagnostic::ty(format!(
                        "a compiled fn rebinds the borrowed alias '{name}' \
                         on a conditional path — its scope-exit ownership \
                         diverges across the compiled frame (F7's \
                         interprocedural ownership summaries)"
                    )));
                    return Ok(());
                }
            }
            FrameKind::FrameRow if self.cond_depth == 0 => {
                // The retirement is unconditional ONLY on a
                // straight-line path: inside a conditional arm the
                // borrow may survive (the arm may not run), so the
                // claim stands and a later store still refuses (W7).
                self.retire_borrower(name);
            }
            FrameKind::FrameRow => {}
            _ => {}
        }
        let kind = self.classify_init(expr, name);
        if matches!(kind, FrameKind::Frame(_))
            && let Expr::Identifier { name: src, .. } = expr
        {
            let root = self
                .frame_root
                .get(src)
                .cloned()
                .unwrap_or_else(|| src.clone());
            self.frame_root.insert(name.to_string(), root);
        }
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), kind);
        }
        walk_expr(self, expr)
    }

    fn visit_index_assign(
        &mut self,
        obj: &Expr,
        key: &Expr,
        value: &Expr,
        _loc: Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        let kspel = Self::key_spelling(key);
        if let Some(base) = Self::base_name(obj) {
            match self.kind_of(&base) {
                FrameKind::Frame(_) => {
                    // W4: parking a frame table into a slot moves a row
                    // whose owner stays in the caller's frame (the p5c
                    // interproc move law's compiled face).
                    if let Expr::Identifier { name: v, .. } = value
                        && matches!(self.kind_of(v), FrameKind::Frame(_))
                    {
                        self.diags.push(Diagnostic::ty(format!(
                            "a compiled fn moves '{v}' into a table slot — \
                             the moved row's owner stays in the caller's \
                             frame (F7's interprocedural ownership summaries)"
                        )));
                        return Ok(());
                    }
                    // W2: a fresh row stored into a caller-owned CAPTURE
                    // (or its alias) displaces the slot's occupant — the
                    // displaced row's verdict is per-inline-instance.
                    // The param-origin stores' law is the call-site wall
                    // (W1), whose mint flag covers locally constructed
                    // arguments.
                    if matches!(self.kind_of(&base), FrameKind::Frame(FrameOrigin::Capture))
                        && matches!(value, Expr::TableCtor { .. })
                    {
                        self.diags.push(Diagnostic::ty(format!(
                            "a compiled fn stores a fresh row into the \
                             captured table '{base}' — the displaced row's \
                             owner lives in the caller's frame, and the \
                             displacement verdicts are per-inline-instance \
                             (F7's interprocedural ownership summaries)"
                        )));
                        return Ok(());
                    }
                }
                FrameKind::FrameRow => {
                    // W2 (row alias): a fresh row stored through a row
                    // read of a frame table mutates the caller-housed
                    // row itself.
                    if matches!(value, Expr::TableCtor { .. }) {
                        self.diags.push(Diagnostic::ty(format!(
                            "a compiled fn stores through the borrowed row \
                             '{base}' — the row's housing lives in the \
                             caller's frame (F7's interprocedural \
                             ownership summaries)"
                        )));
                        return Ok(());
                    }
                }
                _ => {}
            }
            // W7: a same-frame borrow of this slot followed by a store
            // displaces a row a local of this frame still borrows.
            if self
                .borrowed
                .keys()
                .any(|(b, k)| *b == base && (*k == kspel || *k == "?" || kspel == "?"))
            {
                self.diags.push(Diagnostic::ty(format!(
                    "a compiled fn overwrites '{base}[{kspel}]' while a \
                     local of this frame still borrows the row it held — \
                     the displacement's keep verdict is \
                     per-inline-instance (F7's interprocedural ownership \
                     summaries)"
                )));
                return Ok(());
            }
        }
        walk_expr(self, obj)?;
        walk_expr(self, key)?;
        walk_expr(self, value)
    }

    fn visit_table_ctor(
        &mut self,
        entries: &[(CtorKey, Expr)],
        _line: u32,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        for (k, v) in entries {
            if let Expr::Identifier { name: vname, .. } = v
                && matches!(self.kind_of(vname), FrameKind::Frame(_))
            {
                self.diags.push(Diagnostic::ty(format!(
                    "a compiled fn parks '{vname}' into a record field — \
                     the parked row's owner stays in the caller's frame \
                     (F7's interprocedural ownership summaries)"
                )));
                return Ok(());
            }
            if let CtorKey::Expr(ke) = k {
                walk_expr(self, ke)?;
            }
            walk_expr(self, v)?;
        }
        Ok(())
    }

    fn visit_while(
        &mut self,
        condition: &Expr,
        body: &[Stmt],
        _loc: Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        self.scopes.push(BTreeMap::new());
        self.cond_depth += 1;
        let roots = self.frame_root.clone();
        let r = walk_expr(self, condition).and_then(|_| walk_stmts(self, body));
        self.cond_depth -= 1;
        self.frame_root = roots;
        self.scopes.pop();
        r
    }

    fn visit_if(
        &mut self,
        condition: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        _loc: Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        walk_expr(self, condition)?;
        // Each arm walks against the PRE-ARM borrow set and root map:
        // a then-arm borrow must not bleed into the else arm, and an
        // arm's inner-scope aliases die with the arm. The arms' NEW
        // borrows union afterwards — the store after the `if` cannot
        // know which arm ran, so a borrow minted on either path
        // stands.
        self.scopes.push(BTreeMap::new());
        self.cond_depth += 1;
        let roots = self.frame_root.clone();
        let borrowed_before = self.borrowed.clone();
        let r = walk_stmts(self, then_body);
        self.cond_depth -= 1;
        let then_borrows = std::mem::replace(&mut self.borrowed, borrowed_before);
        self.frame_root = roots;
        self.scopes.pop();
        r?;
        self.scopes.push(BTreeMap::new());
        self.cond_depth += 1;
        let roots = self.frame_root.clone();
        let r = walk_stmts(self, else_body);
        self.cond_depth -= 1;
        self.frame_root = roots;
        self.scopes.pop();
        r?;
        for (slot, borrowers) in then_borrows {
            self.borrowed.entry(slot).or_default().extend(borrowers);
        }
        Ok(())
    }

    fn visit_do(&mut self, body: &[Stmt], _loc: Loc, _id: NodeId) -> Result<(), Self::Break> {
        self.scopes.push(BTreeMap::new());
        let roots = self.frame_root.clone();
        let r = walk_stmts(self, body);
        self.frame_root = roots;
        self.scopes.pop();
        r
    }

    fn visit_function(
        &mut self,
        _params: &[String],
        _body: &[Stmt],
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        // Ruling 4 refuses fn literals inside compiled bodies before
        // this probe runs; the probe never descends into one.
        Ok(())
    }
}

/// Card F7 Stage 1: the W1 refusal — the wall's own wording, unchanged
/// from the blanket wall's, so the 15 remaining allowlist entries in
/// `test.lua` keep matching their cases without churn.
fn w1_refusal(name: &str, p: &str) -> Diagnostic {
    Diagnostic::ty(format!(
        "the compiled fn '{name}' stores into its parameter \
         '{p}' — the argument's rows may be borrowed across \
         the compiled frame, and the displacement verdicts are \
         per-inline-instance (F7's interprocedural ownership \
         summaries); pass a locally constructed table"
    ))
}
