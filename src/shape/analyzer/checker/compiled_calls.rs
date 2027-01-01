use super::super::RetReadKey;
use super::super::constraints::UnknownStore;
use super::type_helpers::{body_has_valued_return, key_spelling};
use super::{Checker, FnSummary, ParamFate, ParamReads, ReturnCtx, W1LiftCandidate};
use crate::ast::{CtorKey, Expr, Loc, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::join_ty;
use crate::shape::ty::Ty;
use crate::visit::{Visitor, walk_expr, walk_stmts};
use std::collections::{BTreeMap, BTreeSet};

impl Checker {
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
        // Card 3e Family A: a compiled callee whose every return path
        // hands back a param-row-read — `ParamRowAttached` minus the
        // pure bare-param passthroughs, with recorded read keys — marks
        // its call so a ctor/cell store of the result refuses. A bare
        // passthrough (`return p`, `id(t)`) never marks.
        if !in_divergent
            && self.ctx.ret_origin.get(&fn_ptr) == Some(&crate::shape::RetOrigin::ParamRowAttached)
            && !self.ctx.pure_passthrough.contains_key(&fn_ptr)
            && self
                .ctx
                .ret_param_reads
                .get(&fn_ptr)
                .is_some_and(|m| !m.is_empty())
        {
            self.call_param_row_reads.insert(expr.id());
        }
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

        self.ensure_compiled_env_face(lat, fn_ptr, name)?;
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
            if matches!(lat.resolve(ty), Ty::Tbl(_))
                && self
                    .call_result_locals
                    .contains(&(self.bind_depth_of(cap), cap.to_string()))
            {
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
        self.apply_scc_union_face(lat, fn_ptr, name)?;

        if !self.body_checked.contains(&fn_ptr) {
            self.body_checked.insert(fn_ptr);
            self.check_compiled_body(lat, &def, fn_ptr, name, arg_tys)?;
        }

        self.call_fns.entry(expr.id()).or_default().insert(fn_ptr);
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
                // Stage 2b-2b: the argument face accepts a plain
                // identifier AND a verified pure-passthrough chain
                // (`f(id(a))`, `f(id(id(a)))`) — root callers only (the
                // 2b-1 gate keeps compiled bodies walled), the walk's
                // chain marker AND this Checker's own per-hop
                // re-verification must both hold
                let arg_is_identifier = matches!(arg, Expr::Identifier { .. });
                let arg_ident: Option<String> = match arg {
                    Expr::Identifier { name, .. } => Some(name.clone()),
                    _ => {
                        if self.checking_compiled.is_none()
                            && self.ctx.passthrough_claim_sites.contains(&(expr.id(), i))
                            && let Some(base) = self.verified_passthrough_base(arg)
                        {
                            Some(base)
                        } else {
                            None
                        }
                    }
                };
                let Some(aname) = arg_ident.as_deref() else {
                    return Err(w1_refusal(name, p));
                };
                // the fail-closed guard (F7 Stage 2b-2b, the P-multi-id
                // defense): a call-result argument whose origin is
                // neither FreshOwned nor a tracked passthrough local is
                // a displacement the plan cannot name — refuse
                // unconditionally (Oversight fix 1e: the claim-maps
                // conjunct is GONE — a conditional merge of FreshOwned +
                // pick must not slip through on make_fresh's claims; the
                // pre-patch face stayed silent and lowered keepless)
                let arg_depth = self.bind_depth_of(aname);
                if arg_is_identifier
                    && self
                        .call_result_locals
                        .contains(&(arg_depth, aname.to_string()))
                    && !self
                        .call_result_origins
                        .get(&(arg_depth, aname.to_string()))
                        .is_some_and(|o| *o == crate::shape::RetOrigin::FreshOwned)
                    && !self
                        .passthrough_locals
                        .contains(&(arg_depth, aname.to_string()))
                {
                    return Err(w1_refusal(name, p));
                }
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
                    // the lift predicate (F7 Stage 2b-1): the claim
                    // must be backed by concrete keys the callee's OWN
                    // stores displace, backed by exactly one live
                    // unshadowed non-returned borrower binding the
                    // caller probe can name. Anything less stays
                    // refused here; a candidate that passes every
                    // local condition still waits for the fold's
                    // component-wide verdict (Checker::finish), which
                    // disqualifies addr-taken / divergent callees by
                    // re-raising this same refusal.
                    let hits = self.w1_concrete_hits(site, i, fn_ptr, p, &keys);
                    if hits.is_empty()
                        || !self.w1_lift_candidate(site, i, fn_ptr, p, &hits, &keys, name)
                    {
                        return Err(w1_refusal(name, p));
                    }
                }
            }
        }
        let ret = self
            .fn_defs
            .get(&fn_ptr)
            .map(|d| d.ret.clone())
            .unwrap_or_else(|| def.ret.clone());
        Ok(lat.resolve(&ret))
    }

    fn check_compiled_body(
        &mut self,
        lat: &mut UnknownStore,
        def: &crate::shape::facts::FnDef,
        fn_ptr: NodeId,
        name: &str,
        arg_tys: &[Ty],
    ) -> Result<(), Diagnostic> {
        let body = def.body();

        let mut returned = super::ReturnedCollector::default();
        for stmt in body {
            let _ = walk_stmts(&mut returned, std::slice::from_ref(stmt));
        }
        let returned = returned.finish();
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
            // Card 3e Family A: the compiled body's parameters are the
            // anchor of the param-alias/param-row-read tracking.
            if let Some(frame) = self.frames.last_mut() {
                frame.param_aliases.insert(p.clone());
            }
        }
        self.push_return_ctx(def.ret.clone());
        let saved_loop_depth = std::mem::replace(&mut self.loop_depth, 0);
        self.fn_base_frames.push(self.frames.len());
        let saved_checking = self.checking_compiled;
        self.checking_compiled = Some(fn_ptr);
        // the probe map's re-entrancy guardrail: a nested
        // check_compiled_body (a compiled call checked inside this
        // body's walk) takes this body's partial map out, records into
        // its own fresh map, and restores this one at its exit — the
        // callee's decls can never collide with or wipe the caller's
        let saved_probe_decl_tys = std::mem::take(&mut self.probe_decl_tys);
        let diags_before = self.diagnostics.len();
        self.check_block(lat, body);
        self.checking_compiled = saved_checking;
        let raw_decl_tys = std::mem::replace(&mut self.probe_decl_tys, saved_probe_decl_tys);
        self.fn_base_frames.pop();
        self.loop_depth = saved_loop_depth;
        let ret = match self.return_ctxs.pop() {
            Some(ReturnCtx::Internal(ty, _)) => lat.resolve(&ty),
            _ => unreachable!("push_return_ctx just pushed an Internal context"),
        };
        self.end_scope();
        self.expansion_frame_bases.pop();
        self.expansion_params.pop();
        self.expansion_break_bases.pop();
        self.env_overrides.pop();
        self.expansion_envs.pop();

        // the borrow probe runs AFTER the body's own typecheck: the
        // checker's walk recorded every decl/assignment binding's exact
        // at-point type into probe_decl_tys (harvested above), so the
        // probe gates its borrows and displacement keeps on the same
        // resolved types the register allocator will see.
        //
        // (Option A, F7 P0b wip2): the probe ALWAYS runs — its walls are
        // the compiled lane's historical first surface (the xfailed
        // compiled-lane divergences were minted by these walls
        // preempting check_block), so a probe wall truncates
        // check_block's latent diagnostics before it returns and the
        // surfaced error is exactly the probe's. The plans mint only for
        // a body the typecheck accepted: a half-checked body must not
        // feed the lowerer.
        let check_failed = self.diagnostics.len() > diags_before;
        let mut decl_tys = BTreeMap::new();
        for ((stmt, name), ty) in raw_decl_tys {
            decl_tys.insert((stmt, name), lat.resolve(&ty));
        }
        let resolved_args: Vec<Ty> = arg_tys.iter().map(|t| lat.resolve(t)).collect();
        let call_origins = self.ctx.call_origins.clone();
        let mut borrow_probe = FrameBorrowProbe::new(
            &def.params,
            &resolved_args,
            &self.env_faces.get(&fn_ptr).cloned().unwrap_or_default(),
            returned,
            // the captured set is the union over EVERY closure's capture
            // depths (walk-absolute (depth, name) pairs): an inner
            // closure of this body capturing a body-local is exactly the
            // captured-shadowed face. The probe's scope stack is
            // body-relative, so the guard adds `fn_body_depths[fn_ptr]`
            // — the same translation the param bindings use
            // (`param_depth`).
            self.ctx
                .fn_capture_depths
                .values()
                .flat_map(|m| m.iter().map(|(n, d)| (*d, n.clone())))
                .collect(),
            self.ctx.fn_body_depths.get(&fn_ptr).copied().unwrap_or(0),
            decl_tys,
            self.ctx
                .ret_origin
                .get(&fn_ptr)
                .copied()
                .unwrap_or(crate::shape::RetOrigin::Mixed),
            call_origins,
            self.ctx.pure_passthrough.clone(),
            self.ctx.ret_param_reads.clone(),
            self.call_fns.clone(),
            self.divergent_calls.clone(),
            self.ctx.index_base,
        );
        for stmt in body {
            let _ = walk_stmts(&mut borrow_probe, std::slice::from_ref(stmt));
        }
        if !borrow_probe.diags.is_empty() {
            let mut diags = std::mem::take(&mut borrow_probe.diags);
            self.diagnostics.truncate(diags_before);
            return Err(diags.remove(0));
        }
        if !check_failed {
            for (stmt, borrowers) in borrow_probe.plans {
                self.compiled_store_keeps
                    .entry(stmt)
                    .or_default()
                    .extend(borrowers);
            }
        }

        if matches!(ret, Ty::Closure(_) | Ty::ClosureSet(_)) {
            let targets: Vec<NodeId> = match &ret {
                Ty::Closure(n) => vec![*n],
                Ty::ClosureSet(ts) => ts.clone(),
                _ => unreachable!("the match above narrowed the closure tys"),
            };
            let capturing = targets.iter().any(|t| {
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
        if let Some(rep) = rep {
            self.cycle_call_tys
                .entry(rep)
                .or_default()
                .push(ret.clone());
        }
        if let Some(d) = self.fn_defs.get_mut(&fn_ptr) {
            d.ret = ret;
        }
        Ok(())
    }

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

    #[allow(dead_code)]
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

    fn merge_param_fate(
        &mut self,
        outer: NodeId,
        outer_pos: usize,
        callee: NodeId,
        callee_pos: usize,
    ) {
        if callee == outer {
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
        self.w1_divergent_wall(lat, expr, name, targets, args, &arg_tys)?;

        self.compiled_fn_aliases.insert(name.to_string());
        Ok(ret.unwrap_or_else(|| lat.fresh()))
    }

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

    /// the concrete Some(k) subset of w1_claim_hits' hit — the keys a
    /// lift may act on. The None wildcards (the dynamic-key faces,
    /// :779-780 above) stay refusal-only: they prove the claim overlaps
    /// but never name the displaced row, and `param_displace_cond_dyn_key`
    /// stays walled on them.
    fn w1_concrete_hits(
        &self,
        site: NodeId,
        pos: usize,
        fn_ptr: NodeId,
        param: &str,
        keys: &BTreeSet<Option<i64>>,
    ) -> BTreeSet<i64> {
        let mut hits: BTreeSet<i64> = BTreeSet::new();
        // the direct claim's concrete keys and the census's concrete
        // keys only — the TRANSITIVE map never feeds a lift (Bug 2): a
        // transitive claim means some displacement reaches the callee
        // only through a forwarded call, which the hidden tail does not
        // cover; w1_lift_candidate walls any transitive overlap
        if let Some(m) = self.ctx.call_site_borrows.get(&(fn_ptr, site)) {
            for k in m.get(param).into_iter().flatten() {
                if let Some(k) = k
                    && keys.contains(&Some(*k))
                {
                    hits.insert(*k);
                }
            }
        }
        if let Some((census_keys, _)) = self.ctx.call_site_borrow_census.get(&(site, pos)) {
            for k in census_keys {
                if let Some(k) = k
                    && keys.contains(&Some(*k))
                {
                    hits.insert(*k);
                }
            }
        }
        hits
    }

    /// the Checker-side re-verification of a pure-passthrough chain
    /// argument (F7 Stage 2b-2b): every hop's callee is a
    /// summary-verified pure passthrough (`ret_origin ==
    /// ParamRowAttached`, empty displace/may-displace keys for the
    /// grounded param, a single returned param — `pure_passthrough`)
    /// with a compiled home, and the chain terminates on a plain
    /// identifier. Returns the base identifier's name.
    fn verified_passthrough_base(&self, arg: &Expr) -> Option<String> {
        let Expr::Call { callee, args, .. } = arg else {
            return None;
        };
        let Expr::Identifier { name: cname, .. } = callee.as_ref() else {
            return None;
        };
        let ptr = self.compiled_fn_home(cname)?;
        let i = *self.ctx.pure_passthrough.get(&ptr)?;
        if self.ctx.ret_origin.get(&ptr) != Some(&crate::shape::RetOrigin::ParamRowAttached) {
            return None;
        }
        let params = self.fn_defs.get(&ptr)?.params.clone();
        let p = params.get(i)?;
        let displace_empty = |m: Option<&BTreeSet<Option<i64>>>| m.is_none_or(|ks| ks.is_empty());
        if !displace_empty(self.ctx.fn_displace_params.get(&ptr).and_then(|m| m.get(p)))
            || !displace_empty(
                self.ctx
                    .fn_may_displace_params
                    .get(&ptr)
                    .and_then(|m| m.get(p)),
            )
        {
            return None;
        }
        match args.get(i)? {
            Expr::Identifier { name, .. } => Some(name.clone()),
            nested => self.verified_passthrough_base(nested),
        }
    }

    /// the local lift predicate for one call site (F7 Stage 2b-1). Every
    /// condition here is site-local; the component-wide verdict (no
    /// addr-taken / divergent callee anywhere in the dispatch relation)
    /// stays with the fold in Checker::finish. Passing this records a
    /// W1LiftCandidate and suppresses this instance of the wall.
    #[allow(clippy::too_many_arguments)]
    fn w1_lift_candidate(
        &mut self,
        site: NodeId,
        pos: usize,
        fn_ptr: NodeId,
        param: &str,
        hits: &BTreeSet<i64>,
        keys: &BTreeSet<Option<i64>>,
        name: &str,
    ) -> bool {
        // the site's plan is minted from the caller body's own walk:
        // never inside an inline expansion, never inside a loop
        if !self.inline_stack.is_empty() || self.loop_depth != 0 {
            return false;
        }
        // the 2b-1 gate lifts root-caller sites only (Bug 4): the
        // walk-depth alignment to the lowerer's scopes is production-
        // proven for the root extent (the W7' plans' alignment); a
        // compiled caller's body-relative alignment is later-arc work
        if self.checking_compiled.is_some() {
            return false;
        }
        // the shadowed-registry claims are refusal-only (F7 P0 Finding
        // 1): any hitting key backed by a shadowed-out borrower refuses
        // the site even when a live non-shadowed borrower also backs it —
        // the single-borrower lock would otherwise name the live one and
        // the shadowed row would displace keepless
        for k in hits {
            if self
                .ctx
                .call_site_shadowed_claims
                .contains(&(site, pos, Some(*k)))
            {
                return false;
            }
        }
        // the callee's store is not loop-nested (the banked loop_nested
        // fate — fn_loop_store_params)
        if self
            .ctx
            .fn_loop_store_params
            .contains(&(fn_ptr, param.to_string()))
        {
            return false;
        }
        // the mixed faces stay walled (Bug 2): a dynamic displaced key
        // among the param's fate, a None claim, a census wildcard, or
        // any transitive overlap means some displacement the callee
        // can perform is not covered by the concrete keys the tail
        // keeps for — the un-covered displacement lowers keepless
        if keys.contains(&None) {
            return false;
        }
        if let Some(m) = self.ctx.call_site_borrows.get(&(fn_ptr, site))
            && let Some(ks) = m.get(param)
            && ks.contains(&None)
        {
            return false;
        }
        if let Some((census_keys, census_any)) = self.ctx.call_site_borrow_census.get(&(site, pos))
            && (census_keys.contains(&None) || *census_any)
        {
            return false;
        }
        if let Some(m) = self.ctx.transitive_call_site_borrows.get(&(fn_ptr, site))
            && let Some(ks) = m.get(param)
            && ks.iter().any(|k| keys.contains(k))
        {
            return false;
        }
        // the callee's own body checked (the once-guard runs before
        // this wall, but the fold re-verifies too), and every store
        // that displaces a hitting key is DIRECT (fn_key_stores — not
        // the transitive summary merge) with an EMPTY local W7 keep
        // plan (the W1 x W7 same-row wall: a local co-owner plus the
        // 1-bit detached flag cannot arbitrate two deaths)
        if !self.body_checked.contains(&fn_ptr) {
            return false;
        }
        for k in hits {
            let Some(stores) = self
                .ctx
                .fn_key_stores
                .get(&(fn_ptr, param.to_string(), Some(*k)))
            else {
                return false;
            };
            if stores.is_empty() {
                return false;
            }
            for stmt in stores {
                if self
                    .compiled_store_keeps
                    .get(stmt)
                    .is_some_and(|plan| !plan.is_empty())
                {
                    return false;
                }
            }
        }
        // the borrower backing: EVERY hitting key must be backed by a
        // non-empty borrower entry (Bug 3 — a claimed key with no
        // borrower identity is a claim the plan cannot name; never
        // silently skip it), and the union must be EXACTLY ONE live
        // (depth, name) binding
        let mut borrowers: BTreeSet<(usize, String)> = BTreeSet::new();
        for k in hits {
            let Some(ks) = self.ctx.call_site_key_borrowers.get(&(site, pos, Some(*k))) else {
                return false;
            };
            if ks.is_empty() {
                return false;
            }
            borrowers.extend(ks.iter().cloned());
        }
        if borrowers.len() != 1 {
            return false;
        }
        let borrower = match borrowers.iter().next() {
            Some(b) => b.clone(),
            None => return false,
        };
        let (depth, bname) = &borrower;
        // the borrower is a plain Name keep: no captured (cell) binding
        // — a Slot keep routes through the cell box, and 2b-1's hidden
        // args carry row/cell pointers only for unboxed bindings
        if self
            .ctx
            .fn_capture_depths
            .iter()
            .any(|(_, m)| m.get(bname.as_str()) == Some(depth))
        {
            return false;
        }
        // the call-result borrower face (F7 Stage 2b-2b): a returned
        // row lifts ONLY when its origin is `ParamRowAttached` — the
        // caller mints NO death for it (the ret-death contract's None
        // arm, impl_compiled.rs), so the keep's death is the row's
        // ONLY death. FreshOwned/LocalHousingTransfer carry a plain-free
        // death, ParamRowDisplaced a detached one, Mixed is
        // unverifiable — all stay walled (the swap idiom's double-free
        // face)
        if self.call_result_locals.contains(&(*depth, bname.clone()))
            && !self
                .call_result_origins
                .get(&(*depth, bname.clone()))
                .is_some_and(|o| *o == crate::shape::RetOrigin::ParamRowAttached)
        {
            return false;
        }
        // the borrower is not returned from the enclosing body (the
        // return channel is 2b-2's ret-summary work); the gate lifts
        // root callers only, so the root-AST-wide set is the returned
        // set
        if self.ctx.root_returned.contains(bname) {
            return false;
        }
        // the borrower is not shadowed at the site (the frames-based
        // check the W7' gate uses): a shadowed borrower is never
        // exclude-and-lifted — the whole site stays walled
        if self
            .frames
            .iter()
            .skip(*depth)
            .any(|f| f.types.contains_key(bname))
        {
            return false;
        }
        // one plan per site (Bug 1): a second hitting parameter at the
        // same call site would overwrite the first candidate, and the
        // overwritten borrower's row would displace keepless — two
        // borrower-backed parameters stay walled
        if self.w1_lift_candidates.contains_key(&site) {
            self.w1_lift_candidates.remove(&site);
            return false;
        }
        self.w1_lift_candidates.insert(
            site,
            W1LiftCandidate {
                callee: fn_ptr,
                borrower,
                keys: hits.clone(),
                name: name.to_string(),
                param: param.to_string(),
            },
        );
        true
    }
}

#[derive(Clone, Copy, PartialEq)]
enum FrameOrigin {
    Param,
    Capture,
    Local,
}

impl FrameOrigin {
    /// the strictest of two origins for a monotone join: a capture's
    /// rows answer to the closure environment, a param's to the caller,
    /// a local housing's to this frame — Capture > Param > Local keeps
    /// every caller-facing refusal alive across a conditional path join
    fn stricter(self, other: FrameOrigin) -> FrameOrigin {
        match (self, other) {
            (FrameOrigin::Capture, _) | (_, FrameOrigin::Capture) => FrameOrigin::Capture,
            (FrameOrigin::Param, _) | (_, FrameOrigin::Param) => FrameOrigin::Param,
            _ => FrameOrigin::Local,
        }
    }
}

#[derive(Clone, Copy, PartialEq)]
enum FrameKind {
    Frame(FrameOrigin),
    FrameRow(FrameOrigin),
    CallResult,
    Other,
}

/// one root identity: the root housing's name (`local#n` for a local
/// ctor, `call#n` for a call result, the param/capture's own name) plus
/// the ordered key spellings from that housing down to the table value
/// the identity names. A slot's identity is the housing root extended
/// by the path — so a store through any spelling of the same housing
/// queries exactly the keys the borrows were recorded under, a borrower
/// of a nested row is a strict descendant of the housing's slot (planned
/// when the housing's slot is displaced — the runtime's
/// `mark_kept_descendants` spares it), and a store THROUGH a borrowed
/// row never hits the row itself (its own borrower path is a strict
/// ancestor of the store's path).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct RootPath {
    root: String,
    path: Vec<String>,
}

/// one scoped binding entry: the frame kind, the root identities the
/// binding answers through, and the binding's own resolved type (from
/// the checker-recorded `probe_decl_tys` map — `None` only for shapes
/// the checker could not type). The type gates every borrow recording
/// and every displacement-keep query: only values that can hold a table
/// row (`Ty::Tbl(_)`, or the unconstrained Unknown/Pending fallbacks)
/// ride the keep machinery, so an integer borrower can never reach
/// `ptr_of` as a keep.
struct ScopeBinding {
    kind: FrameKind,
    roots: BTreeSet<RootPath>,
    ty: Option<Ty>,
    /// the D5 container guard's origin record (Stage 2b-2a review fix
    /// 7): a CallResult binding carries its callee's ret-origin, so the
    /// guard resolves copies at their ACTUAL binding depth
    call_origin: Option<crate::shape::RetOrigin>,
}

/// the join of two tracked kinds on a conditional path: never downgrade
/// a tracked kind to Other, keep the stricter origin (the caller-facing
/// refusals survive the join), and prefer the housing shape over the row
/// shape — a binding that is a housing on one path keeps the Frame
/// refuses, and its stores flow through the hit/plan gate, which is
/// keep-sound for every origin. FrameRow beats CallResult (both record
/// borrows; the row shape keeps the store-through wall).
fn join_kinds(a: FrameKind, b: FrameKind) -> FrameKind {
    match (a, b) {
        (FrameKind::Other, k) | (k, FrameKind::Other) => k,
        (FrameKind::Frame(x), FrameKind::Frame(y)) => FrameKind::Frame(x.stricter(y)),
        (FrameKind::Frame(x), FrameKind::FrameRow(y))
        | (FrameKind::FrameRow(y), FrameKind::Frame(x)) => FrameKind::Frame(x.stricter(y)),
        (FrameKind::FrameRow(x), FrameKind::FrameRow(y)) => FrameKind::FrameRow(x.stricter(y)),
        (FrameKind::FrameRow(x), FrameKind::CallResult)
        | (FrameKind::CallResult, FrameKind::FrameRow(x)) => FrameKind::FrameRow(x),
        (FrameKind::Frame(x), FrameKind::CallResult)
        | (FrameKind::CallResult, FrameKind::Frame(x)) => FrameKind::Frame(x),
        (FrameKind::CallResult, FrameKind::CallResult) => FrameKind::CallResult,
    }
}

struct FrameBorrowProbe {
    scopes: Vec<BTreeMap<String, ScopeBinding>>,
    borrowed: BTreeMap<RootPath, BTreeSet<(usize, String)>>,
    cond_depth: usize,
    loop_depth: usize,
    returned: BTreeSet<String>,
    /// the captured bindings across EVERY closure walked so far, as
    /// walk-absolute (depth, name) pairs — the union of all
    /// `fn_capture_depths` values. The probe's scope stack is
    /// body-relative, so the guard queries `(depth + body_offset,
    /// name)`. The union (not just the checked fn's own captures) is
    /// the point: an inner closure of the body capturing a body-local
    /// is exactly the captured-shadowed face (F7 P0)
    captured: BTreeSet<(usize, String)>,
    /// the walk depth of the body's base scope (`fn_body_depths`)
    body_offset: usize,
    /// the borrowers a same-scope re-decl shadowed out while a closure
    /// still reads them: their `borrowed` entries stay (the store's hit
    /// must see them) but they are refusal-only — the store refuses
    /// instead of planning a keep onto the re-declared binding (F7 P0)
    shadowed_captured: BTreeSet<(usize, String)>,
    plans: BTreeMap<NodeId, Vec<(usize, String)>>,
    diags: Vec<Diagnostic>,
    /// the monotonic identity source for local ctor housings: every ctor
    /// classification mints the next `local#n` root, so a re-bound or
    /// re-declared housing never shares borrow keys with the housing it
    /// replaced
    next_local_root: usize,
    /// the monotonic identity source for call-result bindings: every
    /// `Expr::Call` classification mints the next `call#n` root, so
    /// re-declared or re-bound call results never share keys
    next_call_root: usize,
    /// the checker-recorded at-decl / at-assignment binding types for
    /// this body, lattice-resolved at probe build — the exact types the
    /// checker's own walk computed, keyed `(stmt id, name)`
    decl_tys: BTreeMap<(NodeId, String), Ty>,
    /// the body's own return-origin classification (Stage 2b-2a): the
    /// W7 returned-borrower relaxation reads it
    origin: crate::shape::RetOrigin,
    /// call expr id -> the callee's return-origin classification: the
    /// D5 container guard reads it for direct call values
    call_origins: BTreeMap<NodeId, crate::shape::RetOrigin>,
    /// Stage 2b-2b: the verified pure-passthrough summaries (fn -> the
    /// grounded param index) and pure attached param-row reads (fn ->
    /// param index -> shifted read keys) — the compiled∪divergent
    /// unified predicate's summaries
    passthrough: BTreeMap<NodeId, usize>,
    param_reads: BTreeMap<NodeId, ParamReads>,
    /// the call-site -> single-callee map and the divergent dispatches
    /// (the Checker's own registries at probe-build time)
    probe_call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
    probe_divergent: BTreeMap<NodeId, Vec<NodeId>>,
    /// the surface's index base — the summaries' shifted keys map back
    /// to the probe's AST key spellings through it
    index_base: i64,
}

impl FrameBorrowProbe {
    #[allow(clippy::too_many_arguments)]
    fn new(
        params: &[String],
        arg_tys: &[Ty],
        face: &BTreeMap<String, Ty>,
        returned: BTreeSet<String>,
        captured: BTreeSet<(usize, String)>,
        body_offset: usize,
        decl_tys: BTreeMap<(NodeId, String), Ty>,
        origin: crate::shape::RetOrigin,
        call_origins: BTreeMap<NodeId, crate::shape::RetOrigin>,
        passthrough: BTreeMap<NodeId, usize>,
        param_reads: BTreeMap<NodeId, ParamReads>,
        probe_call_fns: BTreeMap<NodeId, BTreeSet<NodeId>>,
        probe_divergent: BTreeMap<NodeId, Vec<NodeId>>,
        index_base: i64,
    ) -> Self {
        let mut seed = BTreeMap::new();
        for (p, ty) in params.iter().zip(arg_tys.iter()) {
            if matches!(ty, Ty::Tbl(_)) {
                let mut roots = BTreeSet::new();
                roots.insert(RootPath {
                    root: p.clone(),
                    path: Vec::new(),
                });
                seed.insert(
                    p.clone(),
                    ScopeBinding {
                        kind: FrameKind::Frame(FrameOrigin::Param),
                        roots,
                        ty: Some(ty.clone()),
                        call_origin: None,
                    },
                );
            }
        }
        for (cap, ty) in face {
            if matches!(ty, Ty::Tbl(_)) {
                let mut roots = BTreeSet::new();
                roots.insert(RootPath {
                    root: cap.clone(),
                    path: Vec::new(),
                });
                seed.insert(
                    cap.clone(),
                    ScopeBinding {
                        kind: FrameKind::Frame(FrameOrigin::Capture),
                        roots,
                        ty: Some(ty.clone()),
                        call_origin: None,
                    },
                );
            }
        }
        Self {
            scopes: vec![seed],
            borrowed: BTreeMap::new(),
            cond_depth: 0,
            loop_depth: 0,
            returned,
            captured,
            body_offset,
            shadowed_captured: BTreeSet::new(),
            plans: BTreeMap::new(),
            diags: Vec::new(),
            next_local_root: 0,
            next_call_root: 0,
            decl_tys,
            origin,
            call_origins,
            passthrough,
            param_reads,
            probe_call_fns,
            probe_divergent,
            index_base,
        }
    }

    /// the innermost entry for `name`, or None when no scope tracks it
    fn binding_of(&self, name: &str) -> Option<&ScopeBinding> {
        for scope in self.scopes.iter().rev() {
            if let Some(b) = scope.get(name) {
                return Some(b);
            }
        }
        None
    }

    fn kind_of(&self, name: &str) -> FrameKind {
        self.binding_of(name)
            .map(|b| b.kind)
            .unwrap_or(FrameKind::Other)
    }

    /// the root identities a name answers through: the binding's roots,
    /// or the bare name at the body root when the binding is untracked —
    /// the fallback keeps every untracked-base query inert (borrows are
    /// only ever recorded under tracked roots)
    fn roots_of(&self, name: &str) -> BTreeSet<RootPath> {
        let mut roots = self
            .binding_of(name)
            .map(|b| b.roots.clone())
            .unwrap_or_default();
        if roots.is_empty() {
            roots.insert(RootPath {
                root: name.to_string(),
                path: Vec::new(),
            });
        }
        roots
    }

    /// the root identifier of an index/field chain plus the ordered key
    /// spellings from that root down to the chain's table value — the
    /// path the chain's slot identity rides
    fn base_and_path(obj: &Expr) -> Option<(String, Vec<String>)> {
        match obj {
            Expr::Identifier { name, .. } => Some((name.clone(), Vec::new())),
            Expr::Index {
                obj: inner, key, ..
            } => {
                let (root, mut path) = Self::base_and_path(inner)?;
                path.push(key_spelling(key));
                Some((root, path))
            }
            Expr::Field {
                obj: inner, name, ..
            } => {
                let (root, mut path) = Self::base_and_path(inner)?;
                path.push(format!("s:{name}"));
                Some((root, path))
            }
            _ => None,
        }
    }

    /// peel `steps` element layers off a table type: `Tbl(inner)` steps
    /// inward, anything else (or running out of layers) returns None
    fn peel_elem_ty(ty: &Ty, steps: usize) -> Option<&Ty> {
        let mut cur = ty;
        for _ in 0..steps {
            match cur {
                Ty::Tbl(inner) => cur = inner,
                _ => return None,
            }
        }
        Some(cur)
    }

    /// the displacement row-ness gate. `borrower_ty` first — it is the
    /// exact resolved type of the register `ptr_of` will inspect: a
    /// scalar borrower can never ride a keep (the `bridges.rs:80` repr
    /// law), a table borrower always can. Unknown/Pending borrowers fall
    /// through to the slot's peeled element type; an unconstrained
    /// Unknown/Pending anywhere lowers to Ptr, so it is conservative to
    /// record.
    fn is_row_ty(peeled: Option<&Ty>, borrower_ty: Option<&Ty>) -> bool {
        if let Some(bt) = borrower_ty {
            if matches!(bt, Ty::Tbl(_)) {
                return true;
            }
            if !matches!(bt, Ty::Unknown(_) | Ty::Pending) {
                return false;
            }
        }
        match peeled {
            Some(Ty::Tbl(_)) => true,
            Some(t) if !matches!(t, Ty::Unknown(_) | Ty::Pending) => false,
            _ => true,
        }
    }

    fn alloc_local_root(&mut self) -> String {
        let n = self.next_local_root;
        self.next_local_root += 1;
        format!("local#{n}")
    }

    fn alloc_call_root(&mut self) -> String {
        let n = self.next_call_root;
        self.next_call_root += 1;
        format!("call#{n}")
    }

    /// the innermost scope holding `name`, or None when no scope does —
    /// this is the assignment target: an outer binding's update must
    /// land in ITS scope, never the innermost one (a blind last_mut
    /// write drops the update at the block's pop and leaks outer names
    /// into inner scopes as spurious shadow hits)
    fn find_depth(&self, name: &str) -> Option<usize> {
        self.scopes
            .iter()
            .rposition(|scope| scope.contains_key(name))
    }

    fn note_borrow(
        &mut self,
        obj: &Expr,
        kspel: &str,
        borrower: &(usize, String),
        borrower_ty: Option<&Ty>,
    ) -> (FrameKind, BTreeSet<RootPath>) {
        let Some((base, mut rel_path)) = Self::base_and_path(obj) else {
            return (FrameKind::Other, BTreeSet::new());
        };
        rel_path.push(kspel.to_string());
        let base_ty = self.binding_of(&base).and_then(|b| b.ty.clone());
        let peeled = base_ty
            .as_ref()
            .and_then(|t| Self::peel_elem_ty(t, rel_path.len()));
        // the type gate: a read whose value can never hold a table row
        // (an integer out of a scalar table, a scalar out of a nested
        // row) records nothing — the displacement of that slot frees no
        // row, so no keep exists to plan
        if !Self::is_row_ty(peeled, borrower_ty) {
            return (FrameKind::Other, BTreeSet::new());
        }
        match self.kind_of(&base) {
            FrameKind::Frame(origin) | FrameKind::FrameRow(origin) => {
                // the borrow lands on the slot identity: the base's ROOT
                // extended by this read's path — a store through the
                // housing, an alias of it, or a row read from it all
                // query the same keys, so the hit survives the spelling
                // the program happened to use
                let mut new_roots = BTreeSet::new();
                for rp in self.roots_of(&base) {
                    let mut path = rp.path.clone();
                    path.extend(rel_path.iter().cloned());
                    let child = RootPath {
                        root: rp.root.clone(),
                        path,
                    };
                    self.borrowed
                        .entry(child.clone())
                        .or_default()
                        .insert(borrower.clone());
                    new_roots.insert(child);
                }
                (FrameKind::FrameRow(origin), new_roots)
            }
            FrameKind::CallResult => {
                let mut new_roots = BTreeSet::new();
                for rp in self.roots_of(&base) {
                    let mut path = rp.path.clone();
                    path.extend(rel_path.iter().cloned());
                    let child = RootPath {
                        root: rp.root.clone(),
                        path,
                    };
                    self.borrowed
                        .entry(child.clone())
                        .or_default()
                        .insert(borrower.clone());
                    new_roots.insert(child);
                }
                (FrameKind::CallResult, new_roots)
            }
            _ => (FrameKind::Other, BTreeSet::new()),
        }
    }

    fn classify_init(
        &mut self,
        expr: &Expr,
        borrower: &(usize, String),
        borrower_ty: Option<&Ty>,
    ) -> (
        FrameKind,
        BTreeSet<RootPath>,
        Option<Ty>,
        Option<crate::shape::RetOrigin>,
    ) {
        match expr {
            Expr::Identifier { name, .. } => match self.binding_of(name) {
                Some(b) => (b.kind, b.roots.clone(), b.ty.clone(), b.call_origin),
                None => (FrameKind::Other, BTreeSet::new(), None, None),
            },
            Expr::Index { obj, key, .. } => {
                let (kind, roots) =
                    self.note_borrow(obj, &key_spelling(key), borrower, borrower_ty);
                (kind, roots, None, None)
            }
            Expr::Field { obj, name, .. } => {
                let (kind, roots) =
                    self.note_borrow(obj, &format!("s:{name}"), borrower, borrower_ty);
                (kind, roots, None, None)
            }
            Expr::Call { args, .. } => {
                // Stage 2b-2b: the compiled∪divergent unified predicate.
                // A pure passthrough SHARES the grounded argument's
                // identity (no move, no graft — both names stay live and
                // answer through the same RootPaths); a pure attached
                // param-row read records the result binding as a
                // borrower of the argument's slot, so a later
                // displacement of that slot plans its keep (Hazard #20).
                // Everything else keeps the isolated call-root face.
                let targets: Option<Vec<NodeId>> =
                    if let Some(ts) = self.probe_divergent.get(&expr.id()) {
                        Some(ts.clone())
                    } else {
                        self.probe_call_fns.get(&expr.id()).and_then(|ts| {
                            if ts.len() == 1 {
                                Some(ts.iter().copied().collect())
                            } else {
                                None
                            }
                        })
                    };
                if let Some(targets) = targets
                    && !targets.is_empty()
                {
                    // the passthrough face: every target passes through
                    // the SAME arg position
                    let pass: Option<Vec<usize>> = targets
                        .iter()
                        .map(|t| self.passthrough.get(t).copied())
                        .collect();
                    if let Some(idx) = pass
                        && let Some(&first) = idx.first()
                        && idx.iter().all(|&x| x == first)
                        && let Some(arg) = args.get(first)
                    {
                        let (kind, roots, init_ty, _src_origin) =
                            self.classify_init(arg, borrower, borrower_ty);
                        let call_origin = self.call_origins.get(&expr.id()).copied();
                        return (kind, roots, init_ty, call_origin);
                    }
                    // the attached param-row read face: every target
                    // reads the SAME param position; the keys join
                    // (singleton concrete, otherwise the "?" wildcard)
                    let reads: Option<Vec<&ParamReads>> =
                        targets.iter().map(|t| self.param_reads.get(t)).collect();
                    if let Some(rs) = reads
                        && !rs.is_empty()
                    {
                        let param = rs[0].keys().next().copied();
                        if let Some(p) = param
                            && rs.iter().all(|m| m.len() == 1 && m.contains_key(&p))
                            && let Some(arg) = args.get(p)
                        {
                            let mut keys: BTreeSet<RetReadKey> = BTreeSet::new();
                            for m in &rs {
                                keys.extend(m[&p].iter().cloned());
                            }
                            // Oversight fix 5: the summaries carry the
                            // SHIFTED key (`const_key_value` = raw −
                            // index_base), so the probe's AST spelling
                            // (what key_spelling produces on the store
                            // side) is shifted + index_base — the old
                            // `k - index_base` was sign-inverted and
                            // only matched at the default base 0
                            let kspel = match keys.iter().next() {
                                Some(RetReadKey::Int(k)) if keys.len() == 1 => {
                                    format!("{}", k + self.index_base)
                                }
                                Some(RetReadKey::Str(s)) if keys.len() == 1 => {
                                    format!("s:{s}")
                                }
                                _ => "?".to_string(),
                            };
                            let (kind, roots) =
                                self.note_borrow(arg, &kspel, borrower, borrower_ty);
                            if !matches!(kind, FrameKind::Other) {
                                let call_origin = self.call_origins.get(&expr.id()).copied();
                                return (kind, roots, None, call_origin);
                            }
                        }
                    }
                }
                let mut roots = BTreeSet::new();
                roots.insert(RootPath {
                    root: self.alloc_call_root(),
                    path: Vec::new(),
                });
                // the D5 container guard's origin record: the call's
                // callee's ret-origin rides the binding (the map is
                // pre-filtered to the compiled∪divergent call sites —
                // the unified gating predicate)
                let call_origin = self.call_origins.get(&expr.id()).copied();
                (FrameKind::CallResult, roots, None, call_origin)
            }
            // a local ctor housing is frame-owned: the body constructs it,
            // so its slots' displacement keeps are plannable (the F7 P0b
            // hole — an untracked housing's borrower store lowered
            // keepless and the walk's detached release hit the corpse).
            // A fresh root per classification separates the identities.
            Expr::TableCtor { .. } => {
                let mut roots = BTreeSet::new();
                roots.insert(RootPath {
                    root: self.alloc_local_root(),
                    path: Vec::new(),
                });
                (FrameKind::Frame(FrameOrigin::Local), roots, None, None)
            }
            _ => (FrameKind::Other, BTreeSet::new(), None, None),
        }
    }

    /// the D5 container guard's recursive predicate (the probe's copy of
    /// the Checker's `expr_may_be_detached`): a possibly-detached
    /// returned row? The Call values resolve the callee's ret-origin
    /// (the call_origins map is pre-filtered to the COMPILED call sites
    /// only — `analyzer/mod.rs` retains on `a.compiled_calls` before
    /// the checker — and thus does not name divergent dispatches; the
    /// Checker's `check_block` runs FIRST with the unified
    /// compiled∪divergent predicate, so any divergent detachment is
    /// already refused before this narrower copy can under-guard it);
    /// the identifiers resolve at their ACTUAL binding depth; ctor
    /// entries recurse.
    fn expr_may_be_detached(&self, expr: &Expr) -> bool {
        match expr {
            // D1.1: the Call arm reads the PRE-FILTERED call_origins map
            // (the callee's name is NOT a CallResult binding — the old
            // callee-name lookup was always None)
            Expr::Call { .. } => self
                .call_origins
                .get(&expr.id())
                .copied()
                .is_some_and(|o| o.may_detach()),
            Expr::Identifier { name, .. } => self
                .find_depth(name)
                .and_then(|d| self.scopes.get(d).and_then(|b| b.get(name)))
                .and_then(|b| b.call_origin)
                .is_some_and(|o| o.may_detach()),
            Expr::TableCtor { entries, .. } => {
                entries.iter().any(|(_, ev)| self.expr_may_be_detached(ev))
            }
            _ => false,
        }
    }

    fn depth_of(&self, name: &str) -> usize {
        for (i, scope) in self.scopes.iter().enumerate().rev() {
            if scope.contains_key(name) {
                return i;
            }
        }
        self.scopes.len() - 1
    }

    fn retire_borrower(&mut self, depth: usize, name: &str) {
        self.borrowed.retain(|_, borrowers| {
            borrowers.remove(&(depth, name.to_string()));
            !borrowers.is_empty()
        });
    }

    fn prune_borrowers(&mut self, depth: usize) {
        self.borrowed.retain(|_, borrowers| {
            borrowers.retain(|(d, _)| *d < depth);
            !borrowers.is_empty()
        });
        // the captured-shadowed marks die with their scope (F7 P0 Bug
        // D): a block-1 mark must not refuse a later block's same-named,
        // uncaptured borrower
        self.shadowed_captured.retain(|(d, _)| *d < depth);
    }

    // a row-borrow rides an identifier copy: `local y = r` / `y = r`
    // makes y a borrower of every slot r borrows, at y's own depth —
    // without this the copy defeats the store's keep plan (the
    // block-pop prune drops r, y is never recorded, and the store
    // lowers keepless over y's row)
    fn propagate_borrow(&mut self, src: &str, src_depth: usize, dst: (usize, String)) {
        let inherit: Vec<RootPath> = self
            .borrowed
            .iter()
            .filter(|(_, vs)| vs.contains(&(src_depth, src.to_string())))
            .map(|(k, _)| k.clone())
            .collect();
        for slot in inherit {
            self.borrowed.entry(slot).or_default().insert(dst.clone());
        }
    }

    // === the move-transfer graft (F7 P0c) ===
    //
    // Storing a tracked housing (or a ctor that parks one) into a slot
    // MOVES the housing's borrowers with it: the destination slot's
    // identity now answers for the row the source name used to answer
    // for. This mirrors the inline lane's slot-content absorption
    // (own_solve.rs — the moved allocs join the slot's set, so later
    // DisplaceSites see them); the probe's equivalent is re-keying the
    // borrower records onto the destination RootPaths.
    //
    // The source identities are KEPT, not vacated: every post-move use
    // of the moved name is already refused mode-independently by the
    // lifetime layer ("may be moved here" — reads AND stores), so the
    // stale entries are unreachable and keeping them is the
    // conservative side. The graft only ever ADDS identities, and a
    // keep planned for a row that is not freed is inert — soundness is
    // monotone in both directions the runtime cares about.
    fn graft_moved_borrowers(
        &mut self,
        value_roots: &BTreeSet<RootPath>,
        dests: &BTreeSet<RootPath>,
        moved_ident: Option<(usize, String)>,
    ) {
        // phase 1 — the borrower map: collect first, apply after (the
        // scan must not fight its own mutations)
        let mut additions: Vec<(RootPath, BTreeSet<(usize, String)>)> = Vec::new();
        for (bp, borrowers) in self.borrowed.iter() {
            for vp in value_roots {
                if vp.root != bp.root
                    || vp.path.len() > bp.path.len()
                    || !vp
                        .path
                        .iter()
                        .zip(bp.path.iter())
                        .all(|(vk, bk)| vk == bk || vk == "?" || bk == "?")
                {
                    continue;
                }
                let suffix = &bp.path[vp.path.len()..];
                for dest in dests {
                    let mut path = dest.path.clone();
                    path.extend(suffix.iter().cloned());
                    let new_rp = RootPath {
                        root: dest.root.clone(),
                        path,
                    };
                    if new_rp == *bp {
                        continue;
                    }
                    // the phantom self-hit skip: the moved binding's own
                    // borrow of its pre-move slot rides no keep — the
                    // incoming housing is the store's VALUE, never its
                    // displaced row, and grafting it would refuse the
                    // later displaces of the destination slot (the
                    // q9 face)
                    let carried: BTreeSet<(usize, String)> = borrowers
                        .iter()
                        .filter(|(bd, bn)| {
                            !(suffix.is_empty()
                                && moved_ident
                                    .as_ref()
                                    .is_some_and(|(md, mn)| *bd == *md && bn == mn))
                        })
                        .cloned()
                        .collect();
                    if carried.is_empty() {
                        continue;
                    }
                    additions.push((new_rp, carried));
                }
            }
        }
        for (rp, vs) in additions {
            self.borrowed.entry(rp).or_default().extend(vs);
        }
        // phase 2 — the active bindings' roots: a post-move child
        // borrow (s = r[0] after the move) resolves through the
        // BORROWER binding's roots; without the graft onto those roots
        // the later displace of the destination slot misses it (the
        // q6 UAF). The moved binding itself is skipped — its own root
        // rides the empty suffix and it is moved-from.
        for (scope_idx, scope) in self.scopes.iter_mut().enumerate() {
            for (bname, binding) in scope.iter_mut() {
                let mut root_additions: Vec<RootPath> = Vec::new();
                for bp in binding.roots.iter() {
                    for vp in value_roots {
                        if vp.root != bp.root
                            || vp.path.len() > bp.path.len()
                            || !vp
                                .path
                                .iter()
                                .zip(bp.path.iter())
                                .all(|(vk, bk)| vk == bk || vk == "?" || bk == "?")
                        {
                            continue;
                        }
                        let suffix = &bp.path[vp.path.len()..];
                        for dest in dests {
                            let mut path = dest.path.clone();
                            path.extend(suffix.iter().cloned());
                            let new_rp = RootPath {
                                root: dest.root.clone(),
                                path,
                            };
                            if new_rp == *bp {
                                continue;
                            }
                            if suffix.is_empty()
                                && moved_ident
                                    .as_ref()
                                    .is_some_and(|(md, mn)| *md == scope_idx && mn == bname)
                            {
                                continue;
                            }
                            root_additions.push(new_rp);
                        }
                    }
                }
                binding.roots.extend(root_additions);
            }
        }
    }

    /// the recursive park/move walk: an identifier value MOVES its
    /// borrowers into the destination identities; a ctor value's
    /// entries compose their own child destinations (the inline ctor
    /// slot store `a[0] = { b }` and the nested park `{ { b } }`);
    /// anything else owns nothing to graft — `foo({ b })` is the
    /// callee's park, never this slot's. The key spellings match the
    /// read side exactly (`key_spelling` for integer/string/expr keys,
    /// `s:{name}` for record fields) so later reads and displaces hit
    /// the grafted identities.
    fn graft_expr_into_dest(&mut self, expr: &Expr, dests: &BTreeSet<RootPath>) {
        match expr {
            Expr::Identifier { name, .. } => {
                if matches!(
                    self.kind_of(name),
                    FrameKind::Frame(FrameOrigin::Param | FrameOrigin::Capture)
                ) {
                    return;
                }
                let Some(binding) = self.binding_of(name) else {
                    return;
                };
                if binding.roots.is_empty() {
                    return;
                }
                let value_roots = binding.roots.clone();
                let moved_ident = Some((self.depth_of(name), name.clone()));
                self.graft_moved_borrowers(&value_roots, dests, moved_ident);
            }
            Expr::TableCtor { entries, .. } => {
                for (k, v) in entries {
                    let kspel = match k {
                        CtorKey::Const { slot, .. } => format!("{slot}"),
                        CtorKey::Expr(ke) => key_spelling(ke),
                        CtorKey::Str(name) => format!("s:{name}"),
                    };
                    let mut child_dests: BTreeSet<RootPath> = BTreeSet::new();
                    for dest in dests {
                        let mut path = dest.path.clone();
                        path.push(kspel.clone());
                        child_dests.insert(RootPath {
                            root: dest.root.clone(),
                            path,
                        });
                    }
                    self.graft_expr_into_dest(v, &child_dests);
                }
            }
            _ => {}
        }
    }
}

impl Visitor for FrameBorrowProbe {
    type Break = std::convert::Infallible;

    fn visit_local_decl(
        &mut self,
        names: &[String],
        exprs: &[Expr],
        _loc: Loc,
        id: NodeId,
    ) -> Result<(), Self::Break> {
        for (i, name) in names.iter().enumerate() {
            let depth = self.scopes.len() - 1;
            // the same-scope-shadow guard (F7 P0): a re-decl in this very
            // scope replaces the entry, so a borrow the OLD binding
            // registered would either go stale (the keep plan resolves
            // onto the NEW binding's register — the repr-law ICE) or,
            // once retired, go blind (the captured row displaces
            // keepless). Retire-if-uncaptured; keep-and-mark-if-captured
            // (the store site refuses on the mark). BEFORE
            // classify_init registers the new binding's own borrows, so
            // the retire cannot eat them.
            if let Some(FrameKind::FrameRow(_) | FrameKind::CallResult) =
                self.scopes.last().and_then(|s| s.get(name)).map(|b| b.kind)
            {
                let walk_depth = depth + self.body_offset;
                if self.captured.contains(&(walk_depth, name.clone())) {
                    self.shadowed_captured.insert((depth, name.clone()));
                } else {
                    self.retire_borrower(depth, name);
                }
            }
            // the D5 container guard (Stage 2b-2a review fix): the
            // guard fires on CONTAINER positions only — a TableCtor init
            // re-inserts the call result into a fresh container (the
            // nested ctor recursion catches `{ { v } }`); a PLAIN
            // `local r = swap(...)` binding takes ownership (the
            // Class-4 contract) and is NOT a container
            if let Some(Expr::TableCtor { .. }) = exprs.get(i)
                && self.expr_may_be_detached(exprs.get(i).unwrap())
            {
                self.diags.push(Diagnostic::ty(
                    "a compiled fn re-inserts a possibly-detached \
                     returned row into a container — the runtime \
                     detached bit has no clear-without-free primitive \
                     (D5); bind the return to a plain local instead",
                ));
                return Ok(());
            }
            let recorded = self.decl_tys.get(&(id, name.to_string())).cloned();
            let (kind, roots, init_ty, call_origin) = exprs
                .get(i)
                .map(|e| self.classify_init(e, &(depth, name.clone()), recorded.as_ref()))
                .unwrap_or((FrameKind::Other, BTreeSet::new(), None, None));
            if matches!(kind, FrameKind::FrameRow(_) | FrameKind::CallResult)
                && let Some(Expr::Identifier { name: src, .. }) = exprs.get(i)
            {
                let src_depth = self.depth_of(src);
                self.propagate_borrow(src, src_depth, (depth, name.clone()));
            }
            // the ctor-park graft (F7 P0c): a ctor init parks its entry
            // values into the fresh housing's slots — the parked
            // borrowers ride the new identities (the q2/q3/q5 faces).
            // Lua evaluation order: the RHS is evaluated BEFORE the LHS
            // binding enters scope, so the graft MUST run before the
            // insert — a shadowing park (`local b = { b }`) names the
            // PRE-bind binding, and the graft must find it (wip1's
            // insert-first order looked up the new binding and grafted
            // nothing)
            let ctor_init = match exprs.get(i) {
                Some(e @ Expr::TableCtor { .. }) => Some((e, roots.clone())),
                _ => None,
            };
            if let Some((e, dests)) = ctor_init {
                self.graft_expr_into_dest(e, &dests);
            }
            if let Some(scope) = self.scopes.last_mut() {
                scope.insert(
                    name.clone(),
                    ScopeBinding {
                        kind,
                        roots,
                        ty: recorded.or(init_ty),
                        call_origin,
                    },
                );
            }
        }
        for e in exprs {
            walk_expr(self, e)?;
        }
        Ok(())
    }

    fn visit_return(
        &mut self,
        value: Option<&Expr>,
        _loc: Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        // the D5 container guard (Stage 2b-2a review fix): the guard
        // fires on CONTAINER positions only — `return { swap(a) }`
        // re-inserts the call result into a fresh container; a PLAIN
        // `return r` / `return swap(...)` hands the row to the caller
        // (the Class-4 free_detached contract) and is NOT a container
        if let Some(Expr::TableCtor { .. }) = value
            && self.expr_may_be_detached(value.unwrap())
        {
            self.diags.push(Diagnostic::ty(
                "a compiled fn re-inserts a possibly-detached returned \
                 row into a container — the runtime detached bit has no \
                 clear-without-free primitive (D5); bind the return to a \
                 plain local instead",
            ));
            return Ok(());
        }
        match value {
            Some(v) => walk_expr(self, v),
            None => Ok(()),
        }
    }

    fn visit_assignment(
        &mut self,
        name: &str,
        expr: &Expr,
        _loc: Loc,
        id: NodeId,
    ) -> Result<(), Self::Break> {
        let depth = self.depth_of(name);
        // the update target: the binding's OWN scope — a blind innermost
        // write drops the update at the block's pop (the housing re-derives
        // as Other outside) and leaks outer names into inner scopes as
        // spurious shadow hits
        let target = self.find_depth(name).unwrap_or(self.scopes.len() - 1);
        match self.kind_of(name) {
            FrameKind::Frame(FrameOrigin::Param | FrameOrigin::Capture) => {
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
            FrameKind::FrameRow(_) if self.cond_depth == 0 => {
                self.retire_borrower(depth, name);
            }
            FrameKind::FrameRow(_) => {}
            _ => {}
        }
        // the D5 container guard (Stage 2b-2a review fix): the guard
        // fires on CONTAINER positions only — `x = { swap(a) }` (the
        // ctor-RHS re-insertion) refuses via the recursive helper; a
        // PLAIN rebind `x = swap(a)` / `w = v` takes ownership (the
        // Class-4 contract) and is NOT a container
        if matches!(expr, Expr::TableCtor { .. }) && self.expr_may_be_detached(expr) {
            self.diags.push(Diagnostic::ty(
                "a compiled fn re-inserts a possibly-detached returned \
                 row into a container — the runtime detached bit has no \
                 clear-without-free primitive (D5); bind the return to a \
                 plain local instead",
            ));
            return Ok(());
        }
        let recorded = self.decl_tys.get(&(id, name.to_string())).cloned();
        let (kind, roots, rhs_ty, call_origin) =
            self.classify_init(expr, &(depth, name.to_string()), recorded.as_ref());
        // the ctor-park graft (F7 P0c): the fresh ctor's own roots are
        // the destinations — never the joined old.roots on a
        // conditional rebind (the new housing is what the entries park
        // into). Lua evaluation order: the RHS is evaluated BEFORE the
        // LHS binding updates, so the graft MUST run before the scope
        // update — a self-park (`b = { b }`) names the PRE-assign
        // binding, and the graft must find it (wip1's update-first
        // order looked up the new binding and grafted nothing)
        let ctor_dests = if matches!(expr, Expr::TableCtor { .. }) {
            Some(roots.clone())
        } else {
            None
        };
        if let Some(dests) = ctor_dests {
            self.graft_expr_into_dest(expr, &dests);
        }
        if let Expr::Identifier { name: src, .. } = expr
            && matches!(
                self.kind_of(src),
                FrameKind::FrameRow(_) | FrameKind::CallResult
            )
        {
            let src_depth = self.depth_of(src);
            self.propagate_borrow(src, src_depth, (depth, name.to_string()));
        }
        let entry = ScopeBinding {
            kind,
            roots,
            ty: recorded.or(rhs_ty),
            call_origin,
        };
        let scope = self
            .scopes
            .get_mut(target)
            .expect("the assignment target scope is on the probe's stack");
        if self.cond_depth == 0 {
            scope.insert(name.to_string(), entry);
        } else {
            // the monotone join: roots only grow (a conditional path may
            // not drop a root the other path's borrows answer through),
            // a tracked kind never downgrades to Other, and a concrete
            // recorded type is never dropped for an untyped one
            match scope.get_mut(name) {
                Some(old) => {
                    old.kind = join_kinds(old.kind, entry.kind);
                    old.roots.extend(entry.roots);
                    if entry.ty.is_some() {
                        old.ty = entry.ty;
                    }
                    // D2.3 (wip5 review fix): the conditional join
                    // preserves a may_detach call_origin — a
                    // non-detaching rebind on one path must not
                    // downgrade the detached origin the other path
                    // recorded (Mixed-style loss reopens the D5 hole)
                    let old_detaches = old.call_origin.is_some_and(|o| o.may_detach());
                    let new_detaches = entry.call_origin.is_some_and(|o| o.may_detach());
                    if !old_detaches || new_detaches {
                        old.call_origin = entry.call_origin;
                    }
                }
                None => {
                    scope.insert(name.to_string(), entry);
                }
            }
        }
        walk_expr(self, expr)
    }

    fn visit_index_assign(
        &mut self,
        obj: &Expr,
        key: &Expr,
        value: &Expr,
        _loc: Loc,
        id: NodeId,
    ) -> Result<(), Self::Break> {
        // the D5 container guard (Stage 2b-2a review fix 7): the shared
        // recursive predicate — Call values gated on the unified
        // compiled∪divergent predicate, identifiers at their ACTUAL
        // binding depth (find_depth, not the stack length), nested ctor
        // entries recursed
        if self.expr_may_be_detached(value) {
            self.diags.push(Diagnostic::ty(
                "a compiled fn re-inserts a possibly-detached returned \
                 row into a container — the runtime detached bit has no \
                 clear-without-free primitive (D5); bind the return to a \
                 plain local instead",
            ));
            return Ok(());
        }
        let kspel = key_spelling(key);
        if let Some((base, mut rel_path)) = Self::base_and_path(obj) {
            rel_path.push(kspel.to_string());
            match self.kind_of(&base) {
                FrameKind::Frame(_) | FrameKind::FrameRow(_) => {
                    // moving a caller-owned table into a slot of a tracked
                    // housing or row — the moved row's owner stays in the
                    // caller's frame. A locally built table moves freely
                    // (the body owns it) and the store flows to the
                    // hit/plan gate below.
                    if let Expr::Identifier { name: v, .. } = value
                        && matches!(
                            self.kind_of(v),
                            FrameKind::Frame(FrameOrigin::Param | FrameOrigin::Capture)
                        )
                    {
                        self.diags.push(Diagnostic::ty(format!(
                            "a compiled fn moves '{v}' into a table slot — \
                             the moved row's owner stays in the caller's \
                             frame (F7's interprocedural ownership summaries)"
                        )));
                        return Ok(());
                    }
                    match self.kind_of(&base) {
                        FrameKind::Frame(FrameOrigin::Capture) => {
                            if matches!(value, Expr::TableCtor { .. }) {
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
                        FrameKind::FrameRow(FrameOrigin::Param | FrameOrigin::Capture) => {
                            // storing a fresh row through a caller-owned
                            // borrowed row — the row's housing lives in the
                            // caller's frame. A local-housing row flows to
                            // the hit/plan gate below and plans its keep.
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
                }
                _ => {}
            }
            // the store type gate: a slot whose element can never hold a
            // table (an integer cell of a scalar table) frees no row when
            // displaced — the keep query cannot fire and the plan would
            // carry a scalar register into a pointer keep
            let base_ty = self.binding_of(&base).and_then(|b| b.ty.clone());
            let peeled = base_ty
                .as_ref()
                .and_then(|t| Self::peel_elem_ty(t, rel_path.len()));
            let scalar_store = matches!(peeled, Some(t) if !matches!(t, Ty::Tbl(_) | Ty::Unknown(_) | Ty::Pending));
            if !scalar_store {
                // the hit query rides the store's slot identity: the
                // base's roots extended by the store's path — a borrower
                // at the same slot or at any STRICT DESCENDANT of it hits
                // (the runtime's mark_kept_descendants spares descendants
                // of a displaced row); a borrower of an ANCESTOR slot
                // (the row the store writes through) never hits itself
                let mut store_paths = BTreeSet::new();
                for rp in self.roots_of(&base) {
                    let mut path = rp.path.clone();
                    path.extend(rel_path.iter().cloned());
                    store_paths.insert(RootPath {
                        root: rp.root,
                        path,
                    });
                }
                let hit: Vec<(usize, String)> = self
                    .borrowed
                    .iter()
                    .filter(|(bp, _)| {
                        store_paths.iter().any(|sp| {
                            sp.root == bp.root
                                && sp.path.len() <= bp.path.len()
                                && sp
                                    .path
                                    .iter()
                                    .zip(bp.path.iter())
                                    .all(|(sk, bk)| sk == bk || sk == "?" || bk == "?")
                        })
                    })
                    .flat_map(|(_, vs)| vs.iter().cloned())
                    .collect();
                // a captured shadowed borrower is refusal-only (F7 P0): its
                // entries survive the re-decl, but the store may never plan a
                // keep onto the re-declared binding's register — the whole
                // site refuses instead
                let shadowed_hit = hit
                    .iter()
                    .any(|(d, n)| self.shadowed_captured.contains(&(*d, n.clone())));
                if !hit.is_empty() {
                    let shadowed = hit
                        .iter()
                        .any(|(d, n)| self.scopes.iter().skip(d + 1).any(|s| s.contains_key(n)));
                    if self.loop_depth == 0
                        && !shadowed
                        && !shadowed_hit
                        && !matches!(
                            self.kind_of(&base),
                            FrameKind::Frame(FrameOrigin::Capture)
                                | FrameKind::FrameRow(FrameOrigin::Capture)
                        )
                        && (hit.iter().all(|(_, n)| !self.returned.contains(n))
                            || matches!(
                                self.origin,
                                crate::shape::RetOrigin::LocalHousingTransfer
                                    | crate::shape::RetOrigin::ParamRowDisplaced
                            ))
                    {
                        let dedup: BTreeSet<(usize, String)> = hit.into_iter().collect();
                        self.plans.insert(id, dedup.into_iter().collect());
                        // the plan does not short-circuit the walk: the value
                        // expression's own faces (W4's record-field park) and
                        // the child walks must still run.
                    } else {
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
                // the move-transfer graft (F7 P0c): the store carried
                // the gate; the value's own borrowers now ride the
                // store's slot identities — a later displacement of
                // this slot (or of any ancestor of theirs) plans their
                // keep (the m8 face, all its syntaxes). Refused sites
                // never reach here; a ctor value recurses its entries
                // (the inline ctor slot store `a[0] = { b }`).
                self.graft_expr_into_dest(value, &store_paths);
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
                && matches!(
                    self.kind_of(vname),
                    FrameKind::Frame(FrameOrigin::Param | FrameOrigin::Capture)
                )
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
        self.loop_depth += 1;
        let r = walk_expr(self, condition).and_then(|_| walk_stmts(self, body));
        self.loop_depth -= 1;
        self.cond_depth -= 1;
        self.scopes.pop();
        self.prune_borrowers(self.scopes.len());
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
        self.scopes.push(BTreeMap::new());
        let arm_depth = self.scopes.len() - 1;
        self.cond_depth += 1;
        let borrowed_before = self.borrowed.clone();
        let shadowed_before = self.shadowed_captured.clone();
        let r = walk_stmts(self, then_body);
        self.cond_depth -= 1;
        let mut then_borrows = std::mem::replace(&mut self.borrowed, borrowed_before);
        // the then arm's captured-shadowed marks swap out with its
        // borrows (F7 P0 Bug D): the else arm must not see them, and
        // they die at the arm's depth below
        let mut then_shadowed = std::mem::replace(&mut self.shadowed_captured, shadowed_before);
        self.scopes.pop();
        self.prune_borrowers(arm_depth);
        r?;
        self.scopes.push(BTreeMap::new());
        self.cond_depth += 1;
        let r = walk_stmts(self, else_body);
        self.cond_depth -= 1;
        self.scopes.pop();
        self.prune_borrowers(arm_depth);
        r?;
        for borrowers in then_borrows.values_mut() {
            borrowers.retain(|(d, _)| *d < arm_depth);
        }
        then_borrows.retain(|_, vs| !vs.is_empty());
        for (slot, borrowers) in then_borrows {
            self.borrowed.entry(slot).or_default().extend(borrowers);
        }
        // the then arm's marks die at the arm's depth; the pre-arm marks
        // merge back (a set union — the else walk already carries them)
        then_shadowed.retain(|(d, _)| *d < arm_depth);
        self.shadowed_captured.extend(then_shadowed);
        Ok(())
    }

    fn visit_do(&mut self, body: &[Stmt], _loc: Loc, _id: NodeId) -> Result<(), Self::Break> {
        self.scopes.push(BTreeMap::new());
        let r = walk_stmts(self, body);
        self.scopes.pop();
        self.prune_borrowers(self.scopes.len());
        r
    }

    fn visit_function(
        &mut self,
        _params: &[String],
        _body: &[Stmt],
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        Ok(())
    }
}

pub(super) fn w1_refusal(name: &str, p: &str) -> Diagnostic {
    Diagnostic::ty(format!(
        "the compiled fn '{name}' stores into its parameter \
         '{p}' — the argument's rows may be borrowed across \
         the compiled frame, and the displacement verdicts are \
         per-inline-instance (F7's interprocedural ownership \
         summaries); pass a locally constructed table"
    ))
}
