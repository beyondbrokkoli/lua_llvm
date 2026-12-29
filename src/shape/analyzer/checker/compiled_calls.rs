use super::super::constraints::UnknownStore;
use super::type_helpers::body_has_valued_return;
use super::{Checker, FnSummary, ParamFate, ReturnCtx, W1LiftCandidate};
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
        let mut borrow_probe = FrameBorrowProbe::new(
            &def.params,
            arg_tys,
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
        );
        for stmt in body {
            let _ = walk_stmts(&mut borrow_probe, std::slice::from_ref(stmt));
        }
        if !borrow_probe.diags.is_empty() {
            let mut diags = std::mem::take(&mut borrow_probe.diags);
            return Err(diags.remove(0));
        }
        for (stmt, borrowers) in borrow_probe.plans {
            self.compiled_store_keeps
                .entry(stmt)
                .or_default()
                .extend(borrowers);
        }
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
        // the borrower is not a call-result binding (a returned row,
        // `r = g(a)`): the return channel is 2b-2's ret-summary work —
        // fn_read_panic and its fiction-read twin stay walled this arc
        // (the sealed 15-cluster split)
        if self.call_result_locals.contains(&(*depth, bname.clone())) {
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
}

#[derive(Clone, Copy, PartialEq)]
enum FrameKind {
    Frame(FrameOrigin),
    FrameRow,
    CallResult,
    Other,
}

struct FrameBorrowProbe {
    scopes: Vec<BTreeMap<String, FrameKind>>,
    borrowed: BTreeMap<(String, String), BTreeSet<(usize, String)>>,
    frame_root: BTreeMap<String, String>,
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
}

impl FrameBorrowProbe {
    fn new(
        params: &[String],
        arg_tys: &[Ty],
        face: &BTreeMap<String, Ty>,
        returned: BTreeSet<String>,
        captured: BTreeSet<(usize, String)>,
        body_offset: usize,
    ) -> Self {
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
            loop_depth: 0,
            returned,
            captured,
            body_offset,
            shadowed_captured: BTreeSet::new(),
            plans: BTreeMap::new(),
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

    fn note_borrow(&mut self, obj: &Expr, kspel: &str, borrower: &(usize, String)) -> FrameKind {
        let Some(base) = Self::base_name(obj) else {
            return FrameKind::Other;
        };
        match self.kind_of(&base) {
            FrameKind::Frame(_) => {
                self.borrowed
                    .entry((base, kspel.to_string()))
                    .or_default()
                    .insert(borrower.clone());
                FrameKind::FrameRow
            }
            FrameKind::CallResult => {
                self.borrowed
                    .entry((base, kspel.to_string()))
                    .or_default()
                    .insert(borrower.clone());
                FrameKind::CallResult
            }
            other => other,
        }
    }

    fn classify_init(&mut self, expr: &Expr, borrower: &(usize, String)) -> FrameKind {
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
        let inherit: Vec<(String, String)> = self
            .borrowed
            .iter()
            .filter(|(_, vs)| vs.contains(&(src_depth, src.to_string())))
            .map(|(k, _)| k.clone())
            .collect();
        for slot in inherit {
            self.borrowed.entry(slot).or_default().insert(dst.clone());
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
        _id: NodeId,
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
            if let Some(FrameKind::FrameRow | FrameKind::CallResult) =
                self.scopes.last().and_then(|s| s.get(name)).copied()
            {
                let walk_depth = depth + self.body_offset;
                if self.captured.contains(&(walk_depth, name.clone())) {
                    self.shadowed_captured.insert((depth, name.clone()));
                } else {
                    self.retire_borrower(depth, name);
                }
            }
            let kind = exprs
                .get(i)
                .map(|e| self.classify_init(e, &(depth, name.clone())))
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
            if matches!(kind, FrameKind::FrameRow | FrameKind::CallResult)
                && let Some(Expr::Identifier { name: src, .. }) = exprs.get(i)
            {
                let src_depth = self.depth_of(src);
                self.propagate_borrow(src, src_depth, (depth, name.clone()));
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
        let depth = self.depth_of(name);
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
                self.retire_borrower(depth, name);
            }
            FrameKind::FrameRow => {}
            _ => {}
        }
        let kind = self.classify_init(expr, &(depth, name.to_string()));
        if let Expr::Identifier { name: src, .. } = expr
            && matches!(
                self.kind_of(src),
                FrameKind::FrameRow | FrameKind::CallResult
            )
        {
            let src_depth = self.depth_of(src);
            self.propagate_borrow(src, src_depth, (depth, name.to_string()));
        }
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
        id: NodeId,
    ) -> Result<(), Self::Break> {
        let kspel = Self::key_spelling(key);
        if let Some(base) = Self::base_name(obj) {
            match self.kind_of(&base) {
                FrameKind::Frame(_) => {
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
            let hit: Vec<(usize, String)> = self
                .borrowed
                .iter()
                .filter(|((b, k), _)| *b == base && (*k == kspel || *k == "?" || kspel == "?"))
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
                    && !matches!(self.kind_of(&base), FrameKind::Frame(FrameOrigin::Capture))
                    && hit.iter().all(|(_, n)| !self.returned.contains(n))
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
        self.loop_depth += 1;
        let roots = self.frame_root.clone();
        let r = walk_expr(self, condition).and_then(|_| walk_stmts(self, body));
        self.loop_depth -= 1;
        self.cond_depth -= 1;
        self.frame_root = roots;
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
        let roots = self.frame_root.clone();
        let borrowed_before = self.borrowed.clone();
        let shadowed_before = self.shadowed_captured.clone();
        let r = walk_stmts(self, then_body);
        self.cond_depth -= 1;
        let mut then_borrows = std::mem::replace(&mut self.borrowed, borrowed_before);
        // the then arm's captured-shadowed marks swap out with its
        // borrows (F7 P0 Bug D): the else arm must not see them, and
        // they die at the arm's depth below
        let mut then_shadowed = std::mem::replace(&mut self.shadowed_captured, shadowed_before);
        self.frame_root = roots;
        self.scopes.pop();
        self.prune_borrowers(arm_depth);
        r?;
        self.scopes.push(BTreeMap::new());
        self.cond_depth += 1;
        let roots = self.frame_root.clone();
        let r = walk_stmts(self, else_body);
        self.cond_depth -= 1;
        self.frame_root = roots;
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
        let roots = self.frame_root.clone();
        let r = walk_stmts(self, body);
        self.frame_root = roots;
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
