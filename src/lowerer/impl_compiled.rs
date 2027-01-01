use super::*;

pub(super) struct CompiledBody {
    pub fn_node: NodeId,
    pub symbol: String,
    pub env_reg: Reg<Ptr>,
    pub params: Vec<CompiledParam>,
    pub ret: Ty,
    pub start: usize,
}

pub(super) struct FnIsolation {
    scopes: Vec<BTreeMap<String, Local>>,
    scope_shadowed: Vec<BTreeMap<(usize, String, u64), Local>>,
    scope_cells: Vec<BTreeSet<RegId>>,
    binding_cells: BindingCells,
    env_regs: Vec<ScopedEnv>,
    env_memos: Vec<EnvMemo>,
    keep_deaths: BTreeMap<(usize, String, u64), PendingDeath>,
    detached_cell_frees: BTreeMap<RegId, DrainPlan>,
    pending_return_deaths: Vec<CarriedDeath>,
    move_srcs: BTreeMap<RegId, RegId>,
    ghost_keeps: BTreeMap<usize, Reg<Ptr>>,
    cell_teardown_keeps: BindingCells,
    joined_boxes: BTreeMap<RegId, (Reg<Ptr>, Option<String>)>,
    join_names: Vec<BTreeSet<String>>,
    loop_carriers: Vec<BTreeMap<String, Reg<Ptr>>>,
    path_reclaimed: Vec<Vec<RegId>>,
    returned_carrier_folds: Vec<Reg<Ptr>>,
    for_latches: BTreeMap<String, (RegId, RegId)>,
    handles: FreeHandles,
    cell_contents: BTreeMap<RegId, (Option<NodeId>, usize, String, Ty)>,
    exit_cover_stash: BTreeSet<String>,
    if_tag_regs: BTreeMap<NodeId, Reg<Bool>>,
    call_tag_regs: BTreeMap<NodeId, Reg<Bool>>,
    reserves: Vec<ActiveReserve>,
    break_ctxs: Vec<BreakCtx>,
    fn_frames: Vec<FnFrame>,
    return_ctxs: Vec<ReturnCtx>,
    reg_len_policies: BTreeMap<u32, LenPolicy>,
    ctrl_depth: u32,
    cur_loc: Option<SourceLoc>,
    fat_fns: BTreeMap<RegId, RegId>,
    maybe_null_env_phis: BTreeSet<RegId>,
}

impl<'a> IrLowerer<'a> {
    pub(super) fn isolate_fn_state(&mut self) -> FnIsolation {
        FnIsolation {
            scopes: std::mem::replace(&mut self.scopes, vec![BTreeMap::new()]),
            scope_shadowed: std::mem::replace(&mut self.scope_shadowed, vec![BTreeMap::new()]),
            scope_cells: std::mem::replace(&mut self.scope_cells, vec![BTreeSet::new()]),
            binding_cells: std::mem::take(&mut self.binding_cells),
            env_regs: std::mem::take(&mut self.env_regs),
            env_memos: std::mem::take(&mut self.env_memos),
            keep_deaths: std::mem::take(&mut self.keep_deaths),
            detached_cell_frees: std::mem::take(&mut self.detached_cell_frees),
            pending_return_deaths: std::mem::take(&mut self.pending_return_deaths),
            move_srcs: std::mem::take(&mut self.move_srcs),
            ghost_keeps: std::mem::take(&mut self.ghost_keeps),
            cell_teardown_keeps: std::mem::take(&mut self.cell_teardown_keeps),
            joined_boxes: std::mem::take(&mut self.joined_boxes),
            join_names: std::mem::take(&mut self.join_names),
            loop_carriers: std::mem::take(&mut self.loop_carriers),
            path_reclaimed: std::mem::take(&mut self.path_reclaimed),
            returned_carrier_folds: std::mem::take(&mut self.returned_carrier_folds),
            for_latches: std::mem::take(&mut self.for_latches),
            handles: std::mem::replace(
                &mut self.handles,
                FreeHandles {
                    site_regs: BTreeMap::new(),
                },
            ),
            cell_contents: std::mem::take(&mut self.cell_contents),
            exit_cover_stash: std::mem::take(&mut self.exit_cover_stash),
            if_tag_regs: std::mem::take(&mut self.if_tag_regs),
            call_tag_regs: std::mem::take(&mut self.call_tag_regs),
            reserves: std::mem::take(&mut self.reserves),
            break_ctxs: std::mem::take(&mut self.break_ctxs),
            fn_frames: std::mem::take(&mut self.fn_frames),
            return_ctxs: std::mem::take(&mut self.return_ctxs),
            reg_len_policies: std::mem::take(&mut self.reg_len_policies),
            ctrl_depth: std::mem::replace(&mut self.ctrl_depth, 0),
            cur_loc: std::mem::take(&mut self.cur_loc),
            fat_fns: std::mem::take(&mut self.fat_fns),
            maybe_null_env_phis: std::mem::take(&mut self.maybe_null_env_phis),
        }
    }

    pub(super) fn restore_fn_state(&mut self, saved: FnIsolation) {
        self.scopes = saved.scopes;
        self.scope_shadowed = saved.scope_shadowed;
        self.scope_cells = saved.scope_cells;
        self.binding_cells = saved.binding_cells;
        self.env_regs = saved.env_regs;
        self.env_memos = saved.env_memos;
        self.keep_deaths = saved.keep_deaths;
        self.detached_cell_frees = saved.detached_cell_frees;
        self.pending_return_deaths = saved.pending_return_deaths;
        self.move_srcs = saved.move_srcs;
        self.ghost_keeps = saved.ghost_keeps;
        self.cell_teardown_keeps = saved.cell_teardown_keeps;
        self.joined_boxes = saved.joined_boxes;
        self.join_names = saved.join_names;
        self.loop_carriers = saved.loop_carriers;
        self.path_reclaimed = saved.path_reclaimed;
        self.returned_carrier_folds = saved.returned_carrier_folds;
        self.for_latches = saved.for_latches;
        self.handles = saved.handles;
        self.cell_contents = saved.cell_contents;
        self.exit_cover_stash = saved.exit_cover_stash;
        self.if_tag_regs = saved.if_tag_regs;
        self.call_tag_regs = saved.call_tag_regs;
        self.reserves = saved.reserves;
        self.break_ctxs = saved.break_ctxs;
        self.fn_frames = saved.fn_frames;
        self.return_ctxs = saved.return_ctxs;
        self.reg_len_policies = saved.reg_len_policies;
        self.ctrl_depth = saved.ctrl_depth;
        self.cur_loc = saved.cur_loc;
        self.fat_fns = saved.fat_fns;
        self.maybe_null_env_phis = saved.maybe_null_env_phis;
        self.current_compiled_fn = None;
    }

    pub(super) fn lower_compiled_fn(
        &mut self,
        fn_node: NodeId,
        start: usize,
    ) -> Result<CompiledBody, LowerError> {
        let def = self
            .shape
            .fn_defs
            .get(&fn_node)
            .cloned()
            .unwrap_or_else(|| {
                panic!(
                    "a compiled mark names a fn with no recorded body — \
                 fn_defs feeds every resolver; the checker records \
                 every accepted fn's literal"
                )
            });
        let ret_ty = def.ret.clone();
        let Some(sig) = def.signature.clone() else {
            return Err(LowerError(Diagnostic::ty(
                "a compiled fn has no fixed signature — parameters are \
                 typed by their first call, and a compiled body needs its \
                 types (Stage-2 marks only reach signature-fixed fns)",
            )));
        };
        if sig.len() != def.params.len() {
            return Err(LowerError(Diagnostic::ty(
                "a compiled fn's signature and parameter list disagree — \
                 a structural desync, not a program error",
            )));
        }
        assert!(
            self.shape.compiled_body_checked.contains(&fn_node),
            "a compiled mark lowers an un-checked body — fn {} was never \
             through the compiled route's once-guard body check (a \
             structural desync, not a program error)",
            fn_node.raw()
        );
        let symbol = format!("alm_fn_{}", fn_node.raw());
        let env_reg = Reg::new(self.next_reg());
        let body_depth = self.shape.fn_body_depths.get(&fn_node).copied().expect(
            "an expanded fn has no recorded body-scope walk depth — \
             the walk stamps every fn literal it accepts: a structural \
             desync, not a program error",
        );
        let scope_key = self.shape.fn_scope_keys.get(&fn_node).copied();
        let face_empty = self
            .shape
            .env_faces
            .get(&fn_node)
            .is_none_or(|f| f.is_empty());
        let saved_current = self.current_compiled_fn;
        self.current_compiled_fn = Some((fn_node, env_reg));
        let scope_base = self.scopes.len();
        self.fn_frames.push(FnFrame {
            base: scope_base,
            walk_depth: body_depth,
            carrier_deaths: Vec::new(),
            return_deaths: Vec::new(),
            return_escape: false,
            hidden_keep_regs: Vec::new(),
        });
        self.return_ctxs.push(ReturnCtx {
            kind: ReturnKind::Inline { ty: ret_ty.clone() },
            exit: None,
            args: Vec::new(),
            call_tag: None,
            tag_args: Vec::new(),
        });
        let entry = self.new_block();
        self.current_block = entry;

        let mut params: Vec<CompiledParam> = Vec::with_capacity(def.params.len());
        let body_result: Result<(), LowerError> = self.in_block(|an| {
            for (p, ty) in def.params.iter().zip(sig) {
                let r = an.next_reg();
                let reg = repr_of(&ty).reg(r);
                let bind_reg = if matches!(ty, Ty::Closure(_) | Ty::ClosureSet(_)) {
                    let null_r = an.next_reg();
                    an.emit(bridges::load_null(Reg::new(null_r)));
                    let null_env = Reg::<Ptr>::new(null_r);
                    if let AnyReg::Ptr(p_reg) = reg {
                        an.note_fat_fn(null_env, p_reg);
                    }
                    AnyReg::Ptr(null_env)
                } else {
                    reg
                };
                an.declare_var(
                    p.clone(),
                    bind_reg,
                    ty.clone(),
                    LayoutVerdict::default(),
                    false,
                )?;
                params.push(CompiledParam {
                    name: p.clone(),
                    reg,
                    ty: ty.clone(),
                });
            }
            // the hidden read-only caller-borrower pointer parameters
            // (F7 Stage 2b-1): appended after the visible tail in the
            // ABI, never declared as bindings — the callee only reads
            // them into its gated stores' keep lists. A zero arity
            // appends nothing, byte-identical to the pre-2b-1 prologue.
            let hidden_arity = an.shape.fn_hidden_arity.get(&fn_node).copied().unwrap_or(0);
            for j in 0..hidden_arity {
                let r = an.next_reg();
                let row = Reg::<Ptr>::new(r);
                params.push(CompiledParam {
                    name: format!("$keep{j}"),
                    reg: AnyReg::Ptr(row),
                    ty: Ty::Tbl(Box::new(Ty::Unknown(0))),
                });
                an.fn_frames
                    .last_mut()
                    .expect("the compiled fn's frame is on the stack")
                    .hidden_keep_regs
                    .push(row);
            }
            if !face_empty {
                an.enter_env_ctx(env_reg, fn_node)?;
            }
            for s in &def.body {
                an.lower_stmt(s)?;
            }
            an.emit_detached_cell_frees_from(an.scopes.len() - 1, true, None);
            if let Some(key) = scope_key {
                an.emit_scope_frees(key, PointKey::FnExit(fn_node))?;
            }
            Ok(())
        });
        self.current_compiled_fn = saved_current;
        if let Err(e) = body_result {
            self.fn_frames.pop();
            self.return_ctxs.pop();
            return Err(e);
        }

        self.fn_frames
            .pop()
            .expect("the compiled fn's frame is on the stack");
        let value = self.finalize_return_ctx()?.expect(
            "an internal return context always yields a value — the \
                 no-return branch mints the typed zero itself",
        );
        self.terminate(Terminator::ReturnVal(value));
        Ok(CompiledBody {
            fn_node,
            symbol,
            env_reg,
            params,
            ret: ret_ty,
            start,
        })
    }

    /// the return-death contract (Stage 2b-2a): the callee's ret-origin
    /// classification decides the caller's ownership death. `Ok(None)`
    /// mints nothing (the caller's argument lifecycle owns the row);
    /// `Ok(Some(orphaned))` mints the `$ret#` death with that flag;
    /// `Err` refuses a `Mixed` summary (the return paths disagree).
    fn ret_death_contract(
        &self,
        targets: &[NodeId],
        ret_ty: &Ty,
    ) -> Result<Option<bool>, LowerError> {
        if !matches!(ret_ty, Ty::Tbl(_)) {
            return Ok(None);
        }
        // the fold across ALL targets (the Stage 2b-2a review fix): a
        // divergent call's death contract is the JOIN of every target's
        // origin — a first-match would plain-free a param row
        // (double-free) or skip the death for a fresh row (leak), and
        // an unclassified target must force Mixed, never be skipped
        let mut origin: Option<crate::shape::RetOrigin> = None;
        for t in targets {
            let Some(o) = self.shape.ret_origin.get(t).copied() else {
                origin = Some(crate::shape::RetOrigin::Mixed);
                break;
            };
            origin = Some(match origin {
                None => o,
                Some(acc) => acc.join(o),
            });
        }
        let origin = origin.unwrap_or(crate::shape::RetOrigin::Mixed);
        match origin {
            crate::shape::RetOrigin::FreshOwned | crate::shape::RetOrigin::LocalHousingTransfer => {
                Ok(Some(true))
            }
            crate::shape::RetOrigin::ParamRowDisplaced => Ok(Some(false)),
            crate::shape::RetOrigin::ParamRowAttached => Ok(None),
            crate::shape::RetOrigin::Mixed => Err(LowerError(Diagnostic::ty(
                "a compiled call's return paths disagree on row ownership \
                 (fresh/housing vs parameter) — the caller cannot share \
                 one death contract across them; make every return path \
                 agree",
            ))),
        }
    }

    pub(super) fn lower_compiled_call(
        &mut self,
        call_ptr: NodeId,
        callee: &Expr,
        args: &[Expr],
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        if let Some(_witnessed) = self.shape.divergent_calls.get(&call_ptr) {
            let name = match callee {
                Expr::Identifier { name, .. } => name.clone(),
                _ => {
                    return Err(LowerError(Diagnostic::ty(
                        "a divergent dispatch dispatches through a name — \
                         the fat value rides the name's register",
                    )));
                }
            };
            let local = self.read_var(&name)?;
            match &local.ty {
                Ty::ClosureSet(_) => {
                    return self.lower_divergent_call(call_ptr, callee, args, reg, _witnessed);
                }
                Ty::Closure(node) => {
                    if !self.shape.compiled_body_checked.contains(node) {
                        return Err(LowerError(Diagnostic::ty(format!(
                            "the divergent dispatch through '{name}' narrowed to a \
                             closure whose body the compiled route never checked"
                        ))));
                    }
                    self.assert_no_hidden_arity(*node, "a divergent dispatch's narrowed target");
                    let ret_ty = self
                        .shape
                        .fn_defs
                        .get(node)
                        .map(|d| d.ret.clone())
                        .expect("a divergent dispatch's narrowed target carries a body");
                    let env_reg = match local.reg {
                        crate::ir::AnyReg::Ptr(p) => p,
                        _ => {
                            return Err(LowerError(Diagnostic::ty(
                                "a divergent dispatch's env word is a pointer register",
                            )));
                        }
                    };
                    let mut arg_vec: Vec<AnyReg> = Vec::with_capacity(args.len());
                    for a in args.iter() {
                        let tr = self.lower_expr(a, None)?;
                        arg_vec.push(tr.reg);
                    }
                    let target = repr_of(&ret_ty).reg(reg);
                    self.emit(bridges::call_direct(
                        target,
                        format!("alm_fn_{}", node.raw()),
                        env_reg,
                        arg_vec,
                    ));
                    let result_id = target.id();
                    let caller_scope = self.scopes.len() - 1;
                    let ret_walk_depth = self.cur_walk_depth();
                    if let Some(orphaned) =
                        self.ret_death_contract(std::slice::from_ref(node), &ret_ty)?
                    {
                        let key = (caller_scope, format!("$ret#{result_id}#0"), 0);
                        self.keep_deaths.insert(
                            key.clone(),
                            PendingDeath {
                                reg: Reg::new(result_id),
                                decl_fn: None,
                                walk_depth: ret_walk_depth,
                                orphaned,
                                displaced_allocs: BTreeSet::new(),
                            },
                        );
                        self.pending_return_deaths.push((
                            key,
                            result_id,
                            orphaned,
                            BTreeSet::new(),
                        ));
                    }
                    return Ok(TypedReg {
                        reg: target,
                        ty: ret_ty,
                    });
                }
                _ => {
                    return Err(LowerError(Diagnostic::ty(format!(
                        "the divergent dispatch through '{name}' has no fat value — \
                         the join that produced the target set must carry the fn word \
                         (a straight-line overwrite of a divergent local refuses here)"
                    ))));
                }
            }
        }
        let fn_node = *self
            .shape
            .call_fns
            .get(&call_ptr)
            .and_then(|fns| fns.iter().next())
            .expect("a compiled call resolves to exactly one callee fn — the mono callee law");
        let def = self.shape.fn_defs.get(&fn_node).cloned().expect(
            "a compiled call names a fn with no body — fn_defs feeds \
             every resolver",
        );
        if def.signature.is_none() {
            return Err(LowerError(Diagnostic::ty(
                "a compiled call targets a fn with no fixed signature — \
                 parameters are typed by their first call",
            )));
        }
        let ret_ty = def.ret.clone();

        let face_nonempty = self
            .shape
            .env_faces
            .get(&fn_node)
            .is_some_and(|f| !f.is_empty());
        let env = if !face_nonempty {
            let r = self.next_reg();
            self.emit(bridges::load_null(Reg::new(r)));
            Reg::new(r)
        } else if let Some((cur_node, cur_env)) = self.current_compiled_fn {
            let cur_rep = self.shape.compiled_scc.get(&cur_node).copied();
            if cur_rep.is_some() && cur_rep == self.shape.compiled_scc.get(&fn_node).copied() {
                cur_env
            } else if let Expr::Identifier { name, .. } = callee
                && let Ok(local) = self.peek_var(name)
                && local.ty == Ty::Closure(fn_node)
                && matches!(local.reg, crate::ir::AnyReg::Ptr(_))
            {
                match local.reg {
                    crate::ir::AnyReg::Ptr(p) => p,
                    _ => unreachable!("the Ptr guard matched above"),
                }
            } else {
                return Err(LowerError(Diagnostic::ty(
                    "a compiled call inside a compiled body targets a \
                     capturing fn outside its recursion SCC — the \
                     callee's env mint lives in another frame (F6b's \
                     fat closures lift this wall)",
                )));
            }
        } else {
            self.mint_env(fn_node)?
        };

        let mut arg_vec: Vec<AnyReg> = Vec::with_capacity(args.len());
        for a in args.iter() {
            let tr = self.lower_expr(a, None)?;
            let arg_reg = match &tr.ty {
                Ty::Closure(node) => {
                    if self
                        .shape
                        .env_faces
                        .get(node)
                        .is_some_and(|f| !f.is_empty())
                    {
                        return Err(LowerError(Diagnostic::ty(
                            "a compiled call's closure argument captures \
                             state — the fat value's env word cannot cross \
                             the compiled frame (F7's interprocedural \
                             ownership summaries)",
                        )));
                    }
                    let r = self.next_reg();
                    self.assert_no_hidden_arity(*node, "a compiled call's closure argument");
                    self.emit(bridges::fn_ptr(
                        Reg::new(r),
                        format!("alm_fn_{}", node.raw()),
                    ));
                    AnyReg::Ptr(Reg::new(r))
                }
                Ty::ClosureSet(targets) => {
                    if targets
                        .iter()
                        .any(|n| self.shape.env_faces.get(n).is_some_and(|f| !f.is_empty()))
                    {
                        return Err(LowerError(Diagnostic::ty(
                            "a compiled call's closure argument captures \
                             state — the fat value's env word cannot cross \
                             the compiled frame (F7's interprocedural \
                             ownership summaries)",
                        )));
                    }
                    for t in targets {
                        self.assert_no_hidden_arity(*t, "a compiled call's closure-set argument");
                    }
                    match tr.reg {
                        crate::ir::AnyReg::Ptr(p) => {
                            let Some(fnp) = self.fat_fn_of(p) else {
                                return Err(LowerError(Diagnostic::ty(
                                    "a compiled call's closure-set argument \
                                     carries no fn word — the fat pair's env \
                                     word cannot cross the compiled frame (F7's \
                                     interprocedural ownership summaries)",
                                )));
                            };
                            AnyReg::Ptr(fnp)
                        }
                        _ => {
                            return Err(LowerError(Diagnostic::ty(
                                "a compiled call's closure-set argument rides a \
                                 non-pointer register (a structural desync, not \
                                 a program error)",
                            )));
                        }
                    }
                }
                _ => tr.reg,
            };
            arg_vec.push(arg_reg);
        }

        let target = repr_of(&ret_ty).reg(reg);
        let symbol = format!("alm_fn_{}", fn_node.raw());
        // the hidden read-only caller-borrower tail (F7 Stage 2b-1):
        // every caller of a callee whose ABI gained hidden args passes
        // exactly fn_hidden_arity pointer args — the lifted sites pass
        // their resolved borrower rows, every other site (claim-free,
        // or an inlined copy whose plan cannot resolve) pads null
        // (null-inert in the runtime's keeps scan). The borrower
        // resolution registers the binding-keyed deaths through
        // resolve_own_keeps, exactly the Stage 2a path.
        let hidden_arity = self
            .shape
            .fn_hidden_arity
            .get(&fn_node)
            .copied()
            .unwrap_or(0);
        let visible_arity = arg_vec.len();
        let mut keep_regs: Vec<Reg<Ptr>> = Vec::new();
        if hidden_arity > 0
            && self.current_instance() == InstanceId::ROOT
            && let Some(plan) = self.shape.compiled_call_keeps.get(&call_ptr)
        {
            let verdicts = self.compiled_call_keep_verdicts(plan);
            keep_regs = self.resolve_own_keeps(&verdicts)?;
        }
        assert!(
            keep_regs.len() <= hidden_arity,
            "the hidden-arg ABI: a lifted site resolved {} borrower \
             registers for a callee whose component arity is {hidden_arity} — \
             the fold's single-borrower lock caps every site at one",
            keep_regs.len()
        );
        while keep_regs.len() < hidden_arity {
            let r = self.next_reg();
            self.emit(bridges::load_null(Reg::new(r)));
            keep_regs.push(Reg::new(r));
        }
        for k in &keep_regs {
            arg_vec.push(AnyReg::Ptr(*k));
        }
        assert_eq!(
            arg_vec.len(),
            visible_arity + hidden_arity,
            "the hidden-arg ABI arity desynced: {visible_arity} visible \
             args plus {hidden_arity} hidden args must be exactly the \
             call's arg tail (a structural desync, not a program error)"
        );
        self.emit(bridges::call_direct(target, symbol, env, arg_vec));
        let value_reg = if matches!(&ret_ty, Ty::Closure(_) | Ty::ClosureSet(_)) {
            let null_r = self.next_reg();
            self.emit(bridges::load_null(Reg::new(null_r)));
            let null_env = Reg::<Ptr>::new(null_r);
            if let (AnyReg::Ptr(t), Ty::ClosureSet(_)) = (target, &ret_ty) {
                self.note_fat_fn(null_env, t);
            }
            AnyReg::Ptr(null_env)
        } else {
            target
        };

        let result_id = target.id();
        let caller_scope = self.scopes.len() - 1;
        let ret_walk_depth = self.cur_walk_depth();
        if let Some(orphaned) = self.ret_death_contract(std::slice::from_ref(&fn_node), &ret_ty)? {
            let key = (caller_scope, format!("$ret#{result_id}#0"), 0);
            self.keep_deaths.insert(
                key.clone(),
                PendingDeath {
                    reg: Reg::new(result_id),
                    decl_fn: None,
                    walk_depth: ret_walk_depth,
                    orphaned,
                    displaced_allocs: BTreeSet::new(),
                },
            );
            self.pending_return_deaths
                .push((key, result_id, orphaned, BTreeSet::new()));
        }
        Ok(TypedReg {
            reg: value_reg,
            ty: ret_ty,
        })
    }

    fn lower_divergent_call(
        &mut self,
        call_ptr: NodeId,
        callee: &Expr,
        args: &[Expr],
        reg: RegId,
        targets: &[NodeId],
    ) -> Result<TypedReg, LowerError> {
        let _ = call_ptr;
        let name = match callee {
            Expr::Identifier { name, .. } => name.clone(),
            _ => {
                return Err(LowerError(Diagnostic::ty(
                    "a divergent dispatch dispatches through a name — \
                     the fat value rides the name's register",
                )));
            }
        };
        let local = self.read_var(&name)?;
        if !matches!(local.ty, Ty::ClosureSet(_)) {
            return Err(LowerError(Diagnostic::ty(format!(
                "the divergent dispatch through '{name}' has no fat value — \
                 the join that produced the target set must carry the fn word \
                 (a straight-line overwrite of a divergent local refuses here)"
            ))));
        }
        let env_reg = match local.reg {
            crate::ir::AnyReg::Ptr(p) => p,
            _ => {
                return Err(LowerError(Diagnostic::ty(
                    "a divergent dispatch's env word is a pointer register",
                )));
            }
        };
        let Some(fnp) = self.fat_fn_of(env_reg) else {
            return Err(LowerError(Diagnostic::ty(format!(
                "the divergent dispatch through '{name}' has no fat value — \
                 the join that produced the target set must carry the fn word \
                 (a straight-line overwrite of a divergent local refuses here)"
            ))));
        };
        for t in targets {
            self.assert_no_hidden_arity(*t, "a divergent dispatch's target");
        }
        let ret_ty = self
            .shape
            .fn_defs
            .get(&targets[0])
            .map(|d| d.ret.clone())
            .expect("a divergent dispatch's targets carry recorded bodies");
        let mut arg_vec: Vec<AnyReg> = Vec::with_capacity(args.len());
        for a in args.iter() {
            let tr = self.lower_expr(a, None)?;
            arg_vec.push(tr.reg);
        }
        let target = repr_of(&ret_ty).reg(reg);
        self.emit(bridges::call_indirect(Some(target), fnp, env_reg, arg_vec));
        let result_id = target.id();
        let caller_scope = self.scopes.len() - 1;
        let ret_walk_depth = self.cur_walk_depth();
        if let Some(orphaned) = self.ret_death_contract(targets, &ret_ty)? {
            let key = (caller_scope, format!("$ret#{result_id}#0"), 0);
            self.keep_deaths.insert(
                key.clone(),
                PendingDeath {
                    reg: Reg::new(result_id),
                    decl_fn: None,
                    walk_depth: ret_walk_depth,
                    orphaned,
                    displaced_allocs: BTreeSet::new(),
                },
            );
            self.pending_return_deaths
                .push((key, result_id, orphaned, BTreeSet::new()));
        }
        Ok(TypedReg {
            reg: target,
            ty: ret_ty,
        })
    }
}
