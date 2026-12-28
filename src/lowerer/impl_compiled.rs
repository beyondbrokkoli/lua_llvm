use super::*;

/// Card F6a: one compiled fn's lowering result — the identity and
/// signature the `CompiledFn` assembly needs, plus the block index the
/// body started at (the body's blocks stay in the shared stream until
/// `lower_program` partitions them out).
pub(super) struct CompiledBody {
    pub fn_node: NodeId,
    pub symbol: String,
    pub env_reg: Reg<Ptr>,
    pub params: Vec<CompiledParam>,
    pub ret: Ty,
    pub start: usize,
}

/// Card F6a (audit fix 3): the function-scoped lowerer state, saved and
/// restored around every compiled-body lowering so a compiled body can
/// never resolve an `@alm_exec` SSA register, drain `@alm_exec`'s envs,
/// or read its keep/death plans. Each fn lowers against a FRESH set;
/// the root's snapshot restores after the whole mark loop.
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
    /// Card F6b Stage 1: the fat-closure companion side table is
    /// fn-scoped like every other register-keyed map — a compiled
    /// body's fat pairs never leak into the next body's (or the
    /// root's) lowering. Empty under the Stage-1 guards.
    fat_fns: BTreeMap<RegId, RegId>,
    maybe_null_env_phis: BTreeSet<RegId>,
}

impl<'a> IrLowerer<'a> {
    /// Audit fix 3: snapshot the root's function-scoped state and
    /// install a fresh set for one compiled body.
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

    /// Audit fix 3: restore the snapshotted state (used both between
    /// fns — each fn keeps its fresh set until the next isolate call —
    /// and after the whole loop, which hands the root's dead set back).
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

    /// Card F6a: lower one compiled fn's body into the shared block
    /// stream (ids stay dense; the partition at the end splits the
    /// ranges out). The frame/context machinery is the inline
    /// expansion's: a fresh `ReturnCtx::Inline` + `FnFrame`, the body
    /// under `in_block` (the scope machinery's own close drains), the
    /// FnExit frees, and `finalize_return_ctx` with F4's
    /// `real_edges > 1` J4 gate — the exit block terminates with
    /// `ReturnVal`, the boundary `Return` being the root body's alone.
    /// The `%env` parameter is BORROWED: it never enters `env_regs`,
    /// so no fn-side drain can fire on the caller's mint.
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
        // Card F6b Stage 2a (the audit guard): a body the compiled route
        // never CHECKED cannot lower — its `fn_defs.ret` would be the
        // unresolved `ensure_fn_ret` node (the inline route reads
        // per-instance rets and never writes it back), and
        // `repr_of(unresolved Unknown)` = `ptr` would silently lower a
        // typed return as a pointer. Every mark (the seal's compiled set
        // and the divergent targets alike) was through
        // `expand_compiled_call_typed`'s once-guard body check, which
        // writes the resolved ret.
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
        // Audit fix 4: the frame's own env identity — recursive and
        // same-SCC calls inside the body forward THIS register (`ptr
        // %env`) instead of re-reading any caller scope.
        let saved_current = self.current_compiled_fn;
        self.current_compiled_fn = Some((fn_node, env_reg));
        let scope_base = self.scopes.len();
        self.fn_frames.push(FnFrame {
            base: scope_base,
            walk_depth: body_depth,
            carrier_deaths: Vec::new(),
            return_deaths: Vec::new(),
            return_escape: false,
        });
        self.return_ctxs.push(ReturnCtx {
            kind: ReturnKind::Inline { ty: ret_ty.clone() },
            exit: None,
            args: Vec::new(),
        });
        let entry = self.new_block();
        self.current_block = entry;

        let mut params: Vec<CompiledParam> = Vec::with_capacity(def.params.len());
        let body_result: Result<(), LowerError> = self.in_block(|an| {
            for (p, ty) in def.params.iter().zip(sig) {
                let r = an.next_reg();
                let reg = repr_of(&ty).reg(r);
                // Card F6b Stage 2b round 2 (the R3 fn-word ABI): a
                // closure-typed parameter arrives carrying the FN WORD
                // (the caller's argument ABI) — the LLVM parameter
                // register keeps that word, and the body's binding
                // takes a fresh NULL env register with the pair
                // recorded (`fat_fns[null_env] = p_reg`). The fn word
                // never rides an env phi: the drain machinery only
                // ever frees the null (the runtime's null-safe free
                // no-ops it), never the word.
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
            // Ruling 1: the env face mounts only when non-empty (an
            // empty face's call sites pass `ptr null`; mounting zero
            // views would be a no-op either way).
            if !face_empty {
                an.enter_env_ctx(env_reg, fn_node)?;
            }
            for s in &def.body {
                an.lower_stmt(s)?;
            }
            // The expansion's body close, verbatim (impl_expr.rs's
            // splice tail): the detached-box drain rides ahead of the
            // FnExit frees.
            an.emit_detached_cell_frees_from(an.scopes.len() - 1, true, None);
            // O2-Q3: the fn body's exit point names the fn node — the
            // suppression map's FnExit key.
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

    /// Card F6b Stage 1: the union fresh-table-return verdict over a
    /// dispatch target set — a `$ret#` caller-owned death registers
    /// when ANY target the dispatch may reach returns a fresh table.
    /// The verdict reads the shape's own `fn_ret_fresh` (complete
    /// before any lowering — the SHAPE-driven law audit fix 5 pinned);
    /// over the Stage-1 singleton target set it is exactly the
    /// `contains()` it replaces, byte-identically.
    pub(super) fn union_ret_fresh(&self, targets: &[NodeId]) -> bool {
        targets.iter().any(|t| self.shape.fn_ret_fresh.contains(t))
    }

    /// Card F6a: one compiled call — args lower in the caller's frame,
    /// the call emits `CallDirect` (env first, then the typed params),
    /// and a fresh-table return registers the target register as a
    /// caller-owned `$ret#` death (audit fix 5: the ownership verdict
    /// is SHAPE-driven — `fn_ret_fresh` is complete before any
    /// lowering starts, so recursion lowering order can never starve
    /// it). This runs BEFORE the instance dispatch: the checker's
    /// zero-instance route never mints kids for a compiled callee, and
    /// the `kids.is_none()` lanes below would misfile the call into
    /// the ffi/builtin faces.
    pub(super) fn lower_compiled_call(
        &mut self,
        call_ptr: NodeId,
        callee: &Expr,
        args: &[Expr],
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        // Card F6b Stage 2a: a WITNESSED divergent call site routes to
        // the fat-value indirect call; the mono path below is
        // byte-identical to its sealed shape. The witness is the
        // checker's `divergent_calls` — `call_fns` accumulates across
        // inline instances and never witnesses a site. The VALUE'S OWN
        // flow narrows the witness: the set rides the fat indirect
        // dispatch; a MONO closure value (a same-block rebind dominated
        // the site) rides the DIRECT mono dispatch to the value's fn
        // with the value's own env word — the checker's per-target body
        // checks covered every witness target, and a mono value outside
        // the witness set (never body-checked) refuses.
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
                    if matches!(ret_ty, Ty::Tbl(_))
                        && self.union_ret_fresh(std::slice::from_ref(node))
                    {
                        let key = (caller_scope, format!("$ret#{result_id}#0"), 0);
                        self.keep_deaths.insert(
                            key.clone(),
                            PendingDeath {
                                reg: Reg::new(result_id),
                                decl_fn: None,
                                walk_depth: ret_walk_depth,
                                orphaned: true,
                                displaced_allocs: BTreeSet::new(),
                            },
                        );
                        self.pending_return_deaths
                            .push((key, result_id, true, BTreeSet::new()));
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

        // Audit fix 4: the env actual never crosses frames by SSA read.
        // An empty face passes `ptr null` (Ruling 1 — the runtime's
        // NULL-tolerant read contract makes the views no-ops); a
        // same-SCC callee inside a compiled body forwards the CURRENT
        // frame's `ptr %env` (direct and mutual recursion share the one
        // creation mint); at the root stream a capturing callee mints
        // its env here (`mint_env`, memoized per statement); anything
        // else — a capturing callee outside the current SCC, called
        // from inside a compiled body — refuses (its env mint lives in
        // another frame; F6b's fat closures lift this).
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
                // Card F6b Stage 2b (the Ruling 4 lift): the callee's
                // OWN local carries its creation env — an inner closure
                // the body just bound (the creation-site mint) or a
                // witnessed home / env-route rebind value. The env box
                // exists in this frame; the call passes it by value.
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

        // Trap-3 contract: the callee's stored positions ride the
        // shape's `contains_tables_forced` set (the analyzer flags the
        // args' ctor mints at the shape stage and refuses any stored
        // table arg whose mint sites it cannot flag); the mints carry
        // the runtime's child-lane reclaim, so the callee-stored rows
        // die with the housing and no caller-side register names them.
        // By the time a compiled call lowers, every stored arg's
        // housing flag is exact.
        let mut arg_vec: Vec<AnyReg> = Vec::with_capacity(args.len());
        for a in args.iter() {
            let tr = self.lower_expr(a, None)?;
            // Card F6b Stage 2b (the R3 arg ABI): a closure-typed
            // argument crosses the compiled frame as its FN WORD — the
            // fat value's env word cannot cross (one ptr per
            // parameter), and a capture-free closure needs no env at
            // all. The callee's closure-typed parameters self-pair
            // their fn words at their own declarations.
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
                    self.emit(bridges::fn_ptr(
                        Reg::new(r),
                        format!("alm_fn_{}", node.raw()),
                    ));
                    AnyReg::Ptr(Reg::new(r))
                }
                Ty::ClosureSet(targets) => {
                    // Card F6b Stage 2b round 2 (the arg-ABI hardening):
                    // a set whose ANY target captures refuses with the
                    // same F7 diagnostic as a mono capturing argument —
                    // the dispatch inside the callee would hand the
                    // capturing target a NULL env word.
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
        self.emit(bridges::call_direct(target, symbol, env, arg_vec));
        // Card F6b Stage 2b round 2 (the R3 fn-word ABI): the call's
        // result register carries the FN WORD (the callee's return
        // fold's runtime value) — the value the caller binds takes a
        // fresh NULL env register. For a closure-set return the pair
        // records the word (`fat_fns[null_env] = target`) so the
        // dispatch through the value reads it; for a mono return the
        // dispatch is symbol-based and needs no pair. Either way the
        // fn word never rides an env phi, so the join/drain machinery
        // never frees it.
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

        // Audit fix 5: the caller-owned death for a FRESH table return
        // (`fn_ret_fresh` — a table return reaching no parameter). The
        // death rides the target register: a consumed-or-unused result
        // frees at the statement's end; a returned or re-housed result
        // is spared by the existing rematch/housing-claim machinery.
        // A param pass-through return (`fn_ret_params`) registers
        // NOTHING — the caller already owns the argument.
        let result_id = target.id();
        let caller_scope = self.scopes.len() - 1;
        let ret_walk_depth = self.cur_walk_depth();
        if matches!(ret_ty, Ty::Tbl(_)) && self.union_ret_fresh(std::slice::from_ref(&fn_node)) {
            let key = (caller_scope, format!("$ret#{result_id}#0"), 0);
            self.keep_deaths.insert(
                key.clone(),
                PendingDeath {
                    reg: Reg::new(result_id),
                    // $ret# synthetic keys are never in `captured`.
                    decl_fn: None,
                    walk_depth: ret_walk_depth,
                    orphaned: true,
                    displaced_allocs: BTreeSet::new(),
                },
            );
            self.pending_return_deaths
                .push((key, result_id, true, BTreeSet::new()));
        }
        Ok(TypedReg {
            reg: value_reg,
            ty: ret_ty,
        })
    }

    /// Card F6b Stage 2a: the divergent dispatch — the callee value is
    /// a fat pair (the env word is the joined register, the fn word the
    /// companion phi the fat join recorded); the call emits
    /// `CallIndirect` (`call <ret> %vF(ptr %vE, <typed args...>)`), and
    /// a fresh-table return registers the caller-owned `$ret#` death
    /// over the target set (`union_ret_fresh`). The targets' return
    /// types unified at the checker, so the dispatch binds one `<ret>`.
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
        // Card F6b Stage 2a (the audit guard): the dispatch's value must
        // BE the divergent set — a straight-line overwrite of a
        // divergent local leaves a mono value whose register carries no
        // fn word (the join's pair died with the overwrite).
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
        // The caller-owned death for a FRESH table return, unioned over
        // the target set — the same contract the mono dispatch spells.
        let result_id = target.id();
        let caller_scope = self.scopes.len() - 1;
        let ret_walk_depth = self.cur_walk_depth();
        if matches!(ret_ty, Ty::Tbl(_)) && self.union_ret_fresh(targets) {
            let key = (caller_scope, format!("$ret#{result_id}#0"), 0);
            self.keep_deaths.insert(
                key.clone(),
                PendingDeath {
                    reg: Reg::new(result_id),
                    // $ret# synthetic keys are never in `captured`.
                    decl_fn: None,
                    walk_depth: ret_walk_depth,
                    orphaned: true,
                    displaced_allocs: BTreeSet::new(),
                },
            );
            self.pending_return_deaths
                .push((key, result_id, true, BTreeSet::new()));
        }
        Ok(TypedReg {
            reg: target,
            ty: ret_ty,
        })
    }
}
