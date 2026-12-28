use super::impl_compiled::CompiledBody;
use super::*;

/// Card F6a: split the shared block stream into the root body's blocks
/// and each compiled fn's range. The lowering keeps ids globally dense
/// (root first, then each fn in mark order, ranges contiguous), so the
/// split drains front-to-back and the root part keeps `id == index`.
/// With no marked fns the whole stream is the root body —
/// byte-identical to the sealed one.
fn partition_compiled(
    all_blocks: Vec<BasicBlock>,
    bodies: Vec<CompiledBody>,
) -> (Vec<BasicBlock>, Vec<CompiledFn>) {
    if bodies.is_empty() {
        return (all_blocks, Vec::new());
    }
    let mut bounds: Vec<usize> = bodies.iter().map(|b| b.start).collect();
    bounds.push(all_blocks.len());
    let mut remaining = all_blocks;
    let root: Vec<BasicBlock> = remaining.drain(..bounds[0]).collect();
    let mut fns = Vec::with_capacity(bodies.len());
    for (i, body) in bodies.iter().enumerate() {
        let len = bounds[i + 1] - bounds[i];
        let fn_blocks: Vec<BasicBlock> = remaining.drain(..len).collect();
        fns.push(CompiledFn {
            fn_node: body.fn_node,
            symbol: body.symbol.clone(),
            env_reg: body.env_reg,
            params: body.params.clone(),
            ret: body.ret.clone(),
            blocks: fn_blocks,
        });
    }
    debug_assert!(
        remaining.is_empty(),
        "the block stream partitioned exactly — root plus fn ranges"
    );
    (root, fns)
}

impl<'a> IrLowerer<'a> {
    pub fn lower_program(&mut self, stmts: &[Stmt]) -> IrProgram {
        let args_reg = self.next_reg();
        self.emit(bridges::bind_args(Reg::new(args_reg)));
        self.push_dbg_bind("arg", AnyReg::Ptr(Reg::new(args_reg)), Some(1));
        self.scopes[0].insert(
            "arg".to_string(),
            Local {
                reg: AnyReg::Ptr(Reg::new(args_reg)),
                cell: None,
                cell_owns: false,
                capture: None,
                decl_fn: None,
                ty: Ty::Tbl(Box::new(
                    self.shape.boundary_elem.clone().unwrap_or(Ty::Unknown(0)),
                )),
                layout: LayoutVerdict::default(),
                binding_gen: 0,
                decl_depth: 0,
                scope_idx: 0,
                env_origin: None,
            },
        );
        self.return_ctxs.push(ReturnCtx {
            kind: ReturnKind::Boundary,
            exit: None,
            args: Vec::new(),
        });
        for stmt in stmts {
            match self.lower_stmt(stmt) {
                Ok(_) => {}
                Err(e) => {
                    self.diagnostics
                        .push(e.0.with_site(Some(stmt.loc().line as usize)));
                    break;
                }
            }
        }
        if let Err(e) = self.emit_root_frees() {
            self.diagnostics.push(e.0);
        }
        if let Err(e) = self.finalize_return_ctx() {
            self.diagnostics.push(e.0);
        }
        // Card F6a: the compiled bodies lower after the root stream —
        // block ids stay globally dense (the partition below relies on
        // it), and each fn's lowering result carries its start index.
        // The marks set is empty until the Stage-2 gate opens, so the
        // loop, the partition, and the program's `fns` field are all
        // inert on every compile that marks no fns.
        // Card F6b Stage 2a: the DIVERGENT dispatch's targets join the
        // mark set — `divergent_targets` holds exactly the fns some
        // `expand_divergent_call` dispatched, so every one was
        // body-checked and signature-fixed (its `fn_defs.ret` written),
        // and its `@alm_fn_N` define exists for the `fn-ptr` words. The
        // sealed set is untouched (no sealed case carries a divergent
        // dispatch). `call_fns` is NEVER the witness: it accumulates
        // across inline instances.
        let mut mark_set: BTreeSet<NodeId> = self.shape.compiled_fns.clone();
        mark_set.extend(self.shape.divergent_targets.iter().copied());
        let marks: Vec<NodeId> = mark_set.into_iter().collect();
        let mut bodies: Vec<CompiledBody> = Vec::new();
        // Audit fix 3: every compiled body lowers against FRESH
        // function-scoped state (scopes, envs, cells, deaths, drains) —
        // an `@alm_exec` register or env is unreachable from inside a
        // compiled fn. The root's snapshot restores after the loop.
        // Round 2 (audit fix 1): the root snapshot alone is not enough
        // — with `marks.len() >= 2` fn_1's leftovers (handles,
        // binding_cells, move_srcs, keep_deaths, env_regs,
        // cell_contents, …) were still installed when fn_2 lowered.
        // Every iteration therefore re-isolates: the previous fn's
        // state is dropped on the floor and a guaranteed-fresh set is
        // installed for this body.
        let root_iso = self.isolate_fn_state();
        for fn_node in marks {
            let _ = self.isolate_fn_state();
            // Card F6a Stage 2: a marked fn with NO fixed signature
            // never had a reachable call — a self-recursive-only fn
            // (its only call sites live in its own never-expanding
            // body) fixes no signature, and skipping the body cannot
            // strand a CallDirect symbol: every dispatch site for it
            // sits inside that same skipped body.
            if self
                .shape
                .fn_defs
                .get(&fn_node)
                .and_then(|d| d.signature.clone())
                .is_none()
            {
                continue;
            }
            let start = self.blocks.len();
            match self.lower_compiled_fn(fn_node, start) {
                Ok(body) => bodies.push(body),
                Err(e) => {
                    // Roll the partial body's blocks back — the ids of
                    // the surviving prefix stay dense, and the compile
                    // dies at the Lower stage on the diagnostic.
                    self.blocks.truncate(start);
                    self.diagnostics.push(e.0);
                    break;
                }
            }
        }
        self.restore_fn_state(root_iso);
        let all_blocks = std::mem::take(&mut self.blocks);
        let (root_blocks, fns) = partition_compiled(all_blocks, bodies);
        IrProgram {
            blocks: root_blocks,
            fns,
            boundary_elem: self.shape.boundary_elem.clone().map(boundary_elem_of),
            entry: crate::ir::EntryKind::Lib,
            source_file: std::path::PathBuf::new(),
        }
    }

    fn zero_reg(&mut self, kind: RegKind) -> AnyReg {
        let r = self.next_reg();
        match kind {
            RegKind::Int => {
                self.emit(bridges::load_int(Reg::new(r), 0));
                AnyReg::Int(Reg::new(r))
            }
            RegKind::Float => {
                self.emit(bridges::load_float(Reg::new(r), 0.0));
                AnyReg::Float(Reg::new(r))
            }
            RegKind::Bool => {
                self.emit(bridges::load_bool(Reg::new(r), false));
                AnyReg::Bool(Reg::new(r))
            }
            RegKind::Ptr => {
                self.emit(bridges::load_null(Reg::new(r)));
                AnyReg::Ptr(Reg::new(r))
            }
            RegKind::Any => {
                self.emit(bridges::load_any_zero(Reg::new(r)));
                AnyReg::Any(Reg::new(r))
            }
        }
    }

    pub(super) fn finalize_return_ctx(&mut self) -> Result<Option<AnyReg>, LowerError> {
        let ctx = self
            .return_ctxs
            .pop()
            .expect("lower_program pushes the root return context");
        let Some(exit) = ctx.exit else {
            if matches!(ctx.kind, ReturnKind::Boundary)
                && self.blocks[self.current_block].terminator.is_none()
            {
                self.terminate(Terminator::Halt);
            }
            let kind = match &ctx.kind {
                ReturnKind::Boundary => RegKind::Ptr,
                ReturnKind::Inline { ty } => repr_of(ty),
            };
            return match ctx.kind {
                ReturnKind::Boundary => Ok(None),
                ReturnKind::Inline { ty } => Ok(Some(string_repr(&ty, self.zero_reg(kind)))),
            };
        };
        let (kind, boundary, ret_ty) = match &ctx.kind {
            ReturnKind::Boundary => (RegKind::Ptr, true, None),
            ReturnKind::Inline { ty } => (repr_of(ty), false, Some(ty)),
        };
        let mut args = ctx.args;
        // Card F4: the REAL return-edge count, before the synthesized
        // fallthrough below — a single-edge body's value register
        // dominates the exit, so its locked drains must keep naming
        // the mint byte-for-byte; a multi-edge body's arms (an early
        // `return f` inside an arm, plus the straight-line
        // fallthrough `return h` AFTER it) need not dominate the exit
        // block, and only the phi does.
        let real_edges = args.len();
        if self.blocks[self.current_block].terminator.is_none() {
            let fallthrough = if boundary {
                let r = self.next_reg();
                self.emit(bridges::load_null(Reg::new(r)));
                AnyReg::Ptr(Reg::new(r))
            } else {
                match ret_ty {
                    Some(ty) => string_repr(ty, self.zero_reg(kind)),
                    None => self.zero_reg(kind),
                }
            };
            self.terminate(Terminator::Jump(exit));
            // The fallthrough is the body's NIL edge (the zero value):
            // its type stays Unknown so the divergent return fold spells
            // it a NULL fn word (the edge is unreachable when every
            // path returned, and a nil closure's call is the
            // reference's own error path).
            args.push((self.current_block, fallthrough, Ty::Unknown(0)));
        }
        let phi_reg = self.next_reg();
        // Card F4 (audit 2, Bug 2): a returned loop carrier's env was
        // re-registered onto its edge's path register at the return
        // edge; fold it onto the result phi unconditionally — the phi
        // is the dominating representative every caller-side drain
        // consumes (single-edge bodies included; only F4's
        // returned-carrier shapes ever carry entries here, so the
        // locked single-edge factories fold nothing).
        let returned_folds = std::mem::take(&mut self.returned_carrier_folds);
        if !returned_folds.is_empty() {
            self.collapse_env_entries(Reg::new(phi_reg), &returned_folds);
        }
        // Card F4 (J4): with more than one real return edge, the
        // edges' envs fold onto the result phi — the phi is the one
        // register that dominates every path past the call, exactly
        // one returned env exists at runtime (the phi holds whichever
        // edge returned), and the runtime's null-safe free no-ops the
        // edges that fed the zero fallthrough. Single-edge bodies
        // (the locked straight-line factories, W2 callees included)
        // fold nothing — their mint register already dominates the
        // exit. The boundary face carries flat cells only (W13) — the
        // scan no-ops there, byte-for-byte.
        if real_edges > 1 {
            let join_inputs: Vec<Reg<Ptr>> = args
                .iter()
                .filter_map(|(_, r, _)| match r {
                    AnyReg::Ptr(p) => Some(*p),
                    _ => None,
                })
                .collect();
            self.collapse_env_entries(Reg::new(phi_reg), &join_inputs);
        }
        self.current_block = exit;
        // Card F6b Stage 2a: the divergent return fold — a body whose
        // return edges carry DIFFERENT closure values mints the fat
        // value's fn word per edge and joins it beside the result phi
        // (the dispatch through the returned value selects the runtime
        // target). Single-edge bodies and flat-cell returns mint
        // nothing.
        let fat_args: Vec<(BlockId, AnyReg, Ty)> = args.clone();
        let phi_args: Vec<(BlockId, AnyReg)> =
            args.iter().map(|(block, reg, _)| (*block, *reg)).collect();
        self.emit(bridges::phi(kind, phi_reg, phi_args));
        if !boundary && real_edges > 1 && matches!(ret_ty, Some(Ty::ClosureSet(_))) {
            self.mint_fat_join(phi_reg, &fat_args, None);
        }
        if boundary {
            self.terminate(Terminator::Return(Reg::new(phi_reg)));
            return Ok(None);
        }
        Ok(Some(match ret_ty {
            Some(ty) => string_repr(ty, kind.reg(phi_reg)),
            None => kind.reg(phi_reg),
        }))
    }
}
