use super::impl_compiled::CompiledBody;
use super::*;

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
            call_tag: None,
            tag_args: Vec::new(),
        });
        let mut stmt_error: Option<crate::diag::Diagnostic> = None;
        for stmt in stmts {
            match self.lower_stmt(stmt) {
                Ok(_) => {}
                Err(e) => {
                    stmt_error = Some(e.0.with_site(Some(stmt.loc().line as usize)));
                    break;
                }
            }
        }
        if let Some(e) = &stmt_error {
            self.diagnostics.push(e.clone());
        }
        // Card 3e Family C: a failed statement aborts the program's
        // lowering — the root drain's plans (ghost keeps captured by
        // housings that never finished lowering) are meaningless on a
        // broken module, and resolving them would ICE past the real
        // refusal.
        if stmt_error.is_none()
            && let Err(e) = self.emit_root_frees()
        {
            self.diagnostics.push(e.0);
        }
        if let Err(e) = self.finalize_return_ctx() {
            self.diagnostics.push(e.0);
        }
        let mut mark_set: BTreeSet<NodeId> = self.shape.compiled_fns.clone();
        mark_set.extend(self.shape.divergent_targets.iter().copied());
        let marks: Vec<NodeId> = mark_set.into_iter().collect();
        let mut bodies: Vec<CompiledBody> = Vec::new();
        let root_iso = self.isolate_fn_state();
        for fn_node in marks {
            let _ = self.isolate_fn_state();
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
        let real_edges = args.len();
        // Card 3e Family C: the inline call's tag phi — every planted
        // return edge carries its `defer` bool; a fallthrough edge (no
        // trailing return) means nothing to free. The phi lands in
        // `call_tag_regs` where every `ArmSplit` arm free for this call
        // resolves its tag.
        let mut tag_args = ctx.tag_args;
        let needs_value_fallthrough = self.blocks[self.current_block].terminator.is_none();
        if needs_value_fallthrough {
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
            args.push((self.current_block, fallthrough, Ty::Unknown(0)));
            if ctx.call_tag.is_some() {
                let r = self.next_reg();
                self.emit(bridges::load_bool(Reg::new(r), true));
                tag_args.push((self.current_block, Reg::new(r)));
            }
            self.terminate(Terminator::Jump(exit));
        }
        let tag_phi: Option<(NodeId, RegId)> = ctx.call_tag.map(|call_expr| {
            let tag_reg = self.next_reg();
            (call_expr, tag_reg)
        });
        let phi_reg = self.next_reg();
        let returned_folds = std::mem::take(&mut self.returned_carrier_folds);
        if !returned_folds.is_empty() {
            self.collapse_env_entries(Reg::new(phi_reg), &returned_folds);
        }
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
        let fat_args: Vec<(BlockId, AnyReg, Ty)> = args.clone();
        let phi_args: Vec<(BlockId, AnyReg)> =
            args.iter().map(|(block, reg, _)| (*block, *reg)).collect();
        self.emit(bridges::phi(kind, phi_reg, phi_args));
        if let Some((call_expr, tag_reg)) = tag_phi {
            let tag_phi_args: Vec<(BlockId, AnyReg)> = tag_args
                .iter()
                .map(|(block, reg)| (*block, AnyReg::Bool(*reg)))
                .collect();
            self.emit(bridges::phi(RegKind::Bool, tag_reg, tag_phi_args));
            self.call_tag_regs.insert(call_expr, Reg::new(tag_reg));
        }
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
