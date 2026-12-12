use super::bridges::{FastProof, StoreLane, choose_store_lane};
use super::collectors::{as_ident, find_moved_names, find_mutated_vars};
use super::*;
use crate::ir::cell::NumRegs;
use crate::surface::LenMode;

impl<'a> IrLowerer<'a> {
    pub(super) fn lower_stmt(&mut self, stmt: &Stmt) -> Result<(), LowerError> {
        self.cur_loc = Some(SourceLoc {
            line: stmt.loc().line,
            col: stmt.loc().col,
        });
        self.env_memos.clear();
        self.cur_stmt = Some(stmt.id());
        match stmt {
            Stmt::LocalDecl { names, exprs, .. } => {
                let mut bindings = Vec::with_capacity(exprs.len());
                for expr in exprs {
                    let target_reg = self.next_reg();
                    let TypedReg { reg, ty } = self.lower_expr(expr, Some(target_reg))?;
                    let layout = self.lookup_layout_for(expr)?;
                    bindings.push((reg, ty, layout));
                }
                while bindings.len() < names.len() {
                    let name = &names[bindings.len()];
                    let ty = self
                        .shape
                        .local_types
                        .get(&(
                            stmt.id(),
                            self.instance_chain
                                .first()
                                .copied()
                                .unwrap_or(InstanceId::ROOT),
                            name.clone(),
                        ))
                        .cloned()
                        .expect(
                            "a bare declaration carries no resolved type — \
                             the checker records every bare declaration's \
                             type before the lowerer reads it",
                        );
                    let reg_id = self.next_reg();
                    let reg = match &ty {
                        Ty::Int => {
                            self.emit(bridges::load_int(Reg::new(reg_id), 0));
                            AnyReg::Int(Reg::new(reg_id))
                        }
                        Ty::Flt => {
                            self.emit(bridges::load_float(Reg::new(reg_id), 0.0));
                            AnyReg::Float(Reg::new(reg_id))
                        }
                        Ty::Bool => {
                            self.emit(bridges::load_bool(Reg::new(reg_id), false));
                            AnyReg::Bool(Reg::new(reg_id))
                        }
                        Ty::Tbl(_) | Ty::Unknown(_) | Ty::Str | Ty::Closure(_) => {
                            self.emit(bridges::load_null(Reg::new(reg_id)));
                            AnyReg::Ptr(Reg::new(reg_id))
                        }
                        Ty::Ffi | Ty::FfiLib | Ty::Async => {
                            self.emit(bridges::load_null(Reg::new(reg_id)));
                            AnyReg::Ptr(Reg::new(reg_id))
                        }
                        Ty::Any => {
                            self.emit(bridges::load_any_zero(Reg::new(reg_id)));
                            AnyReg::Any(Reg::new(reg_id))
                        }
                        Ty::Pending | Ty::Conflict => {
                            unreachable!("flow state never rides the artifact path")
                        }
                    };
                    bindings.push((reg, ty, LayoutVerdict::default()));
                }
                // Card 42b: the inclusive-for latch stash. The desugar's
                // bound decl is `local for$limit = lim + 1`; the add's
                // target is the binding register and its left operand the
                // original limit. The While arm forks on the wrapped add
                // (lim == i64::MAX) below the analyzer.
                if names.len() == 1 && names[0] == "for$limit" {
                    let reg = bindings[0].0;
                    let lim = self.blocks[self.current_block]
                        .instrs
                        .iter()
                        .rev()
                        .find_map(|ins| match ins.view() {
                            Instr::Add(NumRegs::Int { target, left, .. })
                                if target.id == reg.id() =>
                            {
                                Some(left.id)
                            }
                            _ => None,
                        });
                    if let Some(lim) = lim {
                        self.for_latches
                            .insert("for$limit".to_string(), (lim, reg.id()));
                    }
                }
                self.emit_rebind_releases(stmt, false)?;
                if let Some(names) = self.shape.rebind_frees.get(&stmt.id()) {
                    for (n, keeps) in names {
                        let displaced = self.peek_var(n)?;
                        if displaced.cell.is_some() {
                            // A decl-stmt rebind is a SHADOW displacement:
                            // the displaced binding survives in the
                            // generation archive for its captures, and its
                            // cell keeps owning the row it holds (Card 11's
                            // capture law). The unboxed lanes fire only on
                            // the assignment arm, where the binding stays
                            // live and the row genuinely dies.
                            continue;
                        }
                        let table = ptr_of(displaced.reg)?;
                        let keep_regs = self.resolve_keeps(keeps)?;
                        if keep_regs.iter().any(|k| k.id == table.id) {
                            continue;
                        }
                        if keep_regs.is_empty() {
                            self.emit(bridges::table_free(table));
                        } else {
                            self.emit(bridges::table_free_except(table, keep_regs));
                        }
                    }
                }
                if let Some(arms) = self.shape.arm_rebind_frees.get(&stmt.id()) {
                    for e in arms {
                        self.emit_arm_free(e)?;
                    }
                }
                for (i, (name, (reg, ty, layout))) in names.iter().zip(bindings).enumerate() {
                    // Card 6 (model A): the cell owns the row only when the
                    // binding's initializer is its own table construction —
                    // a read, a call, an alias or a param borrows a row
                    // another tree frees.
                    let owns = matches!(exprs.get(i), Some(Expr::TableCtor { .. }));
                    self.declare_var(name.clone(), reg, ty, layout, owns)?;
                }
                self.null_moves_of(stmt)?;
                self.emit_stmt_temp_frees(stmt)?;
            }
            Stmt::Assignment { name, expr, .. } => {
                if matches!(expr, Expr::Function { .. }) && !self.has_var(name) {
                    let target_reg = self.next_reg();
                    let TypedReg { reg, ty } = self.lower_expr(expr, Some(target_reg))?;
                    let layout = self.lookup_layout_for(expr)?;
                    self.declare_var(name.clone(), reg, ty, layout, false)?;
                    return Ok(());
                }
                if matches!(expr, Expr::Nil { .. }) {
                    let local = self.peek_var(name)?;
                    let table_free = self.shape.is_free(stmt) && local.cell.is_none();
                    if table_free {
                        let table = ptr_of(local.reg)?;
                        let keep_regs = self
                            .shape
                            .free_keeps
                            .get(&stmt.id())
                            .map(|ks| self.resolve_keeps(ks))
                            .transpose()?
                            .unwrap_or_default();
                        if keep_regs.iter().any(|k| k.id == table.id) {
                        } else if keep_regs.is_empty() {
                            self.emit(bridges::table_free(table));
                        } else {
                            self.emit(bridges::table_free_except(table, keep_regs));
                        }
                    }
                    if self.shape.release_sites.contains(&stmt.id()) && local.cell.is_none() {
                        let table = ptr_of(local.reg)?;
                        if let Some(keeps) = self.shape.release_keeps.get(&stmt.id()) {
                            let keep_regs = self.resolve_keeps(keeps)?;
                            if keep_regs.iter().any(|k| k.id == table.id) {
                            } else {
                                self.emit(bridges::table_free_detached_keep(table, keep_regs));
                            }
                        } else {
                            self.emit(bridges::table_free_detached(table));
                        }
                    }
                    if let Some(arms) = self.shape.arm_free_sites.get(&stmt.id()) {
                        for e in arms {
                            self.emit_arm_free(e)?;
                        }
                    }
                    // Card 4b (S11.2): the cell route. The walk's
                    // drop_reference plans the nil store's release wherever
                    // the binding lives — the root lanes above free the
                    // housing directly, but a captured binding stores
                    // through its cell. An owning cell's row-face store
                    // reclaims the displaced housing keepless: a live
                    // borrower's row dies the released-row fatal, so the
                    // free fact's keeps ride the store (table_set_keep —
                    // the runtime spares them while reclaiming). A
                    // non-owning cell reclaims nothing at the runtime, so
                    // the planned free fires here, unboxed through the
                    // cell's slot — the same lane Card 6 built for the
                    // rebind; without it a call-initialized capture leaks
                    // its housing (keepless) or strands it behind a
                    // borrower. With no free fact (a borrower's nil store,
                    // a captured param) nothing is owned here and the
                    // plain store stands.
                    if let Some(cell) = local.cell
                        && matches!(local.ty, Ty::Tbl(_))
                        && self.shape.is_free(stmt)
                    {
                        let keep_regs = self
                            .shape
                            .free_keeps
                            .get(&stmt.id())
                            .map(|ks| self.resolve_keeps(ks))
                            .transpose()?
                            .unwrap_or_default();
                        if local.cell_owns {
                            if !keep_regs.is_empty() {
                                let null_reg = self.next_reg();
                                self.emit(bridges::load_null(Reg::new(null_reg)));
                                let idx = self.next_reg();
                                self.emit(bridges::load_int(Reg::new(idx), 0));
                                self.table_set_keep(
                                    cell,
                                    TableKey::Int(Reg::new(idx)),
                                    AnyReg::Ptr(Reg::new(null_reg)),
                                    &local.ty,
                                    keep_regs,
                                )?;
                                return Ok(());
                            }
                        } else {
                            let row = self.unbox_cell_row(ptr_of(local.reg)?, &local.ty)?;
                            if !keep_regs.iter().any(|k| k.id == row.id) {
                                if keep_regs.is_empty() {
                                    self.emit(bridges::table_free(row));
                                } else {
                                    self.emit(bridges::table_free_except(row, keep_regs));
                                }
                            }
                        }
                    }
                    let null_reg = self.next_reg();
                    self.emit(bridges::load_null(Reg::new(null_reg)));
                    self.update_var(
                        name,
                        AnyReg::Ptr(Reg::new(null_reg)),
                        local.ty.clone(),
                        local.layout,
                    )?;
                    return Ok(());
                }
                let new_reg = self.next_reg();
                let TypedReg {
                    reg: actual_reg,
                    ty,
                } = self.lower_expr(expr, Some(new_reg))?;
                let layout = self.lookup_layout_for(expr)?;
                self.emit_rebind_releases(stmt, true)?;
                if let Some(names) = self.shape.rebind_frees.get(&stmt.id()) {
                    for (n, keeps) in names {
                        let displaced = self.peek_var(n)?;
                        if displaced.cell.is_some() {
                            // Card 6 (model A): an owning cell's store
                            // reclaims the displaced row at the runtime; a
                            // non-owning cell reclaims nothing, so the
                            // planned free fires here, unboxed through the
                            // cell's slot.
                            if displaced.cell_owns || !matches!(displaced.ty, Ty::Tbl(_)) {
                                continue;
                            }
                            let row = self.unbox_cell_row(ptr_of(displaced.reg)?, &displaced.ty)?;
                            let keep_regs = self.resolve_keeps(keeps)?;
                            if keep_regs.iter().any(|k| k.id == row.id) {
                                continue;
                            }
                            if keep_regs.is_empty() {
                                self.emit(bridges::table_free(row));
                            } else {
                                self.emit(bridges::table_free_except(row, keep_regs));
                            }
                            continue;
                        }
                        let table = ptr_of(displaced.reg)?;
                        let keep_regs = self.resolve_keeps(keeps)?;
                        if keep_regs.iter().any(|k| k.id == table.id) {
                            continue;
                        }
                        if keep_regs.is_empty() {
                            self.emit(bridges::table_free(table));
                        } else {
                            self.emit(bridges::table_free_except(table, keep_regs));
                        }
                    }
                }
                if let Some(arms) = self.shape.arm_rebind_frees.get(&stmt.id()) {
                    for e in arms {
                        self.emit_arm_free(e)?;
                    }
                }
                self.update_var(name, actual_reg, ty, layout)?;
                self.null_moves_of(stmt)?;
                self.emit_stmt_temp_frees(stmt)?;
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                let TypedReg { reg: t_any, .. } = self.lower_expr(obj, None)?;
                let t_reg = ptr_of(t_any)?;
                let key = self.lower_index_key(key)?;

                // Card 44: the untracked-policy default is the SURFACE's
                // policy, never a hardcoded Reserve. On --len=reserve
                // every table is Reserve-policy by construction
                // (choose_len returns Stamp outright), so Reserve here
                // is exact. Under --len=run an unknown register's table
                // must be treated as Run — the checked lane: the
                // policy map is keyed by the ctor's register, so a
                // store through any other register (a captured table's
                // register — P19) read Reserve and let the fast arm's
                // stamp story run where no stamp exists.
                let fallback = if self.surface.len_mode() == LenMode::Run {
                    if self.surface.index_base() == 1 {
                        LenPolicy::RunBase1
                    } else {
                        LenPolicy::RunBase0
                    }
                } else {
                    LenPolicy::Reserve
                };
                let target_policy = self
                    .reg_len_policies
                    .get(&t_reg.id)
                    .copied()
                    .unwrap_or(fallback);
                let lane = choose_store_lane(self.shape, stmt.id(), target_policy);
                let displace_keeps = self.shape.displace_keeps.get(&stmt.id());
                let lane = if displace_keeps.is_some_and(|k| !k.is_empty()) {
                    StoreLane::Checked
                } else {
                    lane
                };

                if let StoreLane::Fast(FastProof::ReserveEnvelope {
                    loop_id,
                    row_reserve: true,
                    ..
                }) = lane
                {
                    let (bound, offset) = self
                        .reserves
                        .iter()
                        .rev()
                        .find(|r| r.loop_id == loop_id)
                        .map(|r| (r.bound, r.offset))
                        .expect(
                            "a nested-row store's loop is active — the walk \
                             mints eligibility only inside its loop's body",
                        );
                    self.emit_table_reserve(t_reg, bound, offset);
                }

                let store_elem = self.elem_face_of(obj)?;
                let v_reg = self.lower_expr(value, None)?.reg;
                let v_reg = if matches!(store_elem, Ty::Any) {
                    self.pack_any(v_reg)?
                } else {
                    v_reg
                };

                if let Some(ghosts) = self.shape.store_ghost_keeps.get(&stmt.id()) {
                    let row_ptr = ptr_of(v_reg)?;
                    for &g in ghosts {
                        self.ghost_keeps.insert(g, row_ptr);
                    }
                }

                if matches!(value, Expr::TableCtor { .. }) {
                    let reserved = self.reserves.iter().rev().find_map(|r| {
                        self.shape
                            .reserve_plans
                            .get(&r.loop_id)
                            .is_some_and(|p| p.ctor_reserves.contains(&stmt.id()))
                            .then_some((r.bound, r.offset))
                    });
                    if let Some((bound, offset)) = reserved {
                        self.emit_table_reserve(ptr_of(v_reg)?, bound, offset);
                    }
                }

                match lane {
                    StoreLane::Fast(FastProof::ReserveEnvelope {
                        key: shape, sealed, ..
                    }) => {
                        let TableKey::Int(k) = key else {
                            panic!(
                                "a fast-store fact rides a non-integer key — \
                                 the walk proved {shape:?}, which lowers to \
                                 the integer lane"
                            );
                        };
                        let layout = self.lookup_layout_for(obj)?;
                        self.table_set_fast(t_reg, k, v_reg, &store_elem, layout, !sealed)?;
                    }
                    StoreLane::Checked => match displace_keeps.filter(|k| !k.is_empty()) {
                        Some(keeps) if keeps.iter().any(|k| matches!(k, Keep::Slot)) => {
                            let old = self.next_reg();
                            self.emit(bridges::table_get::<Ptr>(Reg::new(old), t_reg, key));
                            self.table_set_keep(
                                t_reg,
                                key,
                                v_reg,
                                &store_elem,
                                vec![Reg::new(old)],
                            )?;
                        }
                        Some(keeps) => {
                            let keep_regs = self.resolve_keeps(keeps)?;
                            self.table_set_keep(t_reg, key, v_reg, &store_elem, keep_regs)?;
                        }
                        None => self.table_set(t_reg, key, v_reg, &store_elem)?,
                    },
                }

                self.null_moves_of(stmt)?;
                self.emit_stmt_temp_frees(stmt)?;
            }
            Stmt::While {
                condition, body, ..
            } => {
                let pre_header = self.current_block;

                let header_block = self.new_block();
                let body_block = self.new_block();
                let exit_block = self.new_block();

                let mut mutated_vars = find_mutated_vars(body, self.shape);
                mutated_vars.extend(find_moved_names(body, self.shape));

                let mut phi_order: Vec<(String, Local)> = mutated_vars
                    .iter()
                    .filter(|name| {
                        self.holds_value(name)
                            && self.peek_var(name).is_ok_and(|l| l.cell.is_none())
                    })
                    .map(|name| {
                        let local = self.peek_var(name)?;
                        Ok((name.clone(), local))
                    })
                    .collect::<Result<Vec<_>, LowerError>>()?;
                phi_order.sort_by(|(name_a, a), (name_b, b)| {
                    (a.reg.id(), name_a).cmp(&(b.reg.id(), name_b))
                });

                let plan: Option<(String, &ReservePlan)> = match condition {
                    Expr::BinaryOp {
                        op: BinOp::LessThan,
                        left,
                        ..
                    } if as_ident(left).is_some() => {
                        let guard = as_ident(left).expect("guarded by as_ident");
                        self.shape
                            .reserve_plans
                            .get(&stmt.id())
                            .map(|plan| (guard.to_string(), plan))
                    }
                    _ => None,
                };

                let conv_bound: Option<&Expr> = match condition {
                    Expr::BinaryOp {
                        op: BinOp::LessThan,
                        right: bound_expr,
                        ..
                    } if plan.is_some() => Some(bound_expr),
                    _ => None,
                };
                // Card 42b: the wrapped-path fork. The inclusive-for's
                // latch add (`for$limit` = lim + 1) wraps at lim ==
                // i64::MAX and the ordinary guard dies early — at MAX the
                // loop runs 0 times where lua5.4 runs the limit inclusive
                // (the Luas do not agree at MAX: luajit hangs, its f64
                // counter absorbing the step at 2^63). The fork re-derives
                // the loop's continuation below the analyzer: %w selects
                // once per loop between today's form and a true-guard +
                // pre-increment `i == lim` exit form. The AST the analyzer
                // saw is untouched by construction.
                let fork: Option<(String, RegId, RegId)> = match condition {
                    Expr::BinaryOp {
                        op: BinOp::LessThan,
                        left,
                        right,
                        ..
                    } => {
                        let guard = as_ident(left);
                        let latch = as_ident(right).filter(|n| *n == "for$limit");
                        match (guard, latch) {
                            (Some(g), Some(l)) => self
                                .for_latches
                                .get(l)
                                .map(|&(lim, fl)| (g.to_string(), lim, fl)),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let w_reg: Option<RegId> = fork.as_ref().map(|(_, lim, fl)| {
                    let w = self.next_reg();
                    // wrapped ⟺ lim + 1 < lim — true iff the latch add
                    // wrapped, i.e. iff lim == i64::MAX.
                    self.cmp3(
                        bridges::less,
                        w,
                        Reg::<Int>::new(*fl),
                        Reg::<Int>::new(*lim),
                    );
                    w
                });
                let mut fork_header_n: Option<BlockId> = None;
                let mut fork_step_w: Option<BlockId> = None;
                let mut fork_step_w_go: Option<BlockId> = None;
                let mut fork_fatal: Option<BlockId> = None;
                let mut conv_bound_reg: Option<Reg<Int>> = None;
                let mut reserve_bound_reg: Option<Reg<Int>> = None;
                let mut reserve_offset_reg: Option<Reg<Int>> = None;
                // Card 29: the guard's pre-header register — the phi's
                // entry input, the value the exit seal's `entered` test
                // replays (entry < bound is the loop-ran-at-least-once
                // law).
                let mut guard_entry_reg: Option<Reg<Int>> = None;
                let mut header_entry = pre_header;
                if let (Some((_guard, plan)), Some(bound_expr)) = (&plan, conv_bound) {
                    let saved_scopes = self.scopes.clone();
                    let TypedReg { reg: b_any, .. } = self.lower_expr(bound_expr, None)?;
                    self.scopes = saved_scopes;
                    let b_reg = int_of(b_any)?;
                    conv_bound_reg = Some(b_reg);
                    reserve_bound_reg = Some(b_reg);
                    guard_entry_reg = Some(int_of(self.read_var_key(&plan.guard_key).reg)?);
                    if let Some(w) = w_reg {
                        // Card 42b: the wrapped fill's gate. The reserve
                        // bound is the latch (lim + 1) — at lim == MAX it
                        // wraps to MIN, and a MIN bound reads as a clean
                        // no-op reserve (span_grow declines negative
                        // wants) while the plan's fast stores still assume
                        // the stamp: the P1-class write. The wrapped path
                        // therefore dies loudly on the existing
                        // reserve-overflow fatal before the loop runs —
                        // which also keeps Card 29's exit-seal extent
                        // arithmetic off the wrapped edge. Inverted
                        // 0-iteration loops (a negative bound, %w false)
                        // keep today's clean no-op reserve.
                        let fatal_block = self.new_block();
                        let gate_block = self.new_block();
                        self.terminate(Terminator::Branch {
                            cond: Reg::new(w),
                            true_block: fatal_block,
                            false_block: gate_block,
                        });
                        self.current_block = fatal_block;
                        for base in &plan.pre_header {
                            if plan.pre_satisfied.contains(&base.key) {
                                continue;
                            }
                            // Card 48: the plan speaks keys — the
                            // register resolves through the binding
                            // key, never a name lookup.
                            let t_reg = ptr_of(self.read_var_key(&base.key).reg)?;
                            let big = self.next_reg();
                            self.emit(bridges::load_int(Reg::new(big), i64::MAX));
                            let big_off = self.next_reg();
                            self.emit(bridges::load_int(Reg::new(big_off), i64::MAX));
                            self.emit_table_reserve(t_reg, Reg::new(big), Some(Reg::new(big_off)));
                        }
                        // the callee never returns past the overflow
                        // fatal; the dead edge into the exit keeps the CFG
                        // total (the recorded #7-class dead phi pred)
                        self.terminate(Terminator::Jump(exit_block));
                        self.current_block = gate_block;
                        header_entry = gate_block;
                        fork_fatal = Some(fatal_block);
                    }
                    if let Some(off) = plan.key_offset.filter(|off| *off != 0) {
                        let k_reg = self.next_reg();
                        self.emit(bridges::load_int(Reg::new(k_reg), off));
                        reserve_offset_reg = Some(Reg::new(k_reg));
                    }
                    for base in &plan.pre_header {
                        if plan.pre_satisfied.contains(&base.key) {
                            continue;
                        }
                        // Card 48: the plan speaks keys — the
                        // register resolves through the binding
                        // key, never a name lookup.
                        let t_reg = ptr_of(self.read_var_key(&base.key).reg)?;
                        self.emit_table_reserve(t_reg, b_reg, reserve_offset_reg);
                    }
                    self.emit_cond_temp_frees(stmt);
                }

                let mut phis: Vec<(String, RegId, LayoutVerdict)> = Vec::new();
                let mut pre_entries: Vec<(AnyReg, Ty, LayoutVerdict)> = Vec::new();

                self.terminate(Terminator::Jump(header_block));
                self.current_block = header_block;

                for (var, pre_loop_local) in phi_order {
                    let phi_reg = self.next_reg();
                    pre_entries.push((
                        pre_loop_local.reg,
                        pre_loop_local.ty.clone(),
                        pre_loop_local.layout,
                    ));
                    self.emit(bridges::phi(
                        repr_of(&pre_loop_local.ty),
                        phi_reg,
                        vec![(header_entry, pre_loop_local.reg)],
                    ));
                    self.update_var(
                        &var,
                        repr_of(&pre_loop_local.ty).reg(phi_reg),
                        pre_loop_local.ty.clone(),
                        pre_loop_local.layout,
                    )?;
                    phis.push((var, phi_reg, pre_loop_local.layout));
                }

                let cond_reg = if let (Some((_, plan)), Some(b_reg)) = (&plan, conv_bound_reg) {
                    // Card 48: the guard resolves through the plan's
                    // binding key.
                    let g_reg = int_of(self.read_var_key(&plan.guard_key).reg)?;
                    let c_reg = self.next_reg();
                    self.cmp3(bridges::less, c_reg, g_reg, b_reg);
                    Reg::new(c_reg)
                } else {
                    let r = bool_of(self.lower_expr(condition, None)?.reg)?;
                    self.emit_cond_temp_frees(stmt);
                    r
                };
                if let Some(w) = w_reg {
                    // Card 42b: wrapped — enter unconditionally (start <=
                    // lim always holds at lim == i64::MAX); normal — the
                    // ordinary guard, byte-identical to today's.
                    let header_n = self.new_block();
                    self.terminate(Terminator::Branch {
                        cond: Reg::new(w),
                        true_block: body_block,
                        false_block: header_n,
                    });
                    self.current_block = header_n;
                    fork_header_n = Some(header_n);
                }
                self.terminate(Terminator::Branch {
                    cond: cond_reg,
                    true_block: body_block,
                    false_block: exit_block,
                });

                if let Some((_, plan)) = &plan {
                    let bound = reserve_bound_reg.expect(
                        "a planned loop lowered its bound in the pre-header — \
                         the plan's presence implies the condition's right \
                         operand was lowered",
                    );
                    for key in &plan.nested {
                        // Card 48: nested bases speak keys too.
                        let local = self.read_var_key(key);
                        self.emit_table_reserve(ptr_of(local.reg)?, bound, reserve_offset_reg);
                    }
                    self.reserves.push(ActiveReserve {
                        loop_id: stmt.id(),
                        bound,
                        offset: reserve_offset_reg,
                    });
                }

                self.break_ctxs.push(BreakCtx {
                    exit_block,
                    phi_vars: phis.iter().map(|(v, _, _)| v.clone()).collect(),
                    breaks: Vec::new(),
                    scope_base: self.scope_cells.len(),
                });
                self.current_block = body_block;
                // Card 42b: the fork intercepts the desugar's step (the
                // body's last statement, shape-guaranteed by the desugar) —
                // it is re-emitted per step path after the body instead.
                let step: Option<(&str, SourceLoc)> = match (&fork, body.last()) {
                    (
                        Some((guard, _, _)),
                        Some(Stmt::Assignment {
                            name,
                            loc,
                            expr:
                                Expr::BinaryOp {
                                    op: BinOp::Add,
                                    left,
                                    right,
                                    ..
                                },
                            ..
                        }),
                    ) if name.as_str() == guard
                        && matches!(
                            left.as_ref(),
                            Expr::Identifier { name: g, .. } if g == guard
                        )
                        && matches!(right.as_ref(), Expr::Integer { value: 1, .. }) =>
                    {
                        Some((
                            guard,
                            SourceLoc {
                                line: loc.line,
                                col: loc.col,
                            },
                        ))
                    }
                    (Some(_), _) => panic!(
                        "Card 42b: a latch-guarded While's last body statement is not \
                         the desugar's step — the shape is desugar-guaranteed"
                    ),
                    _ => None,
                };
                let body_run: &[Stmt] = if step.is_some() {
                    &body[..body.len() - 1]
                } else {
                    body
                };
                self.in_block(|an| {
                    for s in body_run {
                        an.lower_stmt(s)?;
                    }
                    an.emit_scope_frees((stmt.id(), 0))
                })?;
                if plan.is_some() {
                    self.reserves.pop();
                }
                let break_ctx = self
                    .break_ctxs
                    .pop()
                    .expect("while lowered its body with the BreakCtx pushed");

                let end_of_body = self.current_block;
                let mut body_finals: Vec<(AnyReg, Ty, LayoutVerdict)> = Vec::new();
                for (var, _, _) in &phis {
                    let back_edge_local = self.read_var(var)?;
                    body_finals.push((
                        back_edge_local.reg,
                        back_edge_local.ty.clone(),
                        back_edge_local.layout,
                    ));
                }
                let mut fork_step_n: Option<BlockId> = None;
                let mut step_adds: Option<(RegId, RegId)> = None;
                if let (Some((guard, lim, _)), Some(w), Some((_, step_loc))) =
                    (&fork, w_reg, step.as_ref().map(|&(g, l)| (g, l)))
                {
                    // Card 42b: the forked backedge. step_n is today's
                    // step, byte-identical; step_w exits at i == lim
                    // BEFORE the increment — what keeps the increment from
                    // wrapping into a passing guard at lim == i64::MAX.
                    let step_n = self.new_block();
                    let step_w = self.new_block();
                    let step_w_go = self.new_block();
                    self.terminate(Terminator::Branch {
                        cond: Reg::new(w),
                        true_block: step_w,
                        false_block: step_n,
                    });
                    let i_phi = phis
                        .iter()
                        .find(|(v, _, _)| v == guard)
                        .map(|(_, r, _)| *r)
                        .expect(
                            "the guard variable is mutated by the desugar's step — \
                             it rides the header phis",
                        );
                    self.cur_loc = Some(step_loc);
                    self.current_block = step_n;
                    let one_n = self.next_reg();
                    self.emit(bridges::load_int(Reg::new(one_n), 1));
                    let inc_n = self.next_reg();
                    self.emit(bridges::add(
                        Reg::new(inc_n),
                        Reg::<Int>::new(i_phi),
                        Reg::<Int>::new(one_n),
                    ));
                    self.push_dbg_bind(guard, AnyReg::Int(Reg::new(inc_n)), None);
                    self.terminate(Terminator::Jump(header_block));
                    self.current_block = step_w;
                    let at_reg = self.next_reg();
                    self.cmp3(
                        bridges::eq,
                        at_reg,
                        Reg::<Int>::new(i_phi),
                        Reg::<Int>::new(*lim),
                    );
                    self.terminate(Terminator::Branch {
                        cond: Reg::new(at_reg),
                        true_block: exit_block,
                        false_block: step_w_go,
                    });
                    self.current_block = step_w_go;
                    let one_w = self.next_reg();
                    self.emit(bridges::load_int(Reg::new(one_w), 1));
                    let inc_w = self.next_reg();
                    self.emit(bridges::add(
                        Reg::new(inc_w),
                        Reg::<Int>::new(i_phi),
                        Reg::<Int>::new(one_w),
                    ));
                    self.push_dbg_bind(guard, AnyReg::Int(Reg::new(inc_w)), None);
                    self.terminate(Terminator::Jump(header_block));
                    fork_step_n = Some(step_n);
                    fork_step_w = Some(step_w);
                    fork_step_w_go = Some(step_w_go);
                    step_adds = Some((inc_n, inc_w));
                } else {
                    self.terminate(Terminator::Jump(header_block));
                }
                if let (Some(step_n), Some(step_w_go), Some((inc_n, inc_w))) =
                    (fork_step_n, fork_step_w_go, step_adds)
                {
                    let guard_name = fork.as_ref().map(|(g, _, _)| g.as_str());
                    for (var, phi_reg, _) in &phis {
                        let back_edge_local = self.read_var(var)?;
                        let (val_n, val_w) = if Some(var.as_str()) == guard_name {
                            (AnyReg::Int(Reg::new(inc_n)), AnyReg::Int(Reg::new(inc_w)))
                        } else {
                            (back_edge_local.reg, back_edge_local.reg)
                        };
                        for instr in &mut self.blocks[header_block].instrs {
                            if bridges::phi_push(instr, *phi_reg, step_n, val_n) {
                                break;
                            }
                        }
                        for instr in &mut self.blocks[header_block].instrs {
                            if bridges::phi_push(instr, *phi_reg, step_w_go, val_w) {
                                break;
                            }
                        }
                    }
                } else {
                    for (var, phi_reg, _) in &phis {
                        let back_edge_local = self.read_var(var)?;
                        for instr in &mut self.blocks[header_block].instrs {
                            if bridges::phi_push(instr, *phi_reg, end_of_body, back_edge_local.reg)
                            {
                                break;
                            }
                        }
                    }
                }

                for (var, phi_reg, pre_layout) in &phis {
                    let local = self.read_var(var)?;
                    let layout = pre_layout.join(local.layout);
                    let repr = repr_of(&local.ty);
                    self.update_var(var, repr.reg(*phi_reg), local.ty.clone(), layout)?;
                }

                self.current_block = exit_block;

                // Card 42b: the fork's exit edges join here — BEFORE any
                // seal instruction lands in the block, because a phi must
                // open its block. The normal guard-false edge leaves from
                // header_n when the fork is live (today: the header); its
                // value is the header phi (post-increment on that edge —
                // the ordinary after-loop view). The step_w edge carries
                // the body's own final values (the same registers the
                // backedge pushes): the header phi would still hold the
                // previous iteration's view there, and the guard
                // variable's pre-step value IS the header phi (the
                // intercepted step never rebound it). The wrapped fill's
                // fatal edge contributes its dead pre-entry values — the
                // callee never returns past the reserve overflow fatal;
                // the entry only keeps the phi total. The seals below read
                // the guard through this phi: on the reachable (normal)
                // edge it holds the same failing value the header phi
                // held, so Card 29's extent arithmetic is unchanged.
                if !break_ctx.breaks.is_empty() || fork.is_some() {
                    let normal_pred = fork_header_n.unwrap_or(header_block);
                    for (i, (var, phi_reg, pre_layout)) in phis.iter().enumerate() {
                        let local = self.read_var(var)?;
                        let repr = repr_of(&local.ty);
                        let mut args = Vec::with_capacity(3 + break_ctx.breaks.len());
                        args.push((normal_pred, repr.reg(*phi_reg)));
                        let mut layout = pre_layout.join(local.layout);
                        for (brk_block, snap) in &break_ctx.breaks {
                            args.push((*brk_block, snap[i].reg));
                            layout = layout.join(snap[i].layout);
                        }
                        if let Some(step_w) = fork_step_w {
                            let (bf_reg, _, bf_layout) = &body_finals[i];
                            args.push((step_w, *bf_reg));
                            layout = layout.join(*bf_layout);
                        }
                        if let Some(fatal) = fork_fatal {
                            let (pe_reg, _, pe_layout) = &pre_entries[i];
                            args.push((fatal, *pe_reg));
                            layout = layout.join(*pe_layout);
                        }
                        let exit_phi = self.next_reg();
                        self.emit(bridges::phi(repr, exit_phi, args));
                        self.update_var(var, repr.reg(exit_phi), local.ty.clone(), layout)?;
                    }
                }

                // Card 29: the exit seals. For every sealed (loop,
                // base) claim the loop's final written extent is
                // guard_final + (k + 1 - step) — the last iteration's
                // guard value was guard_final - step, its store landed
                // at index guard_final - step + k, and len is the
                // highest written index + 1. The stamp is a max (a
                // prior longer fill stays), and `entered` — the same
                // entry < bound comparison the header made — keeps a
                // never-run loop from stamping an extent nothing
                // wrote. The bound+offset arithmetic already ran under
                // the pre-header reserve, which fatals on overflow, so
                // the extent add cannot wrap here.
                if let (Some((_, plan)), Some(b_reg), Some(entry_reg)) =
                    (&plan, conv_bound_reg, guard_entry_reg)
                    && let Some(seals) = self.shape.seal_plans.get(&stmt.id())
                {
                    // Card 48: the seals speak keys — the guard's
                    // final value and each sealed table resolve
                    // through binding keys, never name lookups.
                    let final_reg = int_of(self.read_var_key(&plan.guard_key).reg)?;
                    for (base, sp) in seals {
                        let t_reg = ptr_of(self.read_var_key(base).reg)?;
                        let ext_reg = match sp.k + 1 - sp.step {
                            // The zero-skip idiom (the reserve's own
                            // key_offset.filter): step-1 base-0 fills
                            // — the overwhelming shape — take the
                            // guard's final value directly.
                            0 => final_reg,
                            off => {
                                let off_reg = self.next_reg();
                                self.emit(bridges::load_int(Reg::new(off_reg), off));
                                let sum_reg = self.next_reg();
                                self.emit(bridges::add(
                                    Reg::new(sum_reg),
                                    final_reg,
                                    Reg::new(off_reg),
                                ));
                                Reg::new(sum_reg)
                            }
                        };
                        let ent_reg = self.next_reg();
                        self.cmp3(bridges::less, ent_reg, entry_reg, b_reg);
                        self.emit(bridges::table_span_seal(t_reg, ext_reg, Reg::new(ent_reg)));
                    }
                }

                // Card 30: the border seals — the exit-seal machinery
                // aimed at the header's border field, for the
                // FillProof claims under --len=run. The proof's ctor
                // stamps Reserve law at runtime and the pre-header
                // reserve stamps border with the reserved span — the
                // Lua face only for the contiguous ran shape at
                // base-1 (the base-0 reserve overstates by one: the
                // span holds [0, bound) but the Lua border ends at
                // bound - 1). The seal writes the law's own final
                // value instead: border = entered ? final : 0 — a
                // PLAIN assignment, never a max (border under Run is
                // a contiguity law; the mint's step-1 conjunct is
                // what justifies writing it whole). final is the len
                // seal's extent at base-1 (the count face) and
                // extent - 1 at base-0 (the highest contiguous key);
                // the zero arm covers the never-ran loop — a dynamic
                // entry can be dead under a positive reserve. The
                // bound+offset arithmetic already ran under the
                // reserve, which fatals on overflow, so the add
                // cannot wrap.
                if self.surface.len_mode() == LenMode::Run
                    && let Some(borders) = self.shape.border_seals.get(&stmt.id())
                    && let (Some((_, plan)), Some(b_reg), Some(entry_reg)) =
                        (&plan, conv_bound_reg, guard_entry_reg)
                {
                    // Card 48: keyed, like the len seal.
                    let final_reg = int_of(self.read_var_key(&plan.guard_key).reg)?;
                    for (base, k) in borders {
                        let t_reg = ptr_of(self.read_var_key(base).reg)?;
                        let off = *k
                            + if self.surface.index_base() == 0 {
                                -1
                            } else {
                                0
                            };
                        let bord_reg = match off {
                            // The len seal's zero-skip idiom: a
                            // GuardOffset spelling whose offset
                            // cancels takes the guard's final value
                            // directly.
                            0 => final_reg,
                            _ => {
                                let off_reg = self.next_reg();
                                self.emit(bridges::load_int(Reg::new(off_reg), off));
                                let sum_reg = self.next_reg();
                                self.emit(bridges::add(
                                    Reg::new(sum_reg),
                                    final_reg,
                                    Reg::new(off_reg),
                                ));
                                Reg::new(sum_reg)
                            }
                        };
                        let ent_reg = self.next_reg();
                        self.cmp3(bridges::less, ent_reg, entry_reg, b_reg);
                        self.emit(bridges::table_border_seal(
                            t_reg,
                            bord_reg,
                            Reg::new(ent_reg),
                        ));
                    }
                }
            }
            Stmt::Do { body, .. } => self.in_do(|an| -> Result<(), LowerError> {
                for s in body {
                    an.lower_stmt(s)?;
                }
                an.emit_scope_frees((stmt.id(), 0))
            })?,

            Stmt::Print { exprs, .. } => {
                let mut operands = Vec::new();
                for e in exprs {
                    let TypedReg { reg: r, ty } = self.lower_expr(e, None)?;
                    operands.push((r.id(), ty));
                }
                self.emit(bridges::print(operands));
                self.emit_stmt_temp_frees(stmt)?;
            }
            Stmt::Expr { expr, .. } => {
                self.lower_expr(expr, None)?;
                self.emit_stmt_temp_frees(stmt)?;
            }
            Stmt::Break { .. } => {
                if let Some(&top) = self.instance_chain.last()
                    && self.break_ctxs.len() <= self.shape.instances[&top].break_base
                {
                    panic!(
                        "'break' crossing an expansion boundary — a break \
                         inside an expansion binds only a loop of its own \
                         body (the checker's scoping), and the lowerer \
                         rides the same instance chain",
                    );
                }
                let phi_vars = self
                    .break_ctxs
                    .last()
                    .expect(
                        "a break always sits in its own loop's ctx — the \
                         checker refuses a break outside any loop at \
                         check time",
                    )
                    .phi_vars
                    .clone();
                let mut snap = Vec::with_capacity(phi_vars.len());
                for var in &phi_vars {
                    snap.push(self.read_var(var)?);
                }
                let frees = self
                    .shape
                    .break_path_frees
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default();
                self.emit_frees(&frees)?;
                self.emit_stmt_temp_frees(stmt)?;
                let scope_base = self.break_ctxs.last().expect("checked above").scope_base;
                self.emit_break_edge_cell_frees(scope_base);
                let ctx = self.break_ctxs.last_mut().expect("checked above");
                let exit_block = ctx.exit_block;
                ctx.breaks.push((self.current_block, snap));
                self.terminate(Terminator::Jump(exit_block));
                self.current_block = self.new_block();
            }
            Stmt::Return { value, .. } => {
                let boundary = matches!(
                    self.return_ctxs.last().map(|ctx| &ctx.kind),
                    Some(ReturnKind::Boundary)
                );
                let val_reg = if boundary {
                    match value {
                        None | Some(Expr::Nil { .. }) => {
                            let r = self.next_reg();
                            self.emit(bridges::load_null(Reg::new(r)));
                            AnyReg::Ptr(Reg::new(r))
                        }
                        Some(expr) => {
                            let TypedReg { reg, .. } = self.lower_expr(expr, None)?;
                            AnyReg::Ptr(ptr_of(reg)?)
                        }
                    }
                } else {
                    match value {
                        Some(expr) if !matches!(expr, Expr::Nil { .. }) => {
                            self.lower_expr(expr, None)?.reg
                        }
                        _ => {
                            panic!(
                                "an internal 'return' without a value — every \
                                 inlined body carries a valued return on \
                                 every path (the checker's R15 gate)",
                            );
                        }
                    }
                };
                let exit = match self.return_ctxs.last_mut().unwrap().exit {
                    Some(exit) => exit,
                    None => {
                        let exit = self.new_block();
                        self.return_ctxs.last_mut().unwrap().exit = Some(exit);
                        exit
                    }
                };
                self.return_ctxs
                    .last_mut()
                    .unwrap()
                    .args
                    .push((self.current_block, val_reg));
                let keep_frees = self
                    .shape
                    .ret_path_keep_frees
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default();
                let keep_temps = self
                    .shape
                    .ret_path_keep_temps
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default();
                // Card 10 (S16): the escape keep exists only when the
                // return carries a row. A scalar return escapes nothing,
                // so the keep-frees fire with their own planned keeps
                // alone (and the detached releases as they are) — ptr_of
                // panics on a scalar repr, so the gate reads the variant
                // instead of bridging through it. keep_temps is planned
                // only for a Tbl/Pending return face, so its loop rides
                // the escape keep's presence.
                let escape = match &val_reg {
                    crate::ir::AnyReg::Ptr(r) => Some(*r),
                    _ => None,
                };
                if !keep_frees.is_empty() {
                    for f in &keep_frees {
                        let carrier = self.read_var(&f.carrier)?;
                        let table = ptr_of(carrier.reg)?;
                        if escape.is_some_and(|k| table.id == k.id) {
                            continue;
                        }
                        if f.detached {
                            // Card 10 (S16): the release fires through the
                            // unboxed row even when the carrier is a cell —
                            // the cell's own death lane lowers after the
                            // return's jump (unreachable on a body that ends
                            // in a return), so trusting it leaks the row.
                            // The paths are disjoint (the fallthrough rides
                            // the scope-exit lane), and a release of an
                            // un-detached row no-ops at the runtime.
                            self.emit(bridges::table_free_detached(table));
                            continue;
                        }
                        let mut keeps: Vec<Reg<Ptr>> = escape.iter().copied().collect();
                        keeps.extend(self.resolve_keeps(&f.keeps)?);
                        keeps.sort_unstable_by_key(|k| k.id);
                        keeps.dedup_by_key(|k| k.id);
                        if keeps.iter().any(|k| k.id == table.id) {
                            continue;
                        }
                        if keeps.is_empty() {
                            self.emit(bridges::table_free(table));
                        } else {
                            self.emit(bridges::table_free_except(table, keeps));
                        }
                    }
                }
                if !keep_temps.is_empty() {
                    let mut regs: Vec<Reg<Ptr>> = keep_temps
                        .iter()
                        .filter_map(|site| self.handles.site_regs.get(site).map(|(reg, _)| *reg))
                        .collect();
                    regs.sort_unstable_by_key(|reg| reg.id);
                    regs.dedup_by_key(|reg| reg.id);
                    if let Some(keep) = escape {
                        for reg in regs.into_iter().rev() {
                            self.emit(bridges::table_free_except(reg, vec![keep]));
                        }
                    } else {
                        // a scalar return escapes no temp: the return
                        // path's construction temps free plain
                        for reg in regs.into_iter().rev() {
                            self.emit(bridges::table_free(reg));
                        }
                    }
                }
                let frees = self
                    .shape
                    .ret_path_frees
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default();
                self.emit_frees(&frees)?;
                self.emit_stmt_temp_frees(stmt)?;
                self.null_moves_of(stmt)?;
                if boundary {
                    self.emit_return_path_drain();
                } else {
                    self.emit_crossed_cell_frees();
                }
                self.terminate(Terminator::Jump(exit));
                self.current_block = self.new_block();
            }
            Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                let cond_reg = bool_of(self.lower_expr(condition, None)?.reg)?;
                self.emit_cond_temp_frees(stmt);

                let then_block = self.new_block();
                let else_block = self.new_block();
                let join_block = self.new_block();

                self.terminate(Terminator::Branch {
                    cond: cond_reg,
                    true_block: then_block,
                    false_block: else_block,
                });

                let mut mutated = find_mutated_vars(then_body, self.shape);
                mutated.extend(find_mutated_vars(else_body, self.shape));
                mutated.extend(find_moved_names(then_body, self.shape));
                mutated.extend(find_moved_names(else_body, self.shape));
                let mutated: Vec<String> = mutated
                    .into_iter()
                    .filter(|name| {
                        self.holds_value(name)
                            && self.peek_var(name).is_ok_and(|l| l.cell.is_none())
                    })
                    .collect();

                let mut phi_order: Vec<(String, RegId)> = mutated
                    .into_iter()
                    .map(|name| {
                        let local = self.peek_var(&name)?;
                        Ok((name, local.reg.id()))
                    })
                    .collect::<Result<Vec<_>, LowerError>>()?;
                phi_order.sort_by(|(name_a, a), (name_b, b)| (a, name_a).cmp(&(b, name_b)));

                let snapshot = self.scopes.clone();

                self.current_block = then_block;
                self.in_block(|an| {
                    for s in then_body {
                        an.lower_stmt(s)?;
                    }
                    an.emit_scope_frees((stmt.id(), 0))
                })?;
                let then_end = self.current_block;
                let then_regs: Vec<(String, AnyReg, Ty, LayoutVerdict)> = phi_order
                    .iter()
                    .map(|(name, _)| {
                        let local = self.read_var(name)?;
                        Ok((name.clone(), local.reg, local.ty, local.layout))
                    })
                    .collect::<Result<Vec<_>, LowerError>>()?;
                let mut then_tag: Option<Reg<Bool>> = None;
                if self.shape.join_tags.contains_key(&stmt.id()) {
                    let r = self.next_reg();
                    self.emit(bridges::load_bool(Reg::new(r), true));
                    then_tag = Some(Reg::new(r));
                }
                self.terminate(Terminator::Jump(join_block));

                self.scopes = snapshot;
                self.current_block = else_block;
                self.in_block(|an| {
                    for s in else_body {
                        an.lower_stmt(s)?;
                    }
                    an.emit_scope_frees((stmt.id(), 1))
                })?;
                let else_end = self.current_block;
                let else_regs: Vec<(String, AnyReg, Ty, LayoutVerdict)> = phi_order
                    .iter()
                    .map(|(name, _)| {
                        let local = self.read_var(name)?;
                        Ok((name.clone(), local.reg, local.ty, local.layout))
                    })
                    .collect::<Result<Vec<_>, LowerError>>()?;
                let mut else_tag: Option<Reg<Bool>> = None;
                if self.shape.join_tags.contains_key(&stmt.id()) {
                    let r = self.next_reg();
                    self.emit(bridges::load_bool(Reg::new(r), false));
                    else_tag = Some(Reg::new(r));
                }
                self.terminate(Terminator::Jump(join_block));

                self.current_block = join_block;
                if let (Some(t), Some(e)) = (then_tag, else_tag) {
                    let tag_reg = self.next_reg();
                    self.emit(bridges::phi(
                        RegKind::Bool,
                        tag_reg,
                        vec![(then_end, AnyReg::Bool(t)), (else_end, AnyReg::Bool(e))],
                    ));
                    self.if_tag_regs.insert(stmt.id(), Reg::new(tag_reg));
                }
                for (i, (name, _)) in phi_order.iter().enumerate() {
                    let phi_reg = self.next_reg();
                    let ty = join_phi_ty(&then_regs[i].2, &else_regs[i].2);
                    let joined = repr_of(&ty);
                    let layout = then_regs[i].3.join(else_regs[i].3);
                    self.emit(bridges::phi(
                        joined,
                        phi_reg,
                        vec![(then_end, then_regs[i].1), (else_end, else_regs[i].1)],
                    ));
                    self.update_var(name, joined.reg(phi_reg), ty, layout)?;
                }
            }
        }
        Ok(())
    }
}
