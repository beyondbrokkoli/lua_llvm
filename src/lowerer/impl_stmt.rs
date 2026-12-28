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
                        Ty::Tbl(_)
                        | Ty::Unknown(_)
                        | Ty::Str
                        | Ty::Closure(_)
                        | Ty::ClosureSet(_) => {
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
                // O3b: a kept borrower's redeclaration — the detached
                // row's release rides the legacy grant when one is
                // planned, otherwise the keep's own pending death frees
                // it before the name is redeclared. Card P3b: ONLY a
                // true same-scope redeclaration — the resolved local
                // must actually LIVE in the innermost scope
                // (`scope_idx == self.scopes.len() - 1`). A capture
                // view shadowed by a fresh local stands for an OUTER
                // (or caller-side) owner — its `scope_idx` is the
                // owner's — and firing through it frees the owner's
                // live row mid-call (the diff-audit UAF hole).
                for name in names {
                    if self
                        .scopes
                        .last()
                        .and_then(|scope| scope.get(name))
                        .is_some_and(|local| local.scope_idx == self.scopes.len() - 1)
                    {
                        self.emit_keep_death_on_rebind(stmt, name);
                    }
                }
                self.emit_rebind_releases(stmt, false)?;
                if let Some(names) = self.shape.rebind_frees.get(&stmt.id()) {
                    for (n, keeps) in names {
                        // C-1 (O2): the suppressed carrier's grant is
                        // dropped whole — its keep list spares nothing
                        // that is not otherwise spared.
                        if self.is_suppressed_rebind(stmt.id(), n) {
                            continue;
                        }
                        let displaced = self.peek_var(n)?;
                        if displaced.cell.is_some() {
                            continue;
                        }
                        // Card F4: a CLOSURE-typed displaced value is the
                        // minted env itself — it has one owner (its
                        // mint's ScopedEnv machinery) and no rebind/move
                        // grant may free it. The alias-of-closure
                        // declaration face (`local alias = f` inside an
                        // escaping arm) never compiled before F4 lifted
                        // the guards, so the solver's move analysis for
                        // it was never exercised; the skip is drift-free
                        // by the same argument.
                        if matches!(displaced.ty, Ty::Closure(_) | Ty::ClosureSet(_)) {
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
                // Card F6b Stage 2a polish (Fix B): the CAPTURING fn
                // home binds the env itself — when the name's flow
                // carries a home-join witness naming THIS literal and
                // the literal's env face is non-empty, the bind mints
                // the home's env (a real pre-edge env word): the
                // rebind-edge reclaim and the joined drain each free it
                // exactly once per path, and a null pre word would
                // strand the captured boxes on the path that never
                // dispatches the home. A capture-free home keeps the
                // null fast path.
                for (i, (name, binding)) in names.iter().zip(bindings.iter_mut()).enumerate() {
                    if let Some(Expr::Function { .. }) = exprs.get(i) {
                        let fn_node = exprs[i].id();
                        let witnessed = self
                            .shape
                            .divergent_home_joins
                            .iter()
                            .any(|((_, n), old)| n == name && *old == fn_node);
                        // Card F6b Stage 2b (the Ruling 4 lift): inside
                        // a compiled body the inner closure's CREATION
                        // mints its env regardless of any join witness
                        // — the env box is the value the body's calls
                        // pass (the creation-site env face, RC-1).
                        let creation_site = self.current_compiled_fn.is_some();
                        let face_empty = self
                            .shape
                            .env_faces
                            .get(&fn_node)
                            .is_none_or(|f| f.is_empty());
                        if (witnessed || creation_site)
                            && !face_empty
                            && matches!(binding.0, AnyReg::Ptr(_))
                        {
                            let env = self.mint_env_fresh(fn_node)?;
                            binding.0 = AnyReg::Ptr(env);
                            binding.1 = Ty::Closure(fn_node);
                        }
                    }
                }
                for (i, (name, (reg, ty, layout))) in names.iter().zip(bindings).enumerate() {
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
                // Card F4 (W4): the stamped env-route rebind — a
                // straight-line fn literal capturing a block-local
                // assigns the outer name the ENV ITSELF (the eager
                // mint at the assignment): every later call through
                // the name mounts the env face from this register
                // (the p2d_6 do-local capture escape), and the
                // displaced env — a prior closure value in the name —
                // reclaims here exactly like the join-carried
                // rebinds. The arm/loop fn-literal rebinds keep the
                // silent drop (the oversight ruling) and the
                // non-capturing straight-line rebinds keep the
                // load_null + use-site mint — byte-for-byte.
                if matches!(expr, Expr::Function { .. })
                    && let Some(&fn_ptr) = self.shape.env_route_rebinds.get(&stmt.id())
                    && self.has_var(name)
                {
                    // Card F6b Stage 2a: a CAPTURE-FREE fat-route rebind
                    // carries the null env word (the capture-free
                    // callee's own fast path) instead of minting an
                    // empty table — the fn word is what the dispatch
                    // reads. The capture-bearing rebinds keep the eager
                    // mint (the env is the value).
                    let face_empty = self
                        .shape
                        .env_faces
                        .get(&fn_ptr)
                        .is_none_or(|f| f.is_empty());
                    let env = if face_empty {
                        let r = self.next_reg();
                        self.emit(bridges::load_null(Reg::new(r)));
                        Reg::new(r)
                    } else {
                        self.mint_env(fn_ptr)?
                    };
                    let layout = self.lookup_layout_for(expr)?;
                    if let Ok(target) = self.peek_var(name)
                        && let AnyReg::Ptr(old_reg) = target.reg
                    {
                        // Card F6b Stage 2a polish (Fix B): a JOIN-CARRIED
                        // rebind whose own env word is NULL takes FALSE —
                        // the displaced env's free emits on this (the
                        // displacing) path, and its entry SURVIVES to the
                        // join's collapse, which re-keys it onto the merge
                        // phi: the other arm's path frees the env through
                        // the joined drain (with a null rebind word no
                        // entry of the rebind's own would fold, and the
                        // displaced env would strand on the other path).
                        // A capturing rebind keeps take=true — its own
                        // mint's entry folds onto the phi and covers both
                        // paths — and a straight-line rebind keeps
                        // take=true too (with no join to fold the entry,
                        // a survivor would double-free at the scope
                        // close).
                        let join_carried = self
                            .join_names
                            .last()
                            .is_some_and(|names| names.iter().any(|n| n == name));
                        self.emit_env_reclaim(old_reg, !join_carried || !face_empty);
                        self.lift_env_drain_scope(env, target.scope_idx);
                    }
                    self.update_var(name, AnyReg::Ptr(env), Ty::Closure(fn_ptr), layout)?;
                    self.null_moves_of(stmt)?;
                    self.emit_stmt_temp_frees(stmt)?;
                    return Ok(());
                }
                if matches!(expr, Expr::Nil { .. }) {
                    let local = self.peek_var(name)?;
                    // O3b: a kept borrower's nil-rebind — the detached
                    // row's release rides the legacy grant when one is
                    // planned, otherwise the keep's own pending death
                    // frees it before the register is overwritten.
                    self.emit_keep_death_on_rebind(stmt, name);
                    // C-1 (O2): a carrier whose pre-rebind state
                    // borrowed an upvalue releases nothing here — the
                    // creator's box or the outer owner frees the row
                    // (PF-O2-6 measured this spelling's fatal).
                    let rebind_suppressed = self.is_suppressed_rebind(stmt.id(), name);
                    let table_free = self.shape.is_free(stmt) && local.cell.is_none();
                    if table_free && !rebind_suppressed {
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
                    if self.shape.release_sites.contains(&stmt.id())
                        && local.cell.is_none()
                        && !rebind_suppressed
                    {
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
                    if let Some(cell) = local.cell
                        && matches!(local.ty, Ty::Tbl(_))
                        && self.shape.is_free(stmt)
                        && !rebind_suppressed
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
                // Card F2+F3: an outer-assigned closure's env outlives
                // this scope — the assignment lifts the mint's drain
                // stamp to the target binding's own declaring scope
                // (the p1b face: `do g = function() ... end end`,
                // `g()` after the close) so the env drains exactly
                // where `g` dies, never inside the assigning scope.
                if matches!(ty, Ty::Closure(_) | Ty::ClosureSet(_))
                    && let crate::ir::AnyReg::Ptr(val_reg) = actual_reg
                    && let Ok(local) = self.peek_var(name)
                {
                    self.lift_env_drain_scope(val_reg, local.scope_idx);
                    // Card F4: the pre-overwrite reclaim — a closure
                    // rebind of a join-carried name (an `If` merge's or
                    // a `While` header's phi_order entry) displaces the
                    // previous env; it drains HERE, with the exact
                    // scoped-drain classification, so the join's
                    // register carries only the surviving env and no
                    // displaced table leaks past its last reader. In a
                    // `While` body the reclaim rides the loop carrier
                    // (its folded entry answers for the previous trip's
                    // env, and the header phi dominates every trip),
                    // then the freshly minted env folds into the
                    // carrier — the invariant "one entry per
                    // loop-carried env" holds when the loop's exit
                    // collapses. In an `If` arm this fires on the
                    // overwriting arm's path ONLY (the other arm still
                    // holds the old env; the merge collapse
                    // re-registers whatever survived). Straight-line
                    // rebinds never reach here (no join names open):
                    // both envs keep their root-drain pair exactly as
                    // before, byte-for-byte.
                    let loop_carrier = self
                        .loop_carriers
                        .last()
                        .and_then(|carriers| carriers.get(name.as_str()))
                        .copied();
                    if let Some(carrier) = loop_carrier {
                        // A carrier with a folded entry (the pre-arm env
                        // rode the header re-registration) classifies
                        // exactly; a BARE-DECL carrier has no entry yet
                        // — the displaced env exists only at runtime —
                        // so the sweep is unconditional with the
                        // conservative keeps.
                        let has_entry = self
                            .env_closure_regs(carrier)
                            .iter()
                            .any(|reg| self.env_regs.iter().any(|e| e.reg.id == reg.id));
                        if has_entry {
                            self.emit_env_reclaim(carrier, true);
                        } else {
                            self.emit_carrier_sweep(carrier, val_reg);
                        }
                        self.collapse_env_entries(carrier, &[val_reg]);
                        // Card F4: inside an expansion the folded entry
                        // leaves `env_regs` and rides the frame's
                        // carrier deaths — an expansion body's scope
                        // close lands in the post-return orphan block,
                        // a deeper stamp would preview-free on every
                        // return edge and then free the same table
                        // again at the root, and the carrier PHI names
                        // the pre-update slot on every path that
                        // bypasses the back-edge. Each return edge
                        // frees the binding's PATH-LOCAL register
                        // instead (see the Return arm); at the ROOT
                        // level the entry stays in `env_regs` — the
                        // root's own fallthrough path is the only exit
                        // and the phi is exact there.
                        if let Some(frame) = self.fn_frames.last_mut() {
                            // Card F4 (audit 2, Bug 2.3): dedup by
                            // binding name — multiple rebinds or nested
                            // loops on one name push ONE death (the
                            // edge free reads the LIVE binding's
                            // register, so the stored carrier only
                            // feeds the classification).
                            if !frame.carrier_deaths.iter().any(|(n, _)| n == name) {
                                frame.carrier_deaths.push((name.clone(), carrier));
                            }
                            self.env_regs.retain(|e| e.reg.id != carrier.id);
                            // Card F4 (audit 2, e4 receipt): the box
                            // holders naming this carrier stay — the
                            // keeps classification needs them on every
                            // path free, and the root exits prune
                            // holders whose env is no longer registered
                            // (see `prune_dead_env_holders`), handing
                            // the box to the unheld pass exactly once,
                            // after all user code.
                        }
                    } else if self
                        .join_names
                        .iter()
                        .any(|names| names.contains(name.as_str()))
                        && let crate::ir::AnyReg::Ptr(old_reg) = local.reg
                    {
                        // Card F4 (audit 2, Bug 1): PATH-LOCAL — the
                        // sibling arm may displace the same env; the
                        // merge retires the entries silently once both
                        // arms' frees have lowered.
                        self.emit_env_reclaim(old_reg, false);
                    }
                }
                // O3b: a kept borrower's rebind — the detached row's
                // release rides the legacy grant when one is planned,
                // otherwise the keep's own pending death frees it here
                // (before the carrier's register is overwritten).
                self.emit_keep_death_on_rebind(stmt, name);
                self.emit_rebind_releases(stmt, true)?;
                // O4b (the cutover): a grant whose carrier's cell OWNS
                // emits no free — the store's runtime reclaim is the
                // displaced row's free, and the grant's keeps ride the
                // store itself so the spared borrowers survive it.
                let mut owning_store_keeps: Vec<Reg<Ptr>> = Vec::new();
                if let Some(names) = self.shape.rebind_frees.get(&stmt.id()) {
                    for (n, keeps) in names {
                        // C-1 (O2): the suppressed carrier's grant is
                        // dropped whole — its keep list spares nothing
                        // that is not otherwise spared.
                        if self.is_suppressed_rebind(stmt.id(), n) {
                            continue;
                        }
                        // Card P1: the self-returning call rebind —
                        // the RHS may BE the displaced row itself (a
                        // call returning its parameter hands the row
                        // back to the same name). The returned
                        // register rides the keep list: the runtime's
                        // root self-spare no-ops the free when the
                        // pointers meet, and a fresh-return arm keeps
                        // its exact displaced-row free.
                        let self_face = self
                            .shape
                            .self_rebind_frees
                            .get(&stmt.id())
                            .is_some_and(|s| s.contains(n));
                        let displaced = self.peek_var(n)?;
                        if displaced.cell.is_some() {
                            if !matches!(displaced.ty, Ty::Tbl(_)) {
                                continue;
                            }
                            // (the Closure-typed cell face cannot arise:
                            // a captured closure rides a box whose slot
                            // rewrites per path — the assign face's
                            // captured residual refuses the rebind)
                            if displaced.cell_owns {
                                let keep_regs = self.resolve_keeps(keeps)?;
                                owning_store_keeps.extend(keep_regs);
                                continue;
                            }
                            let row = self.unbox_cell_row(ptr_of(displaced.reg)?, &displaced.ty)?;
                            let mut keep_regs = self.resolve_keeps(keeps)?;
                            if self_face {
                                keep_regs.push(ptr_of(actual_reg)?);
                            }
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
                        // Card F4: a CLOSURE-typed displaced value is the
                        // minted env — one owner, its mint's ScopedEnv
                        // machinery; no rebind grant frees it.
                        if matches!(displaced.ty, Ty::Closure(_) | Ty::ClosureSet(_)) {
                            continue;
                        }
                        let table = ptr_of(displaced.reg)?;
                        let mut keep_regs = self.resolve_keeps(keeps)?;
                        if self_face {
                            keep_regs.push(ptr_of(actual_reg)?);
                        }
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
                owning_store_keeps.sort_unstable_by_key(|reg| reg.id);
                owning_store_keeps.dedup_by_key(|reg| reg.id);
                if owning_store_keeps.is_empty() {
                    self.update_var(name, actual_reg, ty, layout)?;
                } else {
                    self.update_var_keep(name, actual_reg, ty, layout, owning_store_keeps)?;
                }
                self.null_moves_of(stmt)?;
                self.emit_stmt_temp_frees(stmt)?;
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                // Card F2+F3 (audit pass): the field-store face — the
                // parser lowers the `rec.get = f` spelling to a String
                // key (a field), `t[0] = f` to a computed index key.
                // Captured before `lower_index_key` consumes the AST.
                let key_is_field = matches!(key, Expr::String { .. });
                let TypedReg { reg: t_any, .. } = self.lower_expr(obj, None)?;
                let t_reg = ptr_of(t_any)?;
                let key = self.lower_index_key(key)?;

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
                // O3b: the derived keeps — the solve's per-store
                // verdicts for THIS instance's store are the only keep
                // source; the legacy planner is retired.
                let displace_keeps = self
                    .own_facts
                    .displace_keeps
                    .get(&self.current_instance())
                    .and_then(|m| m.get(&stmt.id()));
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
                let TypedReg {
                    reg: v_reg,
                    ty: v_ty,
                } = self.lower_expr(value, None)?;
                // Card F2+F3 (audit pass): a closure stored INTO a
                // table outlives this scope — the table's rows are
                // readable past every close the store sits inside. A
                // FIELD store (the `rec.get = f` spelling — the parser
                // lowers the dot to a String key) or any chained /
                // non-local object may escape arbitrarily (a returned
                // `rec` rides its row), so the env lifts to the
                // program exit; a plain index store on a simple local
                // lifts to that table's own declaring scope.
                if matches!(v_ty, Ty::Closure(_))
                    && let AnyReg::Ptr(val_reg) = v_reg
                {
                    let field_store = key_is_field;
                    let target_scope = if field_store {
                        0
                    } else {
                        match obj {
                            Expr::Identifier { name, .. } => self
                                .peek_var(name)
                                .map(|local| local.scope_idx)
                                .unwrap_or(0),
                            _ => 0,
                        }
                    };
                    self.lift_env_drain_scope(val_reg, target_scope);
                }
                // O3.5 Fix #2b: the row register captured BEFORE the Any
                // repack — the packed register id differs from the
                // row's.
                let stored_row = v_reg;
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
                        Some(verdicts) => {
                            let keep_regs = self.resolve_own_keeps(verdicts)?;
                            self.table_set_keep(t_reg, key, v_reg, &store_elem, keep_regs)?;
                        }
                        None => self.table_set(t_reg, key, v_reg, &store_elem)?,
                    },
                }

                // O3.5 Fix #2b: the store took ownership — the housing
                // table is now the stored row's sole owning parent (its
                // teardown frees the row regardless of the detached
                // flag), so every pending death riding the stored row's
                // register drops here: a fired death would free the
                // re-housed row on its stale detached flag and the
                // housing's sweep would free the poisoned header again
                // (PF-O35-DETACH). Row-valued stores only — the guard is
                // the value register's own kind; all three store lanes
                // (the fast envelope included) take the row in.
                if let AnyReg::Ptr(row) = stored_row {
                    let housed: Vec<(usize, String, u64)> = self
                        .keep_deaths
                        .iter()
                        .filter(|(_, death)| death.reg.id == row.id)
                        .map(|(k, _)| k.clone())
                        .collect();
                    for key in housed {
                        self.keep_deaths.remove(&key);
                    }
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
                        // Card F6b Stage 2a: a DIVERGENT-HOME-JOIN name
                        // joins even though its fn-home register types
                        // Unknown — the witness spells its pre-loop fn
                        // word (the dispatch selects the taken arm's
                        // fn, so the dead-loop semantics stay exact).
                        (self.holds_value(name)
                            || self
                                .shape
                                .divergent_home_joins
                                .contains_key(&(stmt.id(), (*name).clone())))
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

                // Card F4: the loop's join-carried names — closure
                // rebinds of any of them inside the body fire the
                // pre-overwrite reclaim each iteration (the header phi
                // carries only the surviving env into the next trip).
                // Popped when the loop's exit has lowered.
                self.join_names
                    .push(phi_order.iter().map(|(n, _)| n.clone()).collect());
                self.loop_carriers.push(BTreeMap::new());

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
                let mut guard_entry_reg: Option<Reg<Int>> = None;
                let mut header_entry = pre_header;
                if let (Some((_guard, plan)), Some(bound_expr)) = (&plan, conv_bound) {
                    let saved_scopes = self.scopes.clone();
                    // Card P3c: scope_shadowed rides scopes — restore
                    // the pair together so the maps stay index-aligned.
                    let saved_shadowed = self.scope_shadowed.clone();
                    let TypedReg { reg: b_any, .. } = self.lower_expr(bound_expr, None)?;
                    self.scopes = saved_scopes;
                    self.scope_shadowed = saved_shadowed;
                    let b_reg = int_of(b_any)?;
                    conv_bound_reg = Some(b_reg);
                    reserve_bound_reg = Some(b_reg);
                    guard_entry_reg = Some(int_of(self.read_var_key(&plan.guard_key).reg)?);
                    if let Some(w) = w_reg {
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
                            let t_reg = ptr_of(self.read_var_key(&base.key).reg)?;
                            let big = self.next_reg();
                            self.emit(bridges::load_int(Reg::new(big), i64::MAX));
                            let big_off = self.next_reg();
                            self.emit(bridges::load_int(Reg::new(big_off), i64::MAX));
                            self.emit_table_reserve(t_reg, Reg::new(big), Some(Reg::new(big_off)));
                        }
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
                        let t_reg = ptr_of(self.read_var_key(&base.key).reg)?;
                        self.emit_table_reserve(t_reg, b_reg, reserve_offset_reg);
                    }
                    self.emit_cond_temp_frees(stmt);
                }

                let mut phis: Vec<(String, RegId, Ty, LayoutVerdict)> = Vec::new();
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
                    // Card F4 (J3 header): a pre-loop env riding a
                    // loop-carried name re-registers onto the header
                    // phi — the body's reads and the per-iteration
                    // reclaim must name a register that dominates
                    // every trip (on the zero-iteration path the phi
                    // holds the pre-loop env itself, and the post-loop
                    // drain frees it through the same register). The
                    // match rides the PHI WEB (`env_closure_regs`), not
                    // exact register identity: a W2 callee's result is
                    // its single-edge return phi whose entry names the
                    // body mint — the web reaches it.
                    if let AnyReg::Ptr(pre_reg) = pre_loop_local.reg
                        && !self.env_closure_regs(pre_reg).is_empty()
                    {
                        self.collapse_env_entries(Reg::new(phi_reg), &[pre_reg]);
                    }
                    self.loop_carriers
                        .last_mut()
                        .expect("the loop's carrier map was pushed with its join names")
                        .insert(var.clone(), Reg::new(phi_reg));
                    phis.push((
                        var,
                        phi_reg,
                        pre_loop_local.ty.clone(),
                        pre_loop_local.layout,
                    ));
                }

                let cond_reg = if let (Some((_, plan)), Some(b_reg)) = (&plan, conv_bound_reg) {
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
                    phi_vars: phis.iter().map(|(v, ..)| v.clone()).collect(),
                    breaks: Vec::new(),
                    scope_base: self.scope_cells.len(),
                });
                // Card F4: the body's env census — the mints that
                // survive the body close (their escape lifts moved the
                // drain stamps out) are the ones the latch must carry.
                // The loop's OWN carrier registers seed the census: a
                // body rebind FOLDS its mint's entry onto the header
                // phi mid-body, and without the seed the delta would
                // mistake the header phi for a body-minted env — a
                // phantom latch carrier over it would capture the
                // phi-parallel PRE-update slot and double-free the
                // displaced env the sweep already took down.
                let mut body_envs_before: Vec<RegId> =
                    self.env_regs.iter().map(|e| e.reg.id).collect();
                if let Some(carriers) = self.loop_carriers.last() {
                    for reg in carriers.values() {
                        body_envs_before.push(reg.id);
                    }
                }
                self.current_block = body_block;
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
                    // Card P3e (oversight fix 3): the loop body's close
                    // drain rides ahead of the exit frees (see the do
                    // block's close) — the emission runs per iteration,
                    // freeing each iteration's deferred row before the
                    // iteration's housings free.
                    an.emit_detached_cell_frees_from(an.scopes.len() - 1, true, None);
                    an.emit_scope_frees(
                        (stmt.id(), 0),
                        PointKey::ArmExit {
                            node: stmt.id(),
                            arm: ArmTag::LoopBody,
                        },
                    )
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
                for (var, ..) in &phis {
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
                        .find(|(v, ..)| v == guard)
                        .map(|(_, r, ..)| *r)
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
                    for (var, phi_reg, ..) in &phis {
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
                    for (i, (var, phi_reg, pre_ty, _)) in phis.iter().enumerate() {
                        let back_edge_local = self.read_var(var)?;
                        for instr in &mut self.blocks[header_block].instrs {
                            if bridges::phi_push(instr, *phi_reg, end_of_body, back_edge_local.reg)
                            {
                                break;
                            }
                        }
                        // Card F6b Stage 2a: the carrier's divergent
                        // join — the back edge's closure value joins the
                        // pre-loop value's; when the joined type is the
                        // set, the fat words mint per edge (the
                        // pre-header tail and the latch tail) and the
                        // carrier records the pair, so a post-loop
                        // dispatch selects the runtime target. The
                        // carrier's type joins too (the post-loop reads
                        // see the set). A reserve-fork loop keeps its
                        // own latch shape above — a divergent carrier
                        // there refuses at the dispatch (no fat pair).
                        // The fn-HOME flow's witness spells the
                        // pre-loop edge's fn word (the pre-loop register
                        // types Unknown; the home named the old fn).
                        let home_old = self
                            .shape
                            .divergent_home_joins
                            .get(&(stmt.id(), (*var).clone()));
                        let pre_ty = match (pre_ty, home_old) {
                            (ty, Some(old))
                                if !matches!(ty, Ty::Closure(_) | Ty::ClosureSet(_)) =>
                            {
                                Ty::Closure(*old)
                            }
                            (ty, _) => ty.clone(),
                        };
                        let joined = join_ty(&pre_ty, &back_edge_local.ty);
                        if matches!(joined, Ty::ClosureSet(_)) {
                            self.mint_fat_join(
                                *phi_reg,
                                &[
                                    (header_entry, pre_entries[i].0, pre_ty.clone()),
                                    (end_of_body, back_edge_local.reg, back_edge_local.ty.clone()),
                                ],
                                Some((header_block, *phi_reg)),
                            );
                            self.update_var(
                                var,
                                AnyReg::Ptr(Reg::new(*phi_reg)),
                                joined,
                                pre_entries[i].2,
                            )?;
                            // Card F6b Stage 2a polish (Fix B): the back
                            // edge's env word — a capture-free rebind's
                            // null joined against the pre-loop env marks
                            // the carrier MAYBE-NULL (the root exit's env
                            // drain excepts its held root-declared
                            // boxes; their deaths ride the static
                            // unheld pass).
                            if let AnyReg::Ptr(back_ptr) = back_edge_local.reg
                                && !self.env_closure_regs(Reg::new(*phi_reg)).is_empty()
                                && self.env_closure_regs(back_ptr).is_empty()
                            {
                                self.maybe_null_env_phis.insert(*phi_reg);
                            }
                        }
                    }
                }

                // Card F4 (J3 latch): the body's ANONYMOUS escaped
                // envs — a mount into a record literal rides no
                // loop-carried name, so no header phi carries it, and
                // its raw body register would not dominate the
                // post-loop drain. A null-armed carrier phi joins the
                // latch — appended to the header's phi group (phis
                // render before every other instruction there), with
                // the null arm minting in the pre-header's tail and
                // the fork's two back-edge preds fed explicitly — and
                // the mount env's entry folds onto it. On the
                // zero-iteration path the carrier holds null, and the
                // runtime's null-safe free no-ops the drain.
                let mut mount_carriers: Vec<Reg<Ptr>> = Vec::new();
                {
                    let body_escaped: Vec<Reg<Ptr>> = self
                        .env_regs
                        .iter()
                        .filter(|e| !body_envs_before.contains(&e.reg.id))
                        .map(|e| e.reg)
                        .collect();
                    let mut carrier_consumed: Vec<RegId> = Vec::new();
                    for (var, ..) in &phis {
                        if let Ok(local) = self.read_var(var)
                            && let AnyReg::Ptr(p) = local.reg
                        {
                            for reg in self.env_closure_regs(p) {
                                carrier_consumed.push(reg.id);
                            }
                        }
                    }
                    // An env an open RETURN EDGE carries rides the result
                    // phi (J4's fold — the representative that dominates
                    // every path past the call); the latch must not carry
                    // it again.
                    for ctx in &self.return_ctxs {
                        for (_, reg, _) in &ctx.args {
                            if let AnyReg::Ptr(p) = reg {
                                for reg in self.env_closure_regs(*p) {
                                    carrier_consumed.push(reg.id);
                                }
                            }
                        }
                    }
                    let mount_envs: Vec<Reg<Ptr>> = body_escaped
                        .into_iter()
                        .filter(|r| !carrier_consumed.contains(&r.id))
                        .collect();
                    for env_reg in mount_envs {
                        let null_reg = self.next_reg();
                        self.current_block = pre_header;
                        self.emit(bridges::load_null(Reg::new(null_reg)));
                        let mut args: Vec<(BlockId, AnyReg)> =
                            vec![(pre_header, AnyReg::Ptr(Reg::new(null_reg)))];
                        if let (Some(step_n), Some(step_w_go)) = (fork_step_n, fork_step_w_go) {
                            args.push((step_n, AnyReg::Ptr(env_reg)));
                            args.push((step_w_go, AnyReg::Ptr(env_reg)));
                        } else {
                            args.push((end_of_body, AnyReg::Ptr(env_reg)));
                        }
                        let carrier_reg = self.next_reg();
                        let phi_instr = bridges::phi(RegKind::Ptr, carrier_reg, args);
                        let insert_at = self.blocks[header_block]
                            .instrs
                            .iter()
                            .take_while(|ins| matches!(ins.view(), Instr::Phi(_)))
                            .count();
                        self.blocks[header_block]
                            .instrs
                            .insert(insert_at, phi_instr);
                        self.collapse_env_entries(Reg::new(carrier_reg), &[env_reg]);
                        mount_carriers.push(Reg::new(carrier_reg));
                    }
                }

                for (var, phi_reg, _, pre_layout) in &phis {
                    let local = self.read_var(var)?;
                    let layout = pre_layout.join(local.layout);
                    let repr = repr_of(&local.ty);
                    self.repoint_var(var, repr.reg(*phi_reg), local.ty.clone(), layout)?;
                }

                self.current_block = exit_block;

                if !break_ctx.breaks.is_empty() || fork.is_some() {
                    let normal_pred = fork_header_n.unwrap_or(header_block);
                    for (i, (var, phi_reg, _, pre_layout)) in phis.iter().enumerate() {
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

                // Card F4 (J3 exit): the mount carriers join an exit
                // phi when breaks or the fork give the loop exit more
                // than one predecessor — the carrier (defined in the
                // header) dominates the normal path, and every
                // non-normal pred (a break edge, the fork's at-limit
                // exit, the reserve-fatal edge) feeds null (the
                // constant mints in that pred's tail): a break path's
                // mounted env rides in its record, whose own teardown
                // owns it, and the fatal edge pre-dates any mount.
                // Then the name-carried envs fold onto their post-loop
                // register (the exit phi, or the header phi the
                // repoint installed) — with every body mint already
                // folded into its carrier at its assignment, the phi
                // web's fold reaches the whole loop.
                if (!break_ctx.breaks.is_empty() || fork.is_some()) && !mount_carriers.is_empty() {
                    let normal_pred = fork_header_n.unwrap_or(header_block);
                    for carrier in &mount_carriers {
                        let mut args: Vec<(BlockId, AnyReg)> =
                            vec![(normal_pred, AnyReg::Ptr(*carrier))];
                        if let Some(step_w) = fork_step_w {
                            args.push((step_w, AnyReg::Ptr(*carrier)));
                        }
                        if let Some(fatal) = fork_fatal {
                            let null_reg = self.next_reg();
                            self.current_block = fatal;
                            self.emit(bridges::load_null(Reg::new(null_reg)));
                            args.push((fatal, AnyReg::Ptr(Reg::new(null_reg))));
                        }
                        for (brk_block, _) in &break_ctx.breaks {
                            let null_reg = self.next_reg();
                            self.current_block = *brk_block;
                            self.emit(bridges::load_null(Reg::new(null_reg)));
                            args.push((*brk_block, AnyReg::Ptr(Reg::new(null_reg))));
                        }
                        self.current_block = exit_block;
                        let exit_phi = self.next_reg();
                        self.emit(bridges::phi(RegKind::Ptr, exit_phi, args));
                        self.collapse_env_entries(Reg::new(exit_phi), &[*carrier]);
                    }
                }
                for (var, phi_reg, ..) in &phis {
                    if let Ok(local) = self.peek_var(var)
                        && let AnyReg::Ptr(post_reg) = local.reg
                    {
                        self.collapse_env_entries(post_reg, &[Reg::new(*phi_reg)]);
                    }
                }
                self.join_names.pop();
                self.loop_carriers.pop();

                if let (Some((_, plan)), Some(b_reg), Some(entry_reg)) =
                    (&plan, conv_bound_reg, guard_entry_reg)
                    && let Some(seals) = self.shape.seal_plans.get(&stmt.id())
                    // Card 78: the withheld loops (a closure body with
                    // a non-literal bound) mint no span stamp on the
                    // run lanes — the stamp rides the call-variant
                    // guard value and would regress the extent across
                    // calls. The reserve lane keeps its stamps (the
                    // catalogued reserve-stamp face and the span
                    // parks are untouched).
                    && !(self.surface.len_mode() == LenMode::Run
                        && self.shape.seal_withheld.contains(&stmt.id()))
                {
                    let final_reg = int_of(self.read_var_key(&plan.guard_key).reg)?;
                    for (base, sp) in seals {
                        let t_reg = ptr_of(self.read_var_key(base).reg)?;
                        let ext_reg = match sp.k + 1 - sp.step {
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

                if self.surface.len_mode() == LenMode::Run
                    && let Some(borders) = self.shape.border_seals.get(&stmt.id())
                    && let (Some((_, plan)), Some(b_reg), Some(entry_reg)) =
                        (&plan, conv_bound_reg, guard_entry_reg)
                {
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
                // Card P3e (oversight fix 3): the close's drain rides
                // ahead of the do block's exit frees — the housings must
                // not reach a deferred row first. take == true: the
                // close is the fall-through's last site out of this
                // scope; it fires the fall-through's copy and retires
                // the entry (the edges fired their own copies and kept
                // it).
                an.emit_detached_cell_frees_from(an.scopes.len() - 1, true, None);
                an.emit_scope_frees(
                    (stmt.id(), 0),
                    PointKey::ArmExit {
                        node: stmt.id(),
                        arm: ArmTag::DoBlock,
                    },
                )
            })?,
            Stmt::Print { exprs, .. } => {
                let mut operands = Vec::new();
                for e in exprs {
                    let TypedReg { reg: r, ty } = self.lower_expr(e, None)?;
                    operands.push((r.id(), ty));
                }
                let float_mode = match self.surface.float_render() {
                    crate::surface::FloatRender::Default => 0,
                    crate::surface::FloatRender::Lua54 => 1,
                    crate::surface::FloatRender::Luajit => 2,
                };
                self.emit(bridges::print(operands, float_mode));
                self.emit_stmt_temp_frees(stmt)?;
                // O3.5 Fix #2a (Card P3f): the enclosing statement's end
                // resolves the rematched return-edge deaths no binding
                // claimed — the print's operands may carry one
                // (`print(make_b(true).v)`), and the caller's last read
                // is the operand read above.
                self.resolve_unclaimed_return_deaths(stmt)?;
            }
            Stmt::Expr { expr, .. } => {
                self.lower_expr(expr, None)?;
                self.emit_stmt_temp_frees(stmt)?;
                // Card P3f: the expression statement's end resolves the
                // unclaimed rematched deaths the same way (see Print).
                self.resolve_unclaimed_return_deaths(stmt)?;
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
                // O5: the arbitrated exit-edge rows — the break
                // edge's frees ride the one map.
                let frees = self
                    .shape
                    .exit_edge_frees
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default();
                let scope_base = self.break_ctxs.last().expect("checked above").scope_base;
                // Card P3f: the deaths ride AHEAD of the edge's drains
                // and frees — a displaced row frees before any housing
                // can reach it first, a still-housed row no-ops into the
                // housing's own sweep, and the exit-site resolution
                // reloads a boxed carrier's slot while its box is still
                // live. The edge fires its OWN path's copy and KEEPS the
                // entry (the loop's fall-through close retires it; the
                // coverage skips without removal — each edge is its own
                // path).
                let cov = self.exit_covered_carriers(&frees, &PointKey::Before(stmt.id()));
                self.emit_keep_deaths_from(scope_base, &cov, None, None);
                // Card P3e (oversight fix 1): the scoped deferred-box
                // drain rides AHEAD of the break edge's frees — the
                // housings the edge frees must not reach a deferred row
                // first (a housed row dies with its housing; the
                // borrower's death would then hit a freed row). take ==
                // false: the edge fires ITS path's copy and KEEPS the
                // entry — the loop body's close fires the fall-through's
                // copy and retires the entry, so every path out of the
                // loop frees the row exactly once and no later site
                // re-fires it.
                self.emit_detached_cell_frees_from(scope_base, false, None);
                // Card F2+F3: the break edge's scoped env drain — the
                // envs the edge's path leaves behind (their drain
                // scopes sit at or below the loop's base and no escape
                // lifted them) free on THIS path. take == false: the
                // entry stays for the loop body's close, which fires
                // the fall-through's copy and retires it.
                self.emit_scoped_env_frees(scope_base, false);
                self.emit_frees(&frees, &PointKey::Before(stmt.id()))?;
                self.emit_stmt_temp_frees(stmt)?;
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
                let mut val_ty: Option<Ty> = None;
                let val_reg = if boundary {
                    match value {
                        None | Some(Expr::Nil { .. }) => {
                            let r = self.next_reg();
                            self.emit(bridges::load_null(Reg::new(r)));
                            AnyReg::Ptr(Reg::new(r))
                        }
                        Some(expr) => {
                            let TypedReg { reg, ty } = self.lower_expr(expr, None)?;
                            val_ty = Some(ty);
                            AnyReg::Ptr(ptr_of(reg)?)
                        }
                    }
                } else {
                    match value {
                        Some(expr) if !matches!(expr, Expr::Nil { .. }) => {
                            // Card F6b Stage 2b (the R3 return ABI): the
                            // flag arms the identifier route only for a
                            // DIRECT closure-typed value read — the
                            // capture-free fn word crosses, the env box
                            // never mints.
                            self.r3_return_word = self.current_compiled_fn.is_some()
                                && matches!(expr, Expr::Identifier { .. });
                            let lowered = self.lower_expr(expr, None);
                            self.r3_return_word = false;
                            let TypedReg { reg, ty } = lowered?;
                            val_ty = Some(ty);
                            reg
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
                self.return_ctxs.last_mut().unwrap().args.push((
                    self.current_block,
                    val_reg,
                    val_ty.clone().unwrap_or(Ty::Unknown(0)),
                ));
                // Card P2a: a Closure-typed return escapes its captured
                // carriers — the frame's DETACHED faces must not fire
                // on the rows the closure's env still reads. The
                // keep_deaths drop below is the O3.5 half of this
                // guard; the flag covers the planned-detached route.
                let escape_return =
                    matches!(val_ty, Some(Ty::Closure(_)) | Some(Ty::ClosureSet(_)));
                if escape_return && let Some(frame) = self.fn_frames.last_mut() {
                    frame.return_escape = true;
                }
                // O5: the arbitrated exit-edge rows — the keep lane
                // renders first (the escape skip, then the keeps),
                // the plain lane rides emit_frees.
                let (keep_frees, frees): (Vec<crate::shape::DoExitFree>, _) = self
                    .shape
                    .exit_edge_frees
                    .get(&stmt.id())
                    .cloned()
                    .unwrap_or_default()
                    .into_iter()
                    .partition(|f| f.keep_lane);
                let escape = match &val_reg {
                    crate::ir::AnyReg::Ptr(r) => Some(*r),
                    _ => None,
                };
                // Card F2+F3: a returned closure's env outlives this
                // frame — its drain stamp lifts to the caller's scope
                // (one below the frame's base) BEFORE this edge's
                // drains fire, so the env free rides the caller's own
                // exits instead of the callee's scope closes.
                if escape_return && let Some(ret_env) = escape {
                    let caller_scope = self
                        .fn_frames
                        .last()
                        .map(|f| f.base.saturating_sub(1))
                        .unwrap_or(0);
                    self.lift_env_drain_scope(ret_env, caller_scope);
                }
                // Card P3f: the escape_key half of the rematch — a boxed
                // borrower's `return b` loads a FRESH box slot at this
                // edge, so the RegId rematch against the store-time
                // register never fires; the binding's own death key
                // matches instead. The live Local rides along for the
                // co-housing scans below (their NAME-based half reads
                // it).
                let escape_binding = if escape.is_some() {
                    match value {
                        Some(Expr::Identifier { name, .. }) => {
                            self.peek_var(name).ok().map(|l| (name.clone(), l))
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let escape_key = escape_binding
                    .as_ref()
                    .map(|(name, l)| (l.scope_idx, name.clone(), l.binding_gen));
                // Card P2c: is the returned row ORPHANED at this edge —
                // kept only by the return's own escape keep, with no
                // facts-known co-owner keep on any edge row? The
                // rematched store-displace-keep death then owes the row
                // its single free with no other claimant left (the
                // compile-accepted language refuses a surviving second
                // housing: storing a foreign row into a local table is
                // the release-with-housing refusal, and moving a
                // borrower into an outer slot is the move refusal), so
                // the deferred statement-end free may be unconditional.
                // A co-housed row renders a facts keep on some edge row
                // and stays on the conditional detached free. The plain
                // lane's facts keeps are scanned here; the keep lane's
                // are detected at its emission below.
                let mut escape_facts_kept = false;
                if let Some(e) = escape {
                    let mut found = false;
                    for f in frees.iter() {
                        if f.detached {
                            continue;
                        }
                        let facts_keeps = self.resolve_keeps(&f.keeps)?;
                        // Card P3f: NAME-based half for BOXED borrowers —
                        // the resolved keeps' fresh box slot load never
                        // equals the escape register's RegId (see the
                        // keep lane's matching note).
                        found = found
                            || facts_keeps.iter().any(|k| k.id == e.id)
                            || escape_binding.as_ref().is_some_and(|(en, _)| {
                                f.keeps
                                    .iter()
                                    .any(|k| matches!(k, crate::shape::Keep::Name(n) if n == en))
                            });
                    }
                    escape_facts_kept = found;
                }
                let crossed_base = self.fn_frames.last().map(|f| f.base).unwrap_or(0);
                // O3.5 Fix #1: the edge's coverage is the PLANNED edge
                // frees (the keep lane and the plain lane) — a covered
                // carrier skips without removal.
                let mut cov = self.exit_covered_carriers(&keep_frees, &PointKey::Before(stmt.id()));
                cov.extend(self.exit_covered_carriers(&frees, &PointKey::Before(stmt.id())));
                // O3.5 Fix #4: the closure-escape guard — a returned
                // closure takes its captured carriers' rows along, so
                // their pending deaths drop (conservative: a
                // non-escaping closure of the same name loses its death
                // too; the residual is the catalogued A5/O6 leak class,
                // never a UAF). Card P3b: the match reads the death's
                // CARRIED walk depth — the declaring binding's walk
                // coordinate, the one `self.captured` is keyed in — not
                // the key's scope index (which is now the lowerer's
                // absolute scope coordinate and means something else).
                if matches!(val_ty, Some(Ty::Closure(_)) | Some(Ty::ClosureSet(_))) {
                    let escaped: Vec<(usize, String, u64)> = self
                        .keep_deaths
                        .iter()
                        .filter(|((_, name, _), death)| {
                            self.captured
                                .contains(&(death.decl_fn, death.walk_depth, name.clone()))
                        })
                        .map(|(k, _)| k.clone())
                        .collect();
                    for key in escaped {
                        // Card P2d: the dropped death still owes the row
                        // a free — the returned closure's register IS
                        // its minted env box, so the borrower box's
                        // content death defers onto the env's teardown
                        // lane and the exit paths emit the detached
                        // free (the A5/O6 residual's death, finally
                        // owned instead of dropped).
                        let carried = self
                            .keep_deaths
                            .get(&key)
                            .map(|death| (death.walk_depth, key.1.clone()));
                        if let Some(ret_env) = escape
                            && let Some((walk_depth, name)) = carried
                        {
                            // Card P3e: the pre-P3e deferrals keep the
                            // program-exit drain scope and the plain
                            // sequential emission.
                            self.defer_env_borrower_box(ret_env, walk_depth, &name, 0, false);
                        }
                        self.keep_deaths.remove(&key);
                    }
                    // Card P3e: the deferred boxes riding the returned
                    // closure's env escape with it — their deaths lift
                    // to the program exit (the closure outlives this
                    // frame; a later drain at this frame's scope would
                    // free a row the closure still reads). Card F2+F3:
                    // a plan whose box an earlier-tearing env still
                    // holds is consumed by THAT env's teardown (the
                    // scoped drain consumes pending plans of the boxes
                    // it removes), so the program-exit stamp here stays
                    // the conservative upper bound exactly as before.
                    // The dedup flag rides: escaped boxes can alias at
                    // the drain.
                    if let Some(ret_env) = escape {
                        let envs = self.reachable_env_regs(ret_env);
                        let lift: Vec<RegId> = self
                            .detached_cell_frees
                            .keys()
                            .copied()
                            .filter(|box_id| {
                                self.binding_cells.get(box_id).is_some_and(|holders| {
                                    holders.iter().any(|x| envs.iter().any(|e| e.id == x.id))
                                })
                            })
                            .collect();
                        for box_id in lift {
                            self.detached_cell_frees.entry(box_id).and_modify(|plan| {
                                plan.drain_scope = 0;
                                plan.dedup = true;
                            });
                        }
                    }
                }
                // O3b: the derived keeps' pending deaths on the return
                // edge — Card P3f: they ride AHEAD of the deferred-box
                // drains, the keep lane, and the plain frees (the
                // emit_root_frees order): a housed row's detached free
                // no-ops into the housing's own sweep, a displaced row
                // frees before any housing can reach it first, and the
                // exit-site resolution reloads a boxed carrier's slot
                // while its box is still live. O3.5 Fix #2a: an entry
                // whose register IS the returned register — or whose
                // binding key is the returned identifier's (Card P3f) —
                // rematches onto the frame's return channel instead of
                // firing (freeing it here would free the row before the
                // phi carried it — the measured A3/A7a faces).
                let rematched = self.emit_keep_deaths_from(crossed_base, &cov, escape, escape_key);
                // Card P3e (oversight fix 2): the scoped deferred-box
                // drain rides ahead of every edge free — the boxes whose
                // drain scope the return crosses free their detached
                // rows here (their envs drain after, so the boxes are
                // still live). take == false: the edge fires ITS path's
                // copy and KEEPS the entry — the body's close fires the
                // fall-through's copy and retires the entry before the
                // caller's sites lower, so the early-return path and the
                // fall-through path each free the row exactly once and
                // no caller-side site re-fires it. A Closure-typed
                // return skips the boxes riding the returned closure's
                // env — they escape with it, and the escape guard above
                // lifts their drain scopes to the program exit.
                if !boundary {
                    self.emit_detached_cell_frees_from(
                        crossed_base,
                        false,
                        if escape_return { escape } else { None },
                    );
                    // Card F2+F3: the return edge's scoped env drain —
                    // the frame's own still-dying envs free on THIS
                    // path (the escaped closure's lifted stamp sits
                    // below `crossed_base` and survives the edge).
                    // take == false: the entry stays for the body
                    // close, which fires the fall-through's copy and
                    // retires it.
                    self.emit_scoped_env_frees(crossed_base, false);
                    // Card F4: the frame's loop-carried env deaths —
                    // each edge frees the binding's PATH-LOCAL register
                    // (the dominating representative on this path: the
                    // early-return edge names the just-assigned mint,
                    // the post-loop edge names the carrier phi), so the
                    // env this path held dies here exactly once. The
                    // sweep at each rebind already took the DISPLACED
                    // envs down per trip; this is the survivor's own
                    // death. The list is edge-set-wide (fired without
                    // removal — every edge is its own path, and no root
                    // drain ever sees these entries).
                    let carrier_deaths = self
                        .fn_frames
                        .last()
                        .map(|f| f.carrier_deaths.clone())
                        .unwrap_or_default();
                    for (name, carrier) in &carrier_deaths {
                        let Ok(local) = self.peek_var(name) else {
                            continue;
                        };
                        let AnyReg::Ptr(live_reg) = local.reg else {
                            continue;
                        };
                        // Card F4 (audit 2, Bug 2): a returned carrier
                        // does NOT free here — the env escapes on this
                        // path, so the edge re-registers it onto the
                        // path-local value register at the caller's
                        // drain scope and queues it for the result
                        // phi's fold; a non-returned carrier dies
                        // through the CLASSIFIED path free (keeps for
                        // surviving envs / outer cells / deferred
                        // plans, poisoned content frees, detached
                        // previews — never a raw table_free over an
                        // env that holds or rides them).
                        let returned = match escape {
                            Some(ret) => {
                                ret.id == live_reg.id
                                    || self
                                        .env_closure_regs(ret)
                                        .iter()
                                        .any(|r| r.id == live_reg.id)
                            }
                            None => false,
                        };
                        if returned {
                            self.env_regs.retain(|e| e.reg.id != carrier.id);
                            let frame_caller = self
                                .fn_frames
                                .last()
                                .map(|f| f.base.saturating_sub(1))
                                .unwrap_or(0);
                            self.env_regs.push(ScopedEnv {
                                reg: live_reg,
                                drain_scope: frame_caller,
                            });
                            if let Some(ret) = escape {
                                self.returned_carrier_folds.push(ret);
                            }
                            continue;
                        }
                        self.emit_carrier_death_free(*carrier, live_reg, crossed_base);
                    }
                }
                if !keep_frees.is_empty() {
                    // Card P2e: the keep lane needs the captured
                    // carriers' content-row keeps too — a dying housing
                    // riding the keep lane sweeps its tree exactly like
                    // a plain-lane one, and the returned register alone
                    // (the closure env) does not name the captured rows.
                    let escape_keeps: Vec<Reg<Ptr>> =
                        if escape_return && keep_frees.iter().any(|f| !f.detached) {
                            self.closure_escape_keeps()
                        } else {
                            Vec::new()
                        };
                    for f in &keep_frees {
                        // O7: the by_site rows (the derived keep-temps
                        // bases) resolve through the site registers —
                        // an anonymous base has no carrier to read.
                        let table = if f.by_site {
                            let Some(&(reg, _)) = self.handles.site_regs.get(&f.site) else {
                                continue;
                            };
                            reg
                        } else {
                            let carrier = match &f.key {
                                Some(key) => self.read_var_key(key),
                                None => self.read_var(&f.carrier)?,
                            };
                            ptr_of(carrier.reg)?
                        };
                        if escape.is_some_and(|k| table.id == k.id) {
                            continue;
                        }
                        if f.detached {
                            // Card P2a: the escape flag's keep-lane half
                            // — a captured carrier's detached row rides
                            // out with the returned closure.
                            if escape_return && self.is_carrier_captured(&f.carrier) {
                                continue;
                            }
                            // Card P3f: the returned identifier's OWN
                            // detached row rides the return channel —
                            // the edge's detached free must not spend
                            // the row the caller is about to receive
                            // (the carried death or the receiving
                            // binding owns its free now; the
                            // `load through a released row` face).
                            if escape_binding
                                .as_ref()
                                .is_some_and(|(name, _)| name == &f.carrier)
                            {
                                continue;
                            }
                            if self.claim_block_free(table.id) {
                                self.emit(bridges::table_free_detached(table));
                            }
                            continue;
                        }
                        let facts_keeps = self.resolve_keeps(&f.keeps)?;
                        // Card P3f: the co-housing comparison must ALSO be
                        // NAME-based — resolving the entry's keeps mints a
                        // FRESH box slot load per call, so the RegId match
                        // alone can never see a BOXED borrower's facts
                        // keep (the same instance-identity trap the
                        // escape_key rematch fixed). A planned keep naming
                        // the returned binding means a surviving co-owner
                        // holds the row: the P2c downgrade stays exact.
                        escape_facts_kept |= escape
                            .is_some_and(|e| facts_keeps.iter().any(|k| k.id == e.id))
                            || escape_binding.as_ref().is_some_and(|(en, _)| {
                                f.keeps
                                    .iter()
                                    .any(|k| matches!(k, crate::shape::Keep::Name(n) if n == en))
                            });
                        let mut keeps: Vec<Reg<Ptr>> = escape.iter().copied().collect();
                        keeps.extend(facts_keeps);
                        if !escape_keeps.is_empty() {
                            keeps.extend(escape_keeps.iter().copied());
                            keeps.sort_unstable_by_key(|k| k.id);
                            keeps.dedup_by_key(|k| k.id);
                        }
                        if keeps.iter().any(|k| k.id == table.id) {
                            continue;
                        }
                        if !self.claim_block_free(table.id) {
                            continue;
                        }
                        if keeps.is_empty() {
                            self.emit(bridges::table_free(table));
                        } else {
                            self.emit(bridges::table_free_except(table, keeps));
                        }
                    }
                }
                // Card P2d: the deferred borrower-box content frees ride
                // ahead of the boundary edge's housings and env drain —
                // the boxes are still live here (their envs drain after),
                // and the detached contract no-ops a still-housed row. A
                // boundary return can never CARRY a closure (the dialect
                // refuses a Closure-typed host handoff), so no
                // escape-guard deferral from THIS edge can race it.
                if boundary {
                    self.emit_detached_cell_frees(false);
                }
                self.emit_frees(&frees, &PointKey::Before(stmt.id()))?;
                self.emit_stmt_temp_frees(stmt)?;
                self.null_moves_of(stmt)?;
                if boundary {
                    self.emit_return_path_drain();
                } else {
                    self.emit_crossed_cell_frees();
                }
                // Card P2c: the rematched entries carry their verdict's
                // orphan flag plus the displaced rows' origin sites. The
                // upgrade fires only when every origin site sits inside
                // a dying housing's cell tree on THIS edge (the store
                // the taken arm owns may not execute on the untaken
                // path — the origin's presence in the dying sweep is
                // what makes the orphan claim runtime-true), and no
                // edge row's facts keeps name the escape register (a
                // facts-known co-owner overrides back to the
                // conditional detached free). Card P3f: the tagging
                // stays AFTER the two lanes' emissions — the keep lane's
                // facts-keep detection is an EMISSION-time scan, and the
                // orphan downgrade must see both lanes' verdicts — while
                // the deaths themselves fired AHEAD of every free above.
                let edge_sites: BTreeSet<usize> = keep_frees
                    .iter()
                    .chain(frees.iter())
                    .filter(|f| !f.detached)
                    .map(|f| f.site)
                    .collect();
                let in_dying_sweep = |origin: &usize| -> bool {
                    let mut stack: Vec<usize> = edge_sites.iter().copied().collect();
                    let mut seen: BTreeSet<usize> = edge_sites.clone();
                    while let Some(site) = stack.pop() {
                        if site == *origin {
                            return true;
                        }
                        for child in self.shape.cell_children.get(&site).into_iter().flatten() {
                            if seen.insert(*child) {
                                stack.push(*child);
                            }
                        }
                    }
                    false
                };
                let tagged: Vec<CarriedDeath> = rematched
                    .into_iter()
                    .map(|(k, r, orphaned, allocs)| {
                        (
                            k,
                            r,
                            orphaned
                                && !allocs.is_empty()
                                && allocs.iter().all(|a| in_dying_sweep(&a.site_index()))
                                && !escape_facts_kept,
                            allocs,
                        )
                    })
                    .collect();
                if let Some(frame) = self.fn_frames.last_mut() {
                    // Card P3f: the rematch no longer retires the entry,
                    // so sibling `return b` edges each carry it —
                    // deduplicate by the ORIGINAL key (AND the orphan
                    // verdicts, UNION the displaced allocs) so the call
                    // site inserts ONE `$ret#` death.
                    for (k, r, orphaned, allocs) in tagged {
                        if let Some(existing) = frame
                            .return_deaths
                            .iter_mut()
                            .find(|(ek, _, _, _)| ek == &k)
                        {
                            existing.2 = existing.2 && orphaned;
                            existing.3.extend(allocs);
                        } else {
                            frame.return_deaths.push((k, r, orphaned, allocs));
                        }
                    }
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
                        // Card F6b Stage 2a: a DIVERGENT-HOME-JOIN name
                        // joins even though its fn-home register types
                        // Unknown (see the While side's note).
                        (self.holds_value(name)
                            || self
                                .shape
                                .divergent_home_joins
                                .contains_key(&(stmt.id(), (*name).clone())))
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

                // Card F4: the merge's join-carried names — closure
                // rebinds of any of them inside the arms fire the
                // pre-overwrite reclaim (the join's register carries
                // only the surviving env). Popped when the join has
                // lowered.
                self.join_names
                    .push(phi_order.iter().map(|(n, _)| n.clone()).collect());
                // Card F4 (audit 2, Bug 1): the arms' path-local
                // reclaim record — consumed (silently retired) when the
                // join has lowered.
                self.path_reclaimed.push(Vec::new());

                let snapshot = self.scopes.clone();
                // Card P3c: scope_shadowed rides scopes — restore the
                // pair together so the maps stay index-aligned.
                let snapshot_shadowed = self.scope_shadowed.clone();

                let then_envs_before: Vec<RegId> = self.env_regs.iter().map(|e| e.reg.id).collect();
                self.current_block = then_block;
                self.in_block(|an| {
                    for s in then_body {
                        an.lower_stmt(s)?;
                    }
                    // Card P3e (oversight fix 3): the arm's close drain
                    // rides ahead of the arm's exit frees (see the do
                    // block's close).
                    an.emit_detached_cell_frees_from(an.scopes.len() - 1, true, None);
                    an.emit_scope_frees(
                        (stmt.id(), 0),
                        PointKey::ArmExit {
                            node: stmt.id(),
                            arm: ArmTag::Then,
                        },
                    )
                })?;
                let then_end = self.current_block;
                // Card F4: the then arm's escaped envs — the mints the
                // arm's close did not drain (their escape lifts moved
                // their drain stamps out of the arm). These are the
                // registers the merge must carry dominators for.
                let then_escaped: Vec<ScopedEnv> = self
                    .env_regs
                    .iter()
                    .filter(|e| !then_envs_before.contains(&e.reg.id))
                    .copied()
                    .collect();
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
                self.scope_shadowed = snapshot_shadowed;
                let else_envs_before: Vec<RegId> = self.env_regs.iter().map(|e| e.reg.id).collect();
                self.current_block = else_block;
                self.in_block(|an| {
                    for s in else_body {
                        an.lower_stmt(s)?;
                    }
                    // Card P3e (oversight fix 3): the arm's close drain
                    // rides ahead of the arm's exit frees (see the do
                    // block's close).
                    an.emit_detached_cell_frees_from(an.scopes.len() - 1, true, None);
                    an.emit_scope_frees(
                        (stmt.id(), 1),
                        PointKey::ArmExit {
                            node: stmt.id(),
                            arm: ArmTag::Else,
                        },
                    )
                })?;
                let else_end = self.current_block;
                // Card F4: the else arm's escaped envs (see the then
                // arm's delta).
                let else_escaped: Vec<ScopedEnv> = self
                    .env_regs
                    .iter()
                    .filter(|e| !else_envs_before.contains(&e.reg.id))
                    .copied()
                    .collect();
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
                    // Card F6b Stage 2a: the fn-HOME flow's witness —
                    // the pre-construct value was an fn home (its
                    // register types Unknown), so the join's old-fn word
                    // mints from the witness and the joined type is the
                    // set. A value-flow join (both arms closure-typed)
                    // needs no witness.
                    let home_old = self
                        .shape
                        .divergent_home_joins
                        .get(&(stmt.id(), (*name).clone()))
                        .copied();
                    // Card F6b Stage 2a polish (Fix A): the witness
                    // overrides WHICHEVER arm's ty is non-closure — an
                    // else-only rebind (`if c then else f = fn2 end`)
                    // leaves the THEN arm's ty the fn home's Unknown, and
                    // a then-only override there would collapse the join
                    // to the else arm's fn (the then edge's pre fn is
                    // lost and the dispatch misselects).
                    let then_ty = match home_old {
                        Some(old)
                            if !matches!(then_regs[i].2, Ty::Closure(_) | Ty::ClosureSet(_)) =>
                        {
                            Ty::Closure(old)
                        }
                        _ => then_regs[i].2.clone(),
                    };
                    let else_ty = match home_old {
                        Some(old)
                            if !matches!(else_regs[i].2, Ty::Closure(_) | Ty::ClosureSet(_)) =>
                        {
                            Ty::Closure(old)
                        }
                        _ => else_regs[i].2.clone(),
                    };
                    let ty = join_phi_ty(&then_ty, &else_ty);
                    let join_is_fat = matches!(&ty, Ty::ClosureSet(_));
                    let joined = repr_of(&ty);
                    let layout = then_regs[i].3.join(else_regs[i].3);
                    self.emit(bridges::phi(
                        joined,
                        phi_reg,
                        vec![(then_end, then_regs[i].1), (else_end, else_regs[i].1)],
                    ));
                    self.update_var(name, joined.reg(phi_reg), ty, layout)?;
                    // Card F4 (J1): the env entries the joined inputs
                    // carry fold onto the merge phi — the joined
                    // register dominates the merge and every drain
                    // past it, exactly one arm's env exists at runtime
                    // (the phi holds it), and the runtime's null-safe
                    // free no-ops the paths where the join fed null.
                    // An input whose entry the pre-overwrite reclaim
                    // already retired folds as nothing: its table was
                    // freed on the overwriting arm's path, and on the
                    // other arm it now rides THIS phi.
                    let mut join_inputs: Vec<Reg<Ptr>> = Vec::new();
                    for r in [&then_regs[i].1, &else_regs[i].1] {
                        if let AnyReg::Ptr(p) = r {
                            join_inputs.push(*p);
                        }
                    }
                    self.collapse_env_entries(Reg::new(phi_reg), &join_inputs);
                    // Card F6b Stage 2a: the divergent join mints the
                    // fat value's fn word — one `fn-ptr` per arm tail
                    // and the companion phi beside the merge phi (the
                    // join block is still open, so the phi region stays
                    // contiguous). A mono join mints nothing.
                    if join_is_fat {
                        self.mint_fat_join(
                            phi_reg,
                            &[
                                (then_end, then_regs[i].1, then_ty),
                                (else_end, else_regs[i].1, else_ty),
                            ],
                            None,
                        );
                    }
                }
                // Card F4 (J2): the anonymous mounts — an arm-minted
                // env that escaped into a record literal rides no
                // name, so no merge phi carries it; its raw register
                // would not dominate any post-merge drain. A null-armed
                // phi per mount env carries it out (the null constant
                // mints in the opposite arm's tail — appending to a
                // closed block renders before its terminator, and a
                // bare null load has no ownership semantics). Envs an
                // open RETURN EDGE already carries are consumed too:
                // the result phi (J4's fold) is the dominating
                // representative for every path past the call, and a
                // second carriage on the join would dominate only the
                // join's path.
                let mut consumed: Vec<RegId> = Vec::new();
                for regs in [&then_regs, &else_regs] {
                    for r in regs.iter() {
                        if let AnyReg::Ptr(p) = &r.1 {
                            for reg in self.env_closure_regs(*p) {
                                consumed.push(reg.id);
                            }
                        }
                    }
                }
                for ctx in &self.return_ctxs {
                    for (_, reg, _) in &ctx.args {
                        if let AnyReg::Ptr(p) = reg {
                            for reg in self.env_closure_regs(*p) {
                                consumed.push(reg.id);
                            }
                        }
                    }
                }
                let then_mounts: Vec<Reg<Ptr>> = then_escaped
                    .iter()
                    .map(|e| e.reg)
                    .filter(|r| !consumed.contains(&r.id))
                    .collect();
                let else_mounts: Vec<Reg<Ptr>> = else_escaped
                    .iter()
                    .map(|e| e.reg)
                    .filter(|r| !consumed.contains(&r.id))
                    .collect();
                let mounts = then_mounts
                    .into_iter()
                    .map(|r| (r, then_end, else_end))
                    .chain(else_mounts.into_iter().map(|r| (r, else_end, then_end)));
                for (env_reg, from_end, other_end) in mounts {
                    let null_reg = self.next_reg();
                    self.current_block = other_end;
                    self.emit(bridges::load_null(Reg::new(null_reg)));
                    self.current_block = join_block;
                    let phi_reg = self.next_reg();
                    self.emit(bridges::phi(
                        RegKind::Ptr,
                        phi_reg,
                        vec![
                            (from_end, AnyReg::Ptr(env_reg)),
                            (other_end, AnyReg::Ptr(Reg::new(null_reg))),
                        ],
                    ));
                    self.collapse_env_entries(Reg::new(phi_reg), &[env_reg]);
                }
                // Card F4 (audit 2, Bug 1): both arms' path-local
                // reclaims have lowered — each displaced env's free
                // emitted on its own displacing path — so the recorded
                // entries retire silently. A survivor would double-free
                // at the root on the displacing path; a dropped entry
                // whose free never ran cannot exist (every reclaim
                // emits on its own path).
                if let Some(reclaimed) = self.path_reclaimed.pop() {
                    for reg in &reclaimed {
                        self.env_regs.retain(|e| e.reg.id != *reg);
                    }
                    // Card F4 (audit 2, e1 receipt): the retired envs'
                    // boxes leave `binding_cells` too — their deaths
                    // were emitted per-path by the reclaims, and a
                    // stale holder would hand the box to a root pass
                    // (the unheld sweep, or a holder-pruning drain) a
                    // SECOND time. A box a SURVIVING env shares keeps
                    // that association: only the retired holder prunes.
                    let retired: BTreeSet<RegId> = reclaimed.iter().copied().collect();
                    let mut orphaned: Vec<RegId> = Vec::new();
                    for (&cell, holders) in self.binding_cells.iter() {
                        if holders.iter().any(|h| retired.contains(&h.id))
                            && holders.iter().all(|h| retired.contains(&h.id))
                        {
                            orphaned.push(cell);
                        }
                    }
                    for cell in orphaned {
                        self.binding_cells.remove(&cell);
                    }
                    for holders in self.binding_cells.values_mut() {
                        holders.retain(|h| !retired.contains(&h.id));
                    }
                }
                self.join_names.pop();
            }
        }
        // O3.5 Fix #2a: the enclosing statement's end resolves the
        // rematched return-edge deaths no binding claimed — after the
        // caller's last read of the result, and after the statement's
        // own death hooks (a `return h()` chain's rematch has already
        // taken its entry, so the lookup misses there).
        self.resolve_unclaimed_return_deaths(stmt)?;
        Ok(())
    }
}
