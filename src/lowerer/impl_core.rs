use super::*;

impl<'a> IrLowerer<'a> {
    pub fn new(shape: &'a ShapeFacts, own_facts: &'a OwnFacts, surface: &'a Surface) -> Self {
        Self {
            blocks: vec![BasicBlock::new(0)],
            diagnostics: Vec::new(),
            current_block: 0,
            free_reg: 0,
            scopes: vec![BTreeMap::new()],
            reserves: Vec::new(),
            shape,
            own_facts,
            surface,
            cur_loc: None,
            handles: FreeHandles {
                site_regs: BTreeMap::new(),
            },
            ghost_keeps: BTreeMap::new(),
            cell_teardown_keeps: BTreeMap::new(),
            if_tag_regs: BTreeMap::new(),
            call_tag_regs: BTreeMap::new(),
            ctrl_depth: 0,
            return_ctxs: Vec::new(),
            break_ctxs: Vec::new(),
            instance_chain: Vec::new(),
            event_cursor: BTreeMap::new(),
            env_memos: Vec::new(),
            env_regs: Vec::new(),
            reg_len_policies: BTreeMap::new(),
            binding_cells: BTreeMap::new(),
            cell_contents: BTreeMap::new(),
            fn_frames: Vec::new(),
            captured: shape
                .fn_capture_depths
                .iter()
                .flat_map(|(f, depths)| {
                    let owners = shape.fn_capture_owners.get(f);
                    depths.iter().map(move |(n, &d)| {
                        let owner = owners.and_then(|m| m.get(n)).copied().flatten();
                        (owner, d, n.clone())
                    })
                })
                .collect(),
            scope_cells: vec![BTreeSet::new()],
            for_latches: BTreeMap::new(),
            scope_shadowed: vec![BTreeMap::new()],
            move_srcs: BTreeMap::new(),
            exit_cover_stash: BTreeSet::new(),
            block_freed: BTreeMap::new(),
            keep_deaths: BTreeMap::new(),
            detached_cell_frees: BTreeMap::new(),
            pending_return_deaths: Vec::new(),
            join_names: Vec::new(),
            loop_carriers: Vec::new(),
            path_reclaimed: Vec::new(),
            returned_carrier_folds: Vec::new(),
            joined_boxes: BTreeMap::new(),
            cur_stmt: None,
            current_compiled_fn: None,
            fat_fns: BTreeMap::new(),
            maybe_null_env_phis: BTreeSet::new(),
            r3_return_word: false,
            call_arg_nulled: BTreeSet::new(),
        }
    }

    fn free_dead_scope_cells(&mut self, cells: &BTreeSet<RegId>) {
        let dead: Vec<Reg<Ptr>> = cells
            .iter()
            .filter(|id| {
                self.binding_cells
                    .get(id)
                    .is_some_and(|holders| holders.is_empty())
                    && !self.detached_cell_frees.contains_key(*id)
            })
            .map(|&id| Reg::<Ptr>::new(id))
            .collect();
        for cell in dead {
            self.binding_cells.remove(&cell.id);
            self.free_cell_content(&cell);
            let keeps = self.cell_teardown_keeps_of(cell.id);
            if keeps.iter().any(|k| k.id == cell.id) {
                continue;
            }
            if keeps.is_empty() {
                self.emit(bridges::table_free(cell));
            } else {
                self.emit(bridges::table_free_except(cell, keeps));
            }
        }
    }

    fn free_cell_content(&mut self, cell: &Reg<Ptr>) {
        let Some((owner, depth, name, ty)) = self.cell_contents.get(&cell.id).cloned() else {
            return;
        };
        if !self
            .shape
            .poisoned_cell_frees
            .contains(&(owner, depth, name))
        {
            return;
        }
        let cell = self.rederive_box_load(cell.id);
        let idx = self.next_reg();
        self.emit(bridges::load_int(Reg::new(idx), 0));
        let row = self.next_reg();
        self.table_get(row, cell, TableKey::Int(Reg::new(idx)), &ty);
        self.emit(bridges::table_free(Reg::<Ptr>::new(row)));
    }

    fn cell_teardown_keeps_of(&mut self, cell: RegId) -> Vec<Reg<Ptr>> {
        let Some(mut keeps) = self.cell_teardown_keeps.remove(&cell) else {
            return Vec::new();
        };
        keeps.sort_unstable_by_key(|k| k.id);
        keeps.dedup_by_key(|k| k.id);
        keeps
    }

    pub(super) fn reachable_env_regs(&self, env: Reg<Ptr>) -> Vec<Reg<Ptr>> {
        if self.env_regs.iter().any(|e| e.reg.id == env.id) {
            return vec![env];
        }
        let mut found: Vec<Reg<Ptr>> = Vec::new();
        let mut seen: BTreeSet<RegId> = BTreeSet::new();
        let mut stack = vec![env.id];
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            if let Some(&src) = self.move_srcs.get(&id) {
                stack.push(src);
            }
            for block in &self.blocks {
                for instr in &block.instrs {
                    if let Instr::Phi(crate::ir::PhiRegs::Ptr { target, args }) = instr.view()
                        && target.id == id
                    {
                        for (_, input) in args {
                            if self.env_regs.iter().any(|e| e.reg.id == input.id) {
                                if !found.iter().any(|e| e.id == input.id) {
                                    found.push(*input);
                                }
                            } else {
                                stack.push(input.id);
                            }
                        }
                    }
                }
            }
        }
        found
    }

    pub(super) fn env_closure_regs(&self, reg: Reg<Ptr>) -> Vec<Reg<Ptr>> {
        let mut found: Vec<Reg<Ptr>> = Vec::new();
        let mut seen: BTreeSet<RegId> = BTreeSet::new();
        let mut stack = vec![reg];
        while let Some(next) = stack.pop() {
            if !seen.insert(next.id) {
                continue;
            }
            let carries = self.env_regs.iter().any(|e| e.reg.id == next.id);
            if carries {
                found.push(next);
                continue;
            }
            if let Some(&src) = self.move_srcs.get(&next.id) {
                stack.push(Reg::<Ptr>::new(src));
            }
            for block in &self.blocks {
                for instr in &block.instrs {
                    if let Instr::Phi(crate::ir::PhiRegs::Ptr { target, args }) = instr.view()
                        && target.id == next.id
                    {
                        for (_, input) in args {
                            stack.push(Reg::<Ptr>::new(input.id));
                        }
                    }
                }
            }
        }
        found
    }

    pub(super) fn collapse_env_entries(&mut self, joined: Reg<Ptr>, inputs: &[Reg<Ptr>]) {
        let mut fold: Vec<Reg<Ptr>> = Vec::new();
        for input in inputs {
            for reg in self.env_closure_regs(*input) {
                if !fold.iter().any(|f| f.id == reg.id) {
                    fold.push(reg);
                }
            }
        }
        if fold.is_empty() {
            return;
        }
        if inputs
            .iter()
            .any(|input| self.env_closure_regs(*input).is_empty())
        {
            self.maybe_null_env_phis.insert(joined.id);
        }
        let mut removed: Vec<ScopedEnv> = Vec::new();
        let mut joined_entry: Option<ScopedEnv> = None;
        let mut kept: Vec<ScopedEnv> = Vec::new();
        for e in self.env_regs.iter().copied() {
            if e.reg.id == joined.id {
                joined_entry = Some(e);
            } else if fold.iter().any(|f| f.id == e.reg.id) {
                removed.push(e);
            } else {
                kept.push(e);
            }
        }
        let mut min_scope = joined_entry.map(|e| e.drain_scope);
        if let Some(member_min) = removed.iter().map(|e| e.drain_scope).min() {
            min_scope = Some(match min_scope {
                Some(joined_scope) => joined_scope.min(member_min),
                None => member_min,
            });
        }
        self.env_regs = kept;
        if let Some(mut entry) = joined_entry {
            if let Some(scope) = min_scope {
                entry.drain_scope = scope;
            }
            self.env_regs.push(entry);
        } else if let Some(scope) = min_scope {
            self.env_regs.push(ScopedEnv {
                reg: joined,
                drain_scope: scope,
            });
        }
        let from: Vec<RegId> = fold.iter().map(|r| r.id).collect();
        self.rewrite_env_holders(&from, joined);
    }

    fn rewrite_env_holders(&mut self, from: &[RegId], to: Reg<Ptr>) {
        let mut rehomed: Vec<(RegId, Reg<Ptr>)> = Vec::new();
        for (&box_id, holders) in self.binding_cells.iter_mut() {
            if !holders.iter().any(|h| from.contains(&h.id)) {
                continue;
            }
            holders.retain(|h| !from.contains(&h.id));
            if !holders.iter().any(|h| h.id == to.id) {
                holders.push(to);
            }
            rehomed.push((box_id, to));
        }
        for (box_id, env) in rehomed {
            let face = self
                .cell_contents
                .get(&box_id)
                .map(|(_, _, name, _)| name.clone());
            self.joined_boxes.insert(box_id, (env, face));
        }
    }

    fn rederive_box_load(&mut self, box_id: RegId) -> Reg<Ptr> {
        let Some((env, face)) = self.joined_boxes.get(&box_id) else {
            return Reg::new(box_id);
        };
        let (env, face) = (*env, face.clone());
        let Some(face) = face else {
            return Reg::new(box_id);
        };
        let key = self.next_reg();
        self.emit(bridges::str_key_const(
            Reg::new(key),
            crate::abi::str_key_of_bytes(face.as_bytes()),
        ));
        let out = self.next_reg();
        self.emit(bridges::table_get::<Ptr>(
            Reg::new(out),
            env,
            TableKey::Str(Reg::new(key)),
        ));
        Reg::new(out)
    }

    pub(super) fn lift_env_drain_scope(&mut self, reg: Reg<Ptr>, target_scope: usize) {
        let reachable = self.reachable_env_regs(reg);
        for e in &mut self.env_regs {
            if reachable.iter().any(|r| r.id == e.reg.id) {
                e.drain_scope = e.drain_scope.min(target_scope);
            }
        }
    }

    pub(super) fn emit_scoped_env_frees(&mut self, drain_scope: usize, take: bool) {
        self.emit_scoped_env_frees_root(drain_scope, take, false)
    }

    pub(super) fn emit_scoped_env_frees_root(
        &mut self,
        drain_scope: usize,
        take: bool,
        root: bool,
    ) {
        let (dying, surviving): (Vec<ScopedEnv>, Vec<ScopedEnv>) = self
            .env_regs
            .iter()
            .copied()
            .partition(|e| e.drain_scope >= drain_scope);
        if dying.is_empty() {
            return;
        }
        self.drain_envs(dying, &surviving, drain_scope, take, root);
    }

    pub(super) fn emit_env_reclaim(&mut self, old: Reg<Ptr>, take: bool) {
        let closure = self.env_closure_regs(old);
        let mut dying: Vec<ScopedEnv> = Vec::new();
        let mut surviving: Vec<ScopedEnv> = Vec::new();
        for e in self.env_regs.iter().copied() {
            if closure.iter().any(|c| c.id == e.reg.id) {
                dying.push(e);
            } else {
                surviving.push(e);
            }
        }
        if dying.is_empty() {
            return;
        }
        if !take && let Some(slot) = self.path_reclaimed.last_mut() {
            for e in &dying {
                slot.push(e.reg.id);
            }
        }
        let drain_scope = self.scopes.len().saturating_sub(1);
        self.drain_envs(dying, &surviving, drain_scope, take, false);
    }

    pub(super) fn emit_carrier_sweep(&mut self, carrier: Reg<Ptr>, current: Reg<Ptr>) {
        let drain_scope = self.scopes.len().saturating_sub(1);
        let current_envs = self.env_closure_regs(current);
        let mut keeps: Vec<Reg<Ptr>> = Vec::new();
        for (&cell, holders) in &self.binding_cells {
            let held_by_current = holders
                .iter()
                .any(|h| current_envs.iter().any(|e| e.id == h.id));
            let outer_owned = self.scope_cells[..drain_scope]
                .iter()
                .any(|set| set.contains(&cell));
            let deferred = self
                .detached_cell_frees
                .get(&cell)
                .is_some_and(|p| p.dedup && p.drain_scope < drain_scope);
            if held_by_current || outer_owned || deferred {
                keeps.push(Reg::new(cell));
            }
        }
        keeps.sort_unstable_by_key(|k| k.id);
        keeps.dedup_by_key(|k| k.id);
        let mut face_rows: Vec<(String, bool)> = Vec::new();
        for (&cell, holders) in &self.binding_cells {
            if !holders.iter().any(|h| h.id == carrier.id) {
                continue;
            }
            let Some((owner, depth, face, _)) = self.cell_contents.get(&cell) else {
                continue;
            };
            let poisoned = self
                .shape
                .poisoned_cell_frees
                .contains(&(*owner, *depth, face.clone()));
            let planned = self.detached_cell_frees.contains_key(&cell);
            if poisoned || planned {
                face_rows.push((face.clone(), poisoned));
            }
        }
        for (face, poisoned) in face_rows {
            let key = self.next_reg();
            self.emit(bridges::str_key_const(
                Reg::new(key),
                crate::abi::str_key_of_bytes(face.as_bytes()),
            ));
            let box_reg = self.next_reg();
            self.emit(bridges::table_get::<Ptr>(
                Reg::new(box_reg),
                carrier,
                TableKey::Str(Reg::new(key)),
            ));
            let idx = self.next_reg();
            self.emit(bridges::load_int(Reg::new(idx), 0));
            let row = self.next_reg();
            self.emit(bridges::table_get::<Ptr>(
                Reg::new(row),
                Reg::new(box_reg),
                TableKey::Int(Reg::new(idx)),
            ));
            if poisoned {
                self.emit(bridges::table_free(Reg::new(row)));
            } else {
                self.emit(bridges::table_free_detached(Reg::new(row)));
            }
        }
        if keeps.is_empty() {
            self.emit(bridges::table_free(carrier));
        } else {
            self.emit(bridges::table_free_except(carrier, keeps));
        }
    }

    pub(super) fn emit_carrier_death_free(
        &mut self,
        classification: Reg<Ptr>,
        emit: Reg<Ptr>,
        base: usize,
    ) {
        let base_clamped = base.min(self.scope_cells.len());
        let mut keeps_raw: Vec<RegId> = Vec::new();
        let mut dying_cells: Vec<Reg<Ptr>> = Vec::new();
        let mut detached_previews: Vec<RegId> = Vec::new();
        let mut parked_keeps: Vec<Reg<Ptr>> = Vec::new();
        for (&cell, holders) in &self.binding_cells {
            if !holders.iter().any(|h| h.id == classification.id) {
                continue;
            }
            let by_surviving = holders.iter().any(|h| {
                h.id != classification.id && self.env_regs.iter().any(|e| e.reg.id == h.id)
            });
            let outer = self.scope_cells[..base_clamped]
                .iter()
                .any(|set| set.contains(&cell));
            let deferred = self
                .detached_cell_frees
                .get(&cell)
                .is_some_and(|p| p.dedup && p.drain_scope < base);
            if by_surviving || outer || deferred {
                keeps_raw.push(cell);
            } else {
                dying_cells.push(Reg::new(cell));
                if self
                    .detached_cell_frees
                    .get(&cell)
                    .is_some_and(|p| p.drain_scope < base)
                {
                    detached_previews.push(cell);
                }
                if let Some(parked) = self.cell_teardown_keeps.get(&cell) {
                    parked_keeps.extend(parked.iter().copied());
                }
            }
        }
        let mut keeps: Vec<Reg<Ptr>> = keeps_raw
            .iter()
            .map(|&id| self.rederive_box_load(id))
            .collect();
        keeps.extend(parked_keeps);
        dying_cells.sort_unstable_by_key(|c| std::cmp::Reverse(c.id));
        for cell in &dying_cells {
            self.free_cell_content(cell);
        }
        for cell in &detached_previews {
            let idx = self.next_reg();
            self.emit(bridges::load_int(Reg::new(idx), 0));
            let row = self.next_reg();
            let box_reg = self.rederive_box_load(*cell);
            self.emit(bridges::table_get::<Ptr>(
                Reg::new(row),
                box_reg,
                TableKey::Int(Reg::new(idx)),
            ));
            self.emit(bridges::table_free_detached(Reg::new(row)));
        }
        keeps.sort_unstable_by_key(|k| k.id);
        keeps.dedup_by_key(|k| k.id);
        if keeps.iter().any(|k| k.id == emit.id) {
            return;
        }
        if keeps.is_empty() {
            self.emit(bridges::table_free(emit));
        } else {
            self.emit(bridges::table_free_except(emit, keeps));
        }
    }

    fn drain_envs(
        &mut self,
        dying: Vec<ScopedEnv>,
        surviving: &[ScopedEnv],
        drain_scope: usize,
        take: bool,
        root: bool,
    ) {
        struct DyingEnvPlan {
            env: ScopedEnv,
            keeps_raw: Vec<RegId>,
            dying_cells: Vec<Reg<Ptr>>,
            held_cells: Vec<RegId>,
        }
        if take {
            self.env_regs = surviving.to_vec();
        }
        let mut classified: Vec<DyingEnvPlan> = Vec::with_capacity(dying.len());
        for (i, env) in dying.iter().enumerate() {
            let mut keeps_raw: Vec<RegId> = Vec::new();
            let mut dying_cells: Vec<Reg<Ptr>> = Vec::new();
            let mut held_cells: Vec<RegId> = Vec::new();
            for (&cell_id, holders) in self.binding_cells.iter() {
                let held_here = holders.iter().any(|h| h.id == env.reg.id);
                if !held_here {
                    continue;
                }
                held_cells.push(cell_id);
                let held_by_surviving_env = holders.iter().any(|h| {
                    surviving.iter().any(|s| s.reg.id == h.id)
                        || dying[i + 1..].iter().any(|later| later.reg.id == h.id)
                });
                let owned_by_live_outer_scope = self.scope_cells[..drain_scope]
                    .iter()
                    .any(|set| set.contains(&cell_id))
                    || (root
                        && self.scope_cells[drain_scope].contains(&cell_id)
                        && self.maybe_null_env_phis.contains(&env.reg.id));
                let deferred_to_outer_dedup = self
                    .detached_cell_frees
                    .get(&cell_id)
                    .is_some_and(|p| p.dedup && p.drain_scope < drain_scope);
                if held_by_surviving_env || owned_by_live_outer_scope || deferred_to_outer_dedup {
                    keeps_raw.push(cell_id);
                } else {
                    dying_cells.push(Reg::new(cell_id));
                }
            }
            classified.push(DyingEnvPlan {
                env: *env,
                keeps_raw,
                dying_cells,
                held_cells,
            });
        }
        let mut torn: Vec<(RegId, DrainPlan)> = Vec::new();
        for plan in &classified {
            for cell in &plan.dying_cells {
                if take {
                    if let Some(pending) = self.detached_cell_frees.remove(&cell.id) {
                        torn.push((cell.id, pending));
                    }
                } else if let Some(&pending) = self.detached_cell_frees.get(&cell.id)
                    && pending.drain_scope < drain_scope
                {
                    torn.push((cell.id, pending));
                }
            }
        }
        if !torn.is_empty() {
            torn.sort_by_key(|(id, _)| *id);
            let dedup = torn.len() >= 2 && torn.iter().any(|(_, plan)| plan.dedup);
            let mut rows: Vec<Reg<Ptr>> = Vec::new();
            for (box_id, _) in torn.into_iter().rev() {
                if !self.binding_cells.contains_key(&box_id) {
                    continue;
                }
                let Some((owner, depth, name, ty)) = self.cell_contents.get(&box_id).cloned()
                else {
                    continue;
                };
                if self
                    .shape
                    .poisoned_cell_frees
                    .contains(&(owner, depth, name.clone()))
                {
                    continue;
                }
                let idx = self.next_reg();
                self.emit(bridges::load_int(Reg::new(idx), 0));
                let row_reg = self.next_reg();
                let row = Reg::<Ptr>::new(row_reg);
                let box_reg = self.rederive_box_load(box_id);
                self.table_get(row_reg, box_reg, TableKey::Int(Reg::new(idx)), &ty);
                let prior_count = rows.len();
                rows.push(row);
                if prior_count == 0 || !dedup {
                    self.emit(bridges::table_free_detached(row));
                    continue;
                }
                let free_block = self.new_block();
                let cont = self.new_block();
                let mut j = 0;
                while j + 1 < prior_count {
                    let eq_reg = self.next_reg();
                    self.emit(bridges::eq(Reg::new(eq_reg), row, rows[j]));
                    let next = self.new_block();
                    self.terminate(Terminator::Branch {
                        cond: Reg::new(eq_reg),
                        true_block: cont,
                        false_block: next,
                    });
                    self.current_block = next;
                    j += 1;
                }
                let eq_reg = self.next_reg();
                self.emit(bridges::eq(Reg::new(eq_reg), row, rows[prior_count - 1]));
                self.terminate(Terminator::Branch {
                    cond: Reg::new(eq_reg),
                    true_block: cont,
                    false_block: free_block,
                });
                self.current_block = free_block;
                self.emit(bridges::table_free_detached(row));
                self.terminate(Terminator::Jump(cont));
                self.current_block = cont;
            }
        }
        for plan in classified {
            let DyingEnvPlan {
                env,
                keeps_raw,
                dying_cells,
                held_cells,
            } = plan;
            let mut keeps: Vec<Reg<Ptr>> = keeps_raw
                .iter()
                .map(|&id| self.rederive_box_load(id))
                .collect();
            for cell in &dying_cells {
                self.free_cell_content(cell);
            }
            for cell in &dying_cells {
                keeps.extend(self.cell_teardown_keeps_of(cell.id));
            }
            keeps.sort_unstable_by_key(|k| k.id);
            keeps.dedup_by_key(|k| k.id);
            if keeps.is_empty() {
                self.emit(bridges::table_free(env.reg));
            } else if keeps.iter().any(|k| k.id == env.reg.id) {
            } else {
                self.emit(bridges::table_free_except(env.reg, keeps));
            }
            if take {
                for cell_id in &held_cells {
                    if let Some(holders) = self.binding_cells.get_mut(cell_id) {
                        holders.retain(|h| h.id != env.reg.id);
                    }
                }
                for cell in &dying_cells {
                    self.binding_cells.remove(&cell.id);
                }
            }
        }
    }

    pub(super) fn defer_env_borrower_box(
        &mut self,
        env: Reg<Ptr>,
        depth: usize,
        name: &str,
        drain_scope: usize,
        dedup: bool,
    ) {
        let envs = self.reachable_env_regs(env);
        let boxes: Vec<RegId> = self
            .cell_contents
            .iter()
            .filter(|(box_id, (c_owner, c_depth, c_name, _))| {
                *c_depth == depth
                    && c_name == name
                    && !self.shape.poisoned_cell_frees.contains(&(
                        *c_owner,
                        *c_depth,
                        c_name.clone(),
                    ))
                    && self.binding_cells.get(box_id).is_some_and(|holders| {
                        holders.iter().any(|x| envs.iter().any(|e| e.id == x.id))
                    })
            })
            .map(|(box_id, _)| *box_id)
            .collect();
        for box_id in boxes {
            self.detached_cell_frees
                .entry(box_id)
                .and_modify(|plan| {
                    plan.drain_scope = plan.drain_scope.min(drain_scope);
                    plan.dedup = plan.dedup || dedup;
                })
                .or_insert(DrainPlan { drain_scope, dedup });
        }
    }

    pub(super) fn emit_detached_cell_frees(&mut self, take: bool) {
        self.emit_detached_cell_frees_from(0, take, None);
    }

    pub(super) fn emit_detached_cell_frees_from(
        &mut self,
        min_scope: usize,
        take: bool,
        skip_env: Option<Reg<Ptr>>,
    ) {
        let skip_envs = skip_env
            .map(|env| self.reachable_env_regs(env))
            .unwrap_or_default();
        let selected: Vec<(RegId, DrainPlan)> = self
            .detached_cell_frees
            .iter()
            .filter(|(box_id, plan)| {
                plan.drain_scope >= min_scope
                    && self.binding_cells.contains_key(box_id)
                    && !skip_envs.iter().any(|e| {
                        self.binding_cells
                            .get(box_id)
                            .is_some_and(|holders| holders.iter().any(|x| x.id == e.id))
                    })
            })
            .map(|(box_id, plan)| (*box_id, *plan))
            .collect();
        if take {
            for (box_id, _) in &selected {
                self.detached_cell_frees.remove(box_id);
            }
        }
        let dedup = selected.len() >= 2 && selected.iter().any(|(_, plan)| plan.dedup);
        let mut rows: Vec<Reg<Ptr>> = Vec::new();
        for (box_id, _) in selected.into_iter().rev() {
            if !self.binding_cells.contains_key(&box_id) {
                continue;
            }
            let Some((owner, depth, name, ty)) = self.cell_contents.get(&box_id).cloned() else {
                continue;
            };
            if self
                .shape
                .poisoned_cell_frees
                .contains(&(owner, depth, name.clone()))
            {
                continue;
            }
            let idx = self.next_reg();
            self.emit(bridges::load_int(Reg::new(idx), 0));
            let row_reg = self.next_reg();
            let row = Reg::<Ptr>::new(row_reg);
            let box_reg = self.rederive_box_load(box_id);
            self.table_get(row_reg, box_reg, TableKey::Int(Reg::new(idx)), &ty);
            let prior_count = rows.len();
            rows.push(row);
            if prior_count == 0 || !dedup {
                self.emit(bridges::table_free_detached(row));
                continue;
            }
            let free_block = self.new_block();
            let cont = self.new_block();
            let mut j = 0;
            while j + 1 < prior_count {
                let eq_reg = self.next_reg();
                self.emit(bridges::eq(Reg::new(eq_reg), row, rows[j]));
                let next = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: Reg::new(eq_reg),
                    true_block: cont,
                    false_block: next,
                });
                self.current_block = next;
                j += 1;
            }
            let eq_reg = self.next_reg();
            self.emit(bridges::eq(Reg::new(eq_reg), row, rows[prior_count - 1]));
            self.terminate(Terminator::Branch {
                cond: Reg::new(eq_reg),
                true_block: cont,
                false_block: free_block,
            });
            self.current_block = free_block;
            self.emit(bridges::table_free_detached(row));
            self.terminate(Terminator::Jump(cont));
            self.current_block = cont;
        }
    }

    pub(super) fn emit_return_path_drain(&mut self) {
        self.emit_scoped_env_frees(0, false);
        let envs: Vec<Reg<Ptr>> = self.env_regs.iter().map(|e| e.reg).collect();
        let orphans: Vec<Reg<Ptr>> = self
            .binding_cells
            .iter()
            .filter(|(_, holders)| {
                holders.is_empty() || holders.iter().all(|h| !envs.iter().any(|e| e.id == h.id))
            })
            .map(|(&id, _)| Reg::<Ptr>::new(id))
            .collect();
        for cell in orphans {
            self.free_cell_content(&cell);
            let keeps = self.cell_teardown_keeps_of(cell.id);
            if keeps.iter().any(|k| k.id == cell.id) {
                continue;
            }
            if keeps.is_empty() {
                self.emit(bridges::table_free(cell));
            } else {
                self.emit(bridges::table_free_except(cell, keeps));
            }
        }
    }

    pub(super) fn emit_crossed_cell_frees(&mut self) {
        let base = self.fn_frames.last().map(|f| f.base).unwrap_or(0);
        self.emit_cell_frees_from(base);
    }

    pub(super) fn emit_break_edge_cell_frees(&mut self, base: usize) {
        self.emit_cell_frees_from(base);
    }

    fn emit_cell_frees_from(&mut self, base: usize) {
        let crossed: Vec<RegId> = self.scope_cells[base..]
            .iter()
            .flat_map(|set| set.iter().copied())
            .collect();
        for cell_id in crossed {
            let held_live = self.binding_cells.get(&cell_id).is_some_and(|holders| {
                holders
                    .iter()
                    .any(|h| self.env_regs.iter().any(|e| e.reg.id == h.id))
            });
            let deferred_outer = self
                .detached_cell_frees
                .get(&cell_id)
                .is_some_and(|p| p.dedup && p.drain_scope < base);
            if !held_live && !deferred_outer {
                let cell = Reg::<Ptr>::new(cell_id);
                self.free_cell_content(&cell);
                let keeps = self.cell_teardown_keeps_of(cell_id);
                if keeps.iter().any(|k| k.id == cell.id) {
                    continue;
                }
                if keeps.is_empty() {
                    self.emit(bridges::table_free(cell));
                } else {
                    self.emit(bridges::table_free_except(cell, keeps));
                }
            }
        }
    }

    pub(super) fn cur_walk_depth(&self) -> usize {
        match self.fn_frames.last() {
            Some(frame) => frame.walk_depth + (self.scopes.len() - 1 - frame.base),
            None => self.scopes.len() - 1,
        }
    }

    pub(super) fn new_block(&mut self) -> BlockId {
        let id = self.blocks.len();
        self.blocks.push(BasicBlock::new(id));
        id
    }

    pub(super) fn current_fn_node(&self) -> Option<NodeId> {
        self.instance_chain
            .last()
            .and_then(|id| self.shape.instances.get(id))
            .and_then(|info| info.fn_node)
    }

    pub(super) fn is_carrier_captured(&self, carrier: &str) -> bool {
        self.peek_var(carrier).ok().is_some_and(|l| {
            self.captured
                .contains(&(l.decl_fn, l.decl_depth, carrier.to_string()))
        })
    }

    pub(super) fn next_reg(&mut self) -> RegId {
        let r = self.free_reg;
        self.free_reg += 1;
        r
    }

    pub(super) fn emit(&mut self, instr: Instruction) {
        let block = &mut self.blocks[self.current_block];
        block.locs.push(self.cur_loc);
        block.instrs.push(instr);
    }

    pub(super) fn claim_block_free(&mut self, reg: RegId) -> bool {
        self.block_freed
            .entry(self.current_block)
            .or_default()
            .insert(reg)
    }

    pub(super) fn terminate(&mut self, term: Terminator) {
        let block = &mut self.blocks[self.current_block];
        block.term_loc = self.cur_loc;
        block.terminator = Some(term);
    }

    pub(super) fn push_dbg_bind(&mut self, name: &str, reg: AnyReg, param: Option<u32>) {
        let after = self.blocks[self.current_block].instrs.len().checked_sub(1);
        if let Some(after) = after {
            self.blocks[self.current_block].dbg_values.push(DbgBind {
                after,
                name: name.to_string(),
                reg: reg.id(),
                kind: reg.kind(),
                loc: self.cur_loc,
                param,
            });
        }
    }

    pub(super) fn in_block<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.scopes.push(BTreeMap::new());
        self.scope_shadowed.push(BTreeMap::new());
        self.scope_cells.push(BTreeSet::new());
        self.ctrl_depth += 1;
        let r = f(self);
        self.ctrl_depth -= 1;
        let cells = self.scope_cells.pop().expect("index-aligned");
        let cov = std::mem::take(&mut self.exit_cover_stash);
        self.emit_keep_deaths_at(self.scopes.len() - 1, &cov);
        self.emit_detached_cell_frees_from(self.scopes.len() - 1, true, None);
        self.emit_scoped_env_frees(self.scopes.len() - 1, true);
        self.free_dead_scope_cells(&cells);
        self.scope_shadowed.pop().expect("index-aligned");
        self.scopes.pop();
        r
    }

    pub(super) fn at_depth<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.ctrl_depth += 1;
        let r = f(self);
        self.ctrl_depth -= 1;
        r
    }

    pub(super) fn in_do<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.scopes.push(BTreeMap::new());
        self.scope_shadowed.push(BTreeMap::new());
        self.scope_cells.push(BTreeSet::new());
        let r = f(self);
        let cells = self.scope_cells.pop().expect("index-aligned");
        let cov = std::mem::take(&mut self.exit_cover_stash);
        self.emit_keep_deaths_at(self.scopes.len() - 1, &cov);
        self.emit_detached_cell_frees_from(self.scopes.len() - 1, true, None);
        self.emit_scoped_env_frees(self.scopes.len() - 1, true);
        self.free_dead_scope_cells(&cells);
        self.scope_shadowed.pop().expect("index-aligned");
        self.scopes.pop();
        r
    }

    pub(super) fn current_instance(&self) -> InstanceId {
        self.instance_chain
            .last()
            .copied()
            .unwrap_or(InstanceId::ROOT)
    }

    fn suppressed_key_of(&self, carrier: &str) -> Option<BindingKey> {
        let local = self.peek_var(carrier).ok()?;
        Some(BindingKey {
            depth: local.decl_depth,
            name: carrier.into(),
            generation: local.binding_gen,
        })
    }

    pub(super) fn is_suppressed_exit(&self, pt: &PointKey, carrier: &str) -> bool {
        let Some(key) = self.suppressed_key_of(carrier) else {
            return false;
        };
        self.own_facts
            .suppressed_exit_frees
            .get(&self.current_instance())
            .and_then(|m| m.get(pt))
            .is_some_and(|keys| keys.contains(&key))
    }

    pub(super) fn is_suppressed_rebind(&self, stmt: NodeId, carrier: &str) -> bool {
        let Some(key) = self.suppressed_key_of(carrier) else {
            return false;
        };
        self.own_facts
            .suppressed_rebind_releases
            .get(&self.current_instance())
            .and_then(|m| m.get(&stmt))
            .is_some_and(|keys| keys.contains(&key))
    }

    pub(super) fn emit_scope_frees(
        &mut self,
        key: (NodeId, u8),
        pt: PointKey,
    ) -> Result<(), LowerError> {
        let frees = self
            .shape
            .do_exit_frees
            .get(&key)
            .cloned()
            .unwrap_or_default();
        let cov = self.exit_covered_carriers(&frees, &pt);
        self.exit_cover_stash = cov.clone();
        self.emit_keep_deaths_at(self.scopes.len() - 1, &cov);
        self.emit_frees(&frees, &pt)?;
        if let Some(arms) = self.shape.arm_do_exit_frees.get(&key) {
            for e in arms {
                if self.is_suppressed_exit(&pt, &e.carrier) {
                    continue;
                }
                self.emit_arm_free(e)?;
            }
        }
        Ok(())
    }

    pub(super) fn resolve_keeps(&mut self, keeps: &[Keep]) -> Result<Vec<Reg<Ptr>>, LowerError> {
        let mut regs = Vec::new();
        for k in keeps {
            match k {
                Keep::Name(n) => {
                    let local = match self.read_var(n) {
                        Ok(local) => local,
                        Err(e) => {
                            if self.current_compiled_fn.is_some() {
                                return Err(LowerError(Diagnostic::lifetime(format!(
                                    "a compiled fn's keep names '{}' outside its \
                                     frame — the row's borrower lives in the \
                                     caller's scopes, and the cross-frame keep \
                                     needs the interprocedural ownership \
                                     summaries (F7)",
                                    n
                                ))));
                            }
                            return Err(e);
                        }
                    };
                    let reg = ptr_of(local.reg).expect(
                        "a borrower planned as a keep holds a non-pointer \
                         register — the analyzer plans keeps only over \
                         pointer-carrying names",
                    );
                    regs.push(reg);
                }
                Keep::Ghost(g) => {
                    let &r = self.ghost_keeps.get(g).expect(
                        "a housed row's keep register was never captured — \
                         the analyzer captures every housed row's ghost \
                         keep at mint time",
                    );
                    regs.push(r);
                }
            }
        }
        regs.sort_unstable_by_key(|r| r.id);
        regs.dedup_by_key(|r| r.id);
        Ok(regs)
    }

    pub(super) fn compiled_keep_verdicts(&self, borrowers: &[(usize, String)]) -> Vec<KeepVerdict> {
        // the plan's depths are body-relative (the probe's seed scope is
        // the body's root); the lowerer's stack adds the isolation base
        // scope plus the fn frame's own root, so shift by the frame's base
        let base = self.fn_frames.last().map(|f| f.base).unwrap_or(0);
        borrowers
            .iter()
            .map(|(depth, n)| {
                let local = self
                    .scopes
                    .get(base + depth)
                    .and_then(|s| s.get(n))
                    .cloned()
                    .unwrap_or_else(|| {
                        panic!(
                            "a compiled keep's borrower '{n}' at body depth {depth} is \
                             out of scope — the probe's pruning and the \
                             lowerer's scopes must agree (a structural \
                             desync, not a program error)"
                        )
                    });
                KeepVerdict {
                    key: BindingKey {
                        depth: local.decl_depth,
                        name: n.clone().into(),
                        generation: local.binding_gen,
                    },
                    shape: if local.cell.is_some() {
                        KeepShape::Slot
                    } else {
                        KeepShape::Name(n.clone())
                    },
                    orphaned: false,
                    displaced_allocs: BTreeSet::new(),
                }
            })
            .collect()
    }

    /// the caller-borrower plan's verdicts (F7 Stage 2b-1): the gate
    /// mints ROOT-caller sites only (checking_compiled is None at mint
    /// — Bug 4's alignment lock), and at the root extent the walk depth
    /// and the lowerer's scope index coincide 0-based at the boundary
    /// scope — the same alignment the W7' plans already rely on in
    /// production. A frame here would mean a plan resolved inside a
    /// compiled body: a structural desync.
    pub(super) fn compiled_call_keep_verdicts(
        &self,
        borrowers: &[(usize, String)],
    ) -> Vec<KeepVerdict> {
        assert!(
            self.fn_frames.is_empty(),
            "a caller-borrower plan resolved inside a compiled frame — the \
             gate mints root-caller sites only (a structural desync, not a \
             program error)"
        );
        borrowers
            .iter()
            .map(|(depth, n)| {
                let local = self
                    .scopes
                    .get(*depth)
                    .and_then(|s| s.get(n))
                    .cloned()
                    .unwrap_or_else(|| {
                        panic!(
                            "a caller-borrower plan's binding '{n}' at walk depth \
                             {depth} is out of scope — the walk's live set and \
                             the lowerer's scopes must agree at the call site \
                             (a structural desync, not a program error)"
                        )
                    });
                KeepVerdict {
                    key: BindingKey {
                        depth: local.decl_depth,
                        name: n.clone().into(),
                        generation: local.binding_gen,
                    },
                    shape: if local.cell.is_some() {
                        KeepShape::Slot
                    } else {
                        KeepShape::Name(n.clone())
                    },
                    orphaned: false,
                    displaced_allocs: BTreeSet::new(),
                }
            })
            .collect()
    }

    /// the addr-taken hardening (F7 Stage 2b-1): a fn whose symbol
    /// escapes as an address must never have gained hidden borrower
    /// arguments — an addr_taken miss at the fold would otherwise become
    /// silent ABI UB (the indirect caller passes no tail)
    pub(super) fn assert_no_hidden_arity(&self, node: NodeId, face: &str) {
        assert!(
            self.shape.fn_hidden_arity.get(&node).copied().unwrap_or(0) == 0,
            "the hidden-arg ABI: fn {} gained hidden borrower args but its \
             symbol escapes via {face} — the fold's addr_taken scan missed \
             it (a structural desync, not a program error)",
            node.raw()
        );
    }

    pub(super) fn resolve_own_keeps(
        &mut self,
        verdicts: &[KeepVerdict],
    ) -> Result<Vec<Reg<Ptr>>, LowerError> {
        let mut locals: Vec<Local> = Vec::with_capacity(verdicts.len());
        let mut cache: BTreeMap<crate::shape::BindingKey, Local> = BTreeMap::new();
        for verdict in verdicts {
            if let Some(local) = cache.get(&verdict.key) {
                locals.push(local.clone());
                continue;
            }
            let local = self.read_var_key(&verdict.key);
            cache.insert(verdict.key.clone(), local.clone());
            locals.push(local);
        }
        let min_scope = locals.iter().map(|l| l.scope_idx).min().unwrap_or(0);
        let mut regs = Vec::new();
        for (verdict, local) in verdicts.iter().zip(locals.iter()) {
            let reg = ptr_of(local.reg).expect(
                "a borrower planned as a keep holds a non-pointer \
                 register — the keep derivation plans keeps only over \
                 pointer-carrying bindings",
            );
            match &verdict.shape {
                KeepShape::Name(_) => {
                    self.register_keep_death(
                        verdict.key.name.to_string(),
                        local,
                        reg,
                        verdict.orphaned,
                        verdict.displaced_allocs.clone(),
                    );
                    regs.push(reg);
                }
                KeepShape::Slot => {
                    if !local.cell_owns {
                        self.register_keep_death(
                            verdict.key.name.to_string(),
                            local,
                            reg,
                            verdict.orphaned,
                            verdict.displaced_allocs.clone(),
                        );
                    }
                    regs.push(reg);
                }
                KeepShape::EnvFace { face } => {
                    let env = reg;
                    let key_reg = self.next_reg();
                    self.emit(bridges::str_key_const(
                        Reg::new(key_reg),
                        crate::abi::str_key_of_bytes(face.name.as_bytes()),
                    ));
                    let cell_reg = self.next_reg();
                    let cell = Reg::<Ptr>::new(cell_reg);
                    self.emit(bridges::table_get::<Ptr>(
                        cell,
                        env,
                        TableKey::Str(Reg::new(key_reg)),
                    ));
                    let idx = self.next_reg();
                    self.emit(bridges::load_int(Reg::new(idx), 0));
                    let row_reg = self.next_reg();
                    let row = Reg::<Ptr>::new(row_reg);
                    self.emit(bridges::table_get::<Ptr>(
                        row,
                        cell,
                        TableKey::Int(Reg::new(idx)),
                    ));
                    regs.push(row);
                    self.defer_env_borrower_box(
                        env,
                        face.depth,
                        face.name.as_ref(),
                        min_scope,
                        true,
                    );
                }
            }
        }
        regs.sort_unstable_by_key(|r| r.id);
        regs.dedup_by_key(|r| r.id);
        Ok(regs)
    }

    fn register_keep_death(
        &mut self,
        name: String,
        local: &Local,
        reg: Reg<Ptr>,
        orphaned: bool,
        displaced_allocs: BTreeSet<AllocId>,
    ) {
        if name.starts_with("tuple$") {
            return;
        }
        if let Some(env_reg) = local.env_origin {
            if !local.cell_owns {
                self.defer_env_borrower_box(env_reg, local.decl_depth, &name, 0, false);
            }
            return;
        }
        self.keep_deaths.insert(
            (local.scope_idx, name, local.binding_gen),
            PendingDeath {
                reg,
                decl_fn: local.decl_fn,
                walk_depth: local.decl_depth,
                orphaned,
                displaced_allocs,
            },
        );
    }

    fn exit_entry_covers(&self, f: &DoExitFree, pt: &PointKey) -> bool {
        let Ok(carrier) = self.peek_var(&f.carrier) else {
            return false;
        };
        if matches!(carrier.ty, Ty::Closure(_) | Ty::ClosureSet(_)) {
            return false;
        }
        if self.is_suppressed_exit(pt, &f.carrier) {
            return false;
        }
        if carrier.cell.is_some() {
            if carrier.cell_owns || !matches!(carrier.ty, Ty::Tbl(_)) {
                return false;
            }
            if let Some(owner) = self.shape.site_names.get(&f.site)
                && owner != &f.carrier
            {
                return false;
            }
        }
        true
    }

    pub(super) fn exit_covered_carriers(
        &self,
        frees: &[DoExitFree],
        pt: &PointKey,
    ) -> BTreeSet<String> {
        frees
            .iter()
            .filter(|f| self.exit_entry_covers(f, pt))
            .map(|f| f.carrier.clone())
            .collect()
    }

    fn lookup_live_local(&self, key: &(usize, String, u64)) -> Option<&Local> {
        self.scopes
            .get(key.0)
            .and_then(|s| s.get(&key.1))
            .and_then(|local| {
                (local.scope_idx == key.0 && local.binding_gen == key.2).then_some(local)
            })
    }

    fn death_order_key(&self, key: &(usize, String, u64), death: &PendingDeath) -> (usize, RegId) {
        let reg = match self.lookup_live_local(key) {
            Some(local) => {
                if let Some(box_reg) = local.cell {
                    box_reg.id
                } else if let Ok(r) = ptr_of(local.reg) {
                    r.id
                } else {
                    death.reg.id
                }
            }
            None => death.reg.id,
        };
        (key.0, reg)
    }

    fn resolve_death_reg_at_exit(
        &mut self,
        key: &(usize, String, u64),
        death: &PendingDeath,
    ) -> Reg<Ptr> {
        if let Some(local) = self.lookup_live_local(key).cloned() {
            if let Some(box_reg) = local.cell {
                let box_reg = self.rederive_box_load(box_reg.id);
                let idx = self.next_reg();
                self.emit(bridges::load_int(Reg::new(idx), 0));
                let row_reg = self.next_reg();
                let row = Reg::<Ptr>::new(row_reg);
                self.emit(bridges::table_get::<Ptr>(
                    row,
                    box_reg,
                    TableKey::Int(Reg::new(idx)),
                ));
                return row;
            }
            if let Ok(r) = ptr_of(local.reg) {
                return r;
            }
        }
        Reg::new(death.reg.id)
    }

    fn emit_keep_death_at_exit(
        &mut self,
        key: (usize, String, u64),
        covered: &BTreeSet<String>,
        owning_exit: bool,
    ) {
        if let Ok(local) = self.peek_var(&key.1)
            && local.scope_idx == key.0
            && local.binding_gen == key.2
        {
            let box_owned = local.cell.is_some()
                && (local.cell_owns
                    || self.shape.poisoned_cell_frees.contains(&(
                        local.decl_fn,
                        local.decl_depth,
                        key.1.clone(),
                    )));
            if covered.contains(&key.1) || box_owned {
                if owning_exit {
                    self.keep_deaths.remove(&key);
                }
                return;
            }
        }
        debug_assert!(
            !self.peek_var(&key.1).is_ok_and(|l| {
                l.scope_idx == key.0 && l.binding_gen == key.2 && covered.contains(&key.1)
            }),
            "a pending death fired on a carrier a same-exit legacy free also frees"
        );
        let death = if owning_exit {
            self.keep_deaths.remove(&key)
        } else {
            self.keep_deaths.get(&key).cloned()
        };
        if let Some(death) = death {
            let row = self.resolve_death_reg_at_exit(&key, &death);
            if !self.claim_block_free(row.id) {
                return;
            }
            self.emit(bridges::table_free_detached(row));
        }
    }

    pub(super) fn emit_keep_deaths_at(&mut self, scope: usize, covered: &BTreeSet<String>) {
        let mut keys: Vec<(usize, String, u64)> = self
            .keep_deaths
            .range((scope, String::new(), 0)..)
            .take_while(|((depth, _, _), _)| *depth == scope)
            .map(|(k, _)| k.clone())
            .collect();
        keys.sort_by(|a, b| {
            let ord_a = self.keep_deaths.get(a).map(|d| self.death_order_key(a, d));
            let ord_b = self.keep_deaths.get(b).map(|d| self.death_order_key(b, d));
            ord_b.cmp(&ord_a).then_with(|| b.cmp(a))
        });
        for key in keys {
            self.emit_keep_death_at_exit(key, covered, true);
        }
    }

    pub(super) fn emit_keep_deaths_from(
        &mut self,
        base: usize,
        covered: &BTreeSet<String>,
        escape: Option<Reg<Ptr>>,
        escape_key: Option<(usize, String, u64)>,
    ) -> Vec<CarriedDeath> {
        let mut keys: Vec<(usize, String, u64)> = self
            .keep_deaths
            .range((base, String::new(), 0)..)
            .map(|(k, _)| k.clone())
            .collect();
        keys.sort_by(|a, b| {
            let ord_a = self.keep_deaths.get(a).map(|d| self.death_order_key(a, d));
            let ord_b = self.keep_deaths.get(b).map(|d| self.death_order_key(b, d));
            ord_b.cmp(&ord_a).then_with(|| b.cmp(a))
        });
        let mut rematched: Vec<CarriedDeath> = Vec::new();
        for key in keys {
            if let Some(escape) = escape
                && self.keep_deaths.get(&key).is_some_and(|death| {
                    death.reg.id == escape.id || escape_key.as_ref() == Some(&key)
                })
            {
                let (orphaned, displaced_allocs) = match self.keep_deaths.get(&key) {
                    Some(death) => (death.orphaned, death.displaced_allocs.clone()),
                    None => (false, BTreeSet::new()),
                };
                rematched.push((key, escape.id, orphaned, displaced_allocs));
                continue;
            }
            self.emit_keep_death_at_exit(key, covered, false);
        }
        rematched
    }

    pub(super) fn resolve_unclaimed_return_deaths(
        &mut self,
        stmt: &Stmt,
    ) -> Result<(), LowerError> {
        if self.pending_return_deaths.is_empty() {
            return Ok(());
        }
        let pending = std::mem::take(&mut self.pending_return_deaths);
        let planned = self.stmt_result_frees(stmt)?;
        let mut freed: BTreeSet<RegId> = BTreeSet::new();
        for (key, reg, orphaned, _allocs) in pending {
            if !self
                .keep_deaths
                .get(&key)
                .is_some_and(|death| death.reg.id == reg)
            {
                continue;
            }
            self.keep_deaths.remove(&key);
            if !planned.contains(&reg) && freed.insert(reg) {
                if orphaned {
                    if self.claim_block_free(reg) {
                        self.emit(bridges::table_free(Reg::new(reg)));
                    }
                } else if self.claim_block_free(reg) {
                    self.emit(bridges::table_free_detached(Reg::new(reg)));
                }
            }
        }
        Ok(())
    }

    fn stmt_result_frees(&self, stmt: &Stmt) -> Result<BTreeSet<RegId>, LowerError> {
        let mut out = BTreeSet::new();
        if let Some(temps) = self.shape.stmt_temp_frees.get(&stmt.id()) {
            for t in temps {
                if let Some(&(reg, _)) = self.handles.site_regs.get(&t.site) {
                    out.insert(reg.id);
                }
            }
        }
        if let Some(rows) = self.shape.exit_edge_frees.get(&stmt.id()) {
            for f in rows.iter().filter(|f| f.by_site) {
                if let Some(&(reg, _)) = self.handles.site_regs.get(&f.site) {
                    out.insert(reg.id);
                }
            }
        }
        Ok(out)
    }

    fn emit_keep_death(&mut self, key: &(usize, String, u64)) {
        if let Some(death) = self.keep_deaths.remove(key) {
            let row = self.resolve_death_reg_at_exit(key, &death);
            if !self.claim_block_free(row.id) {
                return;
            }
            self.emit(bridges::table_free_detached(row));
        }
    }

    fn drop_keep_death(&mut self, key: &(usize, String, u64)) {
        self.keep_deaths.remove(key);
    }

    pub(super) fn emit_keep_death_on_rebind(&mut self, stmt: &Stmt, name: &str) {
        let Some(local) = self.peek_var(name).ok() else {
            return;
        };
        let key = (local.scope_idx, name.to_string(), local.binding_gen);
        if !self.keep_deaths.contains_key(&key) {
            return;
        }
        let legacy_releases = self
            .shape
            .rebind_releases
            .get(&stmt.id())
            .is_some_and(|names| names.contains(name))
            || self
                .shape
                .rebind_frees
                .get(&stmt.id())
                .is_some_and(|names| names.contains_key(name))
            || self.shape.is_free(stmt)
            || self.shape.release_sites.contains(&stmt.id());
        let suppressed = self.is_suppressed_rebind(stmt.id(), name);
        if legacy_releases && !suppressed {
            self.drop_keep_death(&key);
        } else {
            self.emit_keep_death(&key);
        }
    }

    pub(super) fn emit_arm_free(&mut self, e: &ArmFreeEntry) -> Result<(), LowerError> {
        let tag = match e.tag {
            TagSrc::If(stmt) => self.if_tag_regs.get(&stmt).copied(),
            TagSrc::Call(expr) => self.call_tag_regs.get(&expr).copied(),
        }
        .expect(
            "a mixed join's tag phi never lowered — every If/Call tag \
             in an arm-free's extent lowers before the join",
        );
        let carrier = self.peek_var(&e.carrier)?;
        if carrier.cell.is_some() {
            return Ok(());
        }
        let table = ptr_of(carrier.reg)?;
        let keep_regs = self.resolve_keeps(&e.keeps)?;
        if keep_regs.iter().any(|k| k.id == table.id) {
            return Ok(());
        }
        let c_reg = self.next_reg();
        self.emit(bridges::load_bool(Reg::new(c_reg), e.nothing_on));
        let eq_reg = self.next_reg();
        self.cmp3(bridges::eq, eq_reg, tag, Reg::new(c_reg));
        let nothing_block = self.new_block();
        let free_block = self.new_block();
        let cont = self.new_block();
        self.terminate(Terminator::Branch {
            cond: Reg::new(eq_reg),
            true_block: nothing_block,
            false_block: free_block,
        });
        self.current_block = free_block;
        if keep_regs.is_empty() {
            if self.claim_block_free(table.id) {
                self.emit(bridges::table_free(table));
            }
        } else if self.claim_block_free(table.id) {
            self.emit(bridges::table_free_except(table, keep_regs));
        }
        self.terminate(Terminator::Jump(cont));
        self.current_block = nothing_block;
        self.terminate(Terminator::Jump(cont));
        self.current_block = cont;
        Ok(())
    }

    pub(super) fn emit_rebind_releases(
        &mut self,
        stmt: &Stmt,
        unbox_boxed: bool,
    ) -> Result<(), LowerError> {
        let Some(names) = self.shape.rebind_releases.get(&stmt.id()) else {
            return Ok(());
        };
        for name in names {
            if self.is_suppressed_rebind(stmt.id(), name) {
                continue;
            }
            let displaced = self.peek_var(name)?;
            if displaced.cell.is_some() {
                if !unbox_boxed || displaced.cell_owns || !matches!(displaced.ty, Ty::Tbl(_)) {
                    continue;
                }
                let row = self.unbox_cell_row(ptr_of(displaced.reg)?, &displaced.ty)?;
                if let Some(keeps) = self
                    .shape
                    .rebind_release_keeps
                    .get(&(stmt.id(), name.clone()))
                {
                    let keep_regs = self.resolve_keeps(keeps)?;
                    if keep_regs.iter().any(|k| k.id == row.id) {
                        continue;
                    }
                    self.emit(bridges::table_free_detached_keep(row, keep_regs));
                } else {
                    self.emit(bridges::table_free_detached(row));
                }
                continue;
            }
            let table = ptr_of(displaced.reg)?;
            if let Some(keeps) = self
                .shape
                .rebind_release_keeps
                .get(&(stmt.id(), name.clone()))
            {
                let keep_regs = self.resolve_keeps(keeps)?;
                if keep_regs.iter().any(|k| k.id == table.id) {
                    continue;
                }
                self.emit(bridges::table_free_detached_keep(table, keep_regs));
            } else {
                self.emit(bridges::table_free_detached(table));
            }
        }
        Ok(())
    }

    pub(super) fn unbox_cell_row(
        &mut self,
        cell: Reg<Ptr>,
        ty: &Ty,
    ) -> Result<Reg<Ptr>, LowerError> {
        let idx = self.next_reg();
        self.emit(bridges::load_int(Reg::new(idx), 0));
        let out = self.next_reg();
        let v = self.table_get(out, cell, TableKey::Int(Reg::new(idx)), ty);
        ptr_of(v)
    }

    pub(super) fn closure_escape_keeps(&mut self) -> Vec<Reg<Ptr>> {
        let mut keeps: BTreeMap<RegId, Reg<Ptr>> = BTreeMap::new();
        let entries: Vec<(Option<NodeId>, usize, String)> = self
            .captured
            .iter()
            .map(|(o, d, n)| (*o, *d, n.clone()))
            .collect();
        for (owner, depth, name) in entries {
            let Ok(carrier) = self.peek_var(&name) else {
                continue;
            };
            if carrier.decl_fn != owner || carrier.decl_depth != depth {
                continue;
            }
            if !matches!(carrier.ty, Ty::Tbl(_)) {
                continue;
            }
            let Some(boxed) = carrier.cell else {
                continue;
            };
            let boxed = self.rederive_box_load(boxed.id);
            if let Ok(row) = self.unbox_cell_row(boxed, &carrier.ty) {
                keeps.insert(row.id, row);
            }
        }
        keeps.into_values().collect()
    }

    pub(super) fn emit_frees(
        &mut self,
        frees: &[DoExitFree],
        pt: &PointKey,
    ) -> Result<(), LowerError> {
        let escape_return = self.fn_frames.last().is_some_and(|f| f.return_escape);
        let mut plain: Vec<Reg<Ptr>> = Vec::new();
        let mut kept: Vec<(Reg<Ptr>, Vec<Reg<Ptr>>)> = Vec::new();
        let mut releases: Vec<Reg<Ptr>> = Vec::new();
        let mut releases_kept: Vec<(Reg<Ptr>, Vec<Reg<Ptr>>)> = Vec::new();
        for f in frees {
            if escape_return && f.detached && self.is_carrier_captured(&f.carrier) {
                continue;
            }
            let carrier = self.peek_var(&f.carrier)?;
            if matches!(carrier.ty, Ty::Closure(_) | Ty::ClosureSet(_)) {
                panic!(
                    "a closure value's env has one owner (its mint) — '{}' \
                     carries a face; a face read never feeds a binding \
                     (the Extraction Law)",
                    f.carrier
                );
            }
            if !self.exit_entry_covers(f, pt) {
                if matches!(carrier.ty, Ty::Tbl(_))
                    && carrier.cell_owns
                    && !self.is_suppressed_exit(pt, &f.carrier)
                    && !f.detached
                    && !f.keeps.is_empty()
                    && let Some(cell) = carrier.cell
                {
                    let keeps = self.resolve_keeps(&f.keeps)?;
                    let entry = self.cell_teardown_keeps.entry(cell.id).or_default();
                    for k in keeps {
                        if !entry.iter().any(|e| e.id == k.id) {
                            entry.push(k);
                        }
                    }
                }
                continue;
            }
            let table = if carrier.cell.is_some() {
                self.unbox_cell_row(ptr_of(carrier.reg)?, &carrier.ty)?
            } else {
                ptr_of(carrier.reg)?
            };
            if f.detached && f.keeps.is_empty() {
                releases.push(table);
            } else if f.detached {
                releases_kept.push((table, self.resolve_keeps(&f.keeps)?));
            } else if f.keeps.is_empty() {
                plain.push(table);
            } else {
                kept.push((table, self.resolve_keeps(&f.keeps)?));
            }
        }

        let escape_keeps: Vec<Reg<Ptr>> =
            if escape_return && (!plain.is_empty() || !kept.is_empty()) {
                self.closure_escape_keeps()
            } else {
                Vec::new()
            };
        if !escape_keeps.is_empty() {
            for (_, keeps) in kept.iter_mut() {
                keeps.extend(escape_keeps.iter().copied());
                keeps.sort_unstable_by_key(|k| k.id);
                keeps.dedup_by_key(|k| k.id);
            }
            for table in plain.drain(..) {
                kept.push((table, escape_keeps.clone()));
            }
        }

        plain.sort_unstable_by_key(|reg| reg.id);
        plain.dedup_by_key(|reg| reg.id);
        let mut seen: BTreeSet<RegId> = BTreeSet::new();
        for (table, keeps) in releases_kept {
            if keeps.iter().any(|k| k.id == table.id) || !seen.insert(table.id) {
                continue;
            }
            if !self.claim_block_free(table.id) {
                continue;
            }
            self.emit(bridges::table_free_detached_keep(table, keeps));
        }
        for table in releases {
            if seen.insert(table.id) && self.claim_block_free(table.id) {
                self.emit(bridges::table_free_detached(table));
            }
        }
        for (table, keeps) in kept {
            if keeps.iter().any(|k| k.id == table.id) || !seen.insert(table.id) {
                continue;
            }
            if !self.claim_block_free(table.id) {
                continue;
            }
            self.emit(bridges::table_free_except(table, keeps));
        }
        for reg in plain.into_iter().rev() {
            if !seen.insert(reg.id) {
                continue;
            }
            if !self.claim_block_free(reg.id) {
                continue;
            }
            self.emit(bridges::table_free(reg));
        }
        Ok(())
    }

    pub(super) fn emit_root_frees(&mut self) -> Result<(), LowerError> {
        if !self.scope_cells[0].is_empty() {
            for (&cell, holders) in self.binding_cells.iter_mut() {
                if self.scope_cells[0].contains(&cell) {
                    holders.retain(|h| self.env_regs.iter().any(|e| e.reg.id == h.id));
                }
            }
        }
        let cov = self.exit_covered_carriers(&self.shape.root_exit_frees, &PointKey::RootExit);
        self.emit_keep_deaths_at(0, &cov);
        self.emit_detached_cell_frees(true);
        debug_assert!(
            self.detached_cell_frees.is_empty(),
            "deferred borrower-box frees outlived the root exit — a \
             box's death was planned past the program's end"
        );
        debug_assert!(
            self.keep_deaths.is_empty(),
            "pending keep deaths outlived every scope — a keep's carrier \
             scope never popped"
        );
        for f in &self.shape.root_exit_frees {
            for k in &f.keeps {
                if let Keep::Name(n) = k {
                    let local = self.read_var(n)?;
                    let reg = ptr_of(local.reg).expect(
                        "a borrower planned as a keep holds a non-pointer \
                         register — the analyzer plans keeps only over \
                         pointer-carrying names",
                    );
                    debug_assert!(
                        !self.env_regs.iter().any(|e| e.reg.id == reg.id),
                        "an env register rode a root free's keeps — the env's one \
                         owner is its mint"
                    );
                }
            }
        }
        self.emit_frees(&self.shape.root_exit_frees, &PointKey::RootExit)?;
        let arms = self.shape.arm_root_exit_frees.clone();
        for e in &arms {
            self.emit_arm_free(e)?;
        }
        self.emit_scoped_env_frees_root(0, true, true);
        let unheld: Vec<Reg<Ptr>> = self
            .binding_cells
            .iter()
            .filter(|(_, holders)| holders.is_empty())
            .map(|(&id, _)| Reg::<Ptr>::new(id))
            .collect();
        for cell in unheld {
            self.binding_cells.remove(&cell.id);
            self.free_cell_content(&cell);
            let keeps = self.cell_teardown_keeps_of(cell.id);
            if keeps.iter().any(|k| k.id == cell.id) {
                continue;
            }
            if keeps.is_empty() {
                self.emit(bridges::table_free(cell));
            } else {
                self.emit(bridges::table_free_except(cell, keeps));
            }
        }
        Ok(())
    }

    pub(super) fn emit_stmt_temp_frees(&mut self, stmt: &Stmt) -> Result<(), LowerError> {
        let Some(temps) = self.shape.stmt_temp_frees.get(&stmt.id()) else {
            return Ok(());
        };
        let mut frees: BTreeMap<u32, (Reg<Ptr>, Vec<Reg<Ptr>>)> = BTreeMap::new();
        for t in temps {
            let Some(&(reg, _)) = self.handles.site_regs.get(&t.site) else {
                continue;
            };
            let keeps = if t.keeps.is_empty() {
                Vec::new()
            } else {
                self.resolve_keeps(&t.keeps)?
            };
            frees
                .entry(reg.id)
                .or_insert((reg, Vec::new()))
                .1
                .extend(keeps);
        }
        for (reg, mut keeps) in frees.into_values().rev() {
            keeps.sort_unstable_by_key(|r| r.id);
            keeps.dedup_by_key(|r| r.id);
            if keeps.iter().any(|k| k.id == reg.id) {
                continue;
            }
            if keeps.is_empty() {
                self.emit(bridges::table_free(reg));
            } else {
                self.emit(bridges::table_free_except(reg, keeps));
            }
        }
        Ok(())
    }

    pub(super) fn emit_cond_temp_frees(&mut self, stmt: &Stmt) {
        let Some(sites) = self.shape.cond_temp_frees.get(&stmt.id()) else {
            return;
        };
        self.emit_site_frees(sites);
    }

    pub(super) fn emit_arm_temp_frees(&mut self, operand: &Expr) {
        let Some(sites) = self.shape.arm_temp_frees.get(&operand.id()) else {
            return;
        };
        self.emit_site_frees(sites);
    }

    fn emit_site_frees(&mut self, sites: &[usize]) {
        let mut free_regs: Vec<Reg<Ptr>> = sites
            .iter()
            .filter_map(|site| self.handles.site_regs.get(site).map(|(reg, _)| *reg))
            .collect();
        free_regs.sort_unstable_by_key(|reg| reg.id);
        free_regs.dedup_by_key(|reg| reg.id);
        for reg in free_regs.into_iter().rev() {
            self.emit(bridges::table_free(reg));
        }
    }

    pub(super) fn declare_var(
        &mut self,
        name: String,
        reg: AnyReg,
        ty: Ty,
        layout: LayoutVerdict,
        owns_row: bool,
    ) -> Result<(), LowerError> {
        let reg = string_repr(&ty, reg);
        let depth = self.scopes.len() - 1;
        let decl_depth = self.cur_walk_depth();
        let binding_gen = match self.scopes.last().unwrap().get(&name) {
            Some(old) if old.decl_depth == decl_depth => {
                let binding_gen = old.binding_gen + 1;
                self.scope_shadowed
                    .last_mut()
                    .expect("scopes and scope_shadowed stay index-aligned")
                    .insert((old.decl_depth, name.clone(), old.binding_gen), old.clone());
                binding_gen
            }
            Some(old) => {
                self.scope_shadowed
                    .last_mut()
                    .expect("scopes and scope_shadowed stay index-aligned")
                    .insert((old.decl_depth, name.clone(), old.binding_gen), old.clone());
                0
            }
            None => 0,
        };
        let boxed =
            matches!(
                ty,
                Ty::Int
                    | Ty::Flt
                    | Ty::Bool
                    | Ty::Str
                    | Ty::Any
                    | Ty::Closure(_)
                    | Ty::ClosureSet(_)
                    | Ty::Tbl(_)
            ) && self
                .captured
                .contains(&(self.current_fn_node(), decl_depth, name.clone()));
        let mut owns = owns_row && matches!(ty, Ty::Tbl(_));
        if boxed && matches!(ty, Ty::Tbl(_)) {
            let inst = self
                .instance_chain
                .last()
                .copied()
                .unwrap_or(InstanceId::ROOT);
            let key = BindingKey {
                depth: decl_depth,
                name: name.as_str().into(),
                generation: binding_gen,
            };
            if let Some(class) = self
                .own_facts
                .cell_classes
                .get(&inst)
                .and_then(|m| m.get(&key))
            {
                match class {
                    CellClass::BoxedOwner => {
                        owns = true;
                    }
                    CellClass::BoxedBorrower | CellClass::Conflicted => {
                        owns = false;
                    }
                    CellClass::Unclassified | CellClass::StackLocal => {}
                }
            }
        }
        let (bind_reg, cell) = if boxed {
            let box_id = self.next_reg();
            let box_reg = Reg::new(box_id);
            let flags = NewFlags {
                sparse: false,
                contains_tables: owns,
                len_policy: LenPolicy::Reserve,
            };
            self.emit(bridges::table_new(box_reg, ty.clone(), flags));
            let idx = self.next_reg();
            self.emit(bridges::load_int(Reg::new(idx), 0));
            self.table_set(box_reg, TableKey::Int(Reg::new(idx)), reg, &ty)?;
            self.binding_cells.insert(box_id, Vec::new());
            if !owns && matches!(ty, Ty::Tbl(_)) {
                self.cell_contents.insert(
                    box_id,
                    (self.current_fn_node(), decl_depth, name.clone(), ty.clone()),
                );
            }
            self.scope_cells
                .last_mut()
                .expect("scopes and scope_cells stay index-aligned")
                .insert(box_id);
            (AnyReg::Ptr(box_reg), Some(box_reg))
        } else {
            (reg, None)
        };
        self.push_dbg_bind(&name, bind_reg, None);
        let inherited: Vec<InheritedDeath> = self
            .keep_deaths
            .iter()
            .filter(|(_, death)| death.reg.id == bind_reg.id())
            .map(|(k, death)| (k.clone(), death.orphaned, death.displaced_allocs.clone()))
            .collect();
        for (old, orphaned, displaced_allocs) in inherited {
            self.keep_deaths.remove(&old);
            self.keep_deaths.insert(
                (depth, name.clone(), binding_gen),
                PendingDeath {
                    reg: Reg::new(bind_reg.id()),
                    decl_fn: self.current_fn_node(),
                    walk_depth: decl_depth,
                    orphaned,
                    displaced_allocs,
                },
            );
        }
        let decl_owner = self.current_fn_node();
        self.scopes.last_mut().unwrap().insert(
            name,
            Local {
                reg: bind_reg,
                cell,
                cell_owns: owns && cell.is_some(),
                capture: None,
                decl_fn: decl_owner,
                ty,
                layout,
                binding_gen,
                decl_depth,
                scope_idx: depth,
                env_origin: None,
            },
        );
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn declare_cell_view(
        &mut self,
        name: String,
        cell: Reg<Ptr>,
        ty: Ty,
        layout: LayoutVerdict,
        cap_depth: usize,
        cap_gen: u64,
        owner_fn: Option<NodeId>,
        env: Reg<Ptr>,
    ) {
        self.push_dbg_bind(&name, AnyReg::Ptr(cell), None);
        let inst = self
            .instance_chain
            .last()
            .copied()
            .unwrap_or(InstanceId::ROOT);
        let key = BindingKey {
            depth: cap_depth,
            name: name.as_str().into(),
            generation: cap_gen,
        };
        let cell_owns = self
            .own_facts
            .cell_classes
            .get(&inst)
            .and_then(|m| m.get(&key))
            .is_some_and(|class| matches!(class, CellClass::BoxedOwner));
        let scope_idx = self.scopes.len() - 1;
        self.scopes.last_mut().unwrap().insert(
            name,
            Local {
                reg: AnyReg::Ptr(cell),
                cell: Some(cell),
                cell_owns,
                capture: None,
                decl_fn: owner_fn,
                ty,
                layout,
                binding_gen: cap_gen,
                decl_depth: cap_depth,
                scope_idx,
                env_origin: Some(env),
            },
        );
    }

    pub(super) fn update_var(
        &mut self,
        name: &str,
        reg: AnyReg,
        ty: Ty,
        layout: LayoutVerdict,
    ) -> Result<(), LowerError> {
        self.update_var_inner(
            name,
            reg,
            ty,
            layout,
            UpdateCtx {
                emit_dbg: true,
                keeps: Vec::new(),
            },
        )
    }

    pub(super) fn update_var_keep(
        &mut self,
        name: &str,
        reg: AnyReg,
        ty: Ty,
        layout: LayoutVerdict,
        keeps: Vec<Reg<Ptr>>,
    ) -> Result<(), LowerError> {
        self.update_var_inner(
            name,
            reg,
            ty,
            layout,
            UpdateCtx {
                emit_dbg: true,
                keeps,
            },
        )
    }

    pub(super) fn repoint_var(
        &mut self,
        name: &str,
        reg: AnyReg,
        ty: Ty,
        layout: LayoutVerdict,
    ) -> Result<(), LowerError> {
        self.update_var_inner(name, reg, ty, layout, UpdateCtx::default())
    }

    fn rekey_deaths_onto_target(&mut self, name: &str, depth: usize, incoming: RegId) {
        let mut chain: Vec<RegId> = vec![incoming];
        while let Some(&last) = chain.last() {
            match self.move_srcs.get(&last) {
                Some(&src) if !chain.contains(&src) => chain.push(src),
                _ => break,
            }
        }
        let inherited: Vec<InheritedDeath> = self
            .keep_deaths
            .iter()
            .filter(|(_, death)| chain.contains(&death.reg.id))
            .map(|(k, death)| (k.clone(), death.orphaned, death.displaced_allocs.clone()))
            .collect();
        if !inherited.is_empty() {
            let local = self.scopes[depth]
                .get(name)
                .expect("the updated binding is at the resolved depth");
            let orphaned = inherited
                .iter()
                .all(|(_, orphaned, allocs)| *orphaned && !allocs.is_empty());
            let mut displaced_allocs: BTreeSet<AllocId> = BTreeSet::new();
            for (_, _, allocs) in &inherited {
                displaced_allocs.extend(allocs.iter().copied());
            }
            for (old, _, _) in &inherited {
                self.keep_deaths.remove(old);
                self.keep_deaths.insert(
                    (local.scope_idx, name.to_string(), local.binding_gen),
                    PendingDeath {
                        reg: Reg::new(incoming),
                        decl_fn: local.decl_fn,
                        walk_depth: local.decl_depth,
                        orphaned,
                        displaced_allocs: displaced_allocs.clone(),
                    },
                );
            }
        }
    }

    fn update_var_inner(
        &mut self,
        name: &str,
        reg: AnyReg,
        ty: Ty,
        layout: LayoutVerdict,
        ctx: UpdateCtx,
    ) -> Result<(), LowerError> {
        let reg = string_repr(&ty, reg);
        let target = self
            .scopes
            .iter()
            .rposition(|s| s.contains_key(name))
            .ok_or_else(|| LowerError(Diagnostic::lower("Undeclared variable")))?;
        let depth = self.scopes[target]
            .get(name)
            .and_then(|l| l.capture)
            .unwrap_or(target);
        self.update_var_at(name, depth, reg, ty, layout, ctx)?;
        self.rekey_deaths_onto_target(name, depth, reg.id());
        Ok(())
    }

    fn update_var_at(
        &mut self,
        name: &str,
        depth: usize,
        reg: AnyReg,
        ty: Ty,
        layout: LayoutVerdict,
        ctx: UpdateCtx,
    ) -> Result<(), LowerError> {
        let Some(scope) = self.scopes.get_mut(depth) else {
            return Ok(());
        };
        let Some(local) = scope.get(name) else {
            return Ok(());
        };
        let cell = local.cell;
        let redirect = local.capture;
        let local_ty = local.ty.clone();
        if let Some(cell) = cell {
            let reg = string_repr(&local_ty, reg);
            let idx = self.next_reg();
            self.emit(bridges::load_int(Reg::new(idx), 0));
            if ctx.keeps.is_empty() {
                self.table_set(cell, TableKey::Int(Reg::new(idx)), reg, &local_ty)?;
            } else {
                self.table_set_keep(
                    cell,
                    TableKey::Int(Reg::new(idx)),
                    reg,
                    &local_ty,
                    ctx.keeps,
                )?;
            }
            let local = self.scopes[depth].get_mut(name).expect("checked above");
            local.layout = layout;
            return Ok(());
        }
        if let Some(owner) = redirect {
            return self.update_var_at(name, owner, reg, ty, layout, ctx);
        }
        let reg = string_repr(&ty, reg);
        let local = self.scopes[depth].get_mut(name).expect("checked above");
        local.reg = reg;
        local.ty = ty;
        local.layout = layout;
        if ctx.emit_dbg {
            self.push_dbg_bind(name, reg, None);
        }
        Ok(())
    }

    pub(super) fn read_var(&mut self, name: &str) -> Result<Local, LowerError> {
        let mut local = self.peek_var(name)?;
        while let Some(owner) = local.capture {
            local = self.scopes[owner]
                .get(name)
                .cloned()
                .ok_or_else(|| LowerError(Diagnostic::lower("Undeclared variable")))?;
        }
        let reg = local.reg;
        let cell = local.cell;
        let ty = local.ty;
        let layout = local.layout;
        let binding_gen = local.binding_gen;
        let cell_owns = local.cell_owns;
        let decl_depth = local.decl_depth;
        let decl_fn = local.decl_fn;
        let scope_idx = local.scope_idx;
        let env_origin = local.env_origin;
        let mut local = Local {
            reg,
            cell: None,
            cell_owns,
            capture: None,
            decl_fn,
            ty,
            layout,
            binding_gen,
            decl_depth,
            scope_idx,
            env_origin,
        };
        if let Some(cell) = cell {
            local.cell = Some(cell);
            return Ok(self.load_cell_local(&local, cell));
        }
        Ok(local)
    }

    pub(super) fn peek_var(&self, name: &str) -> Result<Local, LowerError> {
        for scope in self.scopes.iter().rev() {
            if let Some(local) = scope.get(name) {
                let mut local = local.clone();
                while let Some(owner) = local.capture {
                    local = self.scopes[owner]
                        .get(name)
                        .cloned()
                        .ok_or_else(|| LowerError(Diagnostic::lower("Undeclared variable")))?;
                }
                return Ok(local);
            }
        }
        Err(LowerError(Diagnostic::lower("Undeclared variable")))
    }

    fn load_cell_local(&mut self, local: &Local, cell: Reg<Ptr>) -> Local {
        let idx = self.next_reg();
        self.emit(bridges::load_int(Reg::new(idx), 0));
        let out = self.next_reg();
        let v = self.table_get(out, cell, TableKey::Int(Reg::new(idx)), &local.ty);
        Local {
            reg: v,
            cell: Some(cell),
            cell_owns: local.cell_owns,
            capture: None,
            decl_fn: local.decl_fn,
            ty: local.ty.clone(),
            layout: local.layout,
            binding_gen: local.binding_gen,
            decl_depth: local.decl_depth,
            scope_idx: local.scope_idx,
            env_origin: local.env_origin,
        }
    }

    pub(super) fn capture_owner(
        &self,
        name: &str,
        depth: usize,
        binding_gen: u64,
    ) -> Option<Local> {
        for i in (0..self.scopes.len()).rev() {
            if let Some(local) = self.scopes[i].get(name)
                && local.binding_gen == binding_gen
                && local.decl_depth == depth
            {
                return Some(local.clone());
            }
            if let Some(local) = self.scope_shadowed[i].get(&(depth, name.to_string(), binding_gen))
            {
                return Some(local.clone());
            }
        }
        None
    }

    pub(super) fn canonical_env_of(&self, env: Reg<Ptr>) -> Reg<Ptr> {
        if self.env_regs.iter().any(|e| e.reg.id == env.id) {
            return env;
        }
        let mut seen: BTreeSet<RegId> = BTreeSet::new();
        let mut unique: Option<Reg<Ptr>> = None;
        let mut stack = vec![env.id];
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            for block in &self.blocks {
                for instr in &block.instrs {
                    if let Instr::Phi(crate::ir::PhiRegs::Ptr { target, args }) = instr.view()
                        && target.id == id
                    {
                        for (_, input) in args {
                            if self.env_regs.iter().any(|e| e.reg.id == input.id) {
                                match unique {
                                    None => unique = Some(*input),
                                    Some(prev) if prev.id == input.id => {}
                                    Some(_) => return env,
                                }
                            } else {
                                stack.push(input.id);
                            }
                        }
                    }
                }
            }
        }
        unique.unwrap_or(env)
    }

    pub(super) fn capture_owner_for_view(
        &self,
        name: &str,
        depth: usize,
        binding_gen: u64,
    ) -> Option<Local> {
        let found = self.capture_owner(name, depth, binding_gen)?;
        if let Some(env_reg) = found.env_origin {
            for i in (0..found.scope_idx).rev() {
                if let Some(cand) = self.scopes[i].get(name)
                    && cand.decl_depth == depth
                    && cand.binding_gen == binding_gen
                    && cand.env_origin.is_none()
                    && cand.cell.is_some_and(|c| {
                        self.binding_cells
                            .get(&c.id)
                            .is_some_and(|h| h.iter().any(|e| e.id == env_reg.id))
                    })
                {
                    return Some(cand.clone());
                }
                if let Some(cand) =
                    self.scope_shadowed[i].get(&(depth, name.to_string(), binding_gen))
                    && cand.env_origin.is_none()
                    && cand.cell.is_some_and(|c| {
                        self.binding_cells
                            .get(&c.id)
                            .is_some_and(|h| h.iter().any(|e| e.id == env_reg.id))
                    })
                {
                    return Some(cand.clone());
                }
            }
        }
        Some(found)
    }

    pub(super) fn read_var_key(&mut self, key: &crate::shape::BindingKey) -> Local {
        let local = self
            .capture_owner(&key.name, key.depth, key.generation)
            .unwrap_or_else(|| {
                panic!(
                    "planned base '{}' generation {} resolves to no binding at \
                 walk-scope {} (this scope stack holds {}) — the walk's \
                 chain and this scope stack disagree on the binding's \
                 identity: a structural desync, not a program error",
                    key.name,
                    key.generation,
                    key.depth,
                    self.scopes.len()
                )
            });
        let reg = local.reg;
        let cell = local.cell;
        let ty = local.ty;
        let layout = local.layout;
        let binding_gen = local.binding_gen;
        let cell_owns = local.cell_owns;
        let decl_depth = local.decl_depth;
        let decl_fn = local.decl_fn;
        let scope_idx = local.scope_idx;
        let env_origin = local.env_origin;
        let mut local = Local {
            reg,
            cell: None,
            cell_owns,
            capture: None,
            decl_fn,
            ty,
            layout,
            binding_gen,
            decl_depth,
            scope_idx,
            env_origin,
        };
        if let Some(cell) = cell {
            local.cell = Some(cell);
            return self.load_cell_local(&local, cell);
        }
        local
    }

    pub(super) fn read_var_at(&self, name: &str, depth: usize, binding_gen: u64) -> Local {
        self.capture_owner_for_view(name, depth, binding_gen)
            .unwrap_or_else(|| {
                panic!(
                    "capture '{name}' generation {binding_gen} resolves to no binding at \
                 walk-scope {depth} (this scope stack holds {}) — the walk's \
                 chain and this scope stack disagree on the binding's \
                 identity: a structural desync, not a program error",
                    self.scopes.len()
                )
            })
    }

    pub(super) fn has_var(&self, name: &str) -> bool {
        for scope in self.scopes.iter().rev() {
            if scope.contains_key(name) {
                return true;
            }
        }
        false
    }

    pub(super) fn holds_value(&self, name: &str) -> bool {
        self.peek_var(name)
            .is_ok_and(|local| !matches!(local.ty, Ty::Unknown(_)))
    }

    pub(super) fn null_moved(&mut self, src: &str) -> Result<(), LowerError> {
        let local = self.peek_var(src)?;
        if local.cell.is_some() {
            return Ok(());
        }
        let null_reg = self.next_reg();
        self.emit(bridges::load_null(Reg::new(null_reg)));
        self.update_var(
            src,
            AnyReg::Ptr(Reg::new(null_reg)),
            local.ty.clone(),
            local.layout,
        )
    }

    pub(super) fn null_moves_of(&mut self, stmt: &Stmt) -> Result<(), LowerError> {
        if let Some(srcs) = self.shape.move_poisons.get(&stmt.id()) {
            for src in srcs.clone() {
                // the pre-call seam already nulled this name when the
                // statement's call-arg ctor moved it — a second null
                // here would only emit a redundant load-null (and, at
                // a shadowing decl, would race the fresh binding)
                if self.call_arg_nulled.contains(&src) {
                    continue;
                }
                self.null_moved(&src)?;
            }
        }
        Ok(())
    }
}
