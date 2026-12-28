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
        }
    }

    fn free_dead_scope_cells(&mut self, cells: &BTreeSet<RegId>) {
        let dead: Vec<Reg<Ptr>> = cells
            .iter()
            .filter(|id| {
                // Card F2+F3 (the pin-8 guard): a box whose deferred
                // borrower-box plan still awaits an outer drain is not
                // this close's kill either — the plan's detached free
                // fires first at its own exit, and the root's `unheld`
                // pass / the boundary's `orphans` pass free the box
                // after it.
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
            // Card P3a-2: the parked keeps ride the cell's own free.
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
        // Card F4 (Option b): a phi-joined env's arm-minted box
        // re-derives through the joined register — its raw register
        // does not dominate a post-join drain.
        let cell = self.rederive_box_load(cell.id);
        let idx = self.next_reg();
        self.emit(bridges::load_int(Reg::new(idx), 0));
        let row = self.next_reg();
        self.table_get(row, cell, TableKey::Int(Reg::new(idx)), &ty);
        self.emit(bridges::table_free(Reg::<Ptr>::new(row)));
    }

    /// Card P3a-2: the kept rows this cell's teardown must spare — the
    /// box-owned skips' keeps parked by `emit_frees`. Consumed (the
    /// entry is removed) so nothing lingers past the cell's free.
    fn cell_teardown_keeps_of(&mut self, cell: RegId) -> Vec<Reg<Ptr>> {
        let Some(mut keeps) = self.cell_teardown_keeps.remove(&cell) else {
            return Vec::new();
        };
        keeps.sort_unstable_by_key(|k| k.id);
        keeps.dedup_by_key(|k| k.id);
        keeps
    }

    /// Card P2d: every minted env register the given env resolves to —
    /// the env itself when it is already a mint, otherwise the phi
    /// web's reachable mints (the same walk `canonical_env_of` rides,
    /// collecting EVERY reachable mint instead of requiring a unique
    /// one: a deferral must cover each env the escaped closure's value
    /// may name at runtime).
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
            // Card F4: the walk sees through MOVES (`emit_move_into`'s
            // provenance) — a returned/assigned alias carries its
            // source env, and a lift that misses the move would leave
            // the mint at its arm-local stamp for the return edge's
            // drain to take down under the caller.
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

    /// Card F4: the env registers a value may name — the register
    /// itself when it carries an `env_regs` entry (a mint, or a joined
    /// representative from an earlier collapse), otherwise the phi
    /// web's entry-carrying members. The same walk `reachable_env_regs`
    /// rides, widened to collect joined representatives too: the
    /// collapse, reclaim, and join decisions must see entries at BOTH
    /// levels of a nested join, and a joined representative already
    /// answers for its whole web (its members' entries were folded
    /// away when it was minted).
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
            // Card F4: moves are followed like phis — an aliased env
            // names its source (see `reachable_env_regs`).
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

    /// Card F4: the join collapse — every env entry the join's inputs
    /// may carry folds into ONE entry naming the joined register.
    /// Exactly one env exists at runtime (the phi holds whichever
    /// arm's table ran; the untaken arms' tables never materialized),
    /// so the joined entry's drain frees it exactly once, and the
    /// runtime's null-safe free no-ops the paths where the join fed
    /// null. The folded stamp is the MIN across the fold (an escape
    /// lift on any member must keep protecting the whole join), the
    /// holder lists rewrite onto the joined register (the drain's
    /// classification and the keeps machinery read holders), and the
    /// arm-minted boxes riding the folded envs record their joined
    /// env for the Option-b drain-time re-derivation. An entry the
    /// reclaim already retired folds as nothing; a joined register
    /// that already carries its entry (the no-break `While` exit
    /// re-pointing onto the header phi) just re-stamps to the min.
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
        // Card F6b Stage 2a polish (Fix B): a fold whose inputs include
        // an entry-less edge (a capture-free rebind's null env word
        // joined against a capturing home's env) joins a MAYBE-NULL
        // carrier — the phi's runtime value is null on that path, so
        // the folded boxes' deaths cannot ride the phi's lane walk
        // there. The root exit's env drain excepts such a phi's held
        // root-declared boxes; their deaths ride the static unheld
        // pass instead.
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

    /// Card F4: the holder-list rewrite — every box held by a folded
    /// env re-homes onto the joined representative, so the drain's
    /// `held_here` classification, the surviving-env keeps, and the
    /// outer-cell sparing all keep answering for the boxes the joined
    /// env holds at runtime.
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
        // Card F4 (Option b): the arm-minted boxes riding the folded
        // envs re-derive through the joined register at every
        // drain-site read — their raw registers do not dominate a
        // post-join drain. The face key rides `cell_contents` (the
        // captured binding's name IS the env face key); a box without
        // an entry never reaches the drain passes and answers as
        // itself.
        for (box_id, env) in rehomed {
            let face = self
                .cell_contents
                .get(&box_id)
                .map(|(_, _, name, _)| name.clone());
            self.joined_boxes.insert(box_id, (env, face));
        }
    }

    /// Card F4 (Option b): the drain-site box read — a box whose env
    /// was phi-joined re-derives THROUGH the joined env register
    /// (`alm_tbl_get_skey(%phi_env, face)`): a fresh, dominating load
    /// by construction. On the untaken paths the joined env reads
    /// null, `null_table_reads_zero!` renders the box null, and the
    /// detached free of a null row is a verified no-op
    /// (`alm_tbl_free_detached`, `table.rs:526–529`) — the whole chain
    /// degrades to nothing where nothing was minted. Unmapped boxes
    /// answer as themselves (the zero-drift path).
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

    /// Card F2+F3: the escape lift — the envs the escaping value
    /// names (the mint itself plus the phi web's reachable mints, the
    /// same walk `defer_env_borrower_box` rides) drain no earlier than
    /// `target_scope`. Only LOWERS a stamp (the min): a lift past one
    /// escape never raises another env's death back into a scope it
    /// must have already survived. The deferred borrower-box PLANS are
    /// deliberately untouched: a plan awaiting a box this env holds
    /// fires with the box's actual teardown wherever it happens (the
    /// scoped drain consumes pending plans of the boxes it removes —
    /// the measured p3b do-escape face) — re-stamping plans here can
    /// only fire a row a co-holder's closure still reads (the p3e
    /// cross-frame shared-row fatal).
    pub(super) fn lift_env_drain_scope(&mut self, reg: Reg<Ptr>, target_scope: usize) {
        let reachable = self.reachable_env_regs(reg);
        for e in &mut self.env_regs {
            if reachable.iter().any(|r| r.id == e.reg.id) {
                e.drain_scope = e.drain_scope.min(target_scope);
            }
        }
    }

    /// Card F2+F3: the scoped env drain — the minted envs whose drain
    /// scope has died free here in mint order (the root drain's walk,
    /// generalized per scope). Each dying env's held cells split into
    /// keeps and dying cells: a cell a SURVIVING env or a LATER dying
    /// env still holds is a keep on this env's free (its death belongs
    /// to that env's own teardown), a cell an OUTER live scope owns
    /// (`scope_cells[..drain_scope]`) is a keep too (the outer-cell
    /// sparing — the box outlives the env and dies with its declaring
    /// scope), and everything else dies with the env (the content
    /// free rides this teardown, the parked keeps ride the env's
    /// free — the P3a-2 contract). `take` retires the drained entries:
    /// the env leaves `env_regs`, its id leaves every held cell's
    /// holder list (so a later `free_dead_scope_cells` sees the exact
    /// liveness), and the dying cells leave `binding_cells` entirely
    /// (their teardown already owned the death — the sweep must never
    /// double-fire). `take == false` is the diverting-edge form: the
    /// edge fires ITS path's copy and keeps the entries for the
    /// scope's own close, byte-identical to the boundary drains'
    /// preview semantics. Card F2+F3 (audit pass): an env escaping
    /// its minting scope is kept alive by PRECISE escape lifts at the
    /// escape sites (the return value, an outer assignment, a table
    /// literal element, a table store) — the drain itself stays a
    /// pure stamp comparison with no frame floor.
    pub(super) fn emit_scoped_env_frees(&mut self, drain_scope: usize, take: bool) {
        self.emit_scoped_env_frees_root(drain_scope, take, false)
    }

    /// The scoped drain with the root-exit flag — the root's env
    /// teardown excepts a maybe-null carrier phi's held root-declared
    /// boxes (Fix B: their deaths ride the static unheld pass).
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

    /// Card F4: the pre-overwrite reclaim — the displaced env of a
    /// loop/branch-rebound closure local drains at the rebind site,
    /// with the exact classification the scoped drain uses (surviving
    /// envs, the outer-cell sparing at the current scope, the
    /// `deferred_to_outer_dedup` guard) and `take == true` semantics:
    /// the entry (or entries — a joined representative retires its
    /// whole closure) leaves `env_regs`, holders prune, dying boxes
    /// leave `binding_cells`, pending plans consume. A join-carried
    /// name's displaced env must drain HERE: past the overwrite, its
    /// raw mint register no longer rides any binding, and the join's
    /// register carries only the surviving env — skipping the reclaim
    /// would leak the displaced table (allocated, unreachable) on the
    /// overwriting path. Straight-line rebinds never reach here (no
    /// join names open): both envs keep their root-drain pair exactly
    /// as before, byte-for-byte.
    ///
    /// Card F4 (audit 2, Bug 1): `take == false` is the `If`-arm form —
    /// the reclaim is PATH-LOCAL (the frees emit, the detached plans
    /// preview under the runtime's repeat no-op contract, and the
    /// entries stay in `env_regs`): retiring at the first arm would
    /// leave the sibling arm's reclaim nothing to emit and leak the
    /// displaced env on the sibling's path. The merge consumes the
    /// recorded entries silently (the join's collapse carries only the
    /// surviving envs).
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
            // The old value carried no env (a bare-decl null
            // placeholder) — nothing is owed, and freeing the null
            // register would be a pointless emission.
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

    /// Card F4: the bare-decl loop carrier's per-trip sweep — the
    /// displaced env exists only at RUNTIME (the previous trip's; the
    /// compile-time map has no entry for a carrier that never held a
    /// pre-loop env), so the reclaim is emitted unconditionally and
    /// the classification is the conservative union: the current
    /// trip's mint is surviving (its held cells ride out), the
    /// outer-scope cells are spared (the outer-cell sparing
    /// invariant), and the dedup-deferred boxes wait for their own
    /// exits. Everything else in the displaced env dies with it. The
    /// runtime's null-safe free no-ops the first trip, where the
    /// carrier still holds the bare-decl NULL.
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
        // Card F4 (audit 2, Bug 3): the displaced trip's env-face boxes
        // carry rows that die only through explicit content frees — the
        // compile-time box registers name the SURVIVING trip's tables,
        // so each face's box loads THROUGH the carrier (the runtime
        // value is the displaced env; trip 0 reads NULL → null box →
        // null row → verified no-ops). Poisoned faces release plain
        // (the `free_cell_content` form), deferred-plan faces detached
        // (the contract no-ops the repeats at the owning exit).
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

    /// Card F4 (audit 2, Bug 2): the classified death of a NON-returned
    /// loop carrier on one return edge — `classification` is the
    /// carrier register the holders name, `emit` the edge's PATH-LOCAL
    /// register (the dominating representative on this path), `base`
    /// the crossed frame base. The classification mirrors the scoped
    /// drain: boxes held by surviving envs, owned by outer live cells,
    /// or riding dedup-deferred plans are KEPT (their deaths belong to
    /// their own exits); the dying boxes' poisoned contents free first
    /// (the P3f descending order), their detached rows preview under
    /// the runtime's repeat no-op contract, and the parked cell
    /// teardown keeps ride the env's own free. Never a raw
    /// `table_free` over an env that holds or rides rows.
    pub(super) fn emit_carrier_death_free(
        &mut self,
        classification: Reg<Ptr>,
        emit: Reg<Ptr>,
        base: usize,
    ) {
        // Card F4 (audit 2): the classification snapshots first (pure
        // reads), then the emission pass runs on the snapshot — the
        // rederivations and row loads borrow `self` mutably.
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

    /// The shared drain core (`emit_scoped_env_frees`' body, and Card
    /// F4's reclaims): one env's classified teardown plan — the env
    /// itself, its keep cells, the cells dying with it, and every cell
    /// it held (for the take-time holder pruning).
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
            // Card F4 (audit 2): the keeps as RAW box ids — converted
            // through `rederive_box_load` at emission, so a surviving
            // env holding an arm-minted (phi-joined) box never emits a
            // non-dominating keep register.
            keeps_raw: Vec<RegId>,
            dying_cells: Vec<Reg<Ptr>>,
            held_cells: Vec<RegId>,
        }
        if take {
            self.env_regs = surviving.to_vec();
        }
        // Card F2+F3 (the teardown-consumed plans): a box this pass
        // removes whose P2d content death is still pending fires the
        // detached free HERE — the plan's death is the box's actual
        // teardown lane, and past the removal the plan could only
        // strand (the root exit's ICE, the measured p3b do-escape
        // face). The rows load ahead of every env free in DESCENDING
        // RegId order (the P2d contract: an inner housed row no-ops
        // while its detached housing is alive), and when any consumed
        // plan is dedup-capable and more than one row loads, the P3e
        // pointer-equality cascade frees a shared row exactly once.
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
                    // Card F6b Stage 2a polish (Fix B): a maybe-null
                    // carrier phi's held root-declared box dies through
                    // the root's own unheld pass (static, every path) —
                    // the phi's runtime lane walk would strand it on the
                    // path where the phi fed null.
                    || (root
                        && self.scope_cells[drain_scope].contains(&cell_id)
                        && self.maybe_null_env_phis.contains(&env.reg.id));
                // Card F2+F3 (the pin-8 guard): a box whose deferred
                // borrower-box plan is dedup-capable AND waits for an
                // outer drain (the escape-face deferrals stamp the
                // program exit) never tears down here — the plan's row
                // may be aliased into a box a longer-lived env still
                // mounts (the p3e cross-frame shared row: `g0`'s env
                // holds one box over the row, `g1`'s env another, ONE
                // plan), so firing the plan at this close would free a
                // row the far-side closure still reads. The box rides
                // this env's free as a keep; the plan fires at its own
                // outer exit with the pointer-dedup cascade, and the
                // box's own death waits there too (the root's `unheld`
                // pass / the boundary's `orphans` pass).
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
                // Card F4 (Option b): the joined env's arm-minted box
                // re-derives through the joined register at the drain.
                let box_reg = self.rederive_box_load(box_id);
                self.table_get(row_reg, box_reg, TableKey::Int(Reg::new(idx)), &ty);
                let prior_count = rows.len();
                rows.push(row);
                if prior_count == 0 || !dedup {
                    self.emit(bridges::table_free_detached(row));
                    continue;
                }
                // Card P3e: the pointer-dedup cascade (see
                // `emit_detached_cell_frees_from`) — skip the free when
                // the row equals ANY previously emitted row.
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
            // Card P3a-2: the dying cells' parked keeps ride the env's
            // free — the sweep must spare the housed rows the box-owned
            // skips handed over.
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

    /// Card P2d: defer the borrower box's content-row death to the
    /// program's exit. The env-mounted view's registration gate (and
    /// the Closure-return escape guard) silence the kept row's death
    /// with NO free left anywhere — the box outlives every expansion,
    /// its `contains_tables = 0` skips the env teardown's lane walk,
    /// and the row leaks (the `pd_slot_box_escape` residual). The box
    /// is found among the `cell_contents` entries keyed (depth, name)
    /// whose holders ride one of the env's reachable mints; the exit
    /// paths emit the detached free. Strict mutual exclusion with the
    /// poisoned path: a box the poison's `free_cell_content` already
    /// owns is never deferred (its content free is the poison's).
    /// Card F2+F3: the plan the box's teardown can strand is consumed
    /// by the teardown itself (`emit_scoped_env_frees`), so the
    /// deferral stamps stay the pre-F2+F3 program-exit semantics — a
    /// box whose envs all live to the root exits fires at the root's
    /// detached drain exactly as before (byte-identical), and a box
    /// whose env dies at a scope close has its pending plan consumed
    /// by that close's teardown.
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
            // Card P3e: the drain scope takes the MIN across the
            // deferrals (a cross-frame borrower lifts the death past
            // this frame's exit), and the dedup flag sticks once any
            // escape-face deferral touched the box.
            self.detached_cell_frees
                .entry(box_id)
                .and_modify(|plan| {
                    plan.drain_scope = plan.drain_scope.min(drain_scope);
                    plan.dedup = plan.dedup || dedup;
                })
                .or_insert(DrainPlan { drain_scope, dedup });
        }
    }

    /// Card P2d: emit the deferred borrower-box content frees —
    /// `alm_tbl_free_detached` on each box's CURRENT slot-0 occupant,
    /// in DESCENDING RegId order (an inner housed row's emission fires
    /// while its detached housing is still alive and the runtime
    /// no-ops it; the housing's own free then takes the housed row
    /// down with it — the reverse order would drive the inner
    /// emission into a freed row's `FREE_POISON_ESIZE` header). The
    /// runtime's detached contract makes the emission exact: a
    /// detached row frees exactly once, a still-housed row silently
    /// skips (its housing's own frees own it).
    pub(super) fn emit_detached_cell_frees(&mut self, take: bool) {
        self.emit_detached_cell_frees_from(0, take, None);
    }

    /// Card P3e: the SCOPED deferred borrower-box content frees — the
    /// boxes whose drain scope has died free their slot-0 rows here,
    /// ahead of every housing/cell free on the exit (the boxes are
    /// still live: their envs drain later). `min_scope` selects the
    /// entries whose drain scope has reached this exit; `take` removes
    /// the emitted entries (an edge whose execution CONTINUES must not
    /// re-emit a freed row, and an exit whose path never minted the
    /// box must never emit its register — the removal is what makes
    /// the scoped plan dominance-sound); `take == false` preserves the
    /// boundary emission's preview semantics (a boundary path ends
    /// there, so the entries stay for the other exits, byte-identical
    /// to the pre-P3e drain). `skip_env` names a returned closure's
    /// env — the boxes riding it escape with the closure and must not
    /// fire on this edge. The rows load in DESCENDING RegId order (the
    /// P2d contract: an inner housed row no-ops while its detached
    /// housing is alive), and when any selected entry is dedup-capable
    /// and more than one row loads, each subsequent free rides a
    /// pointer-equality cascade — two expansions' boxes over ONE row
    /// free it exactly once, two distinct rows each free.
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
            // Card F4 (Option b): the joined env's arm-minted box
            // re-derives through the joined register at the drain.
            let box_reg = self.rederive_box_load(box_id);
            self.table_get(row_reg, box_reg, TableKey::Int(Reg::new(idx)), &ty);
            let prior_count = rows.len();
            rows.push(row);
            if prior_count == 0 || !dedup {
                self.emit(bridges::table_free_detached(row));
                continue;
            }
            // Card P3e: the pointer-dedup cascade — skip the free when
            // the row equals ANY previously emitted row (two boxes over
            // one detached row free it exactly once; the runtime's
            // `FREE_POISON_ESIZE` header would fatal the second plain
            // free). The compare chain branches to the continuation on
            // the first hit, falls through to the free on the last
            // compare, and every path joins before the next row.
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
        // Card F2+F3: the boundary's env drain rides the scoped
        // helper (take == false preserves the preview semantics — the
        // boundary path ends here, so the entries stay for the other
        // exits).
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
            // Card P3a-2: the parked keeps ride the cell's own free.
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
            // Card F2+F3 (the pin-8 guard): a box whose dedup-capable
            // deferred plan waits for an outer drain is spared here
            // too — a crossed cell freed ahead of its plan would take
            // the plan's aliased row down before the far-side closure
            // reads it (the p3e cross-frame shared row).
            let deferred_outer = self
                .detached_cell_frees
                .get(&cell_id)
                .is_some_and(|p| p.dedup && p.drain_scope < base);
            if !held_live && !deferred_outer {
                let cell = Reg::<Ptr>::new(cell_id);
                self.free_cell_content(&cell);
                // Card P3a-2: the parked keeps ride the cell's own free.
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

    /// Card P3g: the function whose body is currently lowering
    /// (None = the root chunk) — the owner coordinate for capture
    /// lookups.
    pub(super) fn current_fn_node(&self) -> Option<NodeId> {
        self.instance_chain
            .last()
            .and_then(|id| self.shape.instances.get(id))
            .and_then(|info| info.fn_node)
    }

    /// Card P3g: is THIS carrier (by its live binding's declaring
    /// owner + depth + name) a captured binding of the current fn?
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

    /// Card F6a round 2: claim one table-header free for the CURRENT
    /// block. Returns false when the register already freed in this
    /// block — the caller skips its emission (a second free of a
    /// register is a fatal double free; see the `block_freed` field).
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
        // Card P3f: the pop's deaths ride AHEAD of the scoped drains
        // and the cell frees (the emit_root_frees order) — the boxes
        // stay live for the exit-site resolution, and a displaced row
        // frees before any housing or cell teardown can reach it
        // first. Closes that ran `emit_scope_frees` already retired
        // this scope's entries, so this is the fallback for closes
        // without one: no stash means the deaths all fire
        // (self-arbiting).
        let cov = std::mem::take(&mut self.exit_cover_stash);
        self.emit_keep_deaths_at(self.scopes.len() - 1, &cov);
        // Card P3e: the scoped deferred-box drain — the boxes whose
        // drain scope died with this block free their detached rows
        // here, ahead of every housing/cell free on the exit (the
        // boxes are still live: their envs drain later). The emitted
        // entries leave the map: each scope exit drains its own paths,
        // and an exit whose path never minted the box must never emit
        // its register.
        self.emit_detached_cell_frees_from(self.scopes.len() - 1, true, None);
        // Card F2+F3: the block's minted envs drain at its close —
        // after the keep deaths and the deferred-box drains, before
        // the scope's own cell frees (the env teardown owns its cells'
        // deaths; the escaped envs' stamps were lifted past this scope
        // and stay). Every in_block close rides this — a fn body's
        // FnExit, a while body's, an if arm's, an expansion's.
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
        // Card P3f: the pop's deaths ride AHEAD of the scoped drains
        // and the cell frees (see `in_block`) — closes that ran
        // `emit_scope_frees` already retired this scope's entries, so
        // this tail is the fallback for closes without one.
        let cov = std::mem::take(&mut self.exit_cover_stash);
        self.emit_keep_deaths_at(self.scopes.len() - 1, &cov);
        // Card P3e: the scoped deferred-box drain (see `in_block`) —
        // the do-block's dying boxes free their rows ahead of the
        // scope's own cell frees.
        self.emit_detached_cell_frees_from(self.scopes.len() - 1, true, None);
        // Card F2+F3: the do block's minted envs drain at its close
        // (see `in_block`) — the escaped envs' lifted stamps survive
        // it, the block-local ones free here.
        self.emit_scoped_env_frees(self.scopes.len() - 1, true);
        self.free_dead_scope_cells(&cells);
        self.scope_shadowed.pop().expect("index-aligned");
        self.scopes.pop();
        r
    }

    /// The current lowering instance: the inlined body's minted kid
    /// (the pack's §2.2 seam); ROOT for the outermost extent.
    pub(super) fn current_instance(&self) -> InstanceId {
        self.instance_chain
            .last()
            .copied()
            .unwrap_or(InstanceId::ROOT)
    }

    /// The carrier's reconstituted binding key at the free's site.
    /// O2.5 (F1): the key is the DECLARING binding's — `decl_depth`
    /// stamped at declare time — never the current nesting. The own
    /// facts key a rebind (and every exit state) at the declaring
    /// binding's key (the walk's find-map resolves the assignment's
    /// name by scanning back), so a rebind or an exit free inside a
    /// nested scope must reconstitute the same key the solve recorded;
    /// the current walk depth would name a binding that was never
    /// declared there and the lookup would silently miss.
    fn suppressed_key_of(&self, carrier: &str) -> Option<BindingKey> {
        let local = self.peek_var(carrier).ok()?;
        Some(BindingKey {
            depth: local.decl_depth,
            name: carrier.into(),
            generation: local.binding_gen,
        })
    }

    /// O2-Q3: the alias-of-upvalue discharge — a scope/diverting exit
    /// free whose carrier borrows an upvalue is dropped (the box's
    /// own teardown or the outer owner frees the row exactly once).
    /// The decision is the carrier's STATE at the exit, never its
    /// name (P5's `u` rebinds to an owned row — a name-based rule
    /// would leak it).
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

    /// C-1: the rebind-release suppression — the carrier's
    /// pre-rebind state borrowed an upvalue, so the legacy rebind
    /// grant's release of that row is wrong across the capture
    /// boundary (the creator's box or the outer owner frees it).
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
        // O3.5 Fix #1: the plain families just emitted are the pop's
        // coverage — stashed for the scope-pop death hook (the arm
        // families are never coverage; the pop takes the stash).
        let cov = self.exit_covered_carriers(&frees, &pt);
        self.exit_cover_stash = cov.clone();
        // Card P3f: the deaths ride AHEAD of the housing frees (the
        // emit_root_frees order) — a housed row's detached free no-ops
        // into the housing's own sweep, while a displaced row frees
        // before any housing can reach it first; the exit-site
        // resolution reloads a boxed carrier's slot while the box is
        // still live. The pop hooks' own deaths turn into a no-op
        // for closes that ran this (the entries retired here).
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
                            // Card F6a hardening (compile-diff RC-2): a
                            // keep whose borrower is not in this scope
                            // stack names a CALLER binding when a
                            // compiled body lowers — the inline splice
                            // resolves it against the live caller
                            // scopes, but the isolated compiled body
                            // cannot (one body, many callers). The
                            // cross-frame keep is the interprocedural
                            // ownership question; refuse it by name
                            // instead of the resolver's bare Undeclared.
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

    /// O3b: resolves the derived keep verdicts by their exact
    /// `BindingKey` across the active scope stack and registers each
    /// borrower's pending death (the keep detaches the row; the legacy
    /// exit planning froze before the solve ran, so the keep owes the
    /// row its single free). O3.5 Fix #4: a `KeepShape::Slot` carrier
    /// registers too — an unpoisoned BoxedBorrower box covers NOTHING
    /// (its teardown never sweeps its content — PF-O35-SLOT), so the
    /// death keys the carrier's own binding identity and holds the keep
    /// register (the unboxed row; registers are never reused in this
    /// IR); the exact-site dedup skips it wherever the exit covers the
    /// carrier.
    pub(super) fn resolve_own_keeps(
        &mut self,
        verdicts: &[KeepVerdict],
    ) -> Result<Vec<Reg<Ptr>>, LowerError> {
        // Card P3e pass 1: resolve every verdict's binding EXACTLY
        // once — `read_var_key` emits the cell view's load for a
        // cell-backed binding, so a repeated resolution would
        // duplicate the load (two env-face keeps over ONE closure
        // binding share it — the multi-face face).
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
        // Card P3e: the drain scope — the OUTERMOST kept borrower's
        // declaring LOWERER scope index across this store's verdicts.
        // A deferred box dies when that scope dies: a cross-frame
        // borrower (a caller's closure over the same row) lifts the
        // death past this frame's return, a block-local borrower drains
        // at the block's exit.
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
                        // Card P3f: the verdict's orphan evidence rides
                        // with the death (the Name arm's passthrough) —
                        // only the `return b` rematch consults it (the
                        // P2c statement-end upgrade gates), so a
                        // returned Slot borrower's kept row frees
                        // unconditionally at the caller while every
                        // non-returning exit stays on the conditional
                        // detached form and co-housed survivors keep
                        // their downgrade.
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
                    // Card P3e: the escaped closure's env face — the
                    // closure binding's register IS its minted env
                    // (possibly a phi joining the mint with the nil
                    // fallback), the face entry maps the captured
                    // borrower's name to its box, and the box's slot 0
                    // holds the row. The chain loads the row exactly
                    // the way the closure body's own face reads do
                    // (`enter_env_ctx`), and the box's content death
                    // defers to the min-scope drain with the dedup
                    // flag (two expansions' boxes over ONE row free it
                    // exactly once at the exit).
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

    /// Registers the pending death of one kept borrower — unless the
    /// carrier is a desugar temp: the `tuple$` temps latch their rows
    /// into the tuple's name targets, and the target's own legacy
    /// release owns the row's single free (`$` cannot appear in a user
    /// identifier, so the skip is collision-proof). O3.5: the name-based
    /// `death_planned` skip retired — the per-exit-site coverage dedup
    /// decides at each hook (Fix #1), so a carrier the legacy frees at
    /// ONE exit no longer silences a death owed at every other (the
    /// measured P3_shadow and A7b faces). Card P3b: the death's KEY is
    /// the declaring LOWERER scope index (`scope_idx` — the coordinate
    /// the pop hooks' exact-depth match and the return-edge rematch
    /// scan both read), while `walk_depth` (the declaring walk depth)
    /// rides inside the death for the walk-coordinate lookups
    /// (`self.captured`, the shape's own maps). The declaring binding's
    /// identity rides in `local` (resolved by `read_var_key`).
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
        // Card P3c: an env-mounted cell view stands for a box the
        // closure's ENV owns — the box (and its content row) outlives
        // every individual call expansion, so a death keyed through the
        // view would fire at this expansion's pop and free a row a
        // later call's expansion still reads (the per-call UAF: the
        // escaped `g` called twice reads its kept row every time). The
        // content row's death defers to the env teardown — the box's
        // own sweep wherever the env dies (the poisoned BoxedBorrower's
        // C-2 content free; Card P2d's detached reclaim for the
        // escaped faces) — never to the expansion's pop. The guard
        // reads the view's PROVENANCE (the env the face was read from).
        // Card P2d: the deferred row still owes a free — the borrower
        // box's content death lands in `detached_cell_frees` and the
        // exit paths emit the detached free (a NON-owning box sweeps
        // nothing; an owning box's sweep owns its content — no
        // deferral).
        if let Some(env_reg) = local.env_origin {
            if !local.cell_owns {
                // Card P3e: the pre-P3e deferrals keep the program-exit
                // drain scope and the plain sequential emission (the
                // dedup flag stays off — the pre-P3e faces emit
                // byte-identically).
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

    /// O3.5 Fix #1: does THIS exit-free entry free its carrier's row
    /// at THIS exact exit? The read-only mirror of `emit_frees`'
    /// classification: a suppressed entry, a boxed-owner/non-table cell
    /// and a foreign-site entry free nothing here; any detached flag
    /// covers (the danger is only a second free).
    fn exit_entry_covers(&self, f: &DoExitFree, pt: &PointKey) -> bool {
        let Ok(carrier) = self.peek_var(&f.carrier) else {
            return false;
        };
        if matches!(carrier.ty, Ty::Closure(_) | Ty::ClosureSet(_)) {
            // emit_frees panics on this face; the verdict is moot.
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

    /// O3.5 Fix #1: the carriers whose rows a same-exit legacy free
    /// touches. The `arm_*` families are NEVER coverage — a
    /// tag-conditional arm free fires on one arm's path only, and the
    /// death is self-arbiting there (the measured ffi_mixed rule); the
    /// hooks only ever pass the plain families.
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

    /// Card P3f: the death key's declaring binding, resolved by its
    /// exact scope slot — the exit-site resolution reads the LIVE
    /// local's register coordinates (the dominating declaration reg or
    /// the join phi; the box for a cell-backed binding), never the
    /// store-site register the death captured.
    fn lookup_live_local(&self, key: &(usize, String, u64)) -> Option<&Local> {
        self.scopes
            .get(key.0)
            .and_then(|s| s.get(&key.1))
            .and_then(|local| {
                (local.scope_idx == key.0 && local.binding_gen == key.2).then_some(local)
            })
    }

    /// Card P3f: the death's TEARDOWN ORDER coordinate — the binding's
    /// own register (the box for a cell-backed binding, else the
    /// dominating pointer reg), falling back to the death's saved
    /// register for the synthetic `$ret#…` keys (no binding). Descending
    /// order frees the deeper scopes first and, within one scope, the
    /// later-declared (inner) borrower's row before the outer housing
    /// containing it.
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

    /// Card P3f: the row a pending death frees, resolved AT THE EXIT —
    /// a cell-backed binding reloads its box's slot 0 right here (the
    /// emission dominates every use — the Helium dominance face), an
    /// unboxed binding rides its own dominating declaration/phi
    /// register, and the synthetic `$ret#…` keys (no live binding) keep
    /// the carried register. Must run while the box is still live —
    /// every caller emits the deaths ahead of the housing and cell
    /// frees.
    fn resolve_death_reg_at_exit(
        &mut self,
        key: &(usize, String, u64),
        death: &PendingDeath,
    ) -> Reg<Ptr> {
        if let Some(local) = self.lookup_live_local(key).cloned() {
            if let Some(box_reg) = local.cell {
                // Card F4 (Option b): the joined env's arm-minted box
                // re-derives through the joined register at the drain.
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

    /// O3.5 Fix #1: the per-entry emission rule at one hook — the
    /// carrier's Local resolves on the current scope stack; an entry
    /// the exit's coverage names (with the Local's own
    /// `(decl_depth, binding_gen)` matching the entry's key) skips, and
    /// on a scope pop or the root removes (the row's single free is
    /// owned there; a diverting edge skips WITHOUT removal, each edge
    /// being its own path). A box-owned carrier skips at every exit:
    /// the box's teardown owns the content row's death (a BoxedOwner's
    /// sweep wherever the box dies; a poisoned BoxedBorrower's content
    /// free — the reconcile's C-2 note, the detached row's only free).
    /// An unpoisoned BoxedBorrower covers nothing (PF-O35-SLOT): the
    /// death IS the row's free (the measured A8 heal). Everything else
    /// fires — the mechanical safety invariant: a pending death only
    /// fires on a row no same-exit legacy free will touch afterwards;
    /// the coverage sets are that invariant's encoding. Card P3f: the
    /// firing path resolves the row AT THE EXIT (the live binding's box
    /// reload or its dominating register — never the store-site
    /// register), and a diverting edge fires its OWN path's copy
    /// WITHOUT removing the entry (the owning close retires it;
    /// removing here strands the fall-through's displaced row — the
    /// early-return leak face).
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
        // The mechanical safety invariant, stated: a pending death only
        // fires on a row no same-exit legacy free touches afterwards —
        // the coverage sets above are that invariant's encoding.
        debug_assert!(
            !self.peek_var(&key.1).is_ok_and(|l| {
                l.scope_idx == key.0 && l.binding_gen == key.2 && covered.contains(&key.1)
            }),
            "a pending death fired on a carrier a same-exit legacy free also frees"
        );
        let death = if owning_exit {
            self.keep_deaths.remove(&key)
        } else {
            // Card P3f: the diverting edge fires its OWN path's copy and
            // KEEPS the entry — the owning close retires it (covered →
            // removed, uncovered → one last fire on the paths that
            // fall through). Removing here would consume the death on
            // the EARLY edge's lowering only, stranding the
            // fall-through paths' displaced row (the early-return
            // leak face).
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

    /// Emits the pending deaths of every binding declared in the scope
    /// the caller is about to pop — the scope stack's index IS the
    /// declaring walk depth (`capture_owner` resolves by it).
    pub(super) fn emit_keep_deaths_at(&mut self, scope: usize, covered: &BTreeSet<String>) {
        let mut keys: Vec<(usize, String, u64)> = self
            .keep_deaths
            .range((scope, String::new(), 0)..)
            .take_while(|((depth, _, _), _)| *depth == scope)
            .map(|(k, _)| k.clone())
            .collect();
        // Card P3f: the deaths tear down by DESCENDING (scope, reg) —
        // the deeper scopes first and, within one scope, the inner
        // borrower's row before the outer housing containing it (the
        // map's alphabetical order freed `a_outer` before `z_inner` and
        // reached the inner row through freed housing memory).
        keys.sort_by(|a, b| {
            let ord_a = self.keep_deaths.get(a).map(|d| self.death_order_key(a, d));
            let ord_b = self.keep_deaths.get(b).map(|d| self.death_order_key(b, d));
            ord_b.cmp(&ord_a).then_with(|| b.cmp(a))
        });
        for key in keys {
            self.emit_keep_death_at_exit(key, covered, true);
        }
    }

    /// The diverting-edge hook (a `break` or a `return` crossing
    /// `base` scopes): covered entries skip WITHOUT removal (each edge
    /// is its own path); the rest fire WITHOUT removal either (Card
    /// P3f — the owning close retires them). O3.5 Fix #2a: an entry
    /// whose register IS the returned register — or whose binding key
    /// matches the returned `Expr::Identifier` (Card P3f's
    /// `escape_key`: a boxed borrower's fresh box slot load at the edge
    /// can never equal the store-time register) — is REMATCHED onto the
    /// return channel instead of firing. The rematch hand-off no longer
    /// retires the entry: sibling `return b` edges rematch it again and
    /// the frame's return_deaths dedupes the carries, while the owning
    /// FnExit close fires-or-retires it for the paths that never
    /// returned.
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
        // Card P3f: the same descending (scope, reg) teardown order as
        // the pop hooks (see `emit_keep_deaths_at`).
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
                // Card P3f: the rematch is a diverting edge's hand-off —
                // the entry STAYS pending (this edge is not the row's
                // only exit: the owning FnExit close retires it on the
                // paths that never returned). A boxed borrower's `return
                // b` matches through `escape_key` (the fresh box slot
                // load at THIS edge can never equal the store-time
                // register), and duplicate carries from sibling `return
                // b` edges deduplicate at the frame's return_deaths
                // extend.
                rematched.push((key, escape.id, orphaned, displaced_allocs));
                continue;
            }
            self.emit_keep_death_at_exit(key, covered, false);
        }
        rematched
    }

    /// O3.5 Fix #2a: the rematched return-edge deaths no binding claimed
    /// — resolved at the enclosing statement's end, after the caller's
    /// last read of the result. An entry the statement's planned frees
    /// cover drops (the row's single free is owned there); the rest emit
    /// `alm_tbl_free_detached` on the result register (the row was
    /// spared at the return edge and nothing re-housed it — a binding
    /// consumer would have re-keyed the entry away first). The lookup
    /// guards each entry: a consumer's re-key removed it or moved its
    /// register, and a later rematch (`return h()` chaining through the
    /// outer frame) took it before this statement ended.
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
                // Card P2c: an ORPHANED row (the store displaced every
                // row its borrower held — the row left its housing with
                // this store, and the compile-accepted language refuses
                // a surviving second housing) owes its single free here
                // with no other claimant left; the unconditional free
                // is exact. A co-housed row (a borrower still holding a
                // row the store did not displace — the flow-joined
                // mixed-housing faces) stays on the conditional
                // detached free (the runtime skips a row whose housing
                // never released it — the shared-housing soundness).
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

    /// The registers the statement's own planned frees release — the
    /// sites `stmt_temp_frees` names and the return-edge keep temps,
    /// resolved through the site registers. A call result's row freed
    /// here covers its rematched death.
    fn stmt_result_frees(&self, stmt: &Stmt) -> Result<BTreeSet<RegId>, LowerError> {
        let mut out = BTreeSet::new();
        if let Some(temps) = self.shape.stmt_temp_frees.get(&stmt.id()) {
            for t in temps {
                if let Some(&(reg, _)) = self.handles.site_regs.get(&t.site) {
                    out.insert(reg.id);
                }
            }
        }
        // O7: the derived keep-temps rows (the by_site bases at the
        // return edge) — the rpkt transport's successor in the
        // rematched-death cover.
        if let Some(rows) = self.shape.exit_edge_frees.get(&stmt.id()) {
            for f in rows.iter().filter(|f| f.by_site) {
                if let Some(&(reg, _)) = self.handles.site_regs.get(&f.site) {
                    out.insert(reg.id);
                }
            }
        }
        Ok(out)
    }

    /// Emits one pending death: `alm_tbl_free_detached` — the runtime
    /// frees a detached row exactly once and silently skips a row whose
    /// housing never released it (a keep whose store displaced a
    /// different occupant than the model feared). The edge-scope
    /// emissions keep the conditional form — the unconditional upgrade
    /// is the rematched death's alone (the caller's statement end,
    /// after the last read). Card P3f: the pointer resolves through the
    /// live binding (the dominating box reload or declaration reg —
    /// never the store-site register), so a rebind lowering after a
    /// conditional-arm store cannot reference the arm's load from the
    /// join. The on-rebind caller fires BEFORE `update_var` overwrites
    /// the binding, so the reload still sees the OLD row.
    fn emit_keep_death(&mut self, key: &(usize, String, u64)) {
        if let Some(death) = self.keep_deaths.remove(key) {
            let row = self.resolve_death_reg_at_exit(key, &death);
            if !self.claim_block_free(row.id) {
                return;
            }
            self.emit(bridges::table_free_detached(row));
        }
    }

    /// Drops one pending death without emitting (the legacy's own
    /// rebind release frees the kept row at this same statement).
    fn drop_keep_death(&mut self, key: &(usize, String, u64)) {
        self.keep_deaths.remove(key);
    }

    /// The rebind face of the pending deaths: the carrier's register is
    /// about to be overwritten, so the kept row's free fires here —
    /// unless the legacy's rebind grant already frees the carrier's
    /// pre-rebind row at this same statement.
    pub(super) fn emit_keep_death_on_rebind(&mut self, stmt: &Stmt, name: &str) {
        let Some(local) = self.peek_var(name).ok() else {
            return;
        };
        // Card P3b: the death key is the declaring LOWERER scope index
        // (the same coordinate the pop hooks match); `decl_depth` stays
        // the walk-coordinate stamp on the Local.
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
            // C-1 (O2): the suppressed carrier's release is dropped
            // whole — the creator's box or the outer owner frees the
            // row exactly once.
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

    /// Card P2e: the captured carriers' content rows at a
    /// Closure-typed return — the keeps a dying housing's sweep needs
    /// so it cannot free a row the returned closure still reads (the
    /// pinned `own_p2e_slot_box_escape_no_overwrite*` faces and the
    /// conditional-overwrite/mixed-capture witnesses). The keep holds
    /// the ROW pointer (the cell's content, `table-get cell[0]`), never
    /// the box pointer. Emits the unbox reads — call only when a
    /// non-detached free row actually survives (a coverage-skipped row
    /// must not mint dead reads; the frozen IR goldens stay put).
    pub(super) fn closure_escape_keeps(&mut self) -> Vec<Reg<Ptr>> {
        let mut keeps: BTreeMap<RegId, Reg<Ptr>> = BTreeMap::new();
        // Card P3g: each captured (owner, depth, name) resolves against
        // the LIVE binding — a captured carrier of an ENCLOSING fn (a
        // helper h() returning a closure over outer's r) is protected
        // too, while unrelated same-name locals never match.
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
            // Card F4 (Option b): the joined env's arm-minted box
            // re-derives through the joined register at the drain.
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
        // Card P2a: the enclosing frame returned a Closure-typed value —
        // its captured carriers' rows escape with the closure, so their
        // DETACHED faces skip emission (the measured direct-call
        // box-escape UAF: the unboxed inner row died at the fn exit
        // while the returned closure still read it). Non-detached frees
        // keep their faces — the housing row's own free is untouched.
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
            // O3.5 Fix #1: the skip verdict is the shared
            // classification's — the pending-death coverage reads the
            // same predicate.
            if !self.exit_entry_covers(f, pt) {
                // Card P3a-2: a box-owned carrier's skip hands the
                // content row's death to the cell's teardown — the
                // planned keeps (the housed rows the box's sweep must
                // spare) ride along, resolved here while their ghost
                // registers are known.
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

        // Card P2e: a Closure-typed return carries its captured
        // carriers' rows out of every dying housing this edge sweeps —
        // a dying local's non-detached free must KEEP them (the
        // no-overwrite escape face: the row still sits in the housing's
        // slot, and the plain sweep would free it under the closure —
        // the pinned `own_p2e_slot_box_escape_no_overwrite*` faces).
        // The keep holds the ROW pointer (the cell's content,
        // `table-get cell[0]`), never the box pointer. A keep that
        // names the freed row itself rides the existing self-keep skip
        // (the free is dropped; the captured housing leaks, never
        // UAFs). The rows only ever gain keeps here — no free is added,
        // so a face the sweep could legitimately free keeps freeing.
        // Computed only when a non-detached row actually survives to
        // this point (a coverage-skipped row must not mint dead
        // unbox reads — the frozen IR goldens stay put).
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
        // Card F4 (audit 2, e4 receipt): ROOT-DECLARED cells (they
        // dominate the root exit) drop holders whose envs are no
        // longer registered — an expansion's loop-carrier entries
        // moved to its frame's carrier deaths, and the stale holder
        // would block the unheld pass below forever, leaking the box
        // and its row past the expansion. The root exits run after ALL
        // user code, so the pruned box dies exactly once here. Cells
        // minted inside expansions or loops (NOT dominating the root)
        // keep their holders untouched: their deaths are the carrier
        // deaths' per-edge path frees, and an unheld-pass free here
        // would name a non-dominating register. Live carriers
        // (root-level loops' phis are registered entries) keep their
        // holders and their exact existing drains.
        if !self.scope_cells[0].is_empty() {
            for (&cell, holders) in self.binding_cells.iter_mut() {
                if self.scope_cells[0].contains(&cell) {
                    holders.retain(|h| self.env_regs.iter().any(|e| e.reg.id == h.id));
                }
            }
        }
        // O3b: the root scope's derived-keep pending deaths — the
        // detached rows the root's borrowers still hold die here; the
        // root's own exit frees are the coverage (the deaths emit
        // first, so a covered carrier's row is the root free's alone).
        let cov = self.exit_covered_carriers(&self.shape.root_exit_frees, &PointKey::RootExit);
        self.emit_keep_deaths_at(0, &cov);
        // Card P2d: the deferred borrower-box content frees ride ahead
        // of the housings and the env teardown — every box is still
        // live here (its env has not drained), the detached free
        // reclaims a detached kept row exactly once, and a still-housed
        // occupant no-ops (its housing's own frees own it).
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
        // Card F2+F3: the env teardown rides the scoped drain — every
        // env still live at the root exit drains here (the scope
        // closes already retired their own), the root's unheld pass
        // following exactly as before.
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
            // Card P3a-2: the parked keeps ride the cell's own free.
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
        // O2.5 (F1): the declaring walk depth, stamped once here — at
        // declare time `cur_walk_depth()` IS the declaring depth (the
        // same key the walk's find-map records for the binding).
        let decl_depth = self.cur_walk_depth();
        // Card P3c: only a SAME-DECLARING-DEPTH predecessor is the
        // walk's shadowing predecessor. An env-mounted cell view
        // (Card P3c: `decl_depth` = the CAPTURED binding's walk depth)
        // sits in the same lowerer scope as this expansion's body
        // locals but is NOT a binding of it — bumping past it would
        // stamp the body local with a generation the walk's key never
        // carries (`local r = {42}` shadowing a captured `r`: the
        // walk says generation 0 at the body's depth, a blind bump
        // says 1) and every planned key for the body local would
        // resolve to nothing. The view still parks into
        // `scope_shadowed` either way — under the VIEW's own walk
        // depth — so the pre-shadow keyed reads of the captured
        // binding keep resolving after the body local overwrites the
        // scope's map entry, at any expansion nesting.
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
        // O4b (the lift): the classification IS the owns verdict for
        // boxed table cells — the arms are the solve's verdicts
        // rendered, never the walk's name set. The lookup key is the
        // current instance + the binding's reconstituted key (PF-O2-3).
        // `BoxedOwner` owns outright — a rebound store routes through
        // the cell and the runtime's store law reclaims the displaced
        // occupant exactly once. A write-driven `Conflicted` never
        // owns — the grant's displacement lane frees the pre-epoch row
        // once; the snapshot-simultaneous conflict never reaches here
        // (the reconcile refused it at Stage::Analyze).
        // `Unclassified`/miss (the gated-off `OwnFacts::empty()`, or a
        // non-captured cell) falls back to the legacy verdict exactly.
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
        // O3b: a binding that inherits a kept row's register (the
        // tuple latch `x, a[0] = a[0], {...}` binds the value temp's
        // register to `x`; `local y = r` binds r's own register to y)
        // inherits its pending death too — the row's single free
        // follows the row, not the binding that held it at the store.
        // Card P3b: the inherited death re-keys onto the RECEIVING
        // binding's own coordinates — the lowerer scope index it was
        // just inserted at (`depth`) and its walk depth (`decl_depth`).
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
        // O4b (the lift): the view renders the same verdict the box's
        // declaration did — an owning cell keeps its ownership across
        // the capture boundary (a borrower stamp under an owning box
        // double-frees: the grant's explicit free races the store's
        // runtime reclaim). The lookup is declare_var's, keyed at the
        // CAPTURED binding's key, under the CURRENT instance.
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
        // Card P3b: the cell view is its own expansion-scope local —
        // its death key is the scope it was inserted at.
        // Card P3c: the view STANDS FOR the captured binding — its
        // identity stamps are the CAPTURED binding's walk coordinates
        // (`cap_depth`, `cap_gen`), never the expansion's current
        // nesting: the planned keys (keeps, loop plans) name the
        // captured binding at its declaring key, and a view stamped at
        // `cur_walk_depth()`/gen 0 cannot answer them (the key-desync
        // ICE). `env_origin` records the env the face was read from —
        // the keep-death skip's trigger AND the provenance the view
        // construction verifies a stand-in real binding against (the
        // box's holder list must name this env): the box lives in the
        // closure's env, outlives every call expansion, and its
        // content row's death defers to the env teardown.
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

    /// O4b (the cutover): the keep-aware store into an owning cell —
    /// the displaced occupant's reclaim spares the grant's keeps (the
    /// borrowers the grant planned to survive the displacement). An
    /// empty keep list degrades to the plain reclaim.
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

    /// O3.5 Fix #3: the assignment's register-inheritance remap,
    /// mirroring declare_var's — an incoming register that IS (or was
    /// moved from: the expression lowering reads a name into a fresh
    /// hint register, so the death's register is the move's source) a
    /// kept row's register re-keys the row's pending death onto the
    /// target binding, holding the incoming register the target now
    /// carries (for a boxed target that is the row written into slot 0,
    /// and `free_detached` frees the row itself — correct regardless of
    /// later slot-0 overwrites). The ordering at the valued-Assignment
    /// site is already correct: emit_keep_death_on_rebind precedes
    /// `update_var`, so the old death fires or drops first and a single
    /// map slot is never clobbered while still owed.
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
            // Conservative carry: the re-keyed death is orphaned only
            // when EVERY inherited entry was orphaned with non-empty
            // displaced evidence (any co-owner evidence, or a wiped
            // vacuous set, stays with the conditional detached free),
            // and the displaced allocs union — the return-edge
            // dying-sweep test needs the full origin set.
            let orphaned = inherited
                .iter()
                .all(|(_, orphaned, allocs)| *orphaned && !allocs.is_empty());
            let mut displaced_allocs: BTreeSet<AllocId> = BTreeSet::new();
            for (_, _, allocs) in &inherited {
                displaced_allocs.extend(allocs.iter().copied());
            }
            for (old, _, _) in &inherited {
                self.keep_deaths.remove(old);
                // Card P3b: the re-key lands on the target binding's
                // own coordinates — its lowerer scope index (the slot
                // the binding lives in) and its walk depth.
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
        // O3.5 Fix #3: the assignment's register-inheritance remap —
        // see `rekey_deaths_onto_target`.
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
                // O4b (the cutover): the owning box's reclaim spares
                // the grant's keeps — the borrowers survive the
                // displacement exactly as the grant planned.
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

    /// Resolves a planned binding by IDENTITY (name + declaring walk
    /// depth + generation), innermost scope first. No raw-index lookup:
    /// a callee's scopes ride the caller's inlined stack, so indexing
    /// `self.scopes` by the walk depth lands on whichever binding
    /// happens to sit at that merged position — a caller's same-name
    /// do-local once captured a callee's parameter through it
    /// (O7b's s4_shadow face). `decl_depth` is stamped from
    /// `cur_walk_depth()` at declare time, so the match is in the same
    /// coordinates as the walk's BindingKey.
    pub(super) fn capture_owner(
        &self,
        name: &str,
        depth: usize,
        binding_gen: u64,
    ) -> Option<Local> {
        // Card P3c: the shadowed bindings ride one map PER SCOPE
        // (`scope_shadowed`, index-aligned with `self.scopes`), each
        // parked under the binding's own WALK depth — so this scan
        // interleaves the live and parked candidates at every scope,
        // innermost first. Card P3b's single flat map keyed parks by
        // the parking scope's absolute index while lookups keyed walk
        // depth: the two coincide only in root-rooted expansions, and
        // a `do g() end` expansion parked its view at index 2 while
        // the keep's `(1, "r", gen)` lookup missed (the measured ICE).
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

    /// Card P3c: the MINT register behind a mount-time env value. The
    /// call's closure value rides PHIS between the env's mint (the
    /// register `store_env_cells` filed into `binding_cells`) and the
    /// call expansion that mounts it (`local c2 = L1()` joins the
    /// minted env with the nil fallback path) — the face READS must
    /// keep using the mounted register (the only one defined on every
    /// path), but the views' PROVENANCE stamp needs the mint register
    /// the holder lists know, or `capture_owner_for_view`'s
    /// stand-in verification can never match a real origin through a
    /// phi (the measured cap_audit_cap_cross_frame_* golden moves).
    /// A register that is a minted env answers for itself; a phi's
    /// PTR-typed inputs are followed (cycles guarded). A phi joining
    /// exactly ONE minted env resolves to it; a phi joining SEVERAL
    /// DISTINCT minted envs (`if c then g = make1() else g = make2()
    /// end`) is ambiguous — the stamp falls back to the mounted
    /// register, the provenance check simply misses, and the view
    /// stands for itself (the safe fallback: never pick one env
    /// arbitrarily). Anything else answers for itself the same way.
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

    /// Card P3c: the view-CONSTRUCTION flavor of `capture_owner` —
    /// resolves the binding a captured face STANDS FOR, verifying
    /// PROVENANCE before a real binding may stand in for an env-mounted
    /// view. The keyed READS (`read_var_key`) keep the plain scan: a
    /// planned key names the env-mounted face inside an expansion (the
    /// ICE fix), and the face is the walk's answer even when an outer
    /// frame carries a same-key local. But a VIEW CONSTRUCTION (an env
    /// mint's face store, a non-escaped callee's capture views) that
    /// resolves through an outer view re-homes the box under the
    /// view's register: `binding_cells` holders, the env sweeps' keeps,
    /// and the frozen IR goldens all move with it (the measured
    /// cap_audit_cap_cross_frame_* / cap_cell_backed faces). The real
    /// origin usually sits BELOW the view (the env's face was copied
    /// from it at mint time), so when the found binding carries env
    /// provenance, the scan below the view's scope accepts a real
    /// stand-in ONLY if its cell is the very box the env holds —
    /// `binding_cells[cell]` must list the mounting env among the
    /// holders (`store_env_cells` registered exactly that at mint
    /// time). A sibling frame's same-key local shares the walk's
    /// AST-nesting depth but not the box (its holders name its OWN
    /// env), and is rejected: the `other(g)` cross-frame store hijack
    /// (the measured silent `1 1 9` vs Lua's `1 9 77`). When no
    /// verified stand-in exists — the real binding is off-stack (the
    /// escaped factory's inner literal) — the view itself answers.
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

    fn null_moved(&mut self, src: &str) -> Result<(), LowerError> {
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
                self.null_moved(&src)?;
            }
        }
        Ok(())
    }
}
