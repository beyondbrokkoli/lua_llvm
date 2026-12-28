use super::*;

impl<'a> IrLowerer<'a> {
    // ------------------------------------------------------------------
    // Card F6b Stage 1: the fat-closure companion plumbing (dormant).
    //
    // A fat closure is the unboxed parallel SSA pair the oversight
    // ruled: the env word (today's closure value register — the minted
    // env table, or the null register for a capture-free callee) plus
    // the companion fn word (a `Reg<Ptr>` holding the callee's code
    // pointer, materialized by `bridges::fn_ptr` as
    // `%v = bitcast ptr @alm_fn_N to ptr`). The pair BORROWS its env:
    // the env word keeps the existing `ScopedEnv`/drain ownership and
    // every escape-lift law; the fn word is a plain SSA value with no
    // drop of its own.
    //
    // Stage 1 wired the side table; Stage 2a's mint (`note_fat_fn`) is
    // still the sole external writer, and the type-derived fat joins
    // (`mint_fat_join`) record the joins they mint. Every hook below
    // reads an empty map until a fat value exists, so the sealed
    // lanes' IR bytes are untouched. The Stage-2a plug points are
    // exactly the ones these hooks occupy: the `If` merge phis and the
    // return-edge fold (`mint_fat_join`), and `lower_compiled_call`
    // (the dispatch itself, reading `shape.fn_ret_fresh` through
    // `union_ret_fresh`). There is NO rebinding hook, by design:
    // `fat_fns` is keyed by the SSA register, which is immutable — a
    // register's companion fn word is fixed at its mint (or at the
    // phi/alias move that produced it), and `update_var_at` binds a
    // NEW register to a name without touching any register's pair (a
    // name-keyed re-key would clobber the live aliases that share the
    // old env register and overwrite the new register's own fn word on
    // `f = fn2`).
    // ------------------------------------------------------------------

    /// Record the fat pair: the env register's companion fn word. The
    /// Stage-2 mint at the closure's creation (and at every phi join
    /// that pairs a fresh fn word) is the sole caller under the
    /// Stage-1 guards, so this stays dormant (and `dead_code`-allowed)
    /// until that gate opens.
    #[allow(dead_code)] // Card F6b Stage 2 hookup: the creation-site mint
    pub(super) fn note_fat_fn(&mut self, env: Reg<Ptr>, fnp: Reg<Ptr>) {
        self.fat_fns.insert(env.id, fnp.id);
    }

    /// The companion fn word of an env register, if one is recorded.
    pub(super) fn fat_fn_of(&self, env: Reg<Ptr>) -> Option<Reg<Ptr>> {
        self.fat_fns.get(&env.id).copied().map(Reg::new)
    }

    /// Card F6b Stage 2a: the fat join — a `PhiRegs::Ptr` join whose
    /// merged type is a divergent closure set needs the fat value's fn
    /// word. Each arm contributes its fn word: a mono `Closure(node)`
    /// arm mints `bridges::fn_ptr` (`%v = bitcast ptr @alm_fn_N to
    /// ptr`) in its OWN tail block (the block's terminator is a
    /// separate field, so the append renders before it — the J2
    /// spelling), and an already-fat `ClosureSet` arm reuses its
    /// recorded fn word (the nested join built it). The fn words
    /// phi-join beside the env phi — `at: None` appends into the
    /// CURRENT (still-open) block; `Some(env_phi)` inserts into a
    /// closed header right after that env phi (the latch's carrier
    /// join) — and the joined env register records the pair for the
    /// dispatch. A join with any non-closure arm, or a fat arm with no
    /// recorded fn word, emits NOTHING and records nothing (not a fat
    /// join — the checker's laws keep those shapes away from a
    /// dispatch). Returns the joined fn word when one was minted.
    pub(super) fn mint_fat_join(
        &mut self,
        target_env: RegId,
        arms: &[(BlockId, AnyReg, Ty)],
        at: Option<(BlockId, RegId)>,
    ) -> Option<Reg<Ptr>> {
        // Pass 1: resolve every arm's fn word — no emission on a miss.
        // A NON-closure arm (the synthesized zero fallthrough of a body
        // whose every path returned, or a nil flow) carries a NULL fn
        // word: the edge is never executed (both arms returned), and a
        // nil closure's call is the reference's own error path.
        let mut words: Vec<(BlockId, Reg<Ptr>)> = Vec::with_capacity(arms.len());
        let mut mints: Vec<(BlockId, Reg<Ptr>, NodeId)> = Vec::new();
        let mut nulls: Vec<(BlockId, Reg<Ptr>)> = Vec::new();
        for (block, reg, ty) in arms {
            match ty {
                Ty::Closure(node) => {
                    let word = Reg::new(self.next_reg());
                    words.push((*block, word));
                    mints.push((*block, word, *node));
                }
                Ty::ClosureSet(_) => {
                    let fnp = self.fat_fn_of(Reg::new(reg.id()))?;
                    words.push((*block, fnp));
                }
                _ => {
                    let word = Reg::new(self.next_reg());
                    words.push((*block, word));
                    nulls.push((*block, word));
                }
            }
        }
        if words.is_empty() {
            return None;
        }
        // Pass 2: mint the mono arms' fn words and the null edges' zero
        // words in their own tails.
        let saved_block = self.current_block;
        for (block, word, node) in mints {
            self.current_block = block;
            self.emit(bridges::fn_ptr(word, format!("alm_fn_{}", node.raw())));
        }
        for (block, word) in nulls {
            self.current_block = block;
            self.emit(bridges::load_null(word));
        }
        self.current_block = saved_block;
        // The companion phi joins the fn words on the same edges —
        // beside the env phi, in its block, in its phi group.
        let fnp = self.next_reg();
        let args = words.iter().map(|(b, w)| (*b, AnyReg::Ptr(*w))).collect();
        let phi = bridges::phi(RegKind::Ptr, fnp, args);
        match at {
            None => self.emit(phi),
            Some((block, env_phi_reg)) => {
                let group = self.blocks[block]
                    .instrs
                    .iter()
                    .take_while(|ins| matches!(ins.view(), Instr::Phi(_)))
                    .count();
                let mut at = group;
                for (i, ins) in self.blocks[block].instrs[..group].iter().enumerate() {
                    if let Instr::Phi(crate::ir::PhiRegs::Ptr { target, .. }) = ins.view()
                        && target.id == env_phi_reg
                    {
                        at = i + 1;
                        break;
                    }
                }
                self.blocks[block].instrs.insert(at, phi);
                self.blocks[block].locs.insert(at, None);
            }
        }
        self.fat_fns.insert(target_env, fnp);
        Some(Reg::new(fnp))
    }
}

impl<'a> IrLowerer<'a> {
    pub(super) fn mint_env(&mut self, ptr: NodeId) -> Result<Reg<Ptr>, LowerError> {
        self.mint_env_impl(ptr, true)
    }

    /// Card F6b Stage 2a polish (Fix B): the join-edge mint — a FRESH
    /// env box for the home fn's own face. Never a memo hit (the
    /// memoized reg was minted on a different edge and does not
    /// dominate this one) and never memoized (an edge mints once).
    pub(super) fn mint_env_fresh(&mut self, ptr: NodeId) -> Result<Reg<Ptr>, LowerError> {
        self.mint_env_impl(ptr, false)
    }

    fn mint_env_impl(&mut self, ptr: NodeId, memo: bool) -> Result<Reg<Ptr>, LowerError> {
        let faces: BTreeMap<String, Ty> =
            self.shape.env_faces.get(&ptr).cloned().unwrap_or_default();
        let depths: BTreeMap<String, usize> = self
            .shape
            .env_face_depths
            .get(&ptr)
            .cloned()
            .unwrap_or_default();
        let gens: BTreeMap<String, u64> = self
            .shape
            .env_face_gens
            .get(&ptr)
            .cloned()
            .unwrap_or_default();
        let stmt = self.cur_stmt;
        if memo {
            let stmt = stmt
                .ok_or_else(|| LowerError(Diagnostic::lower("an env mint outside a statement")))?;
            let hit = self.env_memos.iter().position(|memo| {
                memo.stmt == stmt
                    && faces.keys().all(|n| {
                        !memo.depths.contains_key(n) || memo.depths.get(n) == depths.get(n)
                    })
            });
            if let Some(idx) = hit {
                let memo = &self.env_memos[idx];
                let reg = memo.reg;
                let stored = memo.stored.clone();
                self.store_env_cells(reg, faces, &depths, &gens, stored, Some(idx))?;
                return Ok(reg);
            }
        }
        let env_id = self.next_reg();
        let env = Reg::new(env_id);
        let flags = NewFlags {
            sparse: true,
            contains_tables: true,
            len_policy: LenPolicy::Reserve,
        };
        self.emit(bridges::table_new(env, Ty::Str, flags));
        // Card F2+F3: the mint stamps the env's drain scope — the
        // scope the env was minted into. A scope close frees the envs
        // whose lifetime ended with it; escape lifting lowers the
        // stamp when the env outlives the scope.
        self.env_regs.push(ScopedEnv {
            reg: env,
            drain_scope: self.scopes.len().saturating_sub(1),
        });
        let mut stored = BTreeSet::new();
        for name in faces.keys() {
            stored.insert(name.clone());
        }
        self.store_env_cells(env, faces, &depths, &gens, BTreeSet::new(), None)?;
        if memo {
            self.env_memos.push(EnvMemo {
                stmt: stmt.expect("the memo path checked cur_stmt above"),
                reg: env,
                stored,
                depths,
            });
        }
        Ok(env)
    }

    fn store_env_cells(
        &mut self,
        env: Reg<Ptr>,
        faces: BTreeMap<String, Ty>,
        depths: &BTreeMap<String, usize>,
        gens: &BTreeMap<String, u64>,
        already: BTreeSet<String>,
        memo: Option<usize>,
    ) -> Result<(), LowerError> {
        for (name, ty) in faces {
            if already.contains(&name) {
                continue;
            }
            let depth = match depths.get(&name) {
                Some(&depth) => depth,
                None => panic!(
                    "capture '{name}' has no recorded walk-scope depth \
                     in the face's depth map — the checker's face and \
                     the facts disagree on what the body captures: a \
                     structural desync, not a program error"
                ),
            };
            let binding_gen = gens.get(&name).copied().unwrap_or(0);
            let local = self.read_var_at(&name, depth, binding_gen);
            let key = self.next_reg();
            self.emit(bridges::str_key_const(
                Reg::new(key),
                crate::abi::str_key_of_bytes(name.as_bytes()),
            ));
            if let Some(cell) = local.cell {
                if let Some(holders) = self.binding_cells.get_mut(&cell.id) {
                    holders.push(env);
                }
                self.table_set(
                    env,
                    TableKey::Str(Reg::new(key)),
                    AnyReg::Ptr(cell),
                    &Ty::Str,
                )?;
            } else {
                let box_id = self.next_reg();
                let box_reg = Reg::new(box_id);
                self.emit(bridges::table_new(
                    box_reg,
                    ty.clone(),
                    NewFlags {
                        sparse: false,
                        contains_tables: false,
                        len_policy: LenPolicy::Reserve,
                    },
                ));
                let idx = self.next_reg();
                self.emit(bridges::load_int(Reg::new(idx), 0));
                self.table_set(box_reg, TableKey::Int(Reg::new(idx)), local.reg, &ty)?;
                self.binding_cells.insert(box_id, vec![env]);
                if matches!(ty, Ty::Tbl(_)) {
                    self.cell_contents
                        .insert(box_id, (local.decl_fn, depth, name.clone(), ty.clone()));
                }
                self.table_set(
                    env,
                    TableKey::Str(Reg::new(key)),
                    AnyReg::Ptr(box_reg),
                    &Ty::Str,
                )?;
            }
            if let Some(idx) = memo {
                self.env_memos[idx].stored.insert(name.clone());
                self.env_memos[idx].depths.insert(name, depth);
            }
        }
        Ok(())
    }

    pub(super) fn enter_env_ctx(&mut self, env: Reg<Ptr>, ptr: NodeId) -> Result<(), LowerError> {
        // Card P3c: the face READS ride the mounted register (the
        // call's closure value — possibly a phi joining the minted env
        // with the nil fallback path), but the views' PROVENANCE stamps
        // the mint register the `binding_cells` holder lists know
        // (`canonical_env_of`) — a phi-obscured stamp could never
        // verify a real origin stand-in.
        let origin = self.canonical_env_of(env);
        let faces: BTreeMap<String, Ty> =
            self.shape.env_faces.get(&ptr).cloned().unwrap_or_default();
        for (name, ty) in faces.clone() {
            let key = self.next_reg();
            self.emit(bridges::str_key_const(
                Reg::new(key),
                crate::abi::str_key_of_bytes(name.as_bytes()),
            ));
            let cell_id = self.next_reg();
            let cell = Reg::new(cell_id);
            self.emit(bridges::table_get::<Ptr>(
                cell,
                env,
                TableKey::Str(Reg::new(key)),
            ));
            // O4b (the lift): the verdict lookup keys the CAPTURED
            // binding (its walk depth + generation), not the frame.
            let (cap_depth, cap_gen) = self
                .shape
                .fn_capture_depths
                .get(&ptr)
                .and_then(|depths| depths.iter().find(|(n, _)| n.as_str() == name))
                .map(|(n, d)| {
                    (
                        *d,
                        self.shape
                            .fn_capture_gens
                            .get(&ptr)
                            .and_then(|g| g.get(n))
                            .copied()
                            .unwrap_or(0),
                    )
                })
                .unwrap_or((self.cur_walk_depth(), 0));
            let cap_owner = self
                .shape
                .fn_capture_owners
                .get(&ptr)
                .and_then(|m| m.get(&name))
                .copied()
                .flatten();
            self.declare_cell_view(
                name,
                cell,
                ty,
                LayoutVerdict::default(),
                cap_depth,
                cap_gen,
                cap_owner,
                origin,
            );
        }
        Ok(())
    }
}
