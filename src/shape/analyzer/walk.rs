use super::own::ArmTag;
use super::*;
impl Analyzer {
    pub(super) fn poison_moved(&mut self, depth: usize, name: &str) {
        let Some(slot) = self.walk.scopes[depth].get_mut(name) else {
            return;
        };
        let severed: BTreeSet<usize> = slot
            .shape
            .aliases
            .iter()
            .copied()
            .filter(|s| !is_root(s) && !is_ghost(s))
            .collect();
        if !severed.is_empty() {
            self.holds
                .moved_severed
                .entry(name.to_string())
                .or_default()
                .extend(severed);
        }
        slot.shape = TableShape {
            ty: Pending,
            layout: LayoutVerdict::default(),
            aliases: BTreeSet::from([MOVED_ROOT]),
            lineage: BTreeMap::new(),
        };
        slot.prov = None;
        // Card 60: the moved-away name carries no key const
        slot.key_const = None;
    }
    pub(super) fn note_adopt(&mut self, site: usize, line: usize, kind: AdoptKind) {
        let witness = AdoptWitness { line, kind };
        match self.lattice.adopt_witness.entry(site) {
            std::collections::btree_map::Entry::Occupied(mut e) => {
                let candidate = (witness.line, adopt_kind_rank(&witness.kind));
                let held = (e.get().line, adopt_kind_rank(&e.get().kind));
                if candidate < held {
                    e.insert(witness);
                }
            }
            std::collections::btree_map::Entry::Vacant(e) => {
                e.insert(witness);
            }
        }
    }

    pub(super) fn note_adopt_if_flipping(
        &mut self,
        _rec: Gate,
        site: usize,
        vt: &Ty,
        line: Option<usize>,
    ) {
        let cur = self.lattice.site_elem[site].clone();
        if let Some(kind) = first_any_flip(&cur, vt)
            && let Some(l) = line
        {
            self.note_adopt(site, l, kind);
        }
    }

    pub(super) fn walk_stmts(&mut self, rec: Gate, stmts: &[Stmt]) {
        for s in stmts {
            if let Err(err) = self.walk_stmt(rec, s) {
                self.ledger
                    .diagnostics
                    .push(err.0.with_site(Some(s.loc().line as usize)));
                return;
            }
        }
    }

    pub(super) fn walk_stmt(&mut self, rec: Gate, stmt: &Stmt) -> Result<(), ShapeError> {
        omni::note_stmt(stmt.loc().line as usize);
        self.sever_creation_captures(rec, stmt);
        self.walk_stmt_inner(rec, stmt)?;
        self.plan_stmt_temps_now(stmt);
        Ok(())
    }

    fn plan_stmt_temps_now(&mut self, stmt: &Stmt) {
        let mut sites = Vec::new();
        match stmt {
            Stmt::Print { exprs, .. } => {
                for e in exprs {
                    self.collect_temp_sites(e, super::exits::Fate::Dies, &mut sites);
                }
            }
            Stmt::Expr { expr, .. } => {
                self.collect_temp_sites(expr, super::exits::Fate::Dies, &mut sites);
            }
            Stmt::LocalDecl { exprs, .. } => {
                for e in exprs {
                    self.collect_temp_sites(e, super::exits::Fate::Escapes, &mut sites);
                }
            }
            Stmt::Assignment { expr, .. } => {
                self.collect_temp_sites(expr, super::exits::Fate::Escapes, &mut sites);
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                self.collect_temp_sites(obj, super::exits::Fate::Dies, &mut sites);
                self.collect_temp_sites(key, super::exits::Fate::Dies, &mut sites);
                self.collect_temp_sites(value, super::exits::Fate::Escapes, &mut sites);
            }
            _ => {}
        }
        if sites.is_empty() {
            return;
        }
        self.prune_deepfree_children(&mut sites);
        let unique: BTreeSet<usize> = sites.into_iter().collect();
        if unique.is_empty() {
            return;
        }
        let temps: Vec<super::facts::TempFree> = unique
            .into_iter()
            .map(|site| self.temp_free_for(site))
            .collect();
        self.own.stmt_temp_frees.insert(stmt.id(), temps);
    }

    fn record_displaced_base(&mut self, stmt: NodeId, obj: &Expr, key: &Expr) {
        let Expr::Identifier { name, .. } = obj else {
            return;
        };
        let Some((fn_ptr, is_param)) = self
            .fn_walk
            .last()
            .map(|(p, ps)| (*p, ps.iter().any(|x| x == name)))
        else {
            return;
        };
        let key_val = const_key_value(key, self.surface.index_base());
        if is_param {
            self.fn_key_stores
                .entry((fn_ptr, name.clone(), key_val))
                .or_default()
                .insert(stmt);
            if !self.loop_scope_entries.is_empty() {
                self.fn_loop_store_params.insert((fn_ptr, name.clone()));
            }
            if self.walk.arm_depth == 0 {
                self.fn_displace_params
                    .entry(fn_ptr)
                    .or_default()
                    .entry(name.clone())
                    .or_default()
                    .insert(key_val);
            } else {
                self.fn_may_displace_params
                    .entry(fn_ptr)
                    .or_default()
                    .entry(name.clone())
                    .or_default()
                    .insert(key_val);
            }
            return;
        }
        let upval = self.fn_scope_entries.last().is_some_and(|&entry| {
            self.walk.scopes.len() > entry
                && self.walk.scopes[..entry]
                    .iter()
                    .any(|s| s.contains_key(name))
        });
        if upval {
            self.fn_key_stores
                .entry((fn_ptr, name.clone(), key_val))
                .or_default()
                .insert(stmt);
            if self.walk.arm_depth == 0 {
                self.fn_displace_upvals
                    .entry(fn_ptr)
                    .or_default()
                    .entry(name.clone())
                    .or_default()
                    .insert(key_val);
            } else {
                self.fn_may_displace_upvals
                    .entry(fn_ptr)
                    .or_default()
                    .entry(name.clone())
                    .or_default()
                    .insert(key_val);
            }
            return;
        }
        if let Some(p) = self
            .resolve(name)
            .ok()
            .and_then(|(_, bind)| self.param_cell_ghost_owner(fn_ptr, &bind.aliases))
        {
            self.fn_key_stores
                .entry((fn_ptr, p.clone(), key_val))
                .or_default()
                .insert(stmt);
            if !self.loop_scope_entries.is_empty() {
                self.fn_loop_store_params.insert((fn_ptr, p.clone()));
            }
            if self.walk.arm_depth == 0 {
                self.fn_displace_params
                    .entry(fn_ptr)
                    .or_default()
                    .entry(p)
                    .or_default()
                    .insert(key_val);
            } else {
                self.fn_may_displace_params
                    .entry(fn_ptr)
                    .or_default()
                    .entry(p)
                    .or_default()
                    .insert(key_val);
            }
        }
    }

    // Card 79: the boundary predicate at the walk — the obj resolves
    // to the binding carrying the BOUNDARY_ROOT alias (the boundary
    // root's seed binding, mod.rs's boundary_root_scope). The
    // checker's boundary_reads family is the SEED-read latch (the
    // elem's first unresolved view — view_type's seed_read), not a
    // per-read boundary predicate, so the filter lives here.
    fn boundary_obj(&self, obj: &Expr) -> bool {
        let Expr::Identifier { name, .. } = obj else {
            return false;
        };
        self.walk
            .scopes
            .iter()
            .rev()
            .find_map(|s| s.get(name))
            .is_some_and(|b| b.shape.aliases.contains(&BOUNDARY_ROOT))
    }

    // Card 79: the desugared for's numeric control reads — the init
    // decl's and the for$limit latch's bare bracket/field reads on
    // the boundary row. The elem is unresolved at the checker, so the
    // numeric refusals the local twins die at compile never reach the
    // boundary spelling; the control read lowers as the trap (die on
    // absent) instead of the plain read that silently rendered
    // Int(0) and ran zero iterations where the Luas die "bad 'for'
    // limit/initial value (number expected)".
    fn note_for_control_read(&mut self, expr: &Expr) {
        let read_obj = match expr {
            Expr::Index { obj, .. } | Expr::Field { obj, .. } => obj,
            _ => return,
        };
        if self.boundary_obj(read_obj) {
            self.reads.for_control_reads.insert(expr.id());
        }
    }

    fn walk_stmt_inner(&mut self, rec: Gate, stmt: &Stmt) -> Result<(), ShapeError> {
        match stmt {
            Stmt::LocalDecl { names, exprs, .. } => {
                // Card 79: the desugared for's limit latch — a bare
                // bracket/field read as the latch's initializer is the
                // for's numeric control read.
                if names.len() == 1 && names[0] == "for$limit" && exprs.len() == 1 {
                    self.note_for_control_read(&exprs[0]);
                }
                let mut sets = Vec::with_capacity(names.len());
                let mut moved_srcs: Vec<(usize, String)> = Vec::new();
                let olds: Vec<Option<TableShape>> = names
                    .iter()
                    .map(|name| {
                        self.walk
                            .scopes
                            .last()
                            .and_then(|s| s.get(name))
                            .map(|b| b.shape.clone())
                    })
                    .collect();
                // Card P2b: an identifier copy of a fn binding hands the
                // copy the source's fn node — `resolve_fn` on the alias
                // then reaches the callee's ret-shape splice (infer.rs),
                // and the scope-exit planners see the returned row's
                // site (the alias-call leak faces). All pointers resolve
                // from the PRE-DECL scope (Lua's simultaneous RHS), so
                // `local mk = mk` reads the outer fn and `local a, b =
                // f(), b` reads the old b.
                let ptrs: Vec<Option<NodeId>> = exprs
                    .iter()
                    .map(|expr| match expr {
                        Expr::Function { .. } => Some(expr.id()),
                        Expr::Identifier { name: src, .. } => self.resolve_fn(src),
                        _ => None,
                    })
                    .collect();
                for ((name, expr), ptr) in names.iter().zip(exprs.iter()).zip(ptrs) {
                    let binding_gen = self
                        .walk
                        .scopes
                        .last()
                        .and_then(|s| s.get(name))
                        .map(|b| b.binding_gen + 1)
                        .unwrap_or(0);
                    let mut bind = Binding::with_fn(decl_pending_shape(), ptr);
                    bind.decl_fn = self.walk.current_decl_fn();
                    bind.binding_gen = binding_gen;
                    self.walk
                        .scopes
                        .last_mut()
                        .unwrap()
                        .insert(name.clone(), bind);
                    // omni keeps the literal face (None for copies) —
                    // only the binding's fn_ptr propagates.
                    let omni_ptr = if let Expr::Function { .. } = expr {
                        ptr
                    } else {
                        None
                    };
                    omni::fn_face_write(
                        name,
                        self.walk.scopes.len() - 1,
                        self.walk.scopes.len() - 1,
                        omni_ptr,
                        "decl-pre-bind",
                    );
                }
                for name in &names[exprs.len()..] {
                    let binding_gen = self
                        .walk
                        .scopes
                        .last()
                        .and_then(|s| s.get(name))
                        .map(|b| b.binding_gen + 1)
                        .unwrap_or(0);
                    let mut bind = Binding::with_fn(decl_pending_shape(), None);
                    bind.decl_fn = self.walk.current_decl_fn();
                    bind.binding_gen = binding_gen;
                    self.walk
                        .scopes
                        .last_mut()
                        .unwrap()
                        .insert(name.clone(), bind);
                }
                let note_move = |an: &mut Self,
                                 src: &str,
                                 target: &str,
                                 moved: &mut Vec<(usize, String)>|
                 -> Result<(), ShapeError> {
                    if src == target {
                        return Ok(());
                    }
                    let (d, bind) = an.resolve(src)?;
                    an.record_moved_param(src);
                    an.check_boundary_pin(&bind, src)?;
                    if matches!(bind.ty, Tbl(_)) {
                        if moved.iter().any(|(_, m)| m == src) {
                            return Err(ShapeError(Diagnostic::lifetime(format!(
                                "'{src}' is moved more than once — one table \
                                 value has exactly one receiving binding"
                            ))));
                        }
                        moved.push((d, src.to_string()));
                    }
                    Ok(())
                };
                for (name, expr) in names.iter().zip(exprs.iter()) {
                    if let Expr::Identifier { name: src, .. } = expr {
                        note_move(self, src, name, &mut moved_srcs)?;
                    }
                }
                for (idx, expr) in exprs.iter().enumerate() {
                    self.note_decl_scalar_node(&names[idx], expr);
                    if matches!(expr, Expr::Nil { .. }) {
                        sets.push(TableShape {
                            ty: Pending,
                            layout: LayoutVerdict::default(),
                            aliases: BTreeSet::from([NULL_ROOT]),
                            lineage: BTreeMap::new(),
                        });
                    } else if let Expr::Function { params, body, .. } = expr {
                        self.walk_fn_def(
                            rec,
                            expr.id(),
                            params,
                            body,
                            (stmt.id(), ArmTag::FnBody(idx).to_u8()),
                        )?;
                        sets.push(TableShape {
                            ty: Pending,
                            layout: LayoutVerdict::default(),
                            aliases: BTreeSet::new(),
                            lineage: BTreeMap::new(),
                        });
                    } else {
                        let bind = self.infer_bind(rec, expr)?;
                        if self.rhs_pin_derived(expr) {
                            self.pin_justified_names.insert(names[idx].clone());
                        }
                        if matches!(expr, Expr::Field { .. } | Expr::Index { .. })
                            && matches!(bind.ty, Conflict)
                        {
                            crate::alm_dbgln!(
                                "[localdecl] '{}' bound to Conflict aliases={:?}",
                                names[idx],
                                bind.aliases
                            );
                        }
                        self.check_uses(rec, expr)?;
                        self.collect_entry_moves(rec, expr, &mut moved_srcs)?;
                        sets.push(bind);
                    }
                }
                while sets.len() < names.len() {
                    sets.push(TableShape {
                        ty: Pending,
                        layout: LayoutVerdict::default(),
                        aliases: BTreeSet::from([NULL_ROOT]),
                        lineage: BTreeMap::new(),
                    });
                }

                for (name, expr) in names.iter().zip(exprs.iter()) {
                    let depth = self.walk.scopes.len() - 1;
                    let generation = self
                        .walk
                        .scopes
                        .last()
                        .and_then(|s| s.get(name))
                        .map(|b| b.binding_gen)
                        .unwrap_or(0);
                    self.holds.num_assigns.insert(
                        BindingKey {
                            depth,
                            name: name.as_str().into(),
                            generation,
                        },
                        vec![num_of_keyed(expr, &self.walk.scopes)],
                    );
                }

                let depth = self.walk.scopes.len() - 1;
                for name in names {
                    if let Some(generation) = self
                        .walk
                        .scopes
                        .last()
                        .and_then(|s| s.get(name))
                        .map(|b| b.binding_gen)
                    {
                        let key = BindingKey {
                            depth,
                            name: name.as_str().into(),
                            generation,
                        };
                        self.holds
                            .bind_keys
                            .insert((stmt.id(), name.clone()), key.clone());
                        self.holds.stmt_binds.insert(name.clone(), key);
                    }
                }
                let mut written: BTreeMap<String, TableShape> = BTreeMap::new();
                for (idx, (name, set)) in names.iter().zip(sets).enumerate() {
                    let old = written
                        .get(name.as_str())
                        .cloned()
                        .or_else(|| olds[idx].clone());
                    if let Some(old) = old {
                        self.rebind_death(rec, name, depth, stmt, &old, &set.aliases)?;
                    }
                    self.holds.nil_severed.remove(name);
                    self.holds.moved_severed.remove(name);
                    self.check_row_ownership(
                        name,
                        depth,
                        &set,
                        &moved_srcs,
                        stmt.id(),
                        stmt.loc().line as usize,
                    )?;
                    let prov = self.prov_for_bind(exprs.get(idx), &set);
                    // Card 60: the declaration's init expr pins the
                    // binding's key const (a literal, or a copy of
                    // another binding's const) — derived before the
                    // slot borrow
                    let key_const = exprs.get(idx).and_then(|e| self.key_const_of(e));
                    let twin = set.clone();
                    let slot = self
                        .walk
                        .scopes
                        .last_mut()
                        .unwrap()
                        .get_mut(name)
                        .expect("the pre-bind guarantees the target's slot");
                    slot.shape = set;
                    slot.prov = prov;
                    slot.key_const = key_const;
                    written.insert(name.clone(), twin);
                }
                for (d, src) in &moved_srcs {
                    self.poison_moved(*d, src);
                }
                if rec.on() {
                    let entry = self.own.move_poisons.entry(stmt.id()).or_default();
                    for (_, src) in &moved_srcs {
                        entry.insert(src.clone());
                    }
                }
            }

            Stmt::Assignment { name, expr, .. } => {
                let depth_gen = self
                    .walk
                    .scopes
                    .iter()
                    .enumerate()
                    .rev()
                    .find_map(|(depth, s)| s.get(name).map(|b| (depth, b.binding_gen)));
                let key = depth_gen.map_or(
                    BindingKey {
                        depth: usize::MAX,
                        name: name.as_str().into(),
                        generation: u64::MAX,
                    },
                    |(depth, generation)| BindingKey {
                        depth,
                        name: name.as_str().into(),
                        generation,
                    },
                );
                self.holds
                    .bind_keys
                    .insert((stmt.id(), name.clone()), key.clone());
                self.holds.stmt_binds.insert(name.clone(), key.clone());
                let entry = self.holds.num_assigns.entry(key).or_default();
                let shape = num_of_keyed(expr, &self.walk.scopes);
                if !entry.contains(&shape) {
                    entry.push(shape);
                }
                let mut pre_bound = false;
                if let Expr::Function { params, body, .. } = expr {
                    match self.walk.binding_at_mut(name) {
                        Some((home, target)) => {
                            target.fn_ptr = Some(expr.id());
                            omni::fn_face_write(
                                name,
                                home,
                                self.walk.scopes.len() - 1,
                                Some(expr.id()),
                                "assignment",
                            );
                        }
                        None => {
                            pre_bound = true;
                            let depth = self.walk.scopes.len() - 1;
                            let mut bind = Binding::with_fn(decl_pending_shape(), Some(expr.id()));
                            bind.decl_fn = self.walk.current_decl_fn();
                            self.walk.scopes[depth].insert(name.clone(), bind);
                            omni::fn_face_write(
                                name,
                                depth,
                                depth,
                                Some(expr.id()),
                                "pre-bind-placeholder",
                            );
                        }
                    }
                    self.walk_fn_def(
                        rec,
                        expr.id(),
                        params,
                        body,
                        (stmt.id(), ArmTag::FnBody(0).to_u8()),
                    )?;
                } else {
                    if let Some((home, target)) = self.walk.binding_at_mut(name) {
                        target.fn_ptr = None;
                        omni::fn_face_write(
                            name,
                            home,
                            self.walk.scopes.len() - 1,
                            None,
                            "assignment-clear",
                        );
                    }
                }
                if matches!(expr, Expr::Nil { .. }) {
                    self.note_assign_scalar_node(name, expr);
                    self.drop_reference(rec, name, stmt)?;
                    return Ok(());
                }
                let bind = self.infer_bind(rec, expr)?;
                if self.rhs_pin_derived(expr) {
                    self.pin_justified_names.insert(name.clone());
                }
                self.note_assign_scalar_node(name, expr);
                self.check_uses(rec, expr)?;
                let mut moved_srcs: Vec<(usize, String)> = Vec::new();
                if let Expr::Identifier { name: src, .. } = expr {
                    if src != name {
                        self.record_moved_param(src);
                        self.check_boundary_pin(&bind, src)?;
                        if matches!(bind.ty, Tbl(_)) {
                            let (d, _) = self.resolve(src)?;
                            moved_srcs.push((d, src.clone()));
                        }
                    }
                } else {
                    self.collect_entry_moves(rec, expr, &mut moved_srcs)?;
                }

                if matches!(bind.ty, Tbl(_)) {
                    let mut incoming = Pending;
                    for s in &bind.aliases {
                        if !is_root(s) && !is_ghost(s) {
                            incoming = join_ty(&incoming, &self.lattice.site_elem[*s]);
                        }
                    }
                    let line = Some(stmt.loc().line as usize);
                    let mut old: BTreeSet<usize> = self
                        .resolve_aliases(name)?
                        .into_iter()
                        .filter(|s| !is_root(s) && !is_ghost(s))
                        .collect();
                    old.extend(
                        self.holds
                            .nil_severed
                            .get(name)
                            .into_iter()
                            .flatten()
                            .copied(),
                    );
                    old.extend(
                        self.holds
                            .moved_severed
                            .get(name)
                            .into_iter()
                            .flatten()
                            .copied(),
                    );
                    let old: Vec<usize> = old.into_iter().collect();
                    let mut old_sum = Pending;
                    for s in &old {
                        old_sum = join_ty(&old_sum, &self.lattice.site_elem[*s]);
                    }
                    let nested = |t: &Ty| matches!(t, Tbl(_) if decided(t));
                    let joins_clean = |cur: &Ty, vt: &Ty| !matches!(join_ty(cur, vt), Conflict);
                    if value_kind(&incoming) {
                        for s in old {
                            self.note_adopt_if_flipping(rec, s, &incoming, line);
                            self.decide(rec, s, &incoming);
                        }
                    } else if nested(&incoming) {
                        for s in old {
                            if joins_clean(&self.lattice.site_elem[s], &incoming) {
                                self.note_adopt_if_flipping(rec, s, &incoming, line);
                                self.decide(rec, s, &incoming);
                            }
                        }
                    }
                    if value_kind(&old_sum) {
                        for s in &bind.aliases {
                            if !is_root(s) && !is_ghost(s) {
                                self.note_adopt_if_flipping(rec, *s, &old_sum, line);
                                self.decide(rec, *s, &old_sum);
                            }
                        }
                    } else if nested(&old_sum) {
                        for s in &bind.aliases {
                            if !is_root(s)
                                && !is_ghost(s)
                                && joins_clean(&self.lattice.site_elem[*s], &old_sum)
                            {
                                self.note_adopt_if_flipping(rec, *s, &old_sum, line);
                                self.decide(rec, *s, &old_sum);
                            }
                        }
                    }
                }

                if pre_bound {
                    let depth = self.walk.scopes.len() - 1;
                    let slot = self.walk.scopes[depth]
                        .get_mut(name)
                        .expect("the pre-bind guarantees the slot");
                    slot.shape = TableShape {
                        ty: Pending,
                        layout: LayoutVerdict::default(),
                        aliases: BTreeSet::new(),
                        lineage: BTreeMap::new(),
                    };
                    slot.prov = None;
                    // Card 60: the value is a function — no key const
                    slot.key_const = None;
                    return Ok(());
                }
                let target = self.walk.scopes.iter().rposition(|s| s.contains_key(name));
                if let Some(depth) = target {
                    let old = self.walk.scopes[depth]
                        .get(name)
                        .expect("just checked")
                        .shape
                        .clone();
                    // Card P1b: the MULTI-param mixed self-rebind —
                    // the call may return this name's row OR another
                    // parameter's, so the rebind's ownership is mixed
                    // and no single static free covers both faces.
                    // Refuse cleanly (the runtime face was the
                    // presence-test UAF on the self arm); a ghost-only
                    // donor never enters here (the housing's reclaim
                    // owns it), and single-position faces stay with
                    // Card P1.
                    if self.multi_param_self_returning_call(expr, name)
                        && old.aliases.iter().any(|s| !is_root(s) && !is_ghost(s))
                    {
                        return Err(ShapeError(Diagnostic::lifetime(format!(
                            "'{name}' is rebound to a call that may return \
                             '{name}' or another parameter — the mixed \
                             ownership cannot be statically freed; bind \
                             the result to a fresh local instead"
                        ))));
                    }
                    // Card P1: the self-returning call rebind — the
                    // RHS hands this very name's row back. STRICT
                    // face (one ret position, no fresh return):
                    // nothing dies here — no claim, no grant — and
                    // the name keeps its prior sites so the scope-exit
                    // planner frees the row exactly once at exit. MIXED
                    // face (the fresh twin): the grant stays, and the
                    // flag alone tells the lowerer to spare the
                    // returned row in the grant's keeps.
                    // The face needs the donor to hold a REAL site
                    // (a ctor or a read-owned row): a ghost-only donor
                    // (a slot borrower like `r = pass(r)` with r read
                    // from a[0]) rides the housing's own reclaim and
                    // must keep the walk-era grant untouched.
                    let call_self = self.self_returning_call(expr, name)
                        && old.aliases.iter().any(|s| !is_root(s) && !is_ghost(s));
                    let call_strict = call_self
                        && self
                            .expr_call_fn(expr)
                            .is_some_and(|fp| !self.fn_ret_fresh.contains(&fp));
                    if call_self {
                        self.own
                            .self_rebinds
                            .entry(stmt.id())
                            .or_default()
                            .insert(name.clone());
                    }
                    if !call_strict {
                        self.rebind_death(rec, name, depth, stmt, &old, &bind.aliases)?;
                    }
                    self.check_row_ownership(
                        name,
                        depth,
                        &bind,
                        &moved_srcs,
                        stmt.id(),
                        stmt.loc().line as usize,
                    )?;
                    let prov = self.prov_for_bind(Some(expr), &bind);
                    // Card 60: the assigned expr re-derives the key
                    // const — a literal pins it, anything else frees it
                    // (derived before the slot borrow)
                    let key_const = self.key_const_of(expr);
                    let slot = self.walk.scopes[depth].get_mut(name).expect("just checked");
                    slot.shape = bind;
                    // Card P1 (strict): the row is the same one the
                    // name already held — conserve its prior sites so
                    // the exit planner owns the row and frees it once.
                    if call_strict {
                        for s in old.aliases.iter().copied().filter(|s| !is_root(s)) {
                            slot.shape.aliases.insert(s);
                        }
                    }
                    slot.prov = prov;
                    slot.key_const = key_const;
                    if let Some((fn_ptr, params)) = self.fn_walk.last()
                        && params.iter().any(|p| p == name)
                        && matches!(slot.shape.ty, Tbl(_))
                    {
                        let borrowed: BTreeSet<usize> = slot
                            .shape
                            .aliases
                            .iter()
                            .copied()
                            .filter(|s| {
                                !is_root(s) && !is_ghost(s) && !self.fn_body_sites.contains(s)
                            })
                            .collect();
                        if !borrowed.is_empty() {
                            self.fn_rebind_borrowed_sites
                                .entry(*fn_ptr)
                                .or_default()
                                .extend(borrowed);
                        }
                    }
                    for (d, src) in &moved_srcs {
                        self.poison_moved(*d, src);
                    }
                    if rec.on() {
                        let entry = self.own.move_poisons.entry(stmt.id()).or_default();
                        for (_, src) in &moved_srcs {
                            entry.insert(src.clone());
                        }
                    }
                    return Ok(());
                }
                return Err(ShapeError(Diagnostic::scope(format!(
                    "assignment to undeclared variable '{}'",
                    name
                ))));
            }

            Stmt::IndexAssign {
                id,
                obj,
                key,
                value,
                ..
            } => {
                let (t, obj_sites, _) = self.infer_expr(rec, obj)?;
                let (kty, _, _) = self.infer_expr(rec, key)?;
                self.pin_int_use(rec, key, &kty);
                self.check_table_use(rec, obj)?;
                self.check_uses(rec, obj)?;
                self.check_uses(rec, key)?;

                if matches!(value, Expr::Nil { .. }) {
                    return Err(ShapeError(Diagnostic::ty(
                        "'nil' is only valid as the right-hand side of 't = nil' — \
                         it releases a table's memory, it is not a value",
                    )));
                }

                let (vt, vsites, vlineage) = self.infer_expr(rec, value)?;

                // Card 50: a Field read feeding a typed store joins the
                // trap-store candidates beside the Index read — the
                // store-worded skey trap fires on the string-map miss.
                if matches!(*value, Expr::Index { .. } | Expr::Field { .. }) {
                    self.reads
                        .trap_store_read_candidates
                        .entry(value.id())
                        .or_default()
                        .extend(obj_sites.iter().copied());
                }
                self.check_uses(rec, value)?;

                self.note_nil_store(&obj_sites, key, &kty);
                self.note_nil_escape(vsites.iter().copied());

                let boundary_store = match value {
                    Expr::Index { obj, .. } => match obj.as_ref() {
                        Expr::Identifier { name, .. } => self
                            .resolve(name)
                            .map(|(_, bind)| bind.aliases.contains(&BOUNDARY_ROOT))
                            .unwrap_or(false),
                        _ => false,
                    },
                    _ => false,
                };
                if matches!(vt, Pending)
                    && vsites.iter().all(|s| is_root(s) || is_ghost(s))
                    && self.walk.scopes.len() == 1
                {
                    for &s in &obj_sites {
                        if !is_root(&s) && !is_ghost(&s) {
                            self.reads.boundary_fed.insert(s);
                        }
                    }
                }

                let value_ghosts: Vec<usize> = vsites.iter().copied().filter(is_ghost).collect();
                let mut stored_ghosts: Vec<usize> = Vec::new();
                if matches!(vt, Tbl(_)) {
                    if !value_ghosts.is_empty() {
                        let targets: Vec<usize> = obj_sites
                            .iter()
                            .copied()
                            .filter_map(|s| self.proj_node(s))
                            .collect();
                        if targets.is_empty() {
                            return Err(ShapeError(Diagnostic::lifetime(
                                "a row read cannot be stored into an \
                                 unresolved or host-owned table — cells can only house \
                                 rows whose base the lattice can see",
                            )));
                        }
                        for &g in &value_ghosts {
                            let Some(&birth) = self.lattice.ghost_site.get(&g) else {
                                return Err(ShapeError(Diagnostic::lifetime(
                                    "a row read with a dynamic or unproven \
                                     key cannot be stored — its birth site is not visible \
                                     to the lattice; store a row read through a literal \
                                     key instead",
                                )));
                            };
                            for &s in &targets {
                                if s == birth || self.birth_closure(s).contains(&birth) {
                                    return Err(ShapeError(Diagnostic::lifetime(
                                        "cyclic row store — the row read \
                                         would be stored into a table that already contains \
                                         it (alm's element types are finite)",
                                    )));
                                }
                            }
                            self.check_row_housing(g, value)?;
                            stored_ghosts.push(g);
                        }
                        if let Some(k) = const_key_value(key, self.surface.index_base()) {
                            for &s in &targets {
                                if let Some(&existing) =
                                    self.lattice.site_slots.get(&s).and_then(|m| m.get(&k))
                                    && is_ghost(&existing)
                                    && !value_ghosts.iter().any(|&vg| self.same_row(vg, existing))
                                {
                                    return Err(ShapeError(Diagnostic::lifetime(
                                        "the destination cell already houses \
                                         a row — free it through its housing before storing \
                                         another (the displaced row would leak unnamed)",
                                    )));
                                }
                            }
                        }
                    } else if vsites.iter().all(is_root) && !vlineage.is_empty() {
                        return Err(ShapeError(Diagnostic::lifetime(
                            "a row read cannot be stored — borrows hold no \
                             ownership, and cells own exactly the headers they are given",
                        )));
                    }
                }

                for &s in &obj_sites {
                    if !is_root(&s) && !is_ghost(&s) {
                        self.reads.user_store_sites.insert(s);
                    }
                }
                if matches!(vt, Tbl(_)) {
                    self.own.row_value_stores.insert(*id);
                }

                let mut base_obj = obj;
                let mut expected_ty = vt.clone();
                let mut nested = false;

                while let Expr::Index {
                    obj: parent_obj, ..
                } = base_obj
                {
                    expected_ty = Tbl(Box::new(expected_ty));
                    base_obj = parent_obj.as_ref();
                    nested = true;
                }

                let (_, base_sites, _) = self.infer_expr(rec, base_obj)?;

                if nested {
                    for &s in &base_sites {
                        if !is_root(&s) && !is_ghost(&s) {
                            self.reads.user_store_sites.insert(s);
                        }
                    }
                }

                if nested && let Some(name) = get_base_identifier(base_obj) {
                    for &s in &base_sites {
                        if !is_root(&s) && !is_ghost(&s) {
                            self.reads.nested_store_bases.insert(s, name.clone());
                        }
                    }
                }

                let mut value_sites: BTreeSet<usize> = BTreeSet::new();
                if matches!(vt, Tbl(_)) {
                    value_sites.extend(
                        vsites
                            .iter()
                            .copied()
                            .filter(|c| !is_root(c) && !is_ghost(c)),
                    );
                    for &g in &value_ghosts {
                        if let Some(b) = self.lattice.ghost_site.get(&g) {
                            value_sites.insert(*b);
                        }
                    }
                    if value_ghosts.is_empty() {
                        for (&origin, (_, d)) in &vlineage {
                            value_sites.extend(self.reachable_rows(origin, *d));
                        }
                    }
                    let targets: Vec<usize> = obj_sites
                        .iter()
                        .copied()
                        .filter_map(|s| self.proj_node(s))
                        .collect();
                    for &s in &targets {
                        self.reads.tbl_value_stores.insert(s);
                        for &c in &value_sites {
                            self.reads.row_links.entry(s).or_default().insert(c);
                        }
                    }
                }

                if matches!(vt, Tbl(_)) {
                    let proj_bases: Vec<usize> = base_sites
                        .iter()
                        .copied()
                        .filter_map(|x| self.proj_node(x))
                        .collect();
                    for s in proj_bases {
                        self.own.stored_ctor_parents.insert(s);
                    }
                }

                let mut cyclic_sites: BTreeSet<usize> = BTreeSet::new();
                let mut cyc_sources: BTreeSet<usize> = value_sites.clone();
                if matches!(value, Expr::TableCtor { .. }) {
                    self.expr_named_sites(rec, value, &mut cyc_sources);
                }
                if matches!(vt, Tbl(_)) {
                    for (&origin, (_, d)) in &vlineage {
                        if *d >= 2 {
                            cyc_sources.extend(self.reachable_rows(origin, *d));
                        }
                    }
                }
                let lineage_feedback = |s: &usize| {
                    vlineage
                        .iter()
                        .any(|(&origin, (_, d))| origin == *s && (nested || *d >= 2))
                };
                if matches!(vt, Tbl(_)) && !matches!(value, Expr::TableCtor { .. }) {
                    let value_name = match value {
                        Expr::Identifier { name: n, .. } => n.clone(),
                        _ => "<row>".to_string(),
                    };
                    for &s in &base_sites {
                        if is_root(&s) {
                            continue;
                        }
                        let cyclic = lineage_feedback(&s)
                            || cyc_sources
                                .iter()
                                .any(|&v| holds_reaches(&self.holds, v, s));
                        if cyclic {
                            let base_name = get_base_identifier(base_obj)
                                .cloned()
                                .unwrap_or_else(|| "<row>".to_string());
                            cyclic_sites.insert(s);
                            self.holds
                                .cyclic_stores
                                .entry(base_name)
                                .or_insert((value_name.clone(), stmt.loc().line as usize));
                        } else {
                            for &v in &value_sites {
                                self.holds.hold_edges.entry(s).or_default().insert(v);
                            }
                        }
                    }
                } else if matches!(vt, Tbl(_)) && cyc_sources.iter().any(|v| base_sites.contains(v))
                {
                    let base_name = get_base_identifier(base_obj)
                        .cloned()
                        .unwrap_or_else(|| "<row>".to_string());
                    for &s in &base_sites {
                        if !is_root(&s) {
                            cyclic_sites.insert(s);
                            self.holds
                                .cyclic_stores
                                .entry(base_name.clone())
                                .or_insert(("<constructor>".to_string(), stmt.loc().line as usize));
                        }
                    }
                }

                let mut moved_srcs: Vec<(usize, String)> = Vec::new();
                if let Expr::Identifier { name: src, .. } = value {
                    self.record_moved_param(src);
                    let (d, bind) = self.resolve(src)?;
                    self.check_boundary_pin(&bind, src)?;
                    if matches!(vt, Tbl(_)) {
                        moved_srcs.push((d, src.clone()));
                    }
                } else if let Expr::TableCtor { .. } = value {
                    self.collect_entry_moves(rec, value, &mut moved_srcs)?;
                }
                for (d, src) in &moved_srcs {
                    self.poison_moved(*d, src);
                }
                if rec.on() {
                    let entry = self.own.move_poisons.entry(stmt.id()).or_default();
                    for (_, src) in &moved_srcs {
                        entry.insert(src.clone());
                    }
                }

                if matches!(t, Tbl(_) | Pending) {
                    let proj_bases: Vec<usize> = base_sites
                        .iter()
                        .copied()
                        .filter_map(|x| self.proj_node(x))
                        .collect();
                    let line = Some(stmt.loc().line as usize);
                    if matches!(expected_ty, Conflict) {
                        crate::alm_dbgln!(
                            "[idxassign] line {line:?}: storing Conflict into sites {proj_bases:?} (vt={:?})",
                            vt
                        );
                    }
                    for s in proj_bases
                        .iter()
                        .copied()
                        .filter(|x| !cyclic_sites.contains(x))
                    {
                        self.note_adopt_if_flipping(rec, s, &expected_ty, line);
                        self.decide(rec, s, &expected_ty);
                    }
                    if boundary_store && self.walk.scopes.len() == 1 {
                        for s in proj_bases
                            .iter()
                            .copied()
                            .filter(|x| !cyclic_sites.contains(x))
                        {
                            let cur = self.lattice.site_elem[s].clone();
                            if !pinned_scalar(&cur) {
                                continue;
                            }
                            let fixed = self.walk.boundary_fix.clone();
                            match fixed {
                                None => self.walk.boundary_fix = Some(cur),
                                Some(prev) if prev == cur => {}
                                Some(prev) => {
                                    if let Some(l) = line {
                                        self.note_adopt(s, l, AdoptKind::Mix(cur.clone(), prev));
                                    }
                                    self.decide(rec, s, &Any);
                                }
                            }
                        }
                    }
                }

                if rec.on() {
                    let real_base_sites: BTreeSet<usize> = base_sites
                        .iter()
                        .copied()
                        .filter_map(|s| self.proj_node(s))
                        .collect();
                    self.check_key_threshold(
                        rec,
                        const_key_value(key, self.surface.index_base()),
                        &real_base_sites,
                    )?;
                }

                if !stored_ghosts.is_empty() {
                    let slot = const_key_value(key, self.surface.index_base());
                    for &g in &stored_ghosts {
                        let birth = self.lattice.ghost_site[&g];
                        let tgt_sites: Vec<usize> = obj_sites
                            .iter()
                            .copied()
                            .filter_map(|x| self.proj_node(x))
                            .collect();
                        for tgt in tgt_sites {
                            self.reads.row_links.entry(tgt).or_default().insert(birth);
                            self.own.stored_ctor_parents.insert(tgt);
                            if let Some(k) = slot {
                                self.lattice.site_slots.entry(tgt).or_default().insert(k, g);
                            }
                        }
                        self.record_housed_ghost(g);
                        if rec.on() {
                            self.own
                                .store_ghost_keeps
                                .entry(stmt.id())
                                .or_default()
                                .push(g);
                        }
                    }
                }

                if matches!(vt, Tbl(_)) {
                    self.plan_displacement_keep(rec, stmt, obj, key, &obj_sites);
                    self.record_displaced_base(stmt.id(), obj, key);
                }
            }

            Stmt::While {
                condition, body, ..
            } => {
                let (cty, _, _) = self.infer_expr(rec, condition)?;
                self.pin_bool_use(rec, condition, &cty);
                self.check_uses(rec, condition)?;

                if rec.on()
                    && let Some((guard, _)) = extract_guard(condition)
                {
                    self.holds.fill_loops.push((
                        stmt.id(),
                        guard.to_string(),
                        self.walk.scopes.clone(),
                    ));
                }

                let entry = self.walk.scopes.clone();
                let mut head = entry.clone();
                let scope_key = (stmt.id(), ArmTag::LoopBody.to_u8());
                self.loop_scope_entries.push(self.walk.scopes.len());
                loop {
                    self.walk.scopes = head.clone();
                    self.check_uses(rec, condition)?;
                    self.walk.arm_depth += 1;
                    self.with_scope(|an| {
                        an.walk_stmts(rec, body);
                        an.decide_scope_exit(rec, scope_key)
                    })?;
                    self.walk.arm_depth -= 1;
                    let latch = self.walk.scopes.clone();
                    let mut merged = entry.clone();
                    merge_table_scopes(&mut merged, &head, &latch);
                    if merged == head {
                        break;
                    }
                    head = merged;
                }
                self.loop_scope_entries.pop();
                self.walk.scopes = head;
                for depth in 0..self.walk.scopes.len() {
                    let names: Vec<String> = self.walk.scopes[depth].keys().cloned().collect();
                    for name in names {
                        let changed =
                            entry
                                .get(depth)
                                .and_then(|s| s.get(&name))
                                .is_some_and(|e| {
                                    e.shape.aliases != self.walk.scopes[depth][&name].shape.aliases
                                });
                        if changed && let Some(bind) = self.walk.scopes[depth].get_mut(&name) {
                            bind.prov = None;
                        }
                    }
                }
            }

            Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                let (cty, _, _) = self.infer_expr(rec, condition)?;
                self.pin_bool_use(rec, condition, &cty);
                self.check_uses(rec, condition)?;
                let snapshot = self.walk.scopes.clone();
                self.walk.arm_depth += 1;
                self.with_scope(|an| {
                    an.walk_stmts(rec, then_body);
                    an.decide_scope_exit(rec, (stmt.id(), ArmTag::Then.to_u8()))
                })?;
                self.walk.arm_depth -= 1;
                let then_exit = self.walk.scopes.clone();
                self.walk.scopes = snapshot;
                self.walk.arm_depth += 1;
                self.with_scope(|an| {
                    an.walk_stmts(rec, else_body);
                    an.decide_scope_exit(rec, (stmt.id(), ArmTag::Else.to_u8()))
                })?;
                self.walk.arm_depth -= 1;
                let else_exit = self.walk.scopes.clone();
                merge_table_scopes(&mut self.walk.scopes, &then_exit, &else_exit);
                // Card 60: a binding's key const survives the join only
                // when both arms agree on it — disagreeing arms make the
                // key a runtime value. The live binding carries the else
                // arm's const (the merge joined shapes, not consts).
                for depth in 0..self.walk.scopes.len() {
                    let Some(then_scope) = then_exit.get(depth) else {
                        continue;
                    };
                    for (name, bind) in self.walk.scopes[depth].iter_mut() {
                        let agree = then_scope
                            .get(name)
                            .is_some_and(|b| b.key_const == bind.key_const);
                        if !agree {
                            bind.key_const = None;
                        }
                    }
                }
                for depth in 0..self.walk.scopes.len() {
                    let names: Vec<String> = self.walk.scopes[depth].keys().cloned().collect();
                    for name in names {
                        let (Some(tt), Some(et)) = (
                            then_exit.get(depth).and_then(|s| s.get(&name)),
                            else_exit.get(depth).and_then(|s| s.get(&name)),
                        ) else {
                            continue;
                        };
                        if tt.shape.aliases == et.shape.aliases {
                            continue;
                        }
                        let joined = &self.walk.scopes[depth][&name];
                        let mixed = joined.shape.aliases.iter().any(is_ghost)
                            && joined
                                .shape
                                .aliases
                                .iter()
                                .any(|x| !is_root(x) && !is_ghost(x));
                        let cur = self.walk.scopes[depth].get(&name).and_then(|b| b.prov);
                        let new_prov = if mixed && cur.is_none() {
                            self.join_arm_shapes.insert(
                                (stmt.id(), name.clone()),
                                (tt.shape.clone(), et.shape.clone()),
                            );
                            Some(Prov::If(stmt.id()))
                        } else {
                            None
                        };
                        if let Some(bind) = self.walk.scopes[depth].get_mut(&name) {
                            bind.prov = new_prov;
                        }
                    }
                }
            }

            Stmt::Do { body, .. } => {
                // Card 79: the desugared for — [local var = start,
                // local for$limit = limit, while var < for$limit], the
                // desugar's exact emission (analysis.rs's census
                // validates the shape). The init decl's bare bracket
                // read is the for's initial-value control read — the
                // same boundary-filtered trap face as the limit.
                if let [
                    Stmt::LocalDecl {
                        names: inames,
                        exprs: iexprs,
                        ..
                    },
                    Stmt::LocalDecl { names: lnames, .. },
                    Stmt::While { .. },
                ] = body.as_slice()
                    && inames.len() == 1
                    && inames[0] != "for$limit"
                    && iexprs.len() == 1
                    && lnames.len() == 1
                    && lnames[0] == "for$limit"
                {
                    self.note_for_control_read(&iexprs[0]);
                }
                self.with_scope(|an| {
                    an.walk_stmts(rec, body);
                    an.decide_scope_exit(rec, (stmt.id(), ArmTag::DoBlock.to_u8()))
                })?
            }

            Stmt::Print { exprs, .. } => {
                for e in exprs {
                    self.infer_expr(rec, e)?;
                    if matches!(*e, Expr::Index { .. }) {
                        self.reads.box_read_candidates.insert(e.id());
                    }
                    self.check_uses(rec, e)?;
                }
            }

            Stmt::Expr { expr, .. } => {
                self.infer_expr(rec, expr)?;
                self.check_uses(rec, expr)?;
            }

            Stmt::Break { .. } => {
                if let Some(&fn_entry) = self.fn_scope_entries.last()
                    && !self
                        .loop_scope_entries
                        .last()
                        .is_some_and(|&loop_entry| loop_entry > fn_entry)
                {
                    return Err(ShapeError(Diagnostic::ty(
                        "'break' cannot leave an expansion — \
                         write the break inside a loop of the same body",
                    )));
                }
                if rec.on() {
                    self.plan_break_exits(stmt.id());
                }
            }

            Stmt::Return { value, .. } => {
                if let Some((fn_ptr, params)) =
                    self.fn_walk.last().map(|(fp, ps)| (*fp, ps.clone()))
                {
                    let param_read = match value {
                        Some(Expr::Index { obj, .. }) => matches!(
                            obj.as_ref(),
                            Expr::Identifier { name, .. } if params.iter().any(|p| p == name)
                        ),
                        _ => false,
                    };
                    if param_read
                        && let Some(Expr::Index { obj, key, .. }) = value
                        && let Expr::Identifier { name, .. } = obj.as_ref()
                    {
                        self.fn_ret_reads
                            .entry(fn_ptr)
                            .or_default()
                            .entry(name.clone())
                            .or_default()
                            .insert(const_key_value(key, self.surface.index_base()));
                    } else {
                        self.fn_ret_read_impure.insert(fn_ptr);
                    }
                }
                if let Some(v) = value {
                    let (ty, mut aliases, lineage) = self.infer_expr(rec, v)?;
                    self.check_uses(rec, v)?;
                    self.note_nil_escape(aliases.iter().copied());
                    let frame = self.fn_walk.last().map(|(fp, ps)| (*fp, ps.clone()));
                    if let Some((fn_ptr, params)) = frame {
                        let reaches = self.return_reaches_param(v, &params);
                        // Card P1: a table return that reaches NO
                        // parameter is a fresh row leaving the
                        // function (a ctor, a slot read, an outer
                        // value). The strict-alias detection reads
                        // this as the negative half: a function here
                        // never hands its parameter back verbatim.
                        if matches!(ty, Tbl(_) | Pending) && reaches.is_empty() {
                            self.fn_ret_fresh.insert(fn_ptr);
                        }
                        if !reaches.is_empty() {
                            self.fn_ret_params
                                .entry(fn_ptr)
                                .or_default()
                                .extend(reaches);
                        }
                    }
                    let mut reach: BTreeSet<usize> = BTreeSet::new();
                    if matches!(ty, Tbl(_) | Pending) {
                        self.ret_reach_sites(v, &mut reach);
                    }
                    if let Some(slot) = self.fn_ret_reaches.last_mut() {
                        slot.extend(reach.iter().copied());
                    }
                    if rec.on() {
                        self.plan_return_exits(Some((v, &ty)), &reach, stmt.id());
                    }
                    if let Some(slot) = self.fn_rets.last_mut() {
                        if let Some(&entry) = self.fn_scope_entries.last() {
                            let outer_owned: BTreeSet<usize> = self.walk.scopes[..entry]
                                .iter()
                                .flat_map(|scope| scope.values())
                                .flat_map(|b| b.shape.aliases.iter().copied())
                                .filter(|s| !is_root(s))
                                .collect();
                            aliases.retain(|s| is_root(s) || !outer_owned.contains(s));
                        }
                        let shape = TableShape {
                            ty,
                            layout: LayoutVerdict::default(),
                            aliases,
                            lineage,
                        };
                        match slot {
                            None => *slot = Some(shape.clone()),
                            Some(joined) => {
                                joined.join(&shape);
                            }
                        }
                        if let Some(frame) = self.fn_edge_frames.last_mut() {
                            frame.push(shape);
                        }
                    }
                } else if rec.on() {
                    let no_reach = BTreeSet::new();
                    self.plan_return_exits(None, &no_reach, stmt.id());
                }
            }
        }
        Ok(())
    }

    pub(super) fn enter_scope(&mut self) {
        omni::scope_push(
            self.walk.scopes.len(),
            &omni::root_faces_of(&self.walk.scopes),
        );
        self.walk.scopes.push(Scope::new());
        self.walk.scope_housed_ghosts.push(BTreeSet::new());
    }

    /// Card P3a-1: records a housed ghost against the lattice AND every
    /// scope open at the housing — the spare filter
    /// (`housed_in_release_scoped`) reads the dying binding's own scope
    /// set, so a ghost housed in one function's walk is never spared by
    /// another function's dying bindings (the inline call's return edge
    /// resolves before the housing's capture could ever run), while an
    /// ancestor scope's dying owner still spares it.
    pub(super) fn record_housed_ghost(&mut self, g: usize) {
        debug_assert_eq!(
            self.walk.scopes.len(),
            self.walk.scope_housed_ghosts.len(),
            "the housed-ghost scope sets drifted from the scope stack"
        );
        self.lattice.housed_ghosts.insert(g);
        for set in &mut self.walk.scope_housed_ghosts {
            set.insert(g);
        }
    }

    pub(super) fn exit_scope(&mut self) {
        if let Some(dying) = self.walk.scopes.last() {
            for name in dying.keys() {
                let survived = self.walk.scopes[..self.walk.scopes.len() - 1]
                    .iter()
                    .any(|s| s.contains_key(name));
                if !survived {
                    self.holds.nil_severed.remove(name);
                    self.holds.moved_severed.remove(name);
                }
            }
        }
        self.walk.scopes.pop();
        self.walk.scope_housed_ghosts.pop();
        omni::scope_pop(
            self.walk.scopes.len(),
            &omni::root_faces_of(&self.walk.scopes),
        );
    }

    pub(super) fn with_scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.enter_scope();
        let r = f(self);
        self.exit_scope();
        r
    }

    pub(super) fn resolve(&self, name: &str) -> Result<(usize, TableShape), ShapeError> {
        self.walk.resolve(name)
    }

    pub(super) fn resolve_severed_view(
        &self,
        name: &str,
    ) -> Result<(usize, TableShape), ShapeError> {
        let (depth, shape) = self.walk.resolve(name)?;
        if shape.aliases.contains(&MOVED_ROOT)
            && let Some(sites) = self.holds.moved_severed.get(name)
        {
            let mut severed = shape;
            severed.ty = Tbl(Box::new(Pending));
            severed.aliases = sites.clone();
            return Ok((depth, severed));
        }
        Ok((depth, shape))
    }

    pub(super) fn resolve_aliases(&self, name: &str) -> Result<BTreeSet<usize>, ShapeError> {
        Ok(self.resolve(name)?.1.aliases)
    }

    // Card 60: the compile-time key value an expression carries — a
    // string or integer literal, or a copy of another binding's const.
    // Integers adjust by the surface's index base, the way
    // const_key_value does for index keys. None is the wildcard.
    pub(super) fn key_const_of(&self, expr: &Expr) -> Option<GhostKey> {
        match expr {
            Expr::String { value, .. } => Some(GhostKey::Str(value.clone())),
            Expr::Integer { value, .. } => {
                Some(GhostKey::Int(value.checked_sub(self.surface.index_base())?))
            }
            Expr::Identifier { name, .. } => self
                .walk
                .binding_at(name)
                .and_then(|(_, b)| b.key_const.clone()),
            _ => None,
        }
    }

    pub(super) fn prov_for_bind(&self, expr: Option<&Expr>, shape: &TableShape) -> Option<Prov> {
        let has_ghost = shape.aliases.iter().any(is_ghost);
        let has_site = shape.aliases.iter().any(|x| !is_root(x) && !is_ghost(x));
        if !(has_ghost && has_site) {
            return None;
        }
        match expr {
            Some(e @ Expr::Call { .. }) => Some(Prov::Call(e.id())),
            Some(Expr::Identifier { name: src, .. }) => self
                .resolve(src)
                .ok()
                .and_then(|(d, _)| self.walk.prov_at(d, src)),
            Some(
                Expr::Integer { .. }
                | Expr::Float { .. }
                | Expr::Boolean { .. }
                | Expr::String { .. }
                | Expr::Nil { .. }
                | Expr::TableCtor { .. }
                | Expr::Index { .. }
                | Expr::BinaryOp { .. }
                | Expr::UnaryOp { .. }
                | Expr::SysAllocCount { .. }
                | Expr::SysExecCount { .. }
                | Expr::FfiModule { .. }
                | Expr::AsyncModule { .. }
                | Expr::Field { .. }
                | Expr::Function { .. },
            )
            | None => None,
        }
    }

    pub(super) fn expr_named_sites(&self, _rec: Gate, expr: &Expr, out: &mut BTreeSet<usize>) {
        match expr {
            Expr::Identifier { name: n, .. } => {
                if let Ok((_, b)) = self.resolve(n) {
                    out.extend(b.aliases.iter().copied().filter(|&s| !is_root(&s)));
                }
            }
            Expr::TableCtor { entries, .. } => {
                for (_, e) in entries {
                    self.expr_named_sites(_rec, e, out);
                }
            }
            Expr::Integer { .. }
            | Expr::Float { .. }
            | Expr::Boolean { .. }
            | Expr::String { .. }
            | Expr::Nil { .. }
            | Expr::Index { .. }
            | Expr::BinaryOp { .. }
            | Expr::UnaryOp { .. }
            | Expr::SysAllocCount { .. }
            | Expr::SysExecCount { .. }
            | Expr::FfiModule { .. }
            | Expr::AsyncModule { .. }
            | Expr::Field { .. }
            | Expr::Function { .. }
            | Expr::Call { .. } => {}
        }
    }
}

fn merge_table_scopes(into: &mut [Scope], a: &[Scope], b: &[Scope]) {
    for ((into_slot, a_slot), b_slot) in into.iter_mut().zip(a).zip(b) {
        for (name, val) in into_slot.iter_mut() {
            if let Some(x) = a_slot.get(name) {
                val.shape.join(&x.shape);
                // Card 60: the const joins with each source — it
                // survives only when every source agrees on it
                join_key_const(&mut val.key_const, &x.key_const);
            }
            if let Some(x) = b_slot.get(name) {
                val.shape.join(&x.shape);
                join_key_const(&mut val.key_const, &x.key_const);
            }
        }
    }
}
