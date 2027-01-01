use super::*;
pub(super) enum MixedPlan {
    NotMixed,
    Suppress,
    Fire {
        keeps: Vec<String>,
    },
    ArmSplit {
        tag: super::facts::TagSrc,
        nothing_on: bool,
        keeps: Vec<String>,
    },
}

impl Analyzer {
    pub(super) fn arm_defers(&self, name: &str, depth: usize, arm: &TableShape) -> bool {
        arm.aliases.iter().any(is_ghost)
            && arm.lineage.keys().any(|o| {
                origin_housed(
                    &self.walk.scopes,
                    &self.lattice,
                    &self.own,
                    &self.reads,
                    *o,
                    depth,
                    name,
                )
            })
    }

    pub(super) fn arm_keeps(&self, name: &str, depth: usize, arm: &TableShape) -> Vec<String> {
        let mut release: BTreeSet<usize> = BTreeSet::new();
        for &r in arm.aliases.iter().filter(|s| !is_root(s)) {
            release.extend(release_set(&self.lattice, &self.own, &self.reads, r));
        }
        borrowers_of(
            &self.walk.scopes,
            &release,
            self.walk.scopes.len(),
            depth,
            name,
        )
    }

    pub(super) fn plan_mixed(&mut self, name: &str, depth: usize, shape: &TableShape) -> MixedPlan {
        use super::facts::TagSrc;
        let ghosts: Vec<usize> = shape.aliases.iter().copied().filter(is_ghost).collect();
        let sites: Vec<usize> = shape
            .aliases
            .iter()
            .copied()
            .filter(|s| !is_root(s) && !is_ghost(s))
            .collect();
        if ghosts.is_empty() || sites.is_empty() {
            return MixedPlan::NotMixed;
        }
        let union_housed = shape.lineage.keys().any(|o| {
            origin_housed(
                &self.walk.scopes,
                &self.lattice,
                &self.own,
                &self.reads,
                *o,
                depth,
                name,
            )
        });
        let fallback = |an: &Analyzer| -> MixedPlan {
            if union_housed {
                MixedPlan::Suppress
            } else {
                MixedPlan::Fire {
                    keeps: an.arm_keeps_union(name, depth, shape),
                }
            }
        };
        let Some(prov) = self
            .walk
            .scopes
            .get(depth)
            .and_then(|s| s.get(name))
            .and_then(|b| b.prov)
        else {
            return fallback(self);
        };
        let call_edges: Option<Vec<(NodeId, TableShape)>> = match &prov {
            Prov::Call(expr) => self.call_ret_edge_shapes.get(expr).cloned(),
            _ => None,
        };
        let arms: Vec<TableShape> = match (&prov, &call_edges) {
            (Prov::If(stmt), _) => self
                .join_arm_shapes
                .get(&(*stmt, name.to_string()))
                .map(|(t, e)| vec![t.clone(), e.clone()])
                .unwrap_or_default(),
            // Card 3e Family C: the call join reads the SUBSTITUTED
            // per-call-site edges (the caller's fiction ghosts in the
            // borrowed edges' aliases) — without them the union can
            // never match and the plan falls back, exactly the
            // pre-Card-3e behavior.
            (Prov::Call(_), Some(edges)) => edges.iter().map(|(_, s)| s.clone()).collect(),
            (Prov::Call(_), None) => Vec::new(),
        };
        let union: BTreeSet<usize> = arms
            .iter()
            .flat_map(|a| a.aliases.iter().copied())
            .filter(|s| !is_root(s))
            .collect();
        let mine: BTreeSet<usize> = shape
            .aliases
            .iter()
            .copied()
            .filter(|s| !is_root(s))
            .collect();
        if arms.is_empty() || union != mine {
            return fallback(self);
        }
        let defer: Vec<bool> = arms
            .iter()
            .map(|a| self.arm_defers(name, depth, a))
            .collect();
        if defer.iter().all(|&d| d) {
            return MixedPlan::Suppress;
        }
        let keeps: Vec<String> = arms
            .iter()
            .zip(defer.iter())
            .filter(|(_, d)| !**d)
            .flat_map(|(a, _)| self.arm_keeps(name, depth, a))
            .collect();
        if defer.iter().all(|&d| !d) {
            return MixedPlan::Fire { keeps };
        }
        match prov {
            Prov::If(stmt) => {
                self.join_tags.insert(stmt, defer[0]);
                MixedPlan::ArmSplit {
                    tag: TagSrc::If(stmt),
                    nothing_on: defer[0],
                    keeps,
                }
            }
            Prov::Call(expr) => {
                // Card 3e Family C: record the per-return-edge defer
                // verdicts — the lowerer's inline join builds the tag
                // phi from them (`true` = borrowed, nothing to free).
                if let Some(edges) = &call_edges {
                    let mut tags = BTreeMap::new();
                    for ((stmt, _), d) in edges.iter().zip(defer.iter()) {
                        tags.insert(*stmt, *d);
                    }
                    self.call_join_tags.insert(expr, tags);
                }
                MixedPlan::ArmSplit {
                    tag: TagSrc::Call(expr),
                    nothing_on: true,
                    keeps,
                }
            }
        }
    }

    pub(super) fn arm_keeps_union(
        &self,
        name: &str,
        depth: usize,
        shape: &TableShape,
    ) -> Vec<String> {
        let mut release: BTreeSet<usize> = BTreeSet::new();
        for &r in shape.aliases.iter().filter(|s| !is_root(s)) {
            release.extend(release_set(&self.lattice, &self.own, &self.reads, r));
        }
        borrowers_of(
            &self.walk.scopes,
            &release,
            self.walk.scopes.len(),
            depth,
            name,
        )
    }

    pub(super) fn release_descendant_keeps(
        &self,
        dying: impl Iterator<Item = usize>,
        depth: usize,
        name: &str,
    ) -> (Vec<super::facts::Keep>, Vec<usize>) {
        let dying: Vec<usize> = dying.filter(is_ghost).collect();
        if dying.is_empty() {
            return (Vec::new(), Vec::new());
        }
        let mut keeps: Vec<super::facts::Keep> = Vec::new();
        let mut survivors: Vec<usize> = Vec::new();
        let mut seen: BTreeSet<String> = BTreeSet::new();
        for (d, scope) in self.walk.scopes.iter().enumerate() {
            for (n, ts) in scope {
                if d == depth && n == name {
                    continue;
                }
                if value_kind(&ts.shape.ty) {
                    continue;
                }
                let mut hit = false;
                for &g in ts.shape.aliases.iter().filter(|s| is_ghost(s)) {
                    let mut closure = BTreeSet::new();
                    self.ghost_base_closure(g, &mut closure);
                    let descends = dying.iter().any(|dg| {
                        closure.contains(dg)
                            || closure
                                .iter()
                                .any(|b| is_ghost(b) && self.same_row(*b, *dg))
                    });
                    if descends {
                        hit = true;
                        survivors.push(g);
                    }
                }
                if hit && seen.insert(n.clone()) {
                    keeps.push(super::facts::Keep::Name(n.clone()));
                }
            }
        }
        (keeps, survivors)
    }

    pub(super) fn drop_reference(
        &mut self,
        rec: Gate,
        name: &str,
        stmt: &Stmt,
    ) -> Result<(), ShapeError> {
        let (depth, bind) = self.resolve(name)?;
        let roots: Vec<usize> = bind
            .aliases
            .iter()
            .copied()
            .filter(|r| !is_root(r) && !self.is_param_cell_ghost(*r))
            .collect();
        if !roots.is_empty() {
            let owned: Vec<usize> = roots.iter().copied().filter(|r| !is_ghost(r)).collect();
            if !owned.is_empty() {
                self.holds
                    .nil_severed
                    .entry(name.to_string())
                    .or_default()
                    .extend(owned);
            }
        }
        if !roots.is_empty() && rec.on() {
            let mixed_ghost = roots.iter().any(is_ghost);
            let mixed_site = roots.iter().any(|s| !is_ghost(s));
            let detached = self.may_release_detached(&roots);
            let mint_release = |an: &mut Self| {
                if detached {
                    an.own.release_sites.insert(stmt.id());
                }
            };
            if mixed_ghost && mixed_site {
                match self.plan_mixed(name, depth, &bind) {
                    MixedPlan::NotMixed => {}
                    MixedPlan::Suppress => {
                        mint_release(self);
                    }
                    MixedPlan::Fire { keeps } => {
                        self.own.free_sites.insert(stmt.id());
                        if !keeps.is_empty() {
                            self.own.free_keeps.insert(
                                stmt.id(),
                                keeps.into_iter().map(super::facts::Keep::Name).collect(),
                            );
                        }
                    }
                    MixedPlan::ArmSplit {
                        tag,
                        nothing_on,
                        keeps,
                    } => {
                        self.own.arm_free_sites.entry(stmt.id()).or_default().push(
                            super::facts::ArmFreeEntry {
                                carrier: name.to_string(),
                                tag,
                                nothing_on,
                                keeps: keeps.into_iter().map(super::facts::Keep::Name).collect(),
                            },
                        );
                        mint_release(self);
                    }
                }
                let slot = self.walk.scopes[depth]
                    .get_mut(name)
                    .expect("just resolved");
                slot.shape = TableShape {
                    ty: Pending,
                    layout: LayoutVerdict::default(),
                    aliases: BTreeSet::from([NULL_ROOT]),
                    lineage: BTreeMap::new(),
                };
                slot.prov = None;
                slot.key_const = None;
                return Ok(());
            }
            let origins_housed = bind.lineage.keys().any(|o| {
                origin_housed(
                    &self.walk.scopes,
                    &self.lattice,
                    &self.own,
                    &self.reads,
                    *o,
                    depth,
                    name,
                )
            });
            if !origins_housed {
                let mut release: BTreeSet<usize> = BTreeSet::new();
                let mut keeps: Vec<super::facts::Keep> = Vec::new();
                for &r in &roots {
                    release.extend(self.node_release(r));
                }
                let mut harm = release.clone();
                for &r in &roots {
                    let h = self.harm_set(r);
                    harm.extend(h);
                }
                keeps.extend(
                    borrowers_of(
                        &self.walk.scopes,
                        &harm,
                        self.walk.scopes.len(),
                        depth,
                        name,
                    )
                    .into_iter()
                    .map(super::facts::Keep::Name),
                );
                let mut claimed_keeps = keeps.clone();
                for &r in &roots {
                    let (spare, _) = self.housed_in_release(r);
                    if !spare.is_empty() {
                        claimed_keeps.extend(spare.iter().map(|&g| super::facts::Keep::Ghost(g)));
                    }
                }
                for &r in &roots {
                    let (spare_scoped, _) = self.housed_in_release_scoped(r, depth);
                    if !spare_scoped.is_empty() {
                        keeps.extend(spare_scoped.iter().map(|&g| super::facts::Keep::Ghost(g)));
                    }
                }
                self.own.free_sites.insert(stmt.id());
                if !keeps.is_empty() {
                    self.own.free_keeps.insert(stmt.id(), keeps.clone());
                    // the spared-borrower detached marks: the rows the
                    // keep list spares lose their housing here, so the
                    // ghosts riding the kept names (plus the Keep::Ghost
                    // spares themselves) join the detached channel — the
                    // same extend `plan_displacement_keep` performs for
                    // displacement spares. Without it the spared
                    // borrower's own death plans nothing (the m6/m6a
                    // leak genus: free_except spares the row and no
                    // death is ever planned for it).
                    let names: Vec<String> = keeps
                        .iter()
                        .filter_map(|k| match k {
                            super::facts::Keep::Name(n) => Some(n.clone()),
                            super::facts::Keep::Ghost(_) => None,
                        })
                        .collect();
                    let mut spared = self.keep_name_borrow_ghosts(&names, &release);
                    spared.extend(keeps.iter().filter_map(|k| match k {
                        super::facts::Keep::Ghost(g) => Some(*g),
                        super::facts::Keep::Name(_) => None,
                    }));
                    self.lattice.detached_ghosts.extend(spared);
                }
                for &r in &roots {
                    self.mark_claimed(r, &claimed_keeps);
                }
            } else if detached {
                let (keeps, survivors) =
                    self.release_descendant_keeps(roots.iter().copied(), depth, name);
                if keeps.is_empty() {
                    mint_release(self);
                } else {
                    self.own.release_sites.insert(stmt.id());
                    self.own.release_keeps.insert(stmt.id(), keeps);
                    self.lattice.detached_ghosts.extend(survivors);
                }
            } else {
                mint_release(self);
            }
        }
        let slot = self.walk.scopes[depth]
            .get_mut(name)
            .expect("just resolved");
        slot.shape = TableShape {
            ty: Pending,
            layout: LayoutVerdict::default(),
            aliases: BTreeSet::from([NULL_ROOT]),
            lineage: BTreeMap::new(),
        };
        slot.prov = None;
        slot.key_const = None;
        Ok(())
    }

    pub(super) fn rebind_death(
        &mut self,
        rec: Gate,
        name: &str,
        _depth: usize,
        stmt: &Stmt,
        old: &TableShape,
        incoming: &BTreeSet<usize>,
    ) -> Result<(), ShapeError> {
        let died: Vec<usize> = old
            .aliases
            .iter()
            .copied()
            .filter(|&s| !is_root(&s) && !incoming.contains(&s) && !self.is_param_cell_ghost(s))
            .collect();
        let died = if died.is_empty() && old.aliases.contains(&MOVED_ROOT) {
            self.holds
                .capture_severed
                .get(name)
                .into_iter()
                .flatten()
                .copied()
                .filter(|&s| !is_root(&s) && !incoming.contains(&s) && !self.is_param_cell_ghost(s))
                .collect()
        } else {
            died
        };
        if died.is_empty() {
            return Ok(());
        }
        if !rec.on() {
            return Ok(());
        }
        let m_ghost = died.iter().any(is_ghost);
        let m_site = died.iter().any(|s| !is_ghost(s));
        let detached = self.may_release_detached(&died);
        let mint_release = |an: &mut Self| {
            if detached {
                an.own
                    .rebind_releases
                    .entry(stmt.id())
                    .or_default()
                    .insert(name.to_string());
            }
        };
        if m_ghost && m_site {
            match self.plan_mixed(name, _depth, old) {
                MixedPlan::NotMixed => {}
                MixedPlan::Suppress => {
                    mint_release(self);
                    return Ok(());
                }
                MixedPlan::Fire { keeps } => {
                    self.own.rebind_grants.entry(stmt.id()).or_default().insert(
                        name.to_string(),
                        keeps.into_iter().map(super::facts::Keep::Name).collect(),
                    );
                    return Ok(());
                }
                MixedPlan::ArmSplit { .. } => {
                    mint_release(self);
                    return Ok(());
                }
            }
        }
        let has_ghost = m_ghost;
        let housed = old.lineage.keys().any(|o| {
            origin_housed(
                &self.walk.scopes,
                &self.lattice,
                &self.own,
                &self.reads,
                *o,
                _depth,
                name,
            )
        });
        if has_ghost && housed {
            if detached {
                let (keeps, survivors) = self.release_descendant_keeps(
                    died.iter().copied().filter(is_ghost),
                    _depth,
                    name,
                );
                if keeps.is_empty() {
                    mint_release(self);
                } else {
                    self.own
                        .rebind_releases
                        .entry(stmt.id())
                        .or_default()
                        .insert(name.to_string());
                    self.own
                        .rebind_release_keeps
                        .insert((stmt.id(), name.to_string()), keeps);
                    self.lattice.detached_ghosts.extend(survivors);
                }
            }
            return Ok(());
        }
        let mut harm: BTreeSet<usize> = BTreeSet::new();
        let mut release: BTreeSet<usize> = BTreeSet::new();
        let mut keeps: Vec<super::facts::Keep> = Vec::new();
        for &d in &died {
            release.extend(self.node_release(d));
            harm.extend(self.node_release(d));
            harm.extend(self.harm_set(d));
        }
        keeps.extend(
            borrowers_of(
                &self.walk.scopes,
                &harm,
                self.walk.scopes.len(),
                _depth,
                name,
            )
            .into_iter()
            .map(super::facts::Keep::Name),
        );
        let mut claimed_keeps = keeps.clone();
        for &d in &died {
            let (spare, _) = self.housed_in_release(d);
            if !spare.is_empty() {
                claimed_keeps.extend(spare.iter().map(|&g| super::facts::Keep::Ghost(g)));
            }
        }
        for &d in &died {
            let (spare_scoped, _) = self.housed_in_release_scoped(d, _depth);
            if !spare_scoped.is_empty() {
                keeps.extend(spare_scoped.iter().map(|&g| super::facts::Keep::Ghost(g)));
            }
        }
        for &d in &died {
            self.mark_claimed(d, &claimed_keeps);
        }
        if !keeps.is_empty() {
            // the spared-borrower detached marks, mirroring
            // `drop_reference`'s housing-release extend: the rows the
            // rebind grant's keep list spares lose their housing, so
            // the ghosts riding the kept names (plus the Keep::Ghost
            // spares) join the detached channel for their later deaths.
            let names: Vec<String> = keeps
                .iter()
                .filter_map(|k| match k {
                    super::facts::Keep::Name(n) => Some(n.clone()),
                    super::facts::Keep::Ghost(_) => None,
                })
                .collect();
            let mut spared = self.keep_name_borrow_ghosts(&names, &release);
            spared.extend(keeps.iter().filter_map(|k| match k {
                super::facts::Keep::Ghost(g) => Some(*g),
                super::facts::Keep::Name(_) => None,
            }));
            self.lattice.detached_ghosts.extend(spared);
        }
        self.own
            .rebind_grants
            .entry(stmt.id())
            .or_default()
            .insert(name.to_string(), keeps);
        Ok(())
    }
}
