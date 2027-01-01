use super::*;
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Fate {
    Dies,
    Escapes,
}

impl Analyzer {
    pub(super) fn scope_exit_frees(
        &mut self,
        _rec: Gate,
        depth: usize,
    ) -> Result<
        (
            Vec<super::facts::DoExitFree>,
            Vec<super::facts::ArmFreeEntry>,
        ),
        ShapeError,
    > {
        let (frees, arms) = self.compute_scope_frees(depth, true)?;
        Ok((frees, arms))
    }

    pub(super) fn compute_scope_frees(
        &mut self,
        depth: usize,
        split: bool,
    ) -> Result<
        (
            Vec<super::facts::DoExitFree>,
            Vec<super::facts::ArmFreeEntry>,
        ),
        ShapeError,
    > {
        let dying = self.walk.scopes[depth].clone();
        let mut arm_frees: Vec<super::facts::ArmFreeEntry> = Vec::new();
        for (name, bind) in &dying {
            if bind.shape.aliases.contains(&MOVED_ROOT)
                && self.is_binding_captured(bind.decl_fn, depth, name)
            {
                self.own
                    .poisoned_cell_frees
                    .insert((bind.decl_fn, depth, name.clone()));
            }
        }

        struct Batch {
            name: String,
            sites: Vec<usize>,
            ghosts: Vec<usize>,
            housed: bool,
        }
        let mut batch: Vec<Batch> = Vec::new();
        let mut fired_keeps: Vec<(String, Vec<String>)> = Vec::new();
        for (name, bind) in &dying {
            let shape = &bind.shape;
            let roots: Vec<usize> = shape
                .aliases
                .iter()
                .copied()
                .filter(|site| !is_root(site) && !self.is_param_cell_ghost(*site))
                .filter(|site| !self.rebind_borrowed_site(*site))
                .collect();
            if roots.is_empty() {
                continue;
            }
            if value_kind(&shape.ty) {
                continue;
            }
            let ghosts: Vec<usize> = roots.iter().copied().filter(is_ghost).collect();
            let sites: Vec<usize> = roots.iter().copied().filter(|s| !is_ghost(s)).collect();
            if split && !ghosts.is_empty() && !sites.is_empty() {
                match self.plan_mixed(name, depth, shape) {
                    MixedPlan::NotMixed => {}
                    MixedPlan::Suppress => {
                        batch.push(Batch {
                            name: name.clone(),
                            sites,
                            ghosts,
                            housed: true,
                        });
                        continue;
                    }
                    MixedPlan::Fire { keeps } => {
                        batch.push(Batch {
                            name: name.clone(),
                            sites,
                            ghosts,
                            housed: false,
                        });
                        fired_keeps.push((name.clone(), keeps));
                        continue;
                    }
                    MixedPlan::ArmSplit {
                        tag,
                        nothing_on,
                        keeps,
                    } => {
                        arm_frees.push(super::facts::ArmFreeEntry {
                            carrier: name.clone(),
                            tag,
                            nothing_on,
                            keeps: keeps.into_iter().map(super::facts::Keep::Name).collect(),
                        });
                        batch.push(Batch {
                            name: name.clone(),
                            sites,
                            ghosts,
                            housed: true,
                        });
                        continue;
                    }
                }
            }
            let housed = !ghosts.is_empty()
                && shape.lineage.keys().any(|o| {
                    origin_housed(
                        &self.walk.scopes[..depth],
                        &self.lattice,
                        &self.own,
                        &self.reads,
                        *o,
                        depth,
                        name,
                    )
                });
            batch.push(Batch {
                name: name.clone(),
                sites,
                ghosts,
                housed,
            });
        }

        let covered: BTreeSet<usize> = batch
            .iter()
            .filter(|b| !b.housed)
            .flat_map(|b| b.sites.iter().copied())
            .flat_map(|site| release_set(&self.lattice, &self.own, &self.reads, site))
            .collect();
        let covered_flags: Vec<bool> = batch
            .iter()
            .map(|b| {
                b.housed
                    || b.ghosts.iter().any(|_g| {
                        let shape = &dying[&b.name].shape;
                        shape.lineage.keys().any(|o| {
                            !shape.aliases.contains(o)
                                && ghost_origin_covered(&self.lattice, &covered, *o)
                        })
                    })
            })
            .collect();

        let mut frees: Vec<super::facts::DoExitFree> = Vec::new();
        for (i, b) in batch.iter().enumerate() {
            let param_borrower = b.ghosts.iter().any(|g| {
                self.lattice
                    .ghost_mints
                    .get(g)
                    .is_some_and(|m| m.bases.iter().any(|base| self.is_param_cell_ghost(*base)))
            });
            if covered_flags[i] || param_borrower {
                if let Some(ghost) = b
                    .ghosts
                    .iter()
                    .copied()
                    .find(|g| self.lattice.detached_ghosts.contains(g))
                {
                    let (keeps, survivors) =
                        self.release_descendant_keeps(b.ghosts.iter().copied(), depth, &b.name);
                    if keeps.is_empty() {
                        frees.push(super::facts::DoExitFree::release(ghost, b.name.clone()));
                    } else {
                        self.lattice.detached_ghosts.extend(survivors);
                        frees.push(super::facts::DoExitFree::release_with_keeps(
                            ghost,
                            b.name.clone(),
                            keeps,
                        ));
                    }
                }
                continue;
            }
            let forced: Option<Vec<String>> = fired_keeps
                .iter()
                .find(|(n, _)| n == &b.name)
                .map(|(_, k)| k.clone());
            for site in &b.sites {
                let (spare, _) = self.housed_in_release(*site);
                let (spare_scoped, _) = self.housed_in_release_scoped(*site, depth);
                let harm = self.harm_set(*site);
                let mut keeps: Vec<super::facts::Keep> = match &forced {
                    Some(k) => k
                        .iter()
                        .map(|n| super::facts::Keep::Name(n.clone()))
                        .collect(),
                    None => borrowers_of(&self.walk.scopes, &harm, depth, depth, &b.name)
                        .into_iter()
                        .map(super::facts::Keep::Name)
                        .collect(),
                };
                let mut claimed_keeps = keeps.clone();
                if !spare.is_empty() {
                    claimed_keeps.extend(spare.iter().map(|&g| super::facts::Keep::Ghost(g)));
                }
                self.mark_claimed(*site, &claimed_keeps);
                if !spare_scoped.is_empty() {
                    keeps.extend(spare_scoped.iter().map(|&g| super::facts::Keep::Ghost(g)));
                }
                if !keeps.is_empty() {
                    // the spared-borrower detached marks at the do-exit
                    // housing release (the same extend drop_reference
                    // performs mid-scope): the rows this free_except
                    // spares lose their housing, so the ghosts riding
                    // the surviving keep names (plus the Keep::Ghost
                    // spares) join the detached channel. The keep names
                    // come from borrowers_of over the SURVIVING scopes
                    // only, so a dying borrower's ghost never rides the
                    // channel — its row's death is planned by its own
                    // batch at this same exit.
                    let names: Vec<String> = keeps
                        .iter()
                        .filter_map(|k| match k {
                            super::facts::Keep::Name(n) => Some(n.clone()),
                            super::facts::Keep::Ghost(_) => None,
                        })
                        .collect();
                    let mut spared =
                        self.keep_name_borrow_ghosts(&names, &self.node_release(*site));
                    spared.extend(keeps.iter().filter_map(|k| match k {
                        super::facts::Keep::Ghost(g) => Some(*g),
                        super::facts::Keep::Name(_) => None,
                    }));
                    self.lattice.detached_ghosts.extend(spared);
                }
                frees.push(super::facts::DoExitFree::plain(
                    *site,
                    b.name.clone(),
                    keeps,
                ));
            }
            for ghost in &b.ghosts {
                if self.lattice.housed_ghosts.contains(ghost) {
                    continue;
                }
                let harm = self.harm_set(*ghost);
                let keeps: Vec<super::facts::Keep> = match &forced {
                    Some(k) => k
                        .iter()
                        .map(|n| super::facts::Keep::Name(n.clone()))
                        .collect(),
                    None => borrowers_of(
                        &self.walk.scopes,
                        &harm,
                        self.walk.scopes.len(),
                        depth,
                        &b.name,
                    )
                    .into_iter()
                    .map(super::facts::Keep::Name)
                    .collect(),
                };
                frees.push(super::facts::DoExitFree::plain(
                    *ghost,
                    b.name.clone(),
                    keeps,
                ));
            }
        }
        Ok((frees, arm_frees))
    }

    pub(super) fn decide_scope_exit(
        &mut self,
        rec: Gate,
        key: (NodeId, u8),
    ) -> Result<(), ShapeError> {
        if !rec.on() {
            return Ok(());
        }

        let depth = self.walk.scopes.len() - 1;
        let (frees, arms) = self.scope_exit_frees(rec, depth)?;
        self.own.do_exit_frees.insert(key, frees);
        if !arms.is_empty() {
            self.own.arm_do_exit_frees.insert(key, arms);
        }
        Ok(())
    }

    pub(super) fn plan_return_exits(
        &mut self,
        value: Option<(&Expr, &Ty)>,
        reach: &BTreeSet<usize>,
        stmt: NodeId,
    ) {
        let entry = self.fn_scope_entries.last().copied().unwrap_or(0);
        let boundary = self.fn_scope_entries.is_empty();
        let mut plain: Vec<super::facts::DoExitFree> = Vec::new();
        let mut keeps: Vec<super::facts::DoExitFree> = Vec::new();
        // Card 3e Family C: the return edge carries the `ArmSplit`
        // frees too — a mixed binding outliving the return dies under
        // its tag on this edge, not only on the unwind/root paths.
        let mut arm_frees: Vec<super::facts::ArmFreeEntry> = Vec::new();
        for depth in (entry..self.walk.scopes.len()).rev() {
            if let Ok((frees, arms)) = self.compute_scope_frees(depth, true) {
                for mut f in frees {
                    if boundary {
                        // Card 3e Family B: the boundary clear exists to
                        // drop NAME keeps (their borrowers die with the
                        // frame), but it also wiped the `Keep::Ghost`
                        // spares — a donor whose row a sibling housing
                        // still owns lost its keep on the taken return
                        // path and the row died twice (the W1-local-lit
                        // / IA-local-lit DOUBLE FREE). Ghost keeps ride
                        // the mint-time registry, never a frame local,
                        // so they survive the boundary like the
                        // root-exit plan's spares always have.
                        f.keeps
                            .retain(|k| matches!(k, super::facts::Keep::Ghost(_)));
                    }
                    if reach.contains(&f.site) {
                        keeps.push(f);
                    } else {
                        plain.push(f);
                    }
                }
                for mut arm in arms {
                    // the returned value's sites escape with the return
                    // — the caller owns their death contract, so an arm
                    // free for the same carrier would race it
                    let escapes = self
                        .walk
                        .scopes
                        .get(depth)
                        .and_then(|scope| scope.get(&arm.carrier))
                        .is_some_and(|bind| {
                            bind.shape
                                .aliases
                                .iter()
                                .copied()
                                .filter(|s| !is_root(s))
                                .any(|s| reach.contains(&s))
                        });
                    if escapes {
                        continue;
                    }
                    if boundary {
                        arm.keeps
                            .retain(|k| matches!(k, super::facts::Keep::Ghost(_)));
                    }
                    if !arm_frees
                        .iter()
                        .any(|e| e.carrier == arm.carrier && e.tag == arm.tag)
                    {
                        arm_frees.push(arm);
                    }
                }
            }
        }
        plain.sort_by_key(|f| (f.site, f.carrier.clone()));
        plain.dedup_by_key(|f| (f.site, f.carrier.clone()));
        if !plain.is_empty() {
            self.own.ret_path_frees.insert(stmt, plain);
        }
        keeps.sort_by_key(|f| (f.site, f.carrier.clone()));
        keeps.dedup_by_key(|f| (f.site, f.carrier.clone()));
        if !keeps.is_empty() {
            self.own.ret_path_keep_frees.insert(stmt, keeps);
        }
        if arm_frees.is_empty() {
            // Card 3e: a return edge that stopped planning arm frees in
            // this (more-settled) pass must drop its stale entry.
            self.own.arm_exit_edge_frees.remove(&stmt);
        } else {
            self.own.arm_exit_edge_frees.insert(stmt, arm_frees);
        }
        if let Some((v, ty)) = value
            && !matches!(ty, Tbl(_) | Pending)
        {
            let mut sites = Vec::new();
            self.collect_temp_sites(v, Fate::Escapes, &mut sites);
            self.prune_deepfree_children(&mut sites);
            let unique: BTreeSet<usize> = sites.into_iter().collect();
            if !unique.is_empty() {
                let temps: Vec<super::facts::TempFree> = unique
                    .into_iter()
                    .map(|site| self.temp_free_for(site))
                    .collect();
                self.own.stmt_temp_frees.insert(stmt, temps);
            }
        }
    }

    pub(super) fn plan_break_exits(&mut self, stmt: NodeId) {
        self.own.break_path_frees.remove(&stmt);
        let Some(&entry) = self.loop_scope_entries.last() else {
            return;
        };
        if let Some(&fn_entry) = self.fn_scope_entries.last()
            && fn_entry >= entry
        {
            return;
        }
        let mut plain: Vec<super::facts::DoExitFree> = Vec::new();
        for depth in (entry..self.walk.scopes.len()).rev() {
            if let Ok((frees, _)) = self.compute_scope_frees(depth, false) {
                plain.extend(frees);
            }
        }
        plain.sort_by_key(|f| (f.site, f.carrier.clone()));
        plain.dedup_by_key(|f| (f.site, f.carrier.clone()));
        if !plain.is_empty() {
            self.own.break_path_frees.insert(stmt, plain);
        }
    }

    pub(super) fn decide_root_exit(&mut self, rec: Gate) -> Result<(), ShapeError> {
        if !rec.on() {
            return Ok(());
        }

        let (frees, arms) = self.scope_exit_frees(rec, 0)?;
        self.own.root_exit_frees = frees;
        self.own.arm_root_exit_frees = arms;
        Ok(())
    }

    pub(super) fn prune_deepfree_children(&self, sites: &mut Vec<usize>) {
        let mut children: BTreeSet<usize> = BTreeSet::new();
        for &site in sites.iter() {
            children.extend(deepfree_children(
                &self.lattice,
                &self.own,
                &self.reads,
                site,
            ));
        }
        sites.retain(|s| !children.contains(s));
    }

    pub(super) fn temp_free_for(&mut self, site: usize) -> super::facts::TempFree {
        let harm = self.harm_set(site);
        let mut keeps: Vec<super::facts::Keep> = borrowers_of(
            &self.walk.scopes,
            &harm,
            self.walk.scopes.len(),
            usize::MAX,
            "",
        )
        .into_iter()
        .map(super::facts::Keep::Name)
        .collect();
        let (spare, _) = self.housed_in_release(site);
        let (spare_scoped, _) =
            self.housed_in_release_scoped(site, self.walk.scopes.len().saturating_sub(1));
        let mut claimed_keeps = keeps.clone();
        if !spare.is_empty() {
            claimed_keeps.extend(spare.iter().map(|&g| super::facts::Keep::Ghost(g)));
        }
        self.mark_claimed(site, &claimed_keeps);
        if !spare_scoped.is_empty() {
            keeps.extend(spare_scoped.iter().map(|&g| super::facts::Keep::Ghost(g)));
        }
        super::facts::TempFree { site, keeps }
    }

    pub(super) fn plan_stmt_temp_frees(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s {
                Stmt::While {
                    condition, body, ..
                } => {
                    self.plan_cond_temp_frees(condition, s);
                    self.plan_stmt_temp_frees(body);
                }
                Stmt::Do { body, .. } => self.plan_stmt_temp_frees(body),
                Stmt::If {
                    condition,
                    then_body,
                    else_body,
                    ..
                } => {
                    self.plan_cond_temp_frees(condition, s);
                    self.plan_stmt_temp_frees(then_body);
                    self.plan_stmt_temp_frees(else_body);
                }
                _ => {}
            }
            self.plan_fn_bodies_in_stmt(s);
            self.plan_arm_temp_frees_in_stmt(s);
        }
    }

    pub(super) fn plan_cond_temp_frees(&mut self, cond: &Expr, stmt: &Stmt) {
        let mut sites = Vec::new();
        self.collect_temp_sites(cond, Fate::Dies, &mut sites);
        self.prune_deepfree_children(&mut sites);
        if !sites.is_empty() {
            self.own.cond_temp_frees.insert(stmt.id(), sites);
        }
    }

    pub(super) fn plan_arm_temp_frees_in_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::LocalDecl { exprs, .. } | Stmt::Print { exprs, .. } => {
                for e in exprs {
                    self.plan_arm_temp_frees_in_expr(e);
                }
            }
            Stmt::Assignment { expr, .. } | Stmt::Expr { expr, .. } => {
                self.plan_arm_temp_frees_in_expr(expr)
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                self.plan_arm_temp_frees_in_expr(obj);
                self.plan_arm_temp_frees_in_expr(key);
                self.plan_arm_temp_frees_in_expr(value);
            }
            Stmt::While {
                condition, body, ..
            } => {
                self.plan_arm_temp_frees_in_expr(condition);
                for s in body {
                    self.plan_arm_temp_frees_in_stmt(s);
                }
            }
            Stmt::Do { body, .. } => {
                for s in body {
                    self.plan_arm_temp_frees_in_stmt(s);
                }
            }
            Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                self.plan_arm_temp_frees_in_expr(condition);
                for s in then_body.iter().chain(else_body) {
                    self.plan_arm_temp_frees_in_stmt(s);
                }
            }
            Stmt::Return { value, .. } => {
                if let Some(e) = value {
                    self.plan_arm_temp_frees_in_expr(e);
                }
            }
            Stmt::Break { .. } => {}
        }
    }

    pub(super) fn plan_arm_temp_frees_in_expr(&mut self, e: &Expr) {
        match e {
            Expr::BinaryOp {
                op: BinOp::And | BinOp::Or,
                left,
                right,
                ..
            } => {
                for operand in [left.as_ref(), right.as_ref()] {
                    let mut sites = Vec::new();
                    self.collect_temp_sites(operand, Fate::Dies, &mut sites);
                    self.prune_deepfree_children(&mut sites);
                    if !sites.is_empty() {
                        self.own.arm_temp_frees.insert(operand.id(), sites);
                    }
                }
                self.plan_arm_temp_frees_in_expr(left);
                self.plan_arm_temp_frees_in_expr(right);
            }
            Expr::TableCtor { entries, .. } => {
                for (k, v) in entries {
                    if let CtorKey::Expr(ke) = k {
                        self.plan_arm_temp_frees_in_expr(ke);
                    }
                    self.plan_arm_temp_frees_in_expr(v);
                }
            }
            Expr::Index { obj, key, .. } => {
                self.plan_arm_temp_frees_in_expr(obj);
                self.plan_arm_temp_frees_in_expr(key);
            }
            Expr::BinaryOp { left, right, .. } => {
                self.plan_arm_temp_frees_in_expr(left);
                self.plan_arm_temp_frees_in_expr(right);
            }
            Expr::UnaryOp { expr, .. } => self.plan_arm_temp_frees_in_expr(expr),
            Expr::Call { callee, args, .. } => {
                self.plan_arm_temp_frees_in_expr(callee);
                for a in args {
                    self.plan_arm_temp_frees_in_expr(a);
                }
            }
            Expr::Field { obj, .. } => self.plan_arm_temp_frees_in_expr(obj),
            Expr::Function { .. }
            | Expr::Integer { .. }
            | Expr::Float { .. }
            | Expr::Boolean { .. }
            | Expr::String { .. }
            | Expr::Nil { .. }
            | Expr::Identifier { .. }
            | Expr::SysAllocCount { .. }
            | Expr::SysExecCount { .. }
            | Expr::FfiModule { .. }
            | Expr::AsyncModule { .. } => {}
        }
    }

    pub(super) fn collect_temp_sites(&self, e: &Expr, fate: Fate, out: &mut Vec<usize>) {
        match e {
            Expr::TableCtor { entries, .. } => {
                if fate == Fate::Dies
                    && let Some(&site) = self.lattice.sites.get(&e.id())
                {
                    out.push(site);
                }
                for (_, v) in entries {
                    self.collect_temp_sites(v, fate, out);
                }
            }
            Expr::Call { callee, args, .. } => {
                if let Expr::Identifier { name, .. } = callee.as_ref()
                    && let Some(fn_ptr) = self.resolve_fn(name)
                {
                    if fate == Fate::Dies
                        && let Some(shape) = self.fn_ret_shapes.get(&fn_ptr)
                    {
                        out.extend(shape.aliases.iter().copied().filter(|s| {
                            !is_root(s)
                                && !is_ghost(s)
                                // Card 3c: an arm-scoped mint's register
                                // exists only on its own arm's path — a
                                // caller-side dying-temp free of it would
                                // not be dominated (the pre-existing
                                // discarded-mixed-return backend ICE)
                                && !self.arm_minted_sites.contains(s)
                        }));
                    }
                    let empty = BTreeSet::new();
                    let empty_idx = BTreeSet::new();
                    // Card 3b: the arg-fate check reads the NARROWED
                    // escape set — a dying local ctor park (`local u =
                    // { t }`) or a bare local alias (`local u = t`)
                    // records nothing, so the caller's temp arg keeps
                    // its `Dies` fate and is freed by the caller; only
                    // genuine ownership transfer / escape (outer or
                    // local `0x80` index-store, outer assignment,
                    // return through an aliasing local) keeps
                    // `Fate::Escapes`. `fn_moved_params` stays intact
                    // for the boundary pins and the F7 walls.
                    let moved = self.fn_temp_escape_params.get(&fn_ptr).unwrap_or(&empty);
                    let rets = self.fn_ret_params.get(&fn_ptr).unwrap_or(&empty_idx);
                    // Card 3c: the RETURN-WRAP set rides the same branch
                    // as `is_ret` — fate-dependent, so a discarded call's
                    // non-identifier arg keeps its `Dies` fate (the
                    // wrapper dies with the callee's frame and reclaims
                    // the row) and a bound/returned call keeps `Escapes`
                    // (the caller's row travels inside the returned
                    // wrapper).
                    let wraps = self.fn_ret_wrap_params.get(&fn_ptr).unwrap_or(&empty);
                    let params = self.fn_params.get(&fn_ptr).cloned().unwrap_or_default();
                    for (i, a) in args.iter().enumerate() {
                        let is_moved = params.get(i).is_some_and(|p| moved.contains(p));
                        let is_ret = rets.contains(&i);
                        let is_ret_wrap = params.get(i).is_some_and(|p| wraps.contains(p));
                        let arg_fate = if is_moved {
                            Fate::Escapes
                        } else if is_ret || is_ret_wrap {
                            if fate == Fate::Dies && !matches!(a, Expr::Identifier { .. }) {
                                Fate::Dies
                            } else {
                                Fate::Escapes
                            }
                        } else {
                            Fate::Dies
                        };
                        self.collect_temp_sites(a, arg_fate, out);
                    }
                } else if let Expr::Field { .. } = callee.as_ref() {
                    for a in args {
                        self.collect_temp_sites(a, Fate::Dies, out);
                    }
                }
            }
            Expr::Index { obj, key, .. } => {
                self.collect_temp_sites(obj, Fate::Dies, out);
                self.collect_temp_sites(key, Fate::Dies, out);
            }
            Expr::BinaryOp {
                op: BinOp::And | BinOp::Or,
                ..
            } => {}
            Expr::BinaryOp { left, right, .. } => {
                self.collect_temp_sites(left, Fate::Dies, out);
                self.collect_temp_sites(right, Fate::Dies, out);
            }
            Expr::UnaryOp { expr, .. } => self.collect_temp_sites(expr, Fate::Dies, out),
            Expr::Function { .. } => {}
            Expr::FfiModule { .. } => {}
            Expr::AsyncModule { .. } => {}
            Expr::Field { obj, .. } => {
                self.collect_temp_sites(obj, Fate::Dies, out);
            }
            Expr::Integer { .. }
            | Expr::Float { .. }
            | Expr::Boolean { .. }
            | Expr::String { .. }
            | Expr::Nil { .. }
            | Expr::Identifier { .. }
            | Expr::SysAllocCount { .. }
            | Expr::SysExecCount { .. } => {}
        }
    }

    pub(super) fn plan_fn_bodies_in_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::LocalDecl { exprs, .. } | Stmt::Print { exprs, .. } => {
                for e in exprs {
                    self.plan_fn_bodies_in_expr(e);
                }
            }
            Stmt::Assignment { expr, .. } | Stmt::Expr { expr, .. } => {
                self.plan_fn_bodies_in_expr(expr)
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                self.plan_fn_bodies_in_expr(obj);
                self.plan_fn_bodies_in_expr(key);
                self.plan_fn_bodies_in_expr(value);
            }
            Stmt::While { condition, .. } => self.plan_fn_bodies_in_expr(condition),
            Stmt::If { condition, .. } => self.plan_fn_bodies_in_expr(condition),
            Stmt::Do { .. } => {}
            Stmt::Return { value, .. } => {
                if let Some(e) = value {
                    self.plan_fn_bodies_in_expr(e);
                }
            }
            Stmt::Break { .. } => {}
        }
    }

    pub(super) fn plan_fn_bodies_in_expr(&mut self, e: &Expr) {
        match e {
            Expr::Function { body, .. } => self.plan_stmt_temp_frees(body),
            Expr::TableCtor { entries, .. } => {
                for (k, v) in entries {
                    if let CtorKey::Expr(ke) = k {
                        self.plan_fn_bodies_in_expr(ke);
                    }
                    self.plan_fn_bodies_in_expr(v);
                }
            }
            Expr::Index { obj, key, .. } => {
                self.plan_fn_bodies_in_expr(obj);
                self.plan_fn_bodies_in_expr(key);
            }
            Expr::BinaryOp { left, right, .. } => {
                self.plan_fn_bodies_in_expr(left);
                self.plan_fn_bodies_in_expr(right);
            }
            Expr::UnaryOp { expr, .. } => self.plan_fn_bodies_in_expr(expr),
            Expr::Call { callee, args, .. } => {
                self.plan_fn_bodies_in_expr(callee);
                for a in args {
                    self.plan_fn_bodies_in_expr(a);
                }
            }
            Expr::Field { .. }
            | Expr::Integer { .. }
            | Expr::Float { .. }
            | Expr::Boolean { .. }
            | Expr::String { .. }
            | Expr::Nil { .. }
            | Expr::Identifier { .. }
            | Expr::SysAllocCount { .. }
            | Expr::SysExecCount { .. }
            | Expr::FfiModule { .. }
            | Expr::AsyncModule { .. } => {}
        }
    }
}
