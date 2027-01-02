use super::*;
pub(super) fn deepfree_children(
    lattice: &LatticeState,
    own: &OwnershipState,
    reads: &ReadSideState,
    site: usize,
) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    let mut level = BTreeSet::from([site]);
    let mut seen = BTreeSet::new();
    while let Some(&s) = level.iter().next() {
        level.remove(&s);
        if !seen.insert(s) {
            continue;
        }
        let flagged = lattice.child_sites.contains_key(&s) || own.stored_ctor_parents.contains(&s);
        if !flagged {
            continue;
        }
        for src in [&lattice.child_sites, &reads.row_links] {
            if let Some(kids) = src.get(&s) {
                for &k in kids {
                    if !is_root(&k) && out.insert(k) {
                        level.insert(k);
                    }
                }
            }
        }
    }
    out
}

pub(super) fn origin_housed(
    scopes: &[Scope],
    lattice: &LatticeState,
    own: &OwnershipState,
    reads: &ReadSideState,
    origin: usize,
    skip_depth: usize,
    skip_name: &str,
) -> bool {
    for (d, scope) in scopes.iter().enumerate() {
        for (n, ts) in scope {
            if d == skip_depth && n == skip_name {
                continue;
            }
            if ts.shape.aliases.contains(&origin) {
                return true;
            }
            for &s in ts.shape.aliases.iter().filter(|s| !is_root(s)) {
                if deepfree_children(lattice, own, reads, s).contains(&origin) {
                    return true;
                }
            }
        }
    }
    false
}

pub(super) fn release_set(
    lattice: &LatticeState,
    own: &OwnershipState,
    reads: &ReadSideState,
    node: usize,
) -> BTreeSet<usize> {
    let mut s = deepfree_children(lattice, own, reads, node);
    s.insert(node);
    s
}

pub(super) fn borrowers_of(
    scopes: &[Scope],
    release: &BTreeSet<usize>,
    upto: usize,
    skip_depth: usize,
    skip_name: &str,
) -> Vec<String> {
    let mut out = Vec::new();
    for (d, scope) in scopes[..upto].iter().enumerate() {
        for (n, ts) in scope {
            if d == skip_depth && n == skip_name {
                continue;
            }
            if value_kind(&ts.shape.ty) {
                continue;
            }
            if ts.shape.lineage.keys().any(|o| release.contains(o)) {
                out.push(n.clone());
            }
        }
    }
    out
}

pub(super) fn ghost_origin_covered(
    lattice: &LatticeState,
    covered: &BTreeSet<usize>,
    origin: usize,
) -> bool {
    covered.contains(&origin)
        || lattice
            .ghost_mints
            .get(&origin)
            .is_some_and(|m| m.bases.iter().any(|b| covered.contains(b)))
}

pub(super) fn holds_reaches(holds: &HoldsState, from: usize, to: usize) -> bool {
    if from == to {
        return true;
    }
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut stack = vec![from];
    while let Some(x) = stack.pop() {
        if !seen.insert(x) {
            continue;
        }
        if let Some(next) = holds.hold_edges.get(&x) {
            for &y in next {
                if y == to {
                    return true;
                }
                stack.push(y);
            }
        }
    }
    false
}

impl Analyzer {
    pub(super) fn param_cell_ghost(&mut self, fn_ptr: NodeId, param: &str) -> usize {
        let key = (fn_ptr, param.to_string());
        if let Some(&g) = self.param_cell_ghosts.get(&key) {
            return g;
        }
        let g = self.lattice.row_ghost_next;
        self.lattice.row_ghost_next += 1;
        self.lattice.ghost_mints.insert(
            g,
            GhostMint {
                bases: BTreeSet::new(),
                key: None,
            },
        );
        self.param_cell_ghosts.insert(key, g);
        g
    }

    pub(super) fn is_param_cell_ghost(&self, s: usize) -> bool {
        self.param_cell_ghosts.values().any(|&g| g == s)
    }

    /// the claim-only param-cell ghost ids of `fn_ptr`: ghosts minted for
    /// FORWARDED (non-stored) params — identities the claim machinery
    /// uses to name the param's cell across the frame boundary (F7 P0
    /// Finding 2). They must not ride the fn's return shape: an
    /// empty-bases ghost presenting the result as a row borrow flips
    /// downstream walls (the 14_pin_positional_remap boundary face).
    /// Stored params' ghosts keep today's return-path behavior.
    pub(super) fn claim_only_param_ghosts_of(&self, fn_ptr: NodeId) -> BTreeSet<usize> {
        self.param_cell_ghosts
            .iter()
            .filter(|((f, p), _)| {
                *f == fn_ptr
                    && !self
                        .fn_store_params
                        .get(&fn_ptr)
                        .is_some_and(|s| s.contains(p))
            })
            .map(|(_, g)| *g)
            .collect()
    }

    pub(super) fn rebind_borrowed_site(&self, site: usize) -> bool {
        self.fn_walk.last().is_some_and(|(fp, _)| {
            self.fn_rebind_borrowed_sites
                .get(fp)
                .is_some_and(|s| s.contains(&site))
        })
    }

    pub(super) fn param_cell_ghost_owner(
        &self,
        fn_ptr: NodeId,
        aliases: &BTreeSet<usize>,
    ) -> Option<String> {
        for s in aliases {
            if let Some(p) = self
                .param_cell_ghosts
                .iter()
                .find(|((f, _), g)| *f == fn_ptr && **g == *s)
                .map(|((_, p), _)| p.clone())
            {
                return Some(p);
            }
        }
        None
    }

    pub(super) fn param_cell_of(&self, obj: &Expr) -> Option<(NodeId, String)> {
        if let Some((fn_ptr, name)) = self.stored_param_of(obj) {
            return Some((fn_ptr, name));
        }
        let Expr::Identifier { name, .. } = obj else {
            return None;
        };
        let (fn_ptr, is_param) = self
            .fn_walk
            .last()
            .map(|(fp, ps)| (*fp, ps.iter().any(|p| p == name)))?;
        if is_param {
            return None;
        }
        let (_, bind) = self.resolve(name).ok()?;
        let p = self.param_cell_ghost_owner(fn_ptr, &bind.aliases)?;
        Some((fn_ptr, p))
    }

    pub(super) fn stored_param_of(&self, obj: &Expr) -> Option<(NodeId, String)> {
        let Expr::Identifier { name, .. } = obj else {
            return None;
        };
        let (fn_ptr, is_param) = self
            .fn_walk
            .last()
            .map(|(fp, ps)| (*fp, ps.iter().any(|p| p == name)))?;
        if !is_param
            || !self
                .fn_store_params
                .get(&fn_ptr)
                .is_some_and(|s| s.contains(name))
        {
            return None;
        }
        Some((fn_ptr, name.clone()))
    }

    pub(super) fn proj_node(&self, n: usize) -> Option<usize> {
        if is_ghost(&n) {
            self.lattice.ghost_site.get(&n).copied()
        } else if !is_root(&n) {
            Some(n)
        } else {
            None
        }
    }

    pub(super) fn ghost_base_closure(&self, g: usize, out: &mut BTreeSet<usize>) {
        if let Some(m) = self.lattice.ghost_mints.get(&g) {
            for &b in &m.bases {
                if out.insert(b) && is_ghost(&b) {
                    self.ghost_base_closure(b, out);
                }
            }
        }
    }

    pub(super) fn birth_closure(&self, site: usize) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        let mut level = BTreeSet::from([site]);
        let mut seen = BTreeSet::new();
        while let Some(&s) = level.iter().next() {
            level.remove(&s);
            if !seen.insert(s) {
                continue;
            }
            if let Some(kids) = self.lattice.child_sites.get(&s) {
                for &k in kids {
                    if !is_root(&k) && out.insert(k) {
                        level.insert(k);
                    }
                }
            }
        }
        out
    }

    pub(super) fn row_links_closure(&self, site: usize) -> BTreeSet<usize> {
        let mut out = BTreeSet::new();
        let mut level = BTreeSet::from([site]);
        let mut seen = BTreeSet::new();
        while let Some(&s) = level.iter().next() {
            level.remove(&s);
            if !seen.insert(s) {
                continue;
            }
            if let Some(kids) = self.reads.row_links.get(&s) {
                for &k in kids {
                    if !is_root(&k) && out.insert(k) {
                        level.insert(k);
                    }
                }
            }
        }
        out
    }

    pub(super) fn node_release(&self, node: usize) -> BTreeSet<usize> {
        let mut s = release_set(&self.lattice, &self.own, &self.reads, node);
        if is_ghost(&node)
            && let Some(&b) = self.lattice.ghost_site.get(&node)
        {
            s.extend(release_set(&self.lattice, &self.own, &self.reads, b));
            s.insert(b);
        }
        s
    }

    pub(super) fn harm_set(&self, node: usize) -> BTreeSet<usize> {
        let mut s = release_set(&self.lattice, &self.own, &self.reads, node);
        let mut origins: BTreeSet<usize> = BTreeSet::new();
        for &g in &self.lattice.housed_ghosts {
            if let Some(&b) = self.lattice.ghost_site.get(&g)
                && s.contains(&b)
            {
                self.ghost_base_closure(g, &mut origins);
            }
        }
        s.extend(origins);
        s
    }

    pub(super) fn mark_claimed(&mut self, node: usize, keeps: &[super::facts::Keep]) {
        let (_, claim) = self.housed_in_release(node);
        if claim.is_empty() {
            return;
        }
        let mut spared: BTreeSet<usize> = BTreeSet::new();
        for k in keeps {
            match k {
                super::facts::Keep::Ghost(g) => {
                    if let Some(&b) = self.lattice.ghost_site.get(g) {
                        spared.insert(b);
                    }
                }
                super::facts::Keep::Name(n) => {
                    if let Ok((_, ts)) = self.resolve(n)
                        && let Some(&g) = ts.aliases.iter().find(|s| is_ghost(s))
                        && let Some(&b) = self.lattice.ghost_site.get(&g)
                    {
                        spared.insert(b);
                    }
                }
            }
        }
        for g in claim {
            if let Some(&b) = self.lattice.ghost_site.get(&g)
                && !spared.contains(&b)
            {
                self.lattice.claimed_ghosts.insert(g);
            }
        }
    }

    pub(super) fn housed_in_release(&self, node: usize) -> (Vec<usize>, Vec<usize>) {
        let release = release_set(&self.lattice, &self.own, &self.reads, node);
        let housing = self.row_links_closure(node);
        let mut spare = Vec::new();
        let mut claim = Vec::new();
        for &g in &self.lattice.housed_ghosts {
            let Some(&b) = self.lattice.ghost_site.get(&g) else {
                continue;
            };
            if housing.contains(&b) {
                claim.push(g);
            } else if release.contains(&b) {
                spare.push(g);
            }
        }
        (spare, claim)
    }

    pub(super) fn housed_in_release_scoped(
        &self,
        node: usize,
        depth: usize,
    ) -> (Vec<usize>, Vec<usize>) {
        debug_assert_eq!(
            self.walk.scopes.len(),
            self.walk.scope_housed_ghosts.len(),
            "the housed-ghost scope sets drifted from the scope stack"
        );
        let (spare, claim) = self.housed_in_release(node);
        let scoped = match self.walk.scope_housed_ghosts.get(depth) {
            Some(set) => spare
                .into_iter()
                .filter(|g| set.contains(g))
                .collect::<Vec<usize>>(),
            None => Vec::new(),
        };
        (scoped, claim)
    }

    pub(super) fn ghost_row_elem(&self, ghost: usize) -> Ty {
        let mut seen = BTreeSet::new();
        self.ghost_row_elem_seen(ghost, &mut seen)
    }

    /// cycle-safe twin of `ghost_row_elem`: the `s != g` self-skip in
    /// the call-arg extension (`infer.rs`) removes only the length-1
    /// self-edge; length-≥2 ghost cycles — a param-permuting edge
    /// (`g_a <-> g_b`, the m3b/m7 swap spellings) or child-row
    /// recursion (`g_param <-> g_read`, m4) — are intentionally
    /// PRESERVED in `bases` so reachability stays complete (dropping a
    /// cycle-closing edge leaves one SCC member permanently blind to
    /// another member's sites — the measured variantC NO-GO). The
    /// visited set guarantees termination with exact semantics:
    /// joining each distinct base once is join-idempotent (acyclic
    /// results unchanged), and for a cycle every member's DFS covers
    /// the whole SCC plus its downstream — exactly the SCC-collapsed
    /// join fixpoint.
    fn ghost_row_elem_seen(&self, ghost: usize, seen: &mut BTreeSet<usize>) -> Ty {
        if !seen.insert(ghost) {
            return Pending;
        }
        let Some(mint) = self.lattice.ghost_mints.get(&ghost) else {
            return Pending;
        };
        // Stage 2b-2b: the mint's GRAIN decides the peel — discriminated
        // by PROVENANCE, not by the key's shape: a keyed mint is
        // ROW-grain (its bases are the row's sites — the elem is the
        // base's element), and a key-None mint is TABLE-grain ONLY when
        // it is a param-cell ghost (their bases are the ARGUMENT's table
        // sites, so the elem is the base's FULL element, exactly the
        // canonical param-cell read typing at infer.rs' param_cell_of
        // block). A DYNAMIC-KEY row read ALSO mints `key: None` (the
        // key is not a compile-time constant) but stays ROW-grain —
        // `is_param_cell_ghost` is the only sound discriminator.
        // Peeling a table-grain base typed the fed forwarded param's
        // row reads as the row's ELEMENT (a scalar), which
        // value_kind'ed the read's own ghost away and starved the W1
        // claim (the f2_param_caller family's silent face).
        let table_grain = mint.key.is_none() && self.is_param_cell_ghost(ghost);
        let mut r = Pending;
        for &b in &mint.bases {
            if is_ghost(&b) {
                // Oversight fix 2 (the inductive peel): a row-grain
                // ghost reading through a TABLE-grain ghost base peels
                // ONE level off the base's full elem — `g_r` represents
                // the base table's slot content, so reading through it
                // yields the slot type's element. Without the peel the
                // read-through typed `Tbl(Int)` over a runtime `Int`
                // and the repr law ICEd the lowerer (the H1 face).
                let base_elem = self.ghost_row_elem_seen(b, seen);
                if table_grain {
                    r = join_ty(&r, &base_elem);
                } else if let Tbl(inner) = &base_elem {
                    r = join_ty(&r, inner.as_ref());
                }
            } else if !is_root(&b) {
                if table_grain {
                    r = join_ty(&r, &self.lattice.site_elem[b]);
                } else if let Tbl(inner) = &self.lattice.site_elem[b] {
                    r = join_ty(&r, inner.as_ref());
                }
            }
        }
        r
    }

    pub(super) fn same_row(&self, a: usize, b: usize) -> bool {
        if a == b {
            return true;
        }
        match (
            self.lattice.ghost_mints.get(&a),
            self.lattice.ghost_mints.get(&b),
        ) {
            (Some(ma), Some(mb)) => {
                super::ghost_key_eq(&ma.key, &mb.key) && !ma.bases.is_disjoint(&mb.bases)
            }
            _ => false,
        }
    }

    pub(super) fn ghost_borrows_cell(
        &self,
        g: usize,
        targets: &[usize],
        obj_ghosts: &[usize],
        held: &BTreeSet<usize>,
        key: Option<i64>,
    ) -> bool {
        let Some(mint) = self.lattice.ghost_mints.get(&g) else {
            return false;
        };
        let key_ok = match (key, &mint.key) {
            (Some(k), Some(GhostKey::Int(mk))) => k == *mk,
            (Some(_), Some(GhostKey::Str(_))) => false,
            (Some(_), None) | (None, _) => true,
        };
        mint.bases.iter().any(|b| {
            !is_root(b)
                && ((key_ok
                    && (targets.contains(b) || obj_ghosts.iter().any(|&o| self.same_row(*b, o))))
                    || (*b < g
                        && is_ghost(b)
                        && !held.contains(b)
                        && self.ghost_borrows_cell(*b, targets, obj_ghosts, held, key)))
        })
    }

    /// the shared derivation of `cell_borrowers_keyed`/`borrow_census_of`'s
    /// scan context: the argument's projected sites, the ghost sites among
    /// its aliases, and the ghosts held by live bindings
    fn borrow_scan_ctx(
        &self,
        obj_sites: &BTreeSet<usize>,
    ) -> (Vec<usize>, Vec<usize>, BTreeSet<usize>) {
        let targets: Vec<usize> = obj_sites
            .iter()
            .copied()
            .filter_map(|s| self.proj_node(s))
            .collect();
        let obj_ghosts: Vec<usize> = obj_sites.iter().copied().filter(is_ghost).collect();
        let held: BTreeSet<usize> = self
            .walk
            .scopes
            .iter()
            .flatten()
            .filter(|(_, ts)| {
                !ts.shape.aliases.contains(&NULL_ROOT) && !ts.shape.aliases.contains(&MOVED_ROOT)
            })
            .flat_map(|(_, ts)| ts.shape.aliases.iter().copied())
            .filter(is_ghost)
            .collect();
        (targets, obj_ghosts, held)
    }

    /// the claimed keys whose borrower backing comes from the
    /// shadowed-out binding registry — the captured bindings a
    /// same-scope re-decl replaced or a scope exit popped (F7 P0
    /// Finding 1). The scan applies NO name skip: a captured older
    /// binding that happens to share the argument's name is a distinct
    /// row binding, not the current table argument (guardrail 1). The
    /// keys returned here are refusal-only evidence — they ride the
    /// claim's borrowed set so the walls fire, and the lift gate refuses
    /// any of them outright.
    pub(super) fn shadowed_cell_borrower_keys(
        &self,
        obj_sites: &BTreeSet<usize>,
        keys: impl IntoIterator<Item = Option<i64>> + Clone,
    ) -> BTreeSet<Option<i64>> {
        self.shadowed_cell_borrower_hits(obj_sites, keys)
            .into_iter()
            .map(|(k, _)| k)
            .collect()
    }

    /// the same scan as `shadowed_cell_borrower_keys`, carrying each
    /// hit's ghost id: the walk-side keep planner marks a claimed key's
    /// borrower ghosts detached before a displacement spares them, so a
    /// shadowed-backed key without its ghost would plan an incomplete
    /// detach (F7 P0 Bug A)
    pub(super) fn shadowed_cell_borrower_hits(
        &self,
        obj_sites: &BTreeSet<usize>,
        keys: impl IntoIterator<Item = Option<i64>> + Clone,
    ) -> Vec<(Option<i64>, usize)> {
        let (targets, obj_ghosts, held) = self.borrow_scan_ctx(obj_sites);
        if targets.is_empty() && obj_ghosts.is_empty() {
            return Vec::new();
        }
        let mut out: Vec<(Option<i64>, usize)> = Vec::new();
        for (_, _, _, ts) in &self.walk.shadowed_borrows {
            if value_kind(&ts.ty) {
                continue;
            }
            for &g in ts.aliases.iter().filter(|s| is_ghost(s)) {
                for k in keys.clone().into_iter() {
                    if self.ghost_borrows_cell(g, &targets, &obj_ghosts, &held, k) {
                        out.push((k, g));
                    }
                }
            }
        }
        out
    }

    pub(super) fn may_release_detached(&self, ghosts: &[usize]) -> bool {
        ghosts
            .iter()
            .any(|g| self.lattice.detached_ghosts.contains(g))
    }

    pub(super) fn cell_borrowers(
        &self,
        obj_sites: &BTreeSet<usize>,
        keys: impl IntoIterator<Item = Option<i64>> + Clone,
        skip: Option<&str>,
    ) -> (Vec<String>, Vec<usize>) {
        let (borrowers, hits) = self.cell_borrowers_keyed(obj_sites, keys, skip);
        (borrowers.into_iter().map(|(_, n)| n).collect(), hits)
    }

    /// the kept-borrower twin of the displacement hit set: the ghost ids
    /// among the KEEP NAMES' alias sets whose BASE CLOSURE reaches the
    /// dying `release` rows. A housing release spares exactly the rows
    /// its keep list names, so the ghosts riding those names are the
    /// spared-borrower genus the detached channel tracks. The test is
    /// the base-closure intersection (`release_descendant_keeps`' own
    /// descend view), NOT `ghost_borrows_cell`: a borrower read through
    /// another borrower (`inner = outer[0]`) mints its ghost with the
    /// INTERMEDIATE ghost as its base, and `ghost_borrows_cell`'s
    /// recursion refuses to walk through held bases — the closure view
    /// is what sees the nested borrower. Restricting the scan to the
    /// keep names keeps a dying borrower's ghost out of the channel:
    /// its row's death is planned by its own batch at the same point,
    /// and a marked ghost over a freed row would fatal on the later
    /// free_detached.
    pub(super) fn keep_name_borrow_ghosts(
        &self,
        names: &[String],
        release: &BTreeSet<usize>,
    ) -> Vec<usize> {
        if release.is_empty() {
            return Vec::new();
        }
        let mut out: Vec<usize> = Vec::new();
        for n in names {
            let Ok((_, ts)) = self.resolve(n) else {
                continue;
            };
            for &g in ts.aliases.iter().filter(|s| is_ghost(s)) {
                let mut closure = BTreeSet::new();
                self.ghost_base_closure(g, &mut closure);
                let descends = closure.iter().any(|b| release.contains(b))
                    || closure.iter().any(|b| {
                        is_ghost(b) && release.iter().any(|r| is_ghost(r) && self.same_row(*b, *r))
                    });
                if descends {
                    out.push(g);
                }
            }
        }
        out
    }

    /// cell_borrowers with each borrower's walk-scope depth carried
    /// alongside its name — the (depth, name) identity the caller-side
    /// borrower plan keys on (F7 Stage 2b-1). The loop is
    /// cell_borrowers' own, verbatim; the only delta is the enumerate,
    /// so the two can never disagree on which live binding borrows
    /// which key.
    pub(super) fn cell_borrowers_keyed(
        &self,
        obj_sites: &BTreeSet<usize>,
        keys: impl IntoIterator<Item = Option<i64>> + Clone,
        skip: Option<&str>,
    ) -> (BTreeSet<(usize, String)>, Vec<usize>) {
        let targets: Vec<usize> = obj_sites
            .iter()
            .copied()
            .filter_map(|s| self.proj_node(s))
            .collect();
        let obj_ghosts: Vec<usize> = obj_sites.iter().copied().filter(is_ghost).collect();
        if targets.is_empty() && obj_ghosts.is_empty() {
            return (BTreeSet::new(), Vec::new());
        }
        let held: BTreeSet<usize> = self
            .walk
            .scopes
            .iter()
            .flatten()
            .filter(|(_, ts)| {
                !ts.shape.aliases.contains(&NULL_ROOT) && !ts.shape.aliases.contains(&MOVED_ROOT)
            })
            .flat_map(|(_, ts)| ts.shape.aliases.iter().copied())
            .filter(is_ghost)
            .collect();
        let mut borrowers: BTreeSet<(usize, String)> = BTreeSet::new();
        let mut hits: Vec<usize> = Vec::new();
        for (depth, scope) in self.walk.scopes.iter().enumerate() {
            for (n, ts) in scope {
                if skip.is_some_and(|b| b == n) || value_kind(&ts.shape.ty) {
                    continue;
                }
                let mut hit = false;
                for &g in ts.shape.aliases.iter().filter(|s| is_ghost(s)) {
                    if keys
                        .clone()
                        .into_iter()
                        .any(|k| self.ghost_borrows_cell(g, &targets, &obj_ghosts, &held, k))
                    {
                        hit = true;
                        hits.push(g);
                    }
                }
                if hit {
                    borrowers.insert((depth, n.clone()));
                }
            }
        }
        (borrowers, hits)
    }

    pub(super) fn borrow_census_of(
        &self,
        obj_sites: &BTreeSet<usize>,
        skip: Option<&str>,
    ) -> (BTreeSet<Option<i64>>, bool) {
        let targets: Vec<usize> = obj_sites
            .iter()
            .copied()
            .filter_map(|s| self.proj_node(s))
            .collect();
        let obj_ghosts: Vec<usize> = obj_sites.iter().copied().filter(is_ghost).collect();
        if targets.is_empty() && obj_ghosts.is_empty() {
            return (BTreeSet::new(), false);
        }
        let held: BTreeSet<usize> = self
            .walk
            .scopes
            .iter()
            .flatten()
            .filter(|(_, ts)| {
                !ts.shape.aliases.contains(&NULL_ROOT) && !ts.shape.aliases.contains(&MOVED_ROOT)
            })
            .flat_map(|(_, ts)| ts.shape.aliases.iter().copied())
            .filter(is_ghost)
            .collect();
        let mut keys: BTreeSet<Option<i64>> = BTreeSet::new();
        let mut any = false;
        for scope in &self.walk.scopes {
            for (n, ts) in scope {
                if skip.is_some_and(|b| b == n) || value_kind(&ts.shape.ty) {
                    continue;
                }
                for &g in ts.shape.aliases.iter().filter(|s| is_ghost(s)) {
                    if !self.ghost_borrows_cell(g, &targets, &obj_ghosts, &held, None) {
                        continue;
                    }
                    match self.lattice.ghost_mints.get(&g).map(|m| &m.key) {
                        Some(Some(GhostKey::Int(i))) => {
                            keys.insert(Some(*i));
                        }
                        _ => {
                            any = true;
                        }
                    }
                }
            }
        }
        // the shadowed-out binding registry (F7 P0 Finding 1): the same
        // census over the captured bindings a same-scope re-decl replaced
        // or a scope exit popped — with NO name skip (guardrail 1), so the
        // divergent wall's census channel sees a captured shadowed
        // borrower exactly as it sees a live one
        for (_, _, _, ts) in &self.walk.shadowed_borrows {
            if value_kind(&ts.ty) {
                continue;
            }
            for &g in ts.aliases.iter().filter(|s| is_ghost(s)) {
                if !self.ghost_borrows_cell(g, &targets, &obj_ghosts, &held, None) {
                    continue;
                }
                match self.lattice.ghost_mints.get(&g).map(|m| &m.key) {
                    Some(Some(GhostKey::Int(i))) => {
                        keys.insert(Some(*i));
                    }
                    _ => {
                        any = true;
                    }
                }
            }
        }
        (keys, any)
    }

    pub(super) fn plan_displacement_keep(
        &mut self,
        rec: Gate,
        stmt: &Stmt,
        obj: &Expr,
        key: &Expr,
        obj_sites: &BTreeSet<usize>,
    ) {
        let claimed = self.plan_call_kept_displacement(rec, stmt, obj, key);
        let key_const = const_key_value(key, self.surface.index_base());
        let base_name = get_base_identifier(obj);
        let (borrowers, detached) =
            self.cell_borrowers(obj_sites, [key_const], base_name.map(|s| s.as_str()));
        if borrowers.is_empty() {
            return;
        }
        self.lattice.detached_ghosts.extend(detached);
        let _ = (rec, claimed, key_const);
    }

    fn plan_call_kept_displacement(
        &mut self,
        rec: Gate,
        stmt: &Stmt,
        obj: &Expr,
        key: &Expr,
    ) -> Option<(NodeId, String)> {
        let Expr::Identifier { name, .. } = obj else {
            return None;
        };
        let (fn_ptr, is_param) = self
            .fn_walk
            .last()
            .map(|(p, ps)| (*p, ps.iter().any(|x| x == name)))?;
        if !rec.on() {
            return None;
        }
        let mut name = name.clone();
        if !is_param {
            match self.param_cell_ghost_owner(fn_ptr, &self.resolve(&name).ok()?.1.aliases) {
                Some(p) => name = p,
                None => {
                    if !self
                        .fn_displace_upvals
                        .get(&fn_ptr)
                        .is_some_and(|m| m.contains_key(&name))
                        && !self
                            .fn_may_displace_upvals
                            .get(&fn_ptr)
                            .is_some_and(|m| m.contains_key(&name))
                    {
                        return None;
                    }
                }
            }
        }
        let claimed = Some((fn_ptr, name.clone()));
        let key_val = const_key_value(key, self.surface.index_base());
        let sole_store = self
            .fn_key_stores
            .get(&(fn_ptr, name.clone(), key_val))
            .is_some_and(|s| s.len() == 1 && s.contains(&stmt.id()));
        let sites: Vec<(NodeId, NodeId)> = self
            .call_site_borrows
            .keys()
            .filter(|(f, _)| *f == fn_ptr)
            .copied()
            .collect();
        let planned = key_val.is_some()
            && sole_store
            && sites.len() == 1
            && self.call_site_once.contains(&sites[0])
            && self
                .call_site_borrows
                .get(&sites[0])
                .and_then(|m| m.get(&name))
                .is_some_and(|ks| ks.contains(&key_val));
        if planned {
            let hits = self
                .call_site_borrow_ghosts
                .get(&(fn_ptr, sites[0].1))
                .cloned()
                .unwrap_or_default();
            let detached: Vec<usize> = hits
                .iter()
                .filter(|(p, k, _)| p == &name && *k == key_val)
                .map(|(_, _, g)| *g)
                .collect();
            if detached.iter().any(|g| {
                hits.iter()
                    .any(|(p, _, g2)| p != &name && (g2 == g || self.same_row(*g2, *g)))
            }) {
                return claimed;
            }
            self.lattice.detached_ghosts.extend(detached);
        }
        claimed
    }

    pub(super) fn check_row_ownership(
        &mut self,
        name: &str,
        depth: usize,
        shape: &TableShape,
        moved_srcs: &[(usize, String)],
        stmt: NodeId,
        line: usize,
    ) -> Result<(), ShapeError> {
        let new_ghosts: Vec<usize> = shape
            .aliases
            .iter()
            .copied()
            .filter(is_ghost)
            .filter(|g| !self.is_param_cell_ghost(*g))
            .collect();
        if new_ghosts.is_empty() {
            return Ok(());
        }
        for (d, scope) in self.walk.scopes.iter().enumerate() {
            for (n, ts) in scope {
                if d == depth && n == name {
                    continue;
                }
                if moved_srcs.iter().any(|(md, m)| *md == d && m == n) {
                    continue;
                }
                for &old in &new_ghosts {
                    let owner_hit = ts
                        .shape
                        .aliases
                        .iter()
                        .copied()
                        .find(|&g| is_ghost(&g) && self.same_row(old, g));
                    if let Some(owner_ghost) = owner_hit {
                        self.step4_deferrals.push(super::own_facts::Step4Deferral {
                            stmt,
                            line,
                            name: name.to_string(),
                            owner: n.clone(),
                            new_ghost: old,
                            owner_ghost,
                        });
                        return Ok(());
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn check_row_housing(&self, g: usize, value: &Expr) -> Result<(), ShapeError> {
        let skip = match value {
            Expr::Identifier { name: n, .. } => Some(n.as_str()),
            _ => None,
        };
        for scope in &self.walk.scopes {
            for (n, ts) in scope {
                if Some(n.as_str()) == skip {
                    continue;
                }
                for &og in ts.shape.aliases.iter().filter(|s| is_ghost(s)) {
                    if self.same_row(g, og) {
                        return Err(ShapeError(Diagnostic::lifetime(format!(
                            "the row read is already owned by '{n}' — one \
                             row has exactly one housing; store it through '{n}' instead"
                        ))));
                    }
                }
            }
        }
        // `same_row` compares ghosts by their BASES, so a chained
        // re-house — a row re-housed through an intermediate housing —
        // presents a disjoint base and slips past it. the birth sites
        // close that hole: a row re-housed through an intermediate
        // housing carries the same birth site, so the second housing
        // store refuses — one row has exactly one housing at every
        // hop. the site arm pairs only two PRESENT birth sites: a
        // missing birth site never matches (two `None`s are not a
        // shared birth).
        for &h in &self.lattice.housed_ghosts {
            if h != g
                && (self.same_row(g, h)
                    || (self.lattice.ghost_site.contains_key(&g)
                        && self.lattice.ghost_site.get(&g) == self.lattice.ghost_site.get(&h)))
            {
                return Err(ShapeError(Diagnostic::lifetime(
                    "the row read is already housed in another cell — \
                     one row has exactly one housing",
                )));
            }
        }
        Ok(())
    }

    pub(super) fn reachable_rows(&self, origin: usize, depth: usize) -> BTreeSet<usize> {
        let mut level = BTreeSet::from([origin]);
        for _ in 0..depth {
            let mut next = BTreeSet::new();
            for s in &level {
                if let Some(kids) = self.lattice.child_sites.get(s) {
                    next.extend(kids.iter().copied());
                }
                if let Some(kids) = self.reads.row_links.get(s) {
                    next.extend(kids.iter().copied());
                }
            }
            level = next;
        }
        level
    }
}
