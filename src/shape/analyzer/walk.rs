use super::own::ArmTag;
use super::*;

/// the ret-read face a `return` grounds in (Stage 2b-2b): a direct or
/// indirect param-row read, a forwarding to a clean callee, or an alien
/// shape (which keeps the impure mark)
enum RetReadFace {
    Direct,
    Forward,
    Alien,
}

/// the forwarding face's outcome: `Propagated` carries the grounded
/// (param, read-path) pairs, `Defer` waits for the callee's summary to
/// settle (no impure mark — the fixpoint retries), `Decline` is final
enum ForwardFace {
    Propagated(Vec<(String, RetReadPath)>),
    Defer,
    Decline,
}

impl Analyzer {
    /// the ret-read key KIND of one index key expression (Stage 2b-2b,
    /// Oversight fix 3): an Integer literal carries its SHIFTED
    /// `const_key_value`, a String literal its exact string, anything
    /// else (a dynamic key) stays `Dyn` — the walk cannot distinguish
    /// the runtime lane (`index_key_lanes` is checker-side), so `Dyn`
    /// keeps the conservative own-lane face.
    fn ret_read_key(key: &Expr, index_base: i64) -> RetReadKey {
        match key {
            Expr::Integer { .. } => const_key_value(key, index_base)
                .map(RetReadKey::Int)
                .unwrap_or(RetReadKey::Dyn),
            Expr::String { value, .. } => RetReadKey::Str(value.clone()),
            _ => RetReadKey::Dyn,
        }
    }

    /// Card 3d: the unified param-rooted path resolver — an expression
    /// resolves to the (param, read PATH) pairs its value grounds in,
    /// where a bare parameter or a direct param alias yields the EMPTY
    /// path (the caller appends hops). The walk descends index/field
    /// chains (each hop appends its `RetReadKey`, capped at 16 hops),
    /// threads through bindings' recorded read faces (with the
    /// store-param gate — a param the fn stores into never grounds a
    /// read, the swap idiom stays excluded) and through forwarding
    /// calls (`forwarded_ret_reads`). Everything else declines.
    fn resolve_param_path(&self, fn_ptr: NodeId, params: &[String], expr: &Expr) -> ForwardFace {
        const MAX_PATH_HOPS: usize = 16;
        match expr {
            Expr::Identifier { name, .. } => {
                if params.iter().any(|p| p == name) {
                    return ForwardFace::Propagated(vec![(name.clone(), Vec::new())]);
                }
                // the faces ride the binding they were recorded on, but
                // only the CURRENT fn's own bindings may ground them: a
                // binding below the fn's scope entry is a captured
                // outer-function local, never a same-named parameter of
                // this fn — its faces name the outer fn's params
                let fn_scope_floor = self.fn_scope_entries.last().copied().unwrap_or(0);
                if let Ok((depth, b)) = self.walk.resolve_binding(name)
                    && depth >= fn_scope_floor
                {
                    if let Some(idx) = b.param_alias_face
                        && let Some(p) = params.get(idx)
                    {
                        return ForwardFace::Propagated(vec![(p.clone(), Vec::new())]);
                    }
                    if let Some((p, path)) = &b.row_read_face {
                        // the stored param keeps the impure mark (the
                        // swap idiom)
                        if self
                            .fn_store_params
                            .get(&fn_ptr)
                            .is_some_and(|s| s.contains(p))
                        {
                            return ForwardFace::Decline;
                        }
                        return ForwardFace::Propagated(vec![(p.clone(), path.clone())]);
                    }
                    if let Some(fwd) = &b.call_read_face {
                        // the initializer's grounded pairs were recorded
                        // at the local's own walk (an empty record is a
                        // call whose face grounds no keys — the unsettled
                        // callee's Defer marker, retried on the next
                        // fixpoint pass)
                        if fwd.is_empty() {
                            return ForwardFace::Defer;
                        }
                        if fwd.iter().any(|(p, _)| {
                            self.fn_store_params
                                .get(&fn_ptr)
                                .is_some_and(|s| s.contains(p))
                        }) {
                            return ForwardFace::Decline;
                        }
                        return ForwardFace::Propagated(fwd.clone());
                    }
                }
                ForwardFace::Decline
            }
            Expr::Index { obj, key, .. } => match self.resolve_param_path(fn_ptr, params, obj) {
                ForwardFace::Propagated(mut pairs) => {
                    let k = Self::ret_read_key(key, self.surface.index_base());
                    if pairs.iter().any(|(_, path)| path.len() >= MAX_PATH_HOPS) {
                        return ForwardFace::Decline;
                    }
                    for (_, path) in pairs.iter_mut() {
                        path.push(k.clone());
                    }
                    ForwardFace::Propagated(pairs)
                }
                other => other,
            },
            Expr::Field { obj, name, .. } => match self.resolve_param_path(fn_ptr, params, obj) {
                ForwardFace::Propagated(mut pairs) => {
                    let k = RetReadKey::Str(name.clone());
                    if pairs.iter().any(|(_, path)| path.len() >= MAX_PATH_HOPS) {
                        return ForwardFace::Decline;
                    }
                    for (_, path) in pairs.iter_mut() {
                        path.push(k.clone());
                    }
                    ForwardFace::Propagated(pairs)
                }
                other => other,
            },
            Expr::Call { callee, args, .. } => match callee.as_ref() {
                Expr::Identifier { name: cname, id } => {
                    self.forwarded_ret_reads(fn_ptr, params, cname, *id, args)
                }
                _ => ForwardFace::Decline,
            },
            _ => ForwardFace::Decline,
        }
    }

    /// the chained-forwarding ret-read face (Stage 2b-2b): `return
    /// g(p)` / `local r = g(p); return r` propagates the clean callee's
    /// read paths onto `f` for every grounding that maps to one of `f`'s
    /// own params. Gates: the callee resolves to a walked fn literal
    /// that is not `fn_ret_read_impure`, the grounded `f` param is
    /// store-free (the swap idiom stays excluded), and the callee does
    /// not store into the forwarded param either. A callee whose body
    /// has not been walked yet defers to the next fixpoint pass.
    /// Oversight fix 7 (the Bug-7 partial-param leak): once a param's
    /// read paths are in play, its argument MUST ground in one of `f`'s
    /// own params — a missing, non-identifier, or foreign argument
    /// declines the whole face (a partial forwarding would ground half
    /// the summary and lie about the other half). Card 3d: the callee's
    /// FULL `RetReadPath`s forward (read from `fn_ret_reads`, not the
    /// 1-hop `fn_ret_read_keys`), and each grounded argument's resolved
    /// prefix concatenates onto every callee path — `return h(t[0])`
    /// against `h(u) return u[0]` grounds `f` at `t[0][0]`.
    fn forwarded_ret_reads(
        &self,
        fn_ptr: NodeId,
        params: &[String],
        callee_name: &str,
        callee_ref: NodeId,
        args: &[Expr],
    ) -> ForwardFace {
        const MAX_PATH_HOPS: usize = 16;
        let callee = match self.resolve_fn(callee_name) {
            Some(c) => c,
            None => {
                // Card 3f Track B: the lexical lookup finds no fn yet — a root
                // global defined later in the file. The pass-invariant hoist
                // table names it (single-assigned, not shadowed here). With no
                // entry the callee is a closure param, a builtin, a reassigned
                // or `local` forward decl: it NEVER resolves on later passes
                // (the walk scopes reset per pass), so declining (not deferring)
                // keeps the impure mark — a mixed return whose other arm grounds
                // a real read must never publish a pure borrow summary through
                // an unresolvable arm.
                let Some(hoisted) = self.hoisted_callees.get(&callee_ref) else {
                    return ForwardFace::Decline;
                };
                *hoisted
            }
        };
        if callee == fn_ptr {
            return ForwardFace::Decline;
        }
        let Some(g_params) = self.fn_params.get(&callee) else {
            // the callee's body has not been walked yet — its summary
            // is unsettled; the fixpoint's next pass retries
            return ForwardFace::Defer;
        };
        if self.fn_ret_read_impure.contains(&callee) {
            return ForwardFace::Decline;
        }
        // Card 3f Track B: the callee deferred on ITS OWN callee last pass,
        // so its read paths are unsettled rather than absent — defer, do not
        // decline. A reverse chain publishes back to front, one fn per pass;
        // the `!any_param -> Decline` below would otherwise mark this fn
        // sticky-impure one pass before its callee publishes.
        if self.fn_ret_prev_deferred.contains(&callee) {
            return ForwardFace::Defer;
        }
        let mut grounded: Vec<(String, RetReadPath)> = Vec::new();
        let mut any_param = false;
        for (j, g_p) in g_params.iter().enumerate() {
            let Some(callee_paths) = self
                .fn_ret_reads
                .get(&callee)
                .and_then(|m| m.get(g_p))
                .cloned()
            else {
                continue;
            };
            if callee_paths.is_empty() {
                continue;
            }
            let Some(arg) = args.get(j) else {
                return ForwardFace::Decline;
            };
            let resolved = match self.resolve_param_path(fn_ptr, params, arg) {
                ForwardFace::Propagated(pairs) => pairs,
                ForwardFace::Defer => return ForwardFace::Defer,
                ForwardFace::Decline => return ForwardFace::Decline,
            };
            for (an, prefix) in resolved {
                any_param = true;
                if self
                    .fn_store_params
                    .get(&fn_ptr)
                    .is_some_and(|s| s.contains(&an))
                    || self
                        .fn_store_params
                        .get(&callee)
                        .is_some_and(|s| s.contains(g_p))
                {
                    return ForwardFace::Decline;
                }
                for cpath in &callee_paths {
                    let mut combined = prefix.clone();
                    combined.extend(cpath.iter().cloned());
                    if combined.len() > MAX_PATH_HOPS {
                        return ForwardFace::Decline;
                    }
                    grounded.push((an.clone(), combined));
                }
            }
        }
        if !any_param {
            return ForwardFace::Decline;
        }
        ForwardFace::Propagated(grounded)
    }

    /// the Stage 2b-2b per-binding bookkeeping, run at every bind site
    /// (LocalDecl and Assignment): the NON-OWNING passthrough identities
    /// a pure-passthrough call initializer grants (cleared on any other
    /// initializer — a non-passthrough reassignment must not keep the
    /// old identity), and the ret-read faces (the indirect `local x =
    /// t[0]` and chained `local r = g(t)` spellings), carried ON THE
    /// BINDING (Oversight fix 4) so an inner-block shadow can never
    /// clobber an outer binding's record and a branch write never
    /// bleeds across scopes. `passthrough_sites` is invisible to the
    /// exit-free planner (`exits.rs` reads `shape` only), so a
    /// passthrough local never frees nor double-frees its base.
    /// Oversight fix 1d: a conditional/loop arm reassigning an OUTER
    /// binding conservatively clears every face — the arm-merge cannot
    /// prove the other arm produced the same identity.
    fn note_binding_faces(&mut self, name: &str, expr: Option<&Expr>) {
        let sites: BTreeSet<usize> = match expr {
            Some(Expr::Call { id, .. }) => self
                .call_passthrough_sites
                .get(id)
                .cloned()
                .unwrap_or_default(),
            _ => BTreeSet::new(),
        };
        // Card 3d: index/field initializers resolve through the unified
        // path resolver — a single non-empty path grounds the direct
        // read face, several (all non-empty — every hop appends a key)
        // ride the forwarding-local record, and a Defer (an unsettled
        // forwarding callee inside the chain) stores the empty record
        // the fixpoint's next pass replaces.
        let mut row_read: Option<(String, RetReadPath)> = None;
        let mut call_record: Option<GroundedReads> = None;
        match expr {
            Some(e @ (Expr::Index { .. } | Expr::Field { .. })) => {
                if let Some((fn_ptr, params)) =
                    self.fn_walk.last().map(|(fp, ps)| (*fp, ps.clone()))
                {
                    match self.resolve_param_path(fn_ptr, &params, e) {
                        ForwardFace::Propagated(pairs) => {
                            if pairs.len() == 1 && !pairs[0].1.is_empty() {
                                row_read = pairs.into_iter().next();
                            } else if pairs.len() > 1 && pairs.iter().all(|(_, p)| !p.is_empty()) {
                                call_record = Some(pairs);
                            }
                        }
                        ForwardFace::Defer => call_record = Some(Vec::new()),
                        // a declined initializer records nothing: the
                        // later `return r` falls to the alien face and
                        // keeps the impure mark
                        ForwardFace::Decline => {}
                    }
                }
            }
            Some(Expr::Call { callee, args, .. }) => {
                if let Expr::Identifier { name: cname, id } = callee.as_ref() {
                    let face = self
                        .fn_walk
                        .last()
                        .map(|(fp, ps)| self.forwarded_ret_reads(*fp, ps, cname, *id, args));
                    match face {
                        Some(ForwardFace::Propagated(pairs)) => call_record = Some(pairs),
                        Some(ForwardFace::Defer) => {
                            // Card 3f Track B: a call initializer deferred on an
                            // unsettled callee marks its fn deferred this pass
                            if let Some((fp, _)) = self.fn_walk.last() {
                                self.fn_ret_deferred.insert(*fp);
                            }
                            call_record = Some(Vec::new())
                        }
                        // a declined initializer records nothing: the
                        // later `return r` falls to the alien face and
                        // keeps the impure mark
                        _ => {}
                    }
                }
            }
            _ => {}
        };
        // Card 3c: the direct param-alias face (`local u = t`) — the
        // parameter POSITION the binding aliases. A param-rooted
        // initializer records its own position; a param-aliased local
        // initializer propagates the chained face (`local v = u`);
        // everything else (a fresh ctor, a call result) clears it.
        let param_alias: Option<usize> = match expr {
            Some(Expr::Identifier { name: src, .. }) => {
                let fn_scope_floor = self.fn_scope_entries.last().copied().unwrap_or(0);
                if let Some((_, ps)) = self.fn_walk.last()
                    && let Some(idx) = ps.iter().position(|p| p == src)
                {
                    Some(idx)
                } else if let Some((depth, b)) = self.walk.resolve_binding(src).ok()
                    && depth >= fn_scope_floor
                    && let Some(idx) = b.param_alias_face
                {
                    Some(idx)
                } else {
                    None
                }
            }
            _ => None,
        };
        let in_arm = self.walk.arm_depth > 0;
        let top_scope = self.walk.scopes.len() - 1;
        if let Some((depth, target)) = self.walk.binding_at_mut(name) {
            if in_arm && depth < top_scope {
                // the conservative conditional/loop clear (Oversight
                // fix 1d): the other arm's identity is unprovable
                target.passthrough_sites = BTreeSet::new();
                target.row_read_face = None;
                target.call_read_face = None;
                target.param_alias_face = None;
            } else {
                target.passthrough_sites = sites;
                target.row_read_face = row_read;
                target.call_read_face = call_record;
                target.param_alias_face = param_alias;
            }
        }
    }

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
                    // the shadowed-out binding registry (F7 P0 Finding 1):
                    // a same-scope re-decl replaces the scope-map entry,
                    // so a captured old binding would vanish from the
                    // claim's borrower scan — record it first, gated on
                    // captured-ness (an uncaptured binding is
                    // unobservable after the shadow). The RHS has not
                    // walked yet, so every capturer of the old binding
                    // is already recorded and the gen matches.
                    let shadowed_old = self
                        .walk
                        .scopes
                        .last()
                        .and_then(|s| s.get(name))
                        .map(|b| (b.binding_gen, b.shape.clone()));
                    if let Some((old_gen, old_shape)) = shadowed_old {
                        let depth = self.walk.scopes.len() - 1;
                        if old_shape.aliases.iter().any(is_ghost)
                            && self.binding_captured_at(name, depth, old_gen)
                        {
                            self.walk.shadowed_borrows.push((
                                depth,
                                name.clone(),
                                old_gen,
                                old_shape,
                            ));
                        }
                    }
                    let mut bind = Binding::with_fn(decl_pending_shape(), ptr);
                    bind.decl_fn = self.walk.current_decl_fn();
                    bind.binding_gen = binding_gen;
                    self.walk
                        .scopes
                        .last_mut()
                        .unwrap()
                        .insert(name.clone(), bind);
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
                    // the same shadowed-out registry gate as the
                    // with-exprs pre-bind above (F7 P0 Finding 1): a
                    // bare `local r` re-decl replaces the entry too
                    let shadowed_old = self
                        .walk
                        .scopes
                        .last()
                        .and_then(|s| s.get(name))
                        .map(|b| (b.binding_gen, b.shape.clone()));
                    if let Some((old_gen, old_shape)) = shadowed_old {
                        let depth = self.walk.scopes.len() - 1;
                        if old_shape.aliases.iter().any(is_ghost)
                            && self.binding_captured_at(name, depth, old_gen)
                        {
                            self.walk.shadowed_borrows.push((
                                depth,
                                name.clone(),
                                old_gen,
                                old_shape,
                            ));
                        }
                    }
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
                        self.record_local_param_alias(&names[idx], expr);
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
                    self.note_binding_faces(name, exprs.get(idx));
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
                // Card 3b: the narrowed escape rule — an assignment whose
                // TARGET lives outside the current fn (an upvalue/captured
                // binding) genuinely escapes the moved parameter; a local
                // rebind only refreshes the def-time alias map the
                // return-escape check consults.
                let fn_entry = self.fn_scope_entries.last().copied();
                let target_outer = self
                    .walk
                    .resolve_binding(name)
                    .map(|(depth, _)| fn_entry.is_some_and(|fe| depth < fe))
                    .unwrap_or(false);
                if target_outer {
                    let mut escape_candidates: Vec<String> = Vec::new();
                    self.collect_escape_candidates(expr, &mut escape_candidates);
                    self.record_escape_names(escape_candidates);
                } else {
                    self.record_local_param_alias(name, expr);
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
                    slot.key_const = None;
                    self.note_binding_faces(name, Some(expr));
                    return Ok(());
                }
                let target = self.walk.scopes.iter().rposition(|s| s.contains_key(name));
                if let Some(depth) = target {
                    let old = self.walk.scopes[depth]
                        .get(name)
                        .expect("just checked")
                        .shape
                        .clone();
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
                    let call_self = self.self_returning_call(expr, name)
                        && old.aliases.iter().any(|s| !is_root(s) && !is_ghost(s));
                    let call_strict = call_self
                        && self
                            .expr_call_fn(expr)
                            .is_some_and(|fp| !self.fn_ret_nonparam_table.contains(&fp));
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
                    let key_const = self.key_const_of(expr);
                    let slot = self.walk.scopes[depth].get_mut(name).expect("just checked");
                    slot.shape = bind;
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
                    self.note_binding_faces(name, Some(expr));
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
                    // Card 3e Family B: overwriting a donor's slot whose
                    // row another housing still owns refuses — the
                    // displace would release (or dangle) the donated
                    // row. The spared-ghost set names exactly the rows
                    // this table released-but-does-not-house; a
                    // constant-key overwrite may proceed only when the
                    // target slot holds a different row, and a dynamic
                    // key cannot prove that, so it refuses.
                    for &s in &obj_sites {
                        let Some(target) = self.proj_node(s) else {
                            continue;
                        };
                        // Card 3e Family B: the SCOPED housing view — the
                        // lattice's global `housed_ghosts` accumulates
                        // across fixpoint passes (a later statement's
                        // store from a prior pass would poison this one);
                        // the scope-scoped set is the per-pass truth,
                        // exactly what the exit planners spare with.
                        // Depth 0: the root scope's housed view is reset
                        // on every fixpoint pass and stays visible inside
                        // nested `do`/`if`/`while` blocks — a deeper
                        // scope would hide the donor's housing and let
                        // the overwrite through.
                        let (spare, _) = self.housed_in_release_scoped(target, 0);
                        if spare.is_empty() {
                            continue;
                        }
                        let donated = |an: &Self, slot_row: Option<usize>| {
                            slot_row.is_some_and(|row| {
                                spare
                                    .iter()
                                    .any(|g| an.lattice.ghost_site.get(g) == Some(&row))
                            })
                        };
                        match const_key_value(key, self.surface.index_base()) {
                            Some(k) => {
                                if donated(
                                    self,
                                    self.lattice
                                        .site_slots
                                        .get(&target)
                                        .and_then(|m| m.get(&k))
                                        .and_then(|&slot| self.proj_node(slot)),
                                ) {
                                    return Err(ShapeError(Diagnostic::lifetime(
                                        "this cell's row was already donated to \
                                         another housing — overwriting it would \
                                         release or dangle the housed row",
                                    )));
                                }
                            }
                            None => {
                                return Err(ShapeError(Diagnostic::lifetime(
                                    "this cell's row was already donated to \
                                     another housing — overwriting it would \
                                     release or dangle the housed row",
                                )));
                            }
                        }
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
                // Card 3b: the walked value may wrap ctor entries inside
                // calls (`a[0] = g({ b })`), and the obj/key may carry
                // ctor-bearing calls too — the descent finds them; bare
                // identifiers keep their direct fast path below.
                self.collect_entry_moves(rec, obj, &mut moved_srcs)?;
                self.collect_entry_moves(rec, key, &mut moved_srcs)?;
                // Card 3b: a parameter (or a local aliasing/housing one)
                // whose VALUE enters the container genuinely transfers
                // ownership — the narrowed escape set records it so the
                // caller's temp arg stays escaped (E-idx-match,
                // 31_pin_call_arg_fates). The candidates are collected
                // type-gate-free (a def-time param reads `Pending`, not
                // `Tbl`), from the VALUE only — obj/key moves are the
                // dying-shell poison face, never an escape.
                let mut escape_candidates: Vec<String> = Vec::new();
                if let Expr::Identifier { name: src, .. } = value {
                    escape_candidates.push(src.clone());
                    self.record_moved_param(src);
                    let (d, bind) = self.resolve(src)?;
                    self.check_boundary_pin(&bind, src)?;
                    if matches!(vt, Tbl(_)) {
                        moved_srcs.push((d, src.clone()));
                    }
                } else {
                    self.collect_escape_candidates(value, &mut escape_candidates);
                    self.collect_entry_moves(rec, value, &mut moved_srcs)?;
                }
                self.record_escape_names(escape_candidates);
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
                    // Oversight fix 1d: the faces join conservatively
                    // across the loop head and the body latch — a body
                    // that rebinding an outer binding's faces clears
                    // them for the merged state (the conditional-merge
                    // bypass's loop face)
                    for (depth, merged_scope) in merged.iter_mut().enumerate() {
                        let (Some(head_scope), Some(latch_scope)) =
                            (head.get(depth), latch.get(depth))
                        else {
                            continue;
                        };
                        for (name, bind) in merged_scope.iter_mut() {
                            let (Some(hb), Some(lb)) =
                                (head_scope.get(name), latch_scope.get(name))
                            else {
                                continue;
                            };
                            join_arms_faces(bind, hb, lb);
                        }
                    }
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
                // Oversight fix 1d: the faces join conservatively across
                // the arms — any disagreement clears (the H2 conditional
                // bypass: the pre-arm passthrough identity must not
                // survive an arm that rebound the name to a
                // non-passthrough call result)
                for depth in 0..self.walk.scopes.len() {
                    let (Some(then_scope), Some(else_scope)) =
                        (then_exit.get(depth), else_exit.get(depth))
                    else {
                        continue;
                    };
                    for (name, bind) in self.walk.scopes[depth].iter_mut() {
                        let (Some(tb), Some(eb)) = (then_scope.get(name), else_scope.get(name))
                        else {
                            continue;
                        };
                        join_arms_faces(bind, tb, eb);
                    }
                }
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
                let fn_entry = self.fn_scope_entries.last().copied();
                let mut moved_srcs: Vec<(usize, String)> = Vec::new();
                for e in exprs {
                    self.infer_expr(rec, e)?;
                    if matches!(*e, Expr::Index { .. }) {
                        self.reads.box_read_candidates.insert(e.id());
                    }
                    self.check_uses(rec, e)?;
                    self.collect_entry_moves(rec, e, &mut moved_srcs)?;
                }
                // Card 3b: same frame-local gate as `Stmt::Expr` — the
                // capture keep machinery owns outer bindings' housings.
                moved_srcs.retain(|(d, _)| fn_entry.is_none_or(|fe| *d >= fe));
                for (d, src) in &moved_srcs {
                    self.poison_moved(*d, src);
                }
                if rec.on() && !moved_srcs.is_empty() {
                    let entry = self.own.move_poisons.entry(stmt.id()).or_default();
                    for (_, src) in &moved_srcs {
                        entry.insert(src.clone());
                    }
                }
            }

            Stmt::Expr { expr, .. } => {
                self.infer_expr(rec, expr)?;
                self.check_uses(rec, expr)?;
                // Card 3b: the call-arg ctor lifecycle — a ctor entry
                // inside the statement's expression moves its table into
                // the temp, so the binding is poisoned here (its exit
                // free is suppressed; the temp's own teardown owns the
                // death) and the lowerer nulls the register pre-call.
                // ONLY the current fn's own locals poison here: an
                // outer/captured binding's housing is spared by the
                // capture keep machinery (the O7_E1 subtree-borrower
                // contract), and its reads after the call stay legal.
                let fn_entry = self.fn_scope_entries.last().copied();
                let mut moved_srcs: Vec<(usize, String)> = Vec::new();
                self.collect_entry_moves(rec, expr, &mut moved_srcs)?;
                moved_srcs.retain(|(d, _)| fn_entry.is_none_or(|fe| *d >= fe));
                for (d, src) in &moved_srcs {
                    self.poison_moved(*d, src);
                }
                if rec.on() && !moved_srcs.is_empty() {
                    let entry = self.own.move_poisons.entry(stmt.id()).or_default();
                    for (_, src) in &moved_srcs {
                        entry.insert(src.clone());
                    }
                }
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
                // Card 3e Family C: the (param, path) pairs this return
                // edge reads — consumed by the edge-descriptor push at
                // the shape recording below.
                let mut edge_reads: Option<GroundedReads> = None;
                if let Some((fn_ptr, params)) =
                    self.fn_walk.last().map(|(fp, ps)| (*fp, ps.clone()))
                {
                    // the ret-read face (Stage 2b-2b): the direct
                    // `return p[k]` spelling, the indirect
                    // `local x = p[k]; return x` spelling (gated on the
                    // param being store-free, so the swap idiom stays
                    // excluded), and the chained-forwarding
                    // `return g(p)` / `local r = g(p); return r`
                    // spelling (g clean, f store-free on the grounded
                    // param). Every other shape keeps the impure mark.
                    // The hops carry their KIND (`RetReadKey`) for the
                    // own lane's exact `SlotLane` (Oversight fix 3).
                    // Card 3d: the direct and indirect spellings resolve
                    // through the unified path resolver, so multi-hop
                    // chains (`return t[0][0]`, `local x = t; return
                    // x[0][0]`, `local u = t[0]; return u[0]`) ground the
                    // full `RetReadPath`; a bare `local x = t; return x`
                    // stays the pure passthrough's business (no path, no
                    // read face).
                    let mut grounded: Vec<(String, RetReadPath)> = Vec::new();
                    let mut face = RetReadFace::Alien;
                    match value {
                        Some(e @ (Expr::Index { .. } | Expr::Field { .. })) => {
                            match self.resolve_param_path(fn_ptr, &params, e) {
                                ForwardFace::Propagated(pairs)
                                    if pairs.iter().all(|(_, path)| !path.is_empty()) =>
                                {
                                    grounded = pairs;
                                    face = RetReadFace::Direct;
                                }
                                // an unsettled forwarding callee inside
                                // the chain retries on the next fixpoint
                                // pass (no impure mark)
                                ForwardFace::Defer => {
                                    face = RetReadFace::Forward;
                                }
                                _ => {}
                            }
                        }
                        Some(Expr::Identifier { name, .. }) => {
                            let bind = self.walk.resolve_binding(name).ok();
                            // the faces ride the binding they were
                            // recorded on, but only the CURRENT fn's own
                            // bindings may ground them: a binding below
                            // the fn's scope entry is a captured
                            // outer-function local, never a same-named
                            // parameter of this fn — its faces name the
                            // outer fn's params
                            let fn_scope_floor = self.fn_scope_entries.last().copied().unwrap_or(0);
                            if let Some((depth, ref b)) = bind
                                && depth >= fn_scope_floor
                                && let Some((p, path)) = b.row_read_face.clone()
                            {
                                // the indirect read-then-return face: a
                                // stored param keeps the impure mark (the
                                // swap idiom)
                                if self
                                    .fn_store_params
                                    .get(&fn_ptr)
                                    .is_some_and(|s| s.contains(&p))
                                {
                                    face = RetReadFace::Alien;
                                } else if !path.is_empty() {
                                    grounded.push((p, path));
                                    face = RetReadFace::Direct;
                                }
                            } else if let Some((depth, ref b)) = bind
                                && depth >= fn_scope_floor
                                && let Some(fwd) = b.call_read_face.clone()
                            {
                                // the chained-forwarding face: the
                                // initializer's grounded pairs were
                                // recorded at the local's own walk (an
                                // empty record is a call whose face
                                // grounds no keys — read-free, not alien).
                                // Oversight audit (Card 3d): a non-empty
                                // record naming a param the fn stores
                                // into keeps the impure mark — the
                                // forwarding spelling of the swap idiom,
                                // matching `resolve_param_path`'s gate.
                                if fwd.iter().any(|(p, _)| {
                                    self.fn_store_params
                                        .get(&fn_ptr)
                                        .is_some_and(|s| s.contains(p))
                                }) {
                                    face = RetReadFace::Alien;
                                } else {
                                    grounded = fwd;
                                    face = RetReadFace::Forward;
                                }
                            }
                        }
                        Some(Expr::Call { callee, args, .. }) => {
                            face = RetReadFace::Forward;
                            match callee.as_ref() {
                                Expr::Identifier { name: cname, id } => {
                                    match self
                                        .forwarded_ret_reads(fn_ptr, &params, cname, *id, args)
                                    {
                                        ForwardFace::Propagated(fwd) => grounded = fwd,
                                        ForwardFace::Defer => {
                                            // Card 3f Track B: unsettled on a callee
                                            // that deferred last pass — retry next pass
                                            self.fn_ret_deferred.insert(fn_ptr);
                                        }
                                        ForwardFace::Decline => face = RetReadFace::Alien,
                                    }
                                }
                                _ => face = RetReadFace::Alien,
                            }
                        }
                        _ => {}
                    }
                    if grounded.is_empty() {
                        if let RetReadFace::Alien = face {
                            self.fn_ret_read_impure.insert(fn_ptr);
                        }
                        // a known forwarding face whose callee's summary
                        // has not settled yet (Defer) retries on the
                        // next fixpoint pass; an empty propagation (the
                        // callee reads nothing) stays read-free
                    } else {
                        edge_reads = Some(grounded.clone());
                        for (p, path) in grounded {
                            // Card 3d: only real read paths record — a
                            // bare param/alias grounding (empty path) is
                            // the passthrough vocabulary's business. The
                            // 1-hop `fn_ret_read_keys` lane keeps its
                            // exact-`SlotLane` contract; multi-hop paths
                            // live in `fn_ret_reads` alone.
                            if path.is_empty() {
                                continue;
                            }
                            self.fn_ret_reads
                                .entry(fn_ptr)
                                .or_default()
                                .entry(p.clone())
                                .or_default()
                                .insert(path.clone());
                            if path.len() == 1
                                && let Some(k) = path.first()
                            {
                                self.fn_ret_read_keys
                                    .entry(fn_ptr)
                                    .or_default()
                                    .entry(p)
                                    .or_default()
                                    .insert(k.clone());
                            }
                        }
                    }
                }
                if let Some(v) = value {
                    let (ty, mut aliases, lineage) = self.infer_expr(rec, v)?;
                    self.check_uses(rec, v)?;
                    self.note_nil_escape(aliases.iter().copied());
                    let frame = self.fn_walk.last().map(|(fp, ps)| (*fp, ps.clone()));
                    let mut reaches: BTreeSet<usize> = BTreeSet::new();
                    if let Some((fn_ptr, params)) = frame {
                        reaches = self.return_ident_reaches_param(v, &params);
                        if matches!(ty, Tbl(_) | Pending) && reaches.is_empty() {
                            self.fn_ret_nonparam_table.insert(fn_ptr);
                        }
                        if !reaches.is_empty() {
                            self.fn_ret_params
                                .entry(fn_ptr)
                                .or_default()
                                .extend(reaches.iter().copied());
                        }
                    }
                    let mut reach: BTreeSet<usize> = BTreeSet::new();
                    if matches!(ty, Tbl(_) | Pending) {
                        self.ret_reach_sites(v, &mut reach);
                    }
                    if let Some(slot) = self.fn_ret_reaches.last_mut() {
                        slot.extend(reach.iter().copied());
                    }
                    // Card 3b (Sibling 1): a return-position ctor parks
                    // its table entries into the returned value — the
                    // same move the call-arg face performs. Poisoning
                    // here (before plan_return_exits) suppresses the
                    // return-path free of the moved binding so the
                    // returned wrapper owns its death. Same frame-local
                    // gate as the other new arms: an outer/captured
                    // binding's housing is spared by the capture keep
                    // machinery (the O7_E1 subtree-borrower contract),
                    // and its reads after the return stay legal.
                    let fn_entry = self.fn_scope_entries.last().copied();
                    let mut moved_srcs: Vec<(usize, String)> = Vec::new();
                    self.collect_entry_moves(rec, v, &mut moved_srcs)?;
                    moved_srcs.retain(|(d, _)| fn_entry.is_none_or(|fe| *d >= fe));
                    for (d, src) in &moved_srcs {
                        self.poison_moved(*d, src);
                    }
                    if rec.on() && !moved_srcs.is_empty() {
                        let entry = self.own.move_poisons.entry(stmt.id()).or_default();
                        for (_, src) in &moved_srcs {
                            entry.insert(src.clone());
                        }
                    }
                    // the narrowed escape rule: returning a LOCAL that
                    // aliases/houses a parameter escapes it — the
                    // caller's temp arg must survive the call. A bare
                    // `return p` is NOT recorded here (the ret-channel
                    // already governs it via `fn_ret_params`/`is_ret`);
                    // candidates are type-gate-free (a def-time param
                    // reads `Pending`) and stop at calls.
                    let mut escape_candidates: Vec<String> = Vec::new();
                    self.collect_escape_candidates(v, &mut escape_candidates);
                    // Card 3c: the return-face routing (functions.rs
                    // `record_return_face`): a ret-channel-grounded
                    // return (a bare parameter or a direct param-alias
                    // local — `reaches` non-empty) records nothing, a
                    // RETURN-WRAP shape (ctor wrapper / housed-param
                    // local / forwarding call of a wrapping callee)
                    // routes to `fn_ret_wrap_params`, and only the
                    // remaining faces keep the escape route.
                    self.record_return_face(v, !reaches.is_empty(), escape_candidates);
                    if rec.on() {
                        self.plan_return_exits(Some((v, &ty)), &reach, stmt.id());
                    }
                    // F7 P0 Finding 2: the claim-only param-cell ghosts
                    // (forwarded, non-stored params) are claim-side
                    // identities — they must not ride the return shape,
                    // where their empty bases would present the result as
                    // a row borrow and flip downstream walls
                    let claim_ghosts: BTreeSet<usize> = self
                        .fn_walk
                        .last()
                        .map(|&(fn_ptr, _)| self.claim_only_param_ghosts_of(fn_ptr))
                        .unwrap_or_default();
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
                        aliases.retain(|s| !claim_ghosts.contains(s));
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
                            frame.push(shape.clone());
                        }
                        // Card 3e Family C: the edge descriptor rides
                        // the same frame discipline as `fn_edge_frames`.
                        if let Some(frame) = self.fn_ret_edge_details.last_mut() {
                            frame.push((stmt.id(), shape.clone(), edge_reads.take()));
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
        let dying_depth = self.walk.scopes.len().saturating_sub(1);
        let ghost_survivors: Vec<(String, u64, TableShape)> = self
            .walk
            .scopes
            .last()
            .map(|dying| {
                dying
                    .iter()
                    .filter(|(_, b)| b.shape.aliases.iter().any(is_ghost))
                    .map(|(n, b)| (n.clone(), b.binding_gen, b.shape.clone()))
                    .collect()
            })
            .unwrap_or_default();
        for (name, binding_gen, shape) in ghost_survivors {
            if self.binding_captured_at(&name, dying_depth, binding_gen) {
                self.walk
                    .shadowed_borrows
                    .push((dying_depth, name, binding_gen, shape));
            }
        }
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

    /// whether any closure captured the binding `(name, gen)` at walk
    /// scope `depth` — the captured-ness predicate the shadowed-borrower
    /// registry gates on (F7 P0 Finding 1): an uncaptured binding is
    /// unobservable after its shadow or scope exit, so it never enters
    /// the registry and its keepless displacement stays sound. Complete
    /// at the query point: a closure declared after the shadow/re-decl
    /// resolves the name to the NEW binding, so every potential capturer
    /// of the old binding was walked earlier and is already recorded.
    fn binding_captured_at(&self, name: &str, depth: usize, generation: u64) -> bool {
        self.fn_capture_depths.iter().any(|(f, m)| {
            m.get(name) == Some(&depth)
                && self
                    .fn_capture_gens
                    .get(f)
                    .and_then(|g| g.get(name))
                    .is_some_and(|g| *g == generation)
        })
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
                join_key_const(&mut val.key_const, &x.key_const);
            }
            if let Some(x) = b_slot.get(name) {
                val.shape.join(&x.shape);
                join_key_const(&mut val.key_const, &x.key_const);
            }
        }
    }
}

/// the conservative face join for an arm/loop merge (Oversight fix
/// 1d): the passthrough identities and the ret-read faces are MUST-BE
/// facts — when the two merge sides disagree, the merged binding
/// carries NONE of them (a conditional reassignment must not leave a
/// stale identity the claim machinery would answer through)
fn join_arms_faces(into: &mut Binding, a: &Binding, b: &Binding) {
    if a.passthrough_sites == b.passthrough_sites {
        into.passthrough_sites = a.passthrough_sites.clone();
    } else {
        into.passthrough_sites = BTreeSet::new();
    }
    if a.row_read_face == b.row_read_face {
        into.row_read_face = a.row_read_face.clone();
    } else {
        into.row_read_face = None;
    }
    if a.call_read_face == b.call_read_face {
        into.call_read_face = a.call_read_face.clone();
    } else {
        into.call_read_face = None;
    }
    if a.param_alias_face == b.param_alias_face {
        into.param_alias_face = a.param_alias_face;
    } else {
        into.param_alias_face = None;
    }
}
