use super::*;
use crate::ast::Loc;

struct CreationReads {
    out: Vec<String>,
}

impl crate::visit::Visitor for CreationReads {
    type Break = std::convert::Infallible;

    fn visit_identifier(&mut self, name: &str, _id: NodeId) -> Result<(), Self::Break> {
        self.out.push(name.to_string());
        Ok(())
    }

    fn visit_call(&mut self, callee: &Expr, args: &[Expr], _id: NodeId) -> Result<(), Self::Break> {
        if !matches!(callee, Expr::Identifier { .. }) {
            crate::visit::walk_expr(self, callee)?;
        }
        for a in args {
            crate::visit::walk_expr(self, a)?;
        }
        Ok(())
    }

    fn visit_function(
        &mut self,
        _params: &[String],
        _body: &[Stmt],
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        Ok(())
    }
}

fn collect_creation_reads_stmt(stmt: &Stmt, out: &mut Vec<String>) {
    let mut v = CreationReads {
        out: std::mem::take(out),
    };
    let _ = crate::visit::walk_stmt(&mut v, stmt);
    *out = v.out;
}

struct FreeNames {
    bound: BTreeSet<String>,
    out: BTreeSet<String>,
}

impl crate::visit::Visitor for FreeNames {
    type Break = std::convert::Infallible;

    fn visit_identifier(&mut self, name: &str, _id: NodeId) -> Result<(), Self::Break> {
        if !self.bound.contains(name) {
            self.out.insert(name.to_string());
        }
        Ok(())
    }

    fn visit_local_decl(
        &mut self,
        names: &[String],
        exprs: &[Expr],
        _loc: Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        for e in exprs {
            crate::visit::walk_expr(self, e)?;
        }
        for name in names {
            self.bound.insert(name.clone());
        }
        Ok(())
    }

    fn visit_assignment(
        &mut self,
        name: &str,
        expr: &Expr,
        _loc: Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        crate::visit::walk_expr(self, expr)?;
        if !self.bound.contains(name) {
            self.out.insert(name.to_string());
        }
        Ok(())
    }

    fn visit_if(
        &mut self,
        condition: &Expr,
        then_body: &[Stmt],
        else_body: &[Stmt],
        _loc: Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        crate::visit::walk_expr(self, condition)?;
        let entry = self.bound.clone();
        crate::visit::walk_stmts(self, then_body)?;
        self.bound = entry.clone();
        crate::visit::walk_stmts(self, else_body)?;
        self.bound = entry;
        Ok(())
    }

    fn visit_call(&mut self, callee: &Expr, args: &[Expr], _id: NodeId) -> Result<(), Self::Break> {
        if !matches!(callee, Expr::Identifier { .. }) {
            crate::visit::walk_expr(self, callee)?;
        }
        for a in args {
            crate::visit::walk_expr(self, a)?;
        }
        Ok(())
    }

    fn visit_function(
        &mut self,
        params: &[String],
        body: &[Stmt],
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        let saved = self.bound.clone();
        self.bound.extend(params.iter().cloned());
        let _ = crate::visit::walk_stmts(self, body);
        self.bound = saved;
        Ok(())
    }
}

fn transitive_free_names(stmts: &[Stmt], bound: &mut BTreeSet<String>) -> BTreeSet<String> {
    let mut v = FreeNames {
        bound: std::mem::take(bound),
        out: BTreeSet::new(),
    };
    let _ = crate::visit::walk_stmts(&mut v, stmts);
    *bound = v.bound;
    v.out
}

impl Analyzer {
    pub(super) fn resolve_fn(&self, name: &str) -> Option<NodeId> {
        self.walk.resolve_fn(name)
    }

    pub(super) fn is_binding_captured(
        &self,
        owner: Option<NodeId>,
        depth: usize,
        name: &str,
    ) -> bool {
        self.fn_capture_depths.iter().any(|(f, caps)| {
            caps.get(name).is_some_and(|&d| d == depth)
                && self
                    .fn_capture_owners
                    .get(f)
                    .and_then(|m| m.get(name))
                    .copied()
                    == Some(owner)
        })
    }

    pub(super) fn walk_fn_def(
        &mut self,
        rec: Gate,
        fn_ptr: NodeId,
        params: &[String],
        body: &[Stmt],
        key: (NodeId, u8),
    ) -> Result<(), ShapeError> {
        self.fn_scope_keys.insert(fn_ptr, key);
        let mut chain: BTreeMap<String, Option<NodeId>> = BTreeMap::new();
        let mut chain_depth: BTreeMap<String, usize> = BTreeMap::new();
        let mut chain_gen: BTreeMap<String, u64> = BTreeMap::new();
        let mut chain_owner: BTreeMap<String, Option<NodeId>> = BTreeMap::new();
        for (depth, scope) in self.walk.scopes.iter().enumerate() {
            for (n, b) in scope {
                if depth == 0 && b.fn_ptr.is_some() {
                    continue;
                }
                chain.insert(n.clone(), b.fn_ptr);
                chain_depth.insert(n.clone(), depth);
                chain_gen.insert(n.clone(), b.binding_gen);
                chain_owner.insert(n.clone(), b.decl_fn);
            }
        }
        self.fn_def_sites.insert(fn_ptr, chain.clone());
        if omni::enabled() {
            let excluded_root_fns: Vec<String> = self.walk.scopes[0]
                .iter()
                .filter(|(_, b)| b.fn_ptr.is_some())
                .map(|(n, _)| n.clone())
                .collect();
            omni::collection_begin(
                fn_ptr,
                &chain,
                &excluded_root_fns,
                &omni::root_faces_of(&self.walk.scopes),
            );
            omni::dump_scopes(
                &format!("collection fn#{}/body begins", fn_ptr.raw()),
                &self.walk.scopes,
            );
        }
        let mut bound = BTreeSet::new();
        bound.extend(params.iter().cloned());
        let free = transitive_free_names(body, &mut bound);
        let captures: BTreeSet<String> = free
            .into_iter()
            .filter(|n| chain.get(n) == Some(&None))
            .collect();
        let capture_depths: BTreeMap<String, usize> = captures
            .iter()
            .map(|n| {
                (
                    n.clone(),
                    *chain_depth.get(n).expect(
                        "a capture has no recorded walk-scope depth — \
                         captures filter the chain itself, so every \
                         capture's name carries a depth",
                    ),
                )
            })
            .collect();
        let capture_gens: BTreeMap<String, u64> = captures
            .iter()
            .map(|n| {
                (
                    n.clone(),
                    *chain_gen.get(n).expect(
                        "a capture has no recorded walk-scope generation — \
                         captures filter the chain itself, so every \
                         capture's name carries a generation",
                    ),
                )
            })
            .collect();
        let capture_owners: BTreeMap<String, Option<NodeId>> = captures
            .iter()
            .map(|n| {
                (
                    n.clone(),
                    *chain_owner.get(n).expect(
                        "a capture has no recorded walk-scope owner —                          captures filter the chain itself, so every                          capture's name carries an owner",
                    ),
                )
            })
            .collect();
        self.fn_captures.insert(fn_ptr, captures.clone());
        self.fn_capture_depths.insert(fn_ptr, capture_depths);
        self.fn_capture_gens.insert(fn_ptr, capture_gens);
        self.fn_capture_owners.insert(fn_ptr, capture_owners);
        for n in &captures {
            if let Ok((_, bind)) = self.resolve(n) {
                self.note_nil_escape(bind.aliases.iter().copied());
            }
        }
        self.fn_body_depths.insert(fn_ptr, self.walk.scopes.len());
        self.lattice.unknowns.ensure_fn_ret(fn_ptr);
        collect_body_sites(body, &self.lattice.sites, &mut self.fn_body_sites);
        self.fn_params.insert(fn_ptr, params.to_vec());
        // Stage 2b-2b: the passthrough predicate's totality face and the
        // forwarded-param set (the Finding-2 ghost set's other half —
        // the call-site param-cell-ghost base extension is gated on
        // stored ∪ forwarded)
        if matches!(body.last(), Some(Stmt::Return { value: Some(_), .. })) {
            self.fn_ret_valued.insert(fn_ptr);
        }
        let stored: BTreeSet<String> = collect_stored_bases(body, params)
            .into_iter()
            .filter(|n| params.contains(n))
            .collect();
        self.fn_store_params.insert(fn_ptr, stored);
        // the params whose cells the claim machinery must be able to
        // name (F7 P0 Finding 2): every param the body STORES into
        // (directly or through an alias) plus every param the body
        // FORWARDS as a call argument — `collect_passthrough_sites`
        // records forwarded params for every `Expr::Call` argument
        // position regardless of how the callee resolves (direct,
        // divergent/ClosureSet, or unresolved), and propagates param
        // roots through alias inits (`local b = t`), so all three
        // spellings get their param-cell ghost. A param that is neither
        // stored nor forwarded never reaches a displacement, so it keeps
        // its empty alias set (zero shape drift for read-only params).
        // `forwarded` derives from THIS BODY's own passthrough sites
        // ONLY — the shared `fn_passthrough_sites` map already carries
        // other functions' sites (name-keyed, cross-fn), and reading it
        // globally would mark a param forwarded because a DIFFERENT
        // function's same-named param was forwarded.
        let own_passthrough = collect_passthrough_sites(body, params);
        let forwarded: BTreeSet<String> = own_passthrough
            .values()
            .flat_map(|m| m.values().flatten().cloned())
            .collect();
        self.fn_passthrough_sites.extend(own_passthrough);
        self.fn_forwarded_params.insert(fn_ptr, forwarded.clone());
        self.fn_rets.push(None);
        self.fn_edge_frames.push(Vec::new());
        // Card 3e Family C: the return-edge descriptors share the
        // frame's lifetime.
        self.fn_ret_edge_details.push(Vec::new());
        self.fn_ret_reaches.push(BTreeSet::new());
        self.fn_walk.push((fn_ptr, params.to_vec()));
        self.fn_scope_entries.push(self.walk.scopes.len());
        self.walk.owner_fn_stack.push(Some(fn_ptr));
        let mut result = Ok(());
        self.with_scope(|an| {
            let mut cell_ghosts: Vec<(String, usize)> = Vec::new();
            for p in params {
                if an
                    .fn_store_params
                    .get(&fn_ptr)
                    .is_some_and(|s| s.contains(p))
                    || forwarded.contains(p)
                {
                    let g = an.param_cell_ghost(fn_ptr, p);
                    cell_ghosts.push((p.clone(), g));
                }
            }
            let depth = an.walk.scopes.len() - 1;
            let scope = an.walk.scopes.last_mut().unwrap();
            for p in params {
                an.holds.num_assigns.insert(
                    BindingKey {
                        depth,
                        name: p.as_str().into(),
                        generation: 0,
                    },
                    vec![NumExpr::Other],
                );
                // the ghost set is stored ∪ forwarded (F7 P0 Finding 2),
                // but the TYPE follows the STORED face only: a stored
                // param binds Tbl(Pending) (its cell's row is the fn's
                // own store target), while a forwarded-only param keeps
                // ty Pending — the ghost is a claim-side identity, and
                // switching the type would leak Tbl through returns and
                // flip downstream walls (the 14_pin_positional_remap
                // boundary face)
                let stored = an
                    .fn_store_params
                    .get(&fn_ptr)
                    .is_some_and(|s| s.contains(p));
                let ghosted = stored || forwarded.contains(p);
                let mut bind = Binding::new(TableShape {
                    ty: if stored {
                        Ty::Tbl(Box::new(Pending))
                    } else {
                        Pending
                    },
                    layout: LayoutVerdict::default(),
                    aliases: if ghosted {
                        let (_, g) = cell_ghosts
                            .iter()
                            .find(|(n, _)| n == p)
                            .expect("the ghosted param minted its cell ghost");
                        BTreeSet::from([*g])
                    } else {
                        BTreeSet::new()
                    },
                    lineage: BTreeMap::new(),
                });
                bind.decl_fn = Some(fn_ptr);
                scope.insert(p.clone(), bind);
            }
            an.walk_stmts(rec, body);
            if let Err(err) = an.decide_scope_exit(rec, key) {
                result = Err(err);
            }
        });
        self.walk.owner_fn_stack.pop();
        if !matches!(body.last(), Some(Stmt::Return { .. })) {
            self.fn_ret_read_impure.insert(fn_ptr);
        }
        if omni::enabled() {
            omni::collection_end(fn_ptr, &omni::root_faces_of(&self.walk.scopes));
            omni::dump_scopes(
                &format!("collection fn#{}/body returns", fn_ptr.raw()),
                &self.walk.scopes,
            );
        }
        self.fn_scope_entries.pop();
        self.fn_walk.pop();
        let joined = self.fn_rets.pop().unwrap_or(None);
        let edges = self.fn_edge_frames.pop().unwrap_or_default();
        // Card 3e Family C: the edge descriptors publish with their
        // shapes so the call-site substitution can find them.
        let edge_details = self.fn_ret_edge_details.pop().unwrap_or_default();
        if !edge_details.is_empty() {
            self.fn_ret_edge_detail_map.insert(fn_ptr, edge_details);
        }
        let joined_reach = self.fn_ret_reaches.pop().unwrap_or_default();
        if joined.is_some() {
            self.fn_ret_reach.insert(fn_ptr, joined_reach);
        }
        if !edges.is_empty() {
            self.fn_ret_edge_shapes.insert(fn_ptr, edges);
        }
        if let Some(shape) = joined {
            self.fn_ret_shapes.insert(fn_ptr, shape);
        }
        result
    }

    pub(super) fn sever_creation_captures(&mut self, rec: Gate, stmt: &Stmt) {
        let mut readers = Vec::new();
        collect_creation_reads_stmt(stmt, &mut readers);
        if readers.is_empty() {
            return;
        }
        let mut severed: Vec<(usize, String)> = Vec::new();
        for name in readers {
            let Some(ptr) = self.resolve_fn(&name) else {
                continue;
            };
            let Some(caps) = self.fn_captures.get(&ptr).cloned() else {
                continue;
            };
            for cap in caps {
                if let Ok((d, bind)) = self.resolve(&cap)
                    && matches!(bind.ty, Tbl(_))
                    && !severed.iter().any(|(_, n)| n == &cap)
                {
                    severed.push((d, cap));
                }
            }
        }
        if severed.is_empty() {
            return;
        }
        severed.retain(|(_, cap)| !self.sever_relaxable(cap));
        for (d, cap) in &severed {
            self.holds.capture_severed_all.insert(cap.clone());
            if let Ok((_, bind)) = self.resolve(cap) {
                let sites: BTreeSet<usize> = bind
                    .aliases
                    .iter()
                    .copied()
                    .filter(|s| !is_root(s) && !is_ghost(s))
                    .collect();
                if !sites.is_empty() {
                    self.holds
                        .capture_severed
                        .entry(cap.clone())
                        .or_default()
                        .extend(sites);
                }
            }
            self.poison_moved(*d, cap);
        }
        if rec.on() {
            let entry = self.own.move_poisons.entry(stmt.id()).or_default();
            for (_, cap) in &severed {
                entry.insert(cap.clone());
            }
        }
    }

    fn sever_relaxable(&self, cap: &str) -> bool {
        if self.relax_ever_rebound.contains(cap) {
            return false;
        }
        let Some((_, bind)) = self.walk.binding_at(cap) else {
            return false;
        };
        bind.prov.is_none()
    }

    pub(super) fn return_ident_reaches_param(
        &self,
        expr: &Expr,
        params: &[String],
    ) -> BTreeSet<usize> {
        match expr {
            Expr::Identifier { name: n, .. } => {
                if let Some(i) = params.iter().position(|p| p == n) {
                    BTreeSet::from([i])
                } else {
                    // Card 3c: the direct param-alias face — `return u`
                    // where `u` is a binding that aliases exactly one of
                    // this fn's parameters grounds through the binding's
                    // face, the same scope-floor rule the read faces use
                    // (a binding below the fn's scope entry is a captured
                    // outer local, never this fn's alias)
                    let fn_scope_floor = self.fn_scope_entries.last().copied().unwrap_or(0);
                    match self.walk.resolve_binding(n).ok() {
                        Some((depth, b))
                            if depth >= fn_scope_floor && b.param_alias_face.is_some() =>
                        {
                            BTreeSet::from([b.param_alias_face.unwrap()])
                        }
                        _ => BTreeSet::new(),
                    }
                }
            }
            Expr::Call { callee, args, .. } => match callee.as_ref() {
                Expr::Identifier { name, .. } => {
                    let Some(fn_ptr) = self.resolve_fn(name) else {
                        return BTreeSet::new();
                    };
                    let Some(ret) = self.fn_ret_params.get(&fn_ptr) else {
                        return BTreeSet::new();
                    };
                    let mut out = BTreeSet::new();
                    for &j in ret {
                        if let Some(arg) = args.get(j) {
                            out.extend(self.return_ident_reaches_param(arg, params));
                        }
                    }
                    out
                }
                _ => BTreeSet::new(),
            },
            _ => BTreeSet::new(),
        }
    }

    /// the walk-side pure-passthrough predicate (F7 Stage 2b-2b): the
    /// fn's every return grounds in exactly ONE parameter index, the
    /// body reads no param row (`fn_ret_reads` empty), every table
    /// return reaches a param, the body stores into nothing, and the
    /// body ends in a valued `return`. Returns the grounded param's
    /// INDEX — the call `id(args)` passes its result through
    /// `args[index]`.
    pub(super) fn pure_passthrough_param(&self, fn_ptr: NodeId) -> Option<usize> {
        let rets = self.fn_ret_params.get(&fn_ptr)?;
        if rets.len() != 1 {
            return None;
        }
        let i = *rets.iter().next()?;
        let params = self.fn_params.get(&fn_ptr)?;
        let p = params.get(i)?;
        if self
            .fn_ret_reads
            .get(&fn_ptr)
            .is_some_and(|m| !m.is_empty())
        {
            return None;
        }
        if self.fn_ret_nonparam_table.contains(&fn_ptr) {
            return None;
        }
        if self
            .fn_store_params
            .get(&fn_ptr)
            .is_some_and(|s| s.contains(p))
        {
            return None;
        }
        if !self.fn_ret_valued.contains(&fn_ptr) {
            return None;
        }
        Some(i)
    }

    pub(super) fn multi_param_self_returning_call(&self, expr: &Expr, name: &str) -> bool {
        let Some(fn_ptr) = self.expr_call_fn(expr) else {
            return false;
        };
        let Some(ret) = self.fn_ret_params.get(&fn_ptr) else {
            return false;
        };
        if ret.len() <= 1 {
            return false;
        }
        match expr {
            Expr::Call { args, .. } => ret.iter().any(|i| {
                matches!(
                    args.get(*i),
                    Some(Expr::Identifier { name: n, .. }) if n == name
                )
            }),
            _ => false,
        }
    }

    pub(super) fn expr_call_fn(&self, expr: &Expr) -> Option<NodeId> {
        match expr {
            Expr::Call { callee, .. } => match callee.as_ref() {
                Expr::Identifier { name, .. } => self.resolve_fn(name),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn self_returning_call(&self, expr: &Expr, name: &str) -> bool {
        let Some(fn_ptr) = self.expr_call_fn(expr) else {
            return false;
        };
        let Some(ret) = self.fn_ret_params.get(&fn_ptr) else {
            return false;
        };
        if ret.len() != 1 {
            return false;
        }
        let i = *ret.iter().next().expect("the single ret position");
        match expr {
            Expr::Call { args, .. } => matches!(
                args.get(i),
                Some(Expr::Identifier { name: n, .. }) if n == name
            ),
            _ => false,
        }
    }

    pub(super) fn record_moved_param(&mut self, name: &str) {
        if let Some((fn_ptr, params)) = self.fn_walk.last()
            && params.iter().any(|p| p == name)
        {
            self.fn_moved_params
                .entry(*fn_ptr)
                .or_default()
                .insert(name.to_string());
        }
    }

    /// The escape *candidates* for a statement's moved-value expression:
    /// the bare identifier itself, or every identifier that is a direct
    /// entry of the value's ctor (descending through nested ctors
    /// only). Collected WITHOUT the walk-time type gate — a parameter's
    /// binding type is still `Pending` at def-time (the same freeze
    /// behind the `flags 0x00` story), so gating on `Tbl(_)` here would
    /// drop exactly the faces the narrowed escape set exists to
    /// preserve (`u[0] = t`, `carrier[1] = x`). The walk deliberately
    /// STOPS at `Expr::Call`: `u[0] = g({ t })` parks `t` into a dying
    /// temp shell (the q10 poison face), not into the container — no
    /// escape; and row-read values (`u[0] = v[0]`) are borrows, never
    /// ownership transfers.
    pub(super) fn collect_escape_candidates(&self, expr: &Expr, out: &mut Vec<String>) {
        match expr {
            Expr::Identifier { name: n, .. } => out.push(n.clone()),
            Expr::TableCtor { entries, .. } => {
                for (_, e) in entries {
                    if let Expr::Identifier { name: n, .. } = e {
                        out.push(n.clone());
                    } else if matches!(e, Expr::TableCtor { .. }) {
                        self.collect_escape_candidates(e, out);
                    }
                }
            }
            _ => {}
        }
    }

    /// Card 3b: the NARROWED escape recording. A name joins
    /// `fn_temp_escape_params` for the walking fn only when it is a
    /// parameter of that fn, or a local that aliases/houses one (the
    /// def-time `fn_local_param_alias` map). Call sites that place a
    /// temp into the parked argument's position read this set — a dying
    /// local ctor park (`local u = { t }`) or a bare local alias
    /// (`local u = t`) records nothing, so the caller's temp arg keeps
    /// its `Dies` fate and is freed by the caller; an outer/local
    /// `0x80` index-store, an outer assignment, or a return through an
    /// aliasing local records the escape and the temp stays escaped.
    pub(super) fn record_escape_names<I, S>(&mut self, names: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        let Some((fn_ptr, params)) = self.fn_walk.last().map(|(fp, ps)| (*fp, ps.clone())) else {
            return;
        };
        for name in names {
            let name = name.as_ref();
            if params.iter().any(|p| p == name) {
                self.fn_temp_escape_params
                    .entry(fn_ptr)
                    .or_default()
                    .insert(name.to_string());
            } else if let Some(set) = self
                .fn_local_param_alias
                .get(&fn_ptr)
                .and_then(|m| m.get(name).cloned())
            {
                self.fn_temp_escape_params
                    .entry(fn_ptr)
                    .or_default()
                    .extend(set);
            }
        }
    }

    /// The RETURN-face escape recording (Card 3b): only a local that
    /// aliases or houses a parameter escapes it here. A bare
    /// `return p` stays the ret-channel's business — `fn_ret_params`
    /// and `is_ret` already govern it, and recording the param
    /// directly would flip the pure param-return faces' arg fates
    /// (the corpus census drift on `cases/31_pin_call_arg_fates.lua`).
    pub(super) fn record_return_escapes<I, S>(&mut self, names: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        let Some(fn_ptr) = self.fn_walk.last().map(|(fp, _)| *fp) else {
            return;
        };
        for name in names {
            if let Some(set) = self
                .fn_local_param_alias
                .get(&fn_ptr)
                .and_then(|m| m.get(name.as_ref()).cloned())
            {
                self.fn_temp_escape_params
                    .entry(fn_ptr)
                    .or_default()
                    .extend(set);
            }
        }
    }

    /// Card 3c: the RETURN-WRAP recording. A parameter joins
    /// `fn_ret_wrap_params` for the walking fn when the return channel
    /// wraps it without unconditionally escaping: a ctor wrapper
    /// (`return { t }`, entries descended like the escape candidates), a
    /// housed-param local (`local u = { t }; return u` — the name itself
    /// resolves through `fn_local_param_alias`), or a forwarding call
    /// whose callee wraps that argument position. The temp planner reads
    /// the set in the same branch as `fn_ret_params` — fate-dependent,
    /// so a discarded call's non-identifier arg keeps its `Dies` fate
    /// (the wrapper dies with the frame and reclaims the row) and a
    /// bound/returned call keeps `Escapes` (the caller's row travels
    /// inside the returned wrapper). `fn_temp_escape_params` stays
    /// reserved for genuine unconditional escapes (outer/upvalue
    /// index-stores, outer assignments).
    pub(super) fn record_ret_wrap_params<I, S>(&mut self, names: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        let Some(fn_ptr) = self.fn_walk.last().map(|(fp, _)| *fp) else {
            return;
        };
        for name in names {
            if self
                .fn_params
                .get(&fn_ptr)
                .is_some_and(|ps| ps.iter().any(|p| p == name.as_ref()))
            {
                self.fn_ret_wrap_params
                    .entry(fn_ptr)
                    .or_default()
                    .insert(name.as_ref().to_string());
            } else if let Some(set) = self
                .fn_local_param_alias
                .get(&fn_ptr)
                .and_then(|m| m.get(name.as_ref()).cloned())
            {
                self.fn_ret_wrap_params
                    .entry(fn_ptr)
                    .or_default()
                    .extend(set);
            }
        }
    }

    /// Card 3c: the return-face routing. `grounded` is `!reaches
    /// .is_empty()` — a bare-parameter or direct-param-alias return the
    /// ret-channel already grounds records NOTHING here (`fn_ret_params`
    /// / `is_ret` governs the call-site fates, and recording the alias
    /// would flip them back to unconditional escapes). Otherwise a
    /// RETURN-WRAP shape routes to `record_ret_wrap_params` and every
    /// other face keeps the old escape route. `escape_candidates` are
    /// the caller's `collect_escape_candidates` output.
    pub(super) fn record_return_face(
        &mut self,
        v: &Expr,
        grounded: bool,
        escape_candidates: Vec<String>,
    ) {
        if grounded {
            return;
        }
        let wrap_candidates = match v {
            Expr::TableCtor { .. } => escape_candidates.clone(),
            Expr::Identifier { name, .. } => {
                let in_map = self.fn_walk.last().map(|(fp, _)| *fp).is_some_and(|fp| {
                    self.fn_local_param_alias
                        .get(&fp)
                        .is_some_and(|m| m.contains_key(name.as_str()))
                });
                // Card 3c: a returned alias whose shape carries
                // arm-scoped mints (the P5 face — `u` reassigned inside
                // `if`) keeps the OLD escape route: the wrap face's
                // caller-side Dies plan would name those arm-scoped
                // sites, and the inlined free would not be dominated
                let arm_scoped = self.walk.resolve_binding(name).ok().is_some_and(|(_, b)| {
                    b.shape
                        .aliases
                        .iter()
                        .any(|s| self.arm_minted_sites.contains(s))
                });
                if in_map && !arm_scoped {
                    vec![name.clone()]
                } else {
                    Vec::new()
                }
            }
            Expr::Call { callee, args, .. } => {
                let Expr::Identifier { name: cname, .. } = callee.as_ref() else {
                    return self.record_return_escapes(escape_candidates);
                };
                let Some(callee) = self.resolve_fn(cname) else {
                    return self.record_return_escapes(escape_candidates);
                };
                let wraps = self
                    .fn_ret_wrap_params
                    .get(&callee)
                    .cloned()
                    .unwrap_or_default();
                if wraps.is_empty() {
                    return self.record_return_escapes(escape_candidates);
                }
                let callee_params = self.fn_params.get(&callee).cloned().unwrap_or_default();
                let mut candidates: Vec<String> = Vec::new();
                for (j, a) in args.iter().enumerate() {
                    let Some(p) = callee_params.get(j) else {
                        continue;
                    };
                    if !wraps.contains(p) {
                        continue;
                    }
                    if let Expr::Identifier { name: an, .. } = a {
                        candidates.push(an.clone());
                    } else if matches!(a, Expr::TableCtor { .. }) {
                        self.collect_escape_candidates(a, &mut candidates);
                    }
                }
                candidates
            }
            _ => Vec::new(),
        };
        if wrap_candidates.is_empty() {
            self.record_return_escapes(escape_candidates);
        } else {
            self.record_ret_wrap_params(wrap_candidates);
        }
    }

    /// The def-time local→parameter alias/housing map (`local u = t`,
    /// `local u = { t }`, `local u = { t1, t2 }`, nested ctors included,
    /// transitively through further local aliases) the escape recording
    /// and the return-escape check consult. Candidates come from
    /// `collect_escape_candidates` (type-gate-free, call-stopping) and
    /// EVERY match unions in — multi-param ctors keep all their
    /// parameters.
    pub(super) fn record_local_param_alias(&mut self, local: &str, expr: &Expr) {
        let Some((fn_ptr, params)) = self.fn_walk.last().map(|(fp, ps)| (*fp, ps.clone())) else {
            return;
        };
        let mut candidates: Vec<String> = Vec::new();
        self.collect_escape_candidates(expr, &mut candidates);
        let mut matched: BTreeSet<String> = BTreeSet::new();
        {
            let aliases = self.fn_local_param_alias.get(&fn_ptr);
            for name in &candidates {
                if params.iter().any(|p| p == name) {
                    matched.insert(name.clone());
                } else if let Some(set) = aliases.and_then(|m| m.get(name)) {
                    matched.extend(set.iter().cloned());
                }
            }
        }
        if !matched.is_empty() {
            self.fn_local_param_alias
                .entry(fn_ptr)
                .or_default()
                .insert(local.to_string(), matched);
        } else if self.walk.arm_depth == 0 {
            // Card 3c: an unconditional top-level rebind to a value with
            // no param roots retires the stale alias record (`u = {{2}}`
            // after `local u = t`) — the name no longer reaches the
            // parameter, and a return of it must not read the retired
            // record. An arm-scoped write keeps the record (the other
            // arm's decl still holds it).
            if let Some(m) = self.fn_local_param_alias.get_mut(&fn_ptr) {
                m.remove(local);
            }
        }
    }

    pub(super) fn check_boundary_pin(
        &self,
        bind: &TableShape,
        src: &str,
    ) -> Result<(), ShapeError> {
        if bind.aliases.contains(&BOUNDARY_ROOT) {
            return Err(ShapeError(Diagnostic::lifetime(format!(
                "the boundary table '{src}' is pinned — the host owns \
                 its header; read its cells ('{src}[i]') instead of moving the table"
            ))));
        }
        Ok(())
    }

    pub(super) fn ret_reach_sites(&self, e: &Expr, out: &mut BTreeSet<usize>) {
        match e {
            Expr::Identifier { name: n, .. } => {
                if let Ok((_, bind)) = self.resolve(n) {
                    out.extend(bind.aliases.iter().copied().filter(|s| !is_root(s)));
                    out.extend(bind.lineage.keys().copied().filter(|s| !is_root(s)));
                }
            }
            Expr::Index { obj, .. } => self.ret_reach_sites(obj, out),
            Expr::Call { callee, args, .. } => {
                if let Expr::Identifier { name, .. } = callee.as_ref()
                    && let Some(fn_ptr) = self.resolve_fn(name)
                {
                    if let Some(reach) = self.fn_ret_reach.get(&fn_ptr) {
                        out.extend(reach.iter().copied());
                    }
                    if let Some(rets) = self.fn_ret_params.get(&fn_ptr) {
                        for &i in rets {
                            if let Some(a) = args.get(i) {
                                self.ret_reach_sites(a, out);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}
