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

    /// Card P3g: is `(owner, depth, name)` a CAPTURED binding — some
    /// closure's capture census names it at this depth with this
    /// declaring owner (the owner coordinate kills the cross-function
    /// contamination of the old name/depth-only lookups)?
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
        // Card P3g: the DECLARING owner per captured name — the
        // owner-scoped coordinate every capture consumer resolves
        // against (the capturer fn node keys the outer map).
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
        let stored: BTreeSet<String> = collect_stored_bases(body, params)
            .into_iter()
            .filter(|n| params.contains(n))
            .collect();
        self.fn_store_params.insert(fn_ptr, stored);
        // Card F7 Stage 1: this body's syntactic pass-through edges —
        // the call sites whose argument resolves to one of this fn's
        // parameters (the W1 transitive propagation's source facts).
        // Static facts, recomputed identically on every fixpoint pass.
        self.fn_passthrough_sites
            .extend(collect_passthrough_sites(body, params));
        self.fn_rets.push(None);
        self.fn_edge_frames.push(Vec::new());
        self.fn_ret_reaches.push(BTreeSet::new());
        self.fn_walk.push((fn_ptr, params.to_vec()));
        self.fn_scope_entries.push(self.walk.scopes.len());
        // Card P3g: the body's decls stamp THIS fn as their owner
        // (popped on every path — the closure funnels errors through
        // `result`).
        self.walk.owner_fn_stack.push(Some(fn_ptr));
        let mut result = Ok(());
        self.with_scope(|an| {
            let mut cell_ghosts: Vec<(String, usize)> = Vec::new();
            for p in params {
                if an
                    .fn_store_params
                    .get(&fn_ptr)
                    .is_some_and(|s| s.contains(p))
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
                if let Some((_, g)) = cell_ghosts.iter().find(|(n, _)| n == p) {
                    let g = *g;
                    let mut bind = Binding::new(TableShape {
                        ty: Ty::Tbl(Box::new(Pending)),
                        layout: LayoutVerdict::default(),
                        aliases: BTreeSet::from([g]),
                        lineage: BTreeMap::new(),
                    });
                    bind.decl_fn = Some(fn_ptr);
                    scope.insert(p.clone(), bind);
                } else {
                    let mut bind = Binding::new(TableShape {
                        ty: Pending,
                        layout: LayoutVerdict::default(),
                        aliases: BTreeSet::new(),
                        lineage: BTreeMap::new(),
                    });
                    bind.decl_fn = Some(fn_ptr);
                    scope.insert(p.clone(), bind);
                }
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
        // O4a fix 3: the safe sever relaxation — a captured binding
        // that is never rebound anywhere and whose cell is
        // own-initialized cannot diverge from the closure's cell: the
        // row is the same, the name's reads ride the same housing,
        // and the box's free lanes hold without the poison. The
        // Card-10 leak faces all ride a rebind or a borrower cell and
        // keep their sever (measured: the eight corpus sever sites).
        severed.retain(|(_, cap)| !self.sever_relaxable(cap));
        for (d, cap) in &severed {
            // Card F6a hardening (compile-diff S3): the plain sever
            // verdict, before any alias-site visibility filter — the
            // compiled capture wall reads it (the env-drain contract
            // of a severed capture is per-creation).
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

    /// O4a fix 3: is this capture's sever safe to drop? Two gates,
    /// both conservative: the binding is never rebound anywhere in
    /// the program (the pre-analysis walk's set), and its cell is
    /// own-initialized (`prov` is `None` — no call/conditional
    /// demotion; the borrower-cell faces' env-drain frees ride the
    /// poison's `poisoned_cell_frees` and must keep it).
    fn sever_relaxable(&self, cap: &str) -> bool {
        if self.relax_ever_rebound.contains(cap) {
            return false;
        }
        let Some((_, bind)) = self.walk.binding_at(cap) else {
            return false;
        };
        bind.prov.is_none()
    }

    pub(super) fn return_reaches_param(&self, expr: &Expr, params: &[String]) -> BTreeSet<usize> {
        match expr {
            Expr::Identifier { name: n, .. } => {
                params.iter().position(|p| p == n).into_iter().collect()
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
                            out.extend(self.return_reaches_param(arg, params));
                        }
                    }
                    out
                }
                _ => BTreeSet::new(),
            },
            _ => BTreeSet::new(),
        }
    }

    /// Card P1b: the MULTI-param mixed self-rebind face — the call's
    /// ret-reaches set spans MORE than one parameter position and at
    /// least one returned position's argument is the very name being
    /// rebound. The ownership is mixed (the name's row or another
    /// parameter's, per arm) and no single static free covers both
    /// faces: the caller refuses (the runtime face was the
    /// presence-test UAF on the self arm).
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

    /// Card P1: the call expression's mono callee fn node, when the
    /// callee is a plain name resolving to exactly one.
    pub(super) fn expr_call_fn(&self, expr: &Expr) -> Option<NodeId> {
        match expr {
            Expr::Call { callee, .. } => match callee.as_ref() {
                Expr::Identifier { name, .. } => self.resolve_fn(name),
                _ => None,
            },
            _ => None,
        }
    }

    /// Card P1: the self-returning call rebind face — the call
    /// returns exactly ONE parameter position (its fn's ret-reaches
    /// set is that single position) and that position's argument is
    /// the very name being rebound. Whether the face is strict (no
    /// fresh return) or mixed rides `fn_ret_fresh` at the caller.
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
