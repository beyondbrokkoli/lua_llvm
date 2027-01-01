use super::*;
use crate::ast::has_early_exit;
use crate::shape::facts::NilKey;

#[derive(Clone, Debug, PartialEq)]
pub(super) enum NumExpr {
    Lit(i64),
    Var(BindingKey),
    Add(Box<NumExpr>, Box<NumExpr>),
    Mul(Box<NumExpr>, Box<NumExpr>),
    Other,
}

pub(super) fn num_of_keyed(expr: &Expr, scopes: &[Scope]) -> NumExpr {
    let key_of = |name: &str| -> Option<BindingKey> {
        scopes.iter().enumerate().rev().find_map(|(depth, s)| {
            s.get(name).map(|b| BindingKey {
                depth,
                name: name.into(),
                generation: b.binding_gen,
            })
        })
    };
    match expr {
        Expr::Integer { value: v, .. } => NumExpr::Lit(*v),
        Expr::Identifier { name: n, .. } => key_of(n).map_or(NumExpr::Other, NumExpr::Var),
        Expr::BinaryOp {
            op: BinOp::Add,
            left,
            right,
            ..
        } => NumExpr::Add(
            Box::new(num_of_keyed(left, scopes)),
            Box::new(num_of_keyed(right, scopes)),
        ),
        Expr::BinaryOp {
            op: BinOp::Mul,
            left,
            right,
            ..
        } => NumExpr::Mul(
            Box::new(num_of_keyed(left, scopes)),
            Box::new(num_of_keyed(right, scopes)),
        ),
        Expr::BinaryOp { .. }
        | Expr::UnaryOp { .. }
        | Expr::Float { .. }
        | Expr::Boolean { .. }
        | Expr::String { .. }
        | Expr::Nil { .. }
        | Expr::TableCtor { .. }
        | Expr::Index { .. }
        | Expr::SysAllocCount { .. }
        | Expr::SysExecCount { .. }
        | Expr::FfiModule { .. }
        | Expr::AsyncModule { .. }
        | Expr::Field { .. }
        | Expr::Function { .. }
        | Expr::Call { .. } => NumExpr::Other,
    }
}

pub(super) fn provably_nonneg(
    num_assigns: &BTreeMap<BindingKey, Vec<NumExpr>>,
    expr: &NumExpr,
    self_key: &BindingKey,
    path: &mut BTreeSet<BindingKey>,
) -> bool {
    match expr {
        NumExpr::Lit(v) => *v >= 0,
        NumExpr::Var(n) => {
            if n == self_key {
                true
            } else if path.contains(n) {
                false
            } else {
                let Some(shapes) = num_assigns.get(n) else {
                    return false;
                };
                path.insert(n.clone());
                let ok = shapes
                    .iter()
                    .all(|sh| provably_nonneg(num_assigns, sh, n, path));
                path.remove(n);
                ok
            }
        }
        NumExpr::Add(a, b) | NumExpr::Mul(a, b) => {
            provably_nonneg(num_assigns, a, self_key, path)
                && provably_nonneg(num_assigns, b, self_key, path)
        }
        NumExpr::Other => false,
    }
}

pub(super) fn guard_provably_nonneg_expr(
    num_assigns: &BTreeMap<BindingKey, Vec<NumExpr>>,
    expr: &Expr,
    view: &BTreeMap<String, BindingKey>,
) -> bool {
    let mut path = BTreeSet::new();
    let self_key = BindingKey {
        depth: usize::MAX,
        name: "\0guard-self".into(),
        generation: u64::MAX,
    };
    provably_nonneg(num_assigns, &num_of_view(expr, view), &self_key, &mut path)
}

pub(super) fn scope_view(scopes: &[Scope]) -> BTreeMap<String, BindingKey> {
    let mut view = BTreeMap::new();
    for (depth, scope) in scopes.iter().enumerate().rev() {
        for (name, bind) in scope {
            view.entry(name.clone()).or_insert_with(|| BindingKey {
                depth,
                name: name.as_str().into(),
                generation: bind.binding_gen,
            });
        }
    }
    view
}

pub(super) fn num_of_view(expr: &Expr, view: &BTreeMap<String, BindingKey>) -> NumExpr {
    match expr {
        Expr::Integer { value: v, .. } => NumExpr::Lit(*v),
        Expr::Identifier { name: n, .. } => view
            .get(n)
            .map_or(NumExpr::Other, |k| NumExpr::Var(k.clone())),
        Expr::BinaryOp {
            op: BinOp::Add,
            left,
            right,
            ..
        } => NumExpr::Add(
            Box::new(num_of_view(left, view)),
            Box::new(num_of_view(right, view)),
        ),
        Expr::BinaryOp {
            op: BinOp::Mul,
            left,
            right,
            ..
        } => NumExpr::Mul(
            Box::new(num_of_view(left, view)),
            Box::new(num_of_view(right, view)),
        ),
        _ => NumExpr::Other,
    }
}

pub(super) fn guard_provably_nonneg(
    num_assigns: &BTreeMap<BindingKey, Vec<NumExpr>>,
    key: &BindingKey,
) -> bool {
    num_assigns.get(key).is_some_and(|shapes| {
        let mut path = BTreeSet::new();
        shapes
            .iter()
            .all(|sh| provably_nonneg(num_assigns, sh, key, &mut path))
    })
}

pub(super) fn guard_only_ascends(
    num_assigns: &BTreeMap<BindingKey, Vec<NumExpr>>,
    stmts: &[Stmt],
    guard: &str,
    view: &BTreeMap<String, BindingKey>,
) -> bool {
    for s in stmts {
        match s {
            Stmt::Assignment { name, expr, .. } if name == guard => {
                let Expr::BinaryOp {
                    op: BinOp::Add,
                    left,
                    right,
                    ..
                } = expr
                else {
                    return false;
                };
                if !matches!(left.as_ref(), Expr::Identifier { name: n, .. } if n == guard) {
                    return false;
                }
                if !guard_provably_nonneg_expr(num_assigns, right, view) {
                    return false;
                }
            }
            Stmt::While { body, .. } | Stmt::Do { body, .. } => {
                if !guard_only_ascends(num_assigns, body, guard, view) {
                    return false;
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } if !guard_only_ascends(num_assigns, then_body, guard, view)
                || !guard_only_ascends(num_assigns, else_body, guard, view) =>
            {
                return false;
            }
            _ => {}
        }
    }
    true
}

impl Analyzer {
    pub(super) fn infer_bind(&mut self, rec: Gate, expr: &Expr) -> Result<TableShape, ShapeError> {
        let (ty, aliases, lineage) = self.infer_expr(rec, expr)?;
        Ok(TableShape {
            ty,
            layout: LayoutVerdict::default(),
            aliases,
            lineage,
        })
    }

    pub(super) fn collect_entry_moves(
        &mut self,
        rec: Gate,
        expr: &Expr,
        out: &mut Vec<(usize, String)>,
    ) -> Result<(), ShapeError> {
        self.collect_entry_moves_in(rec, expr, None, out)
    }

    /// The ctor-entry move walk (Card 3b): an `Expr::Identifier` is
    /// moved exactly when it is a DIRECT entry of an `Expr::TableCtor`.
    /// The walk descends through calls (each call's arguments are
    /// ctor-bearing positions — `g({ b })`, `g({ { b } })`,
    /// `g(h({ b }))`), index/field/unary/plain-binary wrappers, and
    /// nested ctors; it never descends into `Expr::Function` bodies or
    /// `and`/`or` arms (an arm may not run, so its ctor must not move a
    /// live local unconditionally), and a bare `g(b)` argument is not a
    /// ctor entry, so it moves nothing. When the descent sits inside a
    /// call, every moved name also lands in that call's
    /// `call_arg_move_poisons` — the lowerer nulls them right after the
    /// call's arguments are lowered, before the (inlined) callee body
    /// runs. Duplicate moves of one name inside the walked expression
    /// refuse with the standing one-receiving-binding law (the silent
    /// dedup this replaces left the compiled lane double-freeing).
    fn collect_entry_moves_in(
        &mut self,
        rec: Gate,
        expr: &Expr,
        call: Option<NodeId>,
        out: &mut Vec<(usize, String)>,
    ) -> Result<(), ShapeError> {
        match expr {
            Expr::TableCtor { entries, .. } => {
                for (_, e) in entries {
                    if let Expr::Identifier { name: n, .. } = e {
                        let (d, bind) = self.resolve(n)?;
                        self.record_moved_param(n);
                        self.check_boundary_pin(&bind, n)?;
                        if matches!(bind.ty, Tbl(_)) {
                            if out.iter().any(|(_, m)| m == n) {
                                return Err(ShapeError(Diagnostic::lifetime(format!(
                                    "'{n}' is moved more than once — one table \
                                     value has exactly one receiving binding"
                                ))));
                            }
                            out.push((d, n.clone()));
                            // the pre-call nulling only touches the
                            // current fn's own locals — an outer/captured
                            // binding's register is shared with its
                            // owner's frame and its housing is the
                            // capture machinery's business
                            let frame_local = self
                                .fn_scope_entries
                                .last()
                                .copied()
                                .is_none_or(|fe| d >= fe);
                            if let Some(id) = call
                                && frame_local
                                && rec.on()
                            {
                                self.call_arg_move_poisons
                                    .entry(id)
                                    .or_default()
                                    .insert(n.clone());
                            }
                        }
                    } else {
                        self.collect_entry_moves_in(rec, e, call, out)?;
                    }
                }
            }
            Expr::Call { callee, args, .. } => {
                self.collect_entry_moves_in(rec, callee, None, out)?;
                for a in args {
                    self.collect_entry_moves_in(rec, a, Some(expr.id()), out)?;
                }
            }
            Expr::Index { obj, key, .. } => {
                self.collect_entry_moves_in(rec, obj, call, out)?;
                self.collect_entry_moves_in(rec, key, call, out)?;
            }
            Expr::Field { obj, .. } => self.collect_entry_moves_in(rec, obj, call, out)?,
            Expr::UnaryOp { expr, .. } => self.collect_entry_moves_in(rec, expr, call, out)?,
            Expr::BinaryOp {
                op: BinOp::And | BinOp::Or,
                ..
            } => {}
            Expr::BinaryOp { left, right, .. } => {
                self.collect_entry_moves_in(rec, left, call, out)?;
                self.collect_entry_moves_in(rec, right, call, out)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn infer_module_call(
        &mut self,
        rec: Gate,
        obj: &Expr,
        name: &str,
        args: &[Expr],
        call_id: NodeId,
    ) -> Result<(Ty, BTreeSet<usize>, RowLineage), ShapeError> {
        let base = match obj {
            Expr::Identifier { name: n, .. } => n.as_str(),
            _ => {
                return Err(ShapeError(Diagnostic::scope(
                    "the ffi surface's '.' base must be a name",
                )));
            }
        };
        let (_, bind) = self.resolve_severed_view(base)?;
        let module = bind.ty == Ffi;
        if module || bind.ty == FfiLib {
            for a in args {
                let (_, asites, _) = self.infer_expr(rec, a)?;
                self.note_nil_escape(asites.iter().copied());
            }
            if module && name == "new" {
                for a in args {
                    let (_, asites, _) = self.infer_expr(rec, a)?;
                    self.note_nil_escape(asites.iter().copied());
                }
                if let Some(&site) = self.lattice.sites.get(&call_id) {
                    self.note_nil_escape([site]);
                    let ty = match self.lattice.site_elem[site].clone() {
                        Pending => Pending,
                        e => Tbl(Box::new(e)),
                    };
                    return Ok((ty, BTreeSet::from([site]), BTreeMap::new()));
                }
                return Ok((Pending, BTreeSet::new(), BTreeMap::new()));
            }
            return Ok(if module && name == "load" {
                (FfiLib, BTreeSet::new(), BTreeMap::new())
            } else if module && name == "arg_kind" {
                (Int, BTreeSet::new(), BTreeMap::new())
            } else {
                (Pending, BTreeSet::new(), BTreeMap::new())
            });
        }
        if bind.ty == Async {
            for a in args {
                let (_, asites, _) = self.infer_expr(rec, a)?;
                self.note_nil_escape(asites.iter().copied());
            }
            return Ok(if name == "status" {
                (Str, BTreeSet::new(), BTreeMap::new())
            } else {
                (Int, BTreeSet::new(), BTreeMap::new())
            });
        }
        if matches!(bind.ty, Tbl(_)) {
            for a in args {
                let (_, asites, _) = self.infer_expr(rec, a)?;
                self.note_nil_escape(asites.iter().copied());
            }
            return Ok((Pending, BTreeSet::new(), BTreeMap::new()));
        }
        Err(ShapeError(Diagnostic::scope(format!(
            "'{base}' is not the ffi module, a loaded library, or the async \
             module — '.' is the module surfaces', tables use '[]'"
        ))))
    }

    fn infer_cell_read(
        &mut self,
        rec: Gate,
        expr: &Expr,
        obj: &Expr,
        base: (Ty, BTreeSet<usize>, RowLineage),
        key: Option<(&Expr, &Ty)>,
        field: Option<&str>,
    ) -> Result<(Ty, BTreeSet<usize>, RowLineage), ShapeError> {
        let (t, sites, mut lineage) = base;
        // a forwarded param's cell ghost (F7 P0 Finding 2) makes the
        // param's cell readable even though the binding's ty is still
        // Pending — the ghost is the read's only site and the borrower
        // mint below needs it; without this relaxation the read
        // short-circuits and the claim loses its borrower. PENDING ONLY:
        // a Conflict or decided non-table ty with a ghost site is a real
        // type error, not a claim-side identity.
        let ghost_read = sites.iter().any(|s| self.is_param_cell_ghost(*s));
        if !matches!(t, Tbl(_)) && !(matches!(t, Pending) && ghost_read) {
            let r = if matches!(t, Pending) {
                Pending
            } else {
                Conflict
            };
            for (&origin, (name, d)) in &lineage {
                if is_ghost(&origin) {
                    continue;
                }
                let depth = d + 1;
                let e = self
                    .reads
                    .row_reads
                    .entry(origin)
                    .or_insert((name.clone(), depth));
                if depth > e.1 {
                    e.1 = depth;
                }
            }
            return Ok((r, BTreeSet::new(), BTreeMap::new()));
        }
        if let Some((key, kt)) = key {
            self.pin_int_use(rec, key, kt);
        }
        let const_key = if let Some(field) = field {
            Some(GhostKey::Str(field.to_string()))
        } else {
            match key.map(|(k, _)| k) {
                Some(Expr::String { value, .. }) => Some(GhostKey::Str(value.clone())),
                Some(k) => const_key_value(k, self.surface.index_base()).map(GhostKey::Int),
                None => None,
            }
        };
        let mint_key = const_key.clone().or_else(|| match key {
            Some((Expr::Identifier { name, .. }, _)) => self
                .walk
                .binding_at(name)
                .and_then(|(_, b)| b.key_const.clone()),
            _ => None,
        });
        if matches!(obj, Expr::Identifier { .. })
            && let Some(k) = &const_key
        {
            self.note_nil_read(expr.id(), &sites, k);
        }
        let claimed_rows: BTreeSet<usize> = self
            .lattice
            .claimed_ghosts
            .iter()
            .filter_map(|g| self.lattice.ghost_site.get(g).copied())
            .collect();
        if !claimed_rows.is_empty() {
            let err = || {
                ShapeError(Diagnostic::lifetime(
                    "this row was already released with its \
                     housing — read it through the housing's cell before it \
                     drops",
                ))
            };
            for &s in &sites {
                let row = if is_ghost(&s) {
                    self.lattice.ghost_site.get(&s).copied()
                } else {
                    Some(s)
                };
                if row.is_some_and(|r| claimed_rows.contains(&r)) {
                    return Err(err());
                }
            }
            let slot_claimed = |base: usize, k: Option<i64>| -> bool {
                self.lattice.site_slots.get(&base).is_some_and(|m| {
                    m.iter().any(|(kk, node)| {
                        k.is_none_or(|x| *kk == x)
                            && self
                                .proj_node(*node)
                                .is_some_and(|p| claimed_rows.contains(&p))
                    })
                })
            };
            let k = const_key.as_ref().and_then(|g| match g {
                GhostKey::Int(i) => Some(*i),
                GhostKey::Str(_) => None,
            });
            for &s in &sites {
                if !is_root(&s) && slot_claimed(s, k) {
                    return Err(err());
                }
            }
        }
        let mut r = Pending;
        for s in &sites {
            if !is_root(s) && !is_ghost(s) {
                self.lattice.needed[*s] = true;
                r = join_ty(&r, &self.lattice.site_elem[*s]);
            } else if is_ghost(s) {
                r = join_ty(&r, &self.ghost_row_elem(*s));
            }
        }
        if field.is_none()
            && let Some((fn_ptr, name)) = self.param_cell_of(obj)
        {
            let cell_ty = self
                .param_cell_ghosts
                .get(&(fn_ptr, name))
                .and_then(|&g| self.lattice.ghost_mints.get(&g))
                .map(|mint| {
                    let mut ty = Pending;
                    for b in &mint.bases {
                        if !is_root(b) && !is_ghost(b) {
                            ty = join_ty(&ty, &self.lattice.site_elem[*b]);
                        }
                    }
                    ty
                });
            if let Some(ty) = cell_ty {
                r = ty;
            }
        }
        for (&origin, (name, d)) in &lineage {
            if is_ghost(&origin) {
                continue;
            }
            let depth = d + 1;
            let e = self
                .reads
                .row_reads
                .entry(origin)
                .or_insert((name.clone(), depth));
            if depth > e.1 {
                e.1 = depth;
            }
        }
        for (_, d) in lineage.values_mut() {
            *d += 1;
        }
        match obj {
            Expr::Identifier { name, .. } => {
                for &s in &sites {
                    if !is_root(&s) {
                        lineage.entry(s).or_insert((name.clone(), 1));
                    }
                }
            }
            Expr::TableCtor { .. } => {
                for &s in &sites {
                    if !is_root(&s) {
                        lineage.entry(s).or_insert((format!("anon${s}"), 1));
                    }
                }
            }
            _ => {}
        }
        let claim_covers_param = if field.is_none() {
            match self.param_cell_of(obj) {
                Some((fn_ptr, name)) => {
                    let key_val = match &const_key {
                        Some(GhostKey::Int(i)) => Some(*i),
                        _ => None,
                    };
                    self.call_site_borrows.iter().any(|((f, _), m)| {
                        *f == fn_ptr && m.get(&name).is_some_and(|ks| ks.contains(&key_val))
                    })
                }
                None => false,
            }
        } else {
            false
        };
        let aliases = if lineage.is_empty()
            || value_kind(&r)
            || matches!(r, Conflict)
            || claim_covers_param
        {
            BTreeSet::new()
        } else {
            let node = expr.id();
            let ghost = match self.lattice.row_ghosts.get(&node) {
                Some(&g) => g,
                None => {
                    let g = self.lattice.row_ghost_next;
                    self.lattice.row_ghost_next += 1;
                    self.lattice.row_ghosts.insert(node, g);
                    if let Some(&site) = self.lattice.sites.get(&node) {
                        self.lattice.row_ghost_origins.insert(g, site);
                    }
                    g
                }
            };
            let bases: BTreeSet<usize> = sites.iter().copied().filter(|s| !is_root(s)).collect();
            self.lattice.ghost_mints.insert(
                ghost,
                GhostMint {
                    bases,
                    key: mint_key,
                },
            );
            if let Some(GhostKey::Int(k)) = const_key {
                let real: Vec<usize> = sites
                    .iter()
                    .copied()
                    .filter(|s| !is_root(s) && !is_ghost(s))
                    .collect();
                if real.len() == 1
                    && let Some(&slot) = self
                        .lattice
                        .site_slots
                        .get(&real[0])
                        .and_then(|m| m.get(&k))
                {
                    let birth = if is_ghost(&slot) {
                        self.lattice.ghost_site.get(&slot).copied()
                    } else {
                        Some(slot)
                    };
                    if let Some(b) = birth {
                        self.lattice.ghost_site.insert(ghost, b);
                    }
                }
            }
            BTreeSet::from([ghost])
        };
        Ok((r, aliases, lineage))
    }

    /// Card 3d: the multi-hop fiction mint — one ghost per hop of one
    /// `RetReadPath`, chained exactly like `infer_cell_read`'s reads
    /// (the PR3 `({ { b } })[0][0]` shape): hop 0 grounds in the
    /// argument's real sites (the `site_slots` birth registration),
    /// every later hop grounds in the previous hop's ghost (its `real`
    /// filter is empty — no birth, the same shape). `scalar_gate` is
    /// the Card 3c branch split: a dying-ctor argument gates scalar
    /// results at EVERY depth (the row joins `fiction_ty` only — no
    /// ghost, no lineage), while the identifier/passthrough argument
    /// keeps its unconditional 1-hop mint and only gates multi-hop
    /// scalars. `identifier_name` names the lineage's origin (`None`
    /// keeps the ctor branch's `anon$<site>` spelling). The peeled
    /// `hop_ty` joins `fiction_ty` either way — the call's return type.
    #[allow(clippy::too_many_arguments)]
    fn mint_ret_read_path_fiction(
        &mut self,
        expr_id: NodeId,
        pos: usize,
        bases: &BTreeSet<usize>,
        path: &RetReadPath,
        scalar_gate: bool,
        identifier_name: Option<&str>,
        fiction_ty: &mut Option<Ty>,
        aliases: &mut BTreeSet<usize>,
        lineage: &mut RowLineage,
    ) {
        // an empty path grounds nothing — the bare param/alias case is
        // the passthrough vocabulary's business, and the mint below
        // must never run zero hops (its `leaf_ghost` seed would leak
        // site 0 into `aliases`)
        if path.is_empty() {
            return;
        }
        // the peeled type of the path's final hop: hop 0 joins the
        // bases' element types (ghost bases route through
        // `ghost_row_elem` — real sites are marked needed), every
        // later hop peels one `Tbl` off
        let mut hop_ty = Pending;
        for &s in bases {
            if is_ghost(&s) {
                hop_ty = join_ty(&hop_ty, &self.ghost_row_elem(s));
            } else {
                hop_ty = join_ty(&hop_ty, &self.lattice.site_elem[s]);
                self.lattice.needed[s] = true;
            }
        }
        for _ in 1..path.len() {
            hop_ty = match hop_ty {
                Tbl(inner) => *inner,
                Pending => Pending,
                _ => Conflict,
            };
        }
        if (value_kind(&hop_ty) || matches!(hop_ty, Conflict)) && (scalar_gate || path.len() >= 2) {
            *fiction_ty = Some(match fiction_ty.take() {
                None => hop_ty,
                Some(t) => join_ty(&t, &hop_ty),
            });
            return;
        }
        let mut cur_bases = bases.clone();
        let mut prefix: RetReadPath = Vec::with_capacity(path.len());
        let mut leaf_ghost = 0usize;
        for k in path {
            prefix.push(k.clone());
            let ghost = match self.ret_read_ghosts.entry((expr_id, pos, prefix.clone())) {
                std::collections::btree_map::Entry::Occupied(e) => *e.get(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    let g = self.lattice.row_ghost_next;
                    self.lattice.row_ghost_next += 1;
                    e.insert(g);
                    g
                }
            };
            let ghost_key = match k {
                RetReadKey::Int(i) => Some(GhostKey::Int(*i)),
                RetReadKey::Str(s) => Some(GhostKey::Str(s.clone())),
                RetReadKey::Dyn => None,
            };
            match self.lattice.ghost_mints.entry(ghost) {
                std::collections::btree_map::Entry::Vacant(e) => {
                    e.insert(GhostMint {
                        bases: cur_bases.clone(),
                        key: ghost_key,
                    });
                }
                std::collections::btree_map::Entry::Occupied(mut e) => {
                    // the fixpoint's later passes re-mint with the same
                    // prefix — the bases only ever grow (a set union)
                    let mint = e.get_mut();
                    mint.bases.extend(cur_bases.iter().copied());
                }
            }
            if let RetReadKey::Int(kk) = k {
                let real: Vec<usize> = cur_bases
                    .iter()
                    .copied()
                    .filter(|s| !is_root(s) && !is_ghost(s))
                    .collect();
                if let [real_site] = real.as_slice()
                    && let Some(&slot) = self
                        .lattice
                        .site_slots
                        .get(real_site)
                        .and_then(|m| m.get(kk))
                {
                    let birth = if is_ghost(&slot) {
                        self.lattice.ghost_site.get(&slot).copied()
                    } else {
                        Some(slot)
                    };
                    if let Some(b) = birth {
                        self.lattice.ghost_site.insert(ghost, b);
                    }
                }
            }
            cur_bases = BTreeSet::from([ghost]);
            leaf_ghost = ghost;
        }
        aliases.insert(leaf_ghost);
        for &s in bases {
            let depth = path.len();
            let name = match identifier_name {
                Some(n) => n.to_string(),
                None => format!("anon${s}"),
            };
            match lineage.entry(s) {
                std::collections::btree_map::Entry::Vacant(v) => {
                    v.insert((name, depth));
                }
                std::collections::btree_map::Entry::Occupied(mut o) => {
                    // never lower an existing depth — the deepest read
                    // through the base wins
                    if depth > o.get().1 {
                        o.get_mut().1 = depth;
                    }
                }
            }
        }
        *fiction_ty = Some(match fiction_ty.take() {
            None => hop_ty,
            Some(t) => join_ty(&t, &hop_ty),
        });
    }

    pub(super) fn infer_expr(
        &mut self,
        rec: Gate,
        expr: &Expr,
    ) -> Result<(Ty, BTreeSet<usize>, RowLineage), ShapeError> {
        match expr {
            Expr::Integer { .. } => Ok((Int, BTreeSet::new(), BTreeMap::new())),
            Expr::Float { .. } => Ok((Flt, BTreeSet::new(), BTreeMap::new())),
            Expr::Boolean { .. } => Ok((Bool, BTreeSet::new(), BTreeMap::new())),
            Expr::String { .. } => Ok((Str, BTreeSet::new(), BTreeMap::new())),
            Expr::Nil { .. } => Ok((Conflict, BTreeSet::new(), BTreeMap::new())),
            Expr::TableCtor { entries, .. } => {
                let id = self.lattice.sites[&expr.id()];
                // Card 3c: record the arm-scoped mints — a ctor built
                // inside a conditional/loop arm owns a register that
                // exists only on that arm's path, so no caller-side
                // dying-temp plan may name it (the inlined free would
                // not be dominated)
                if self.walk.arm_depth > 0 {
                    self.arm_minted_sites.insert(id);
                }
                let mut first_elem_ty: Option<Ty> = None;
                let mut row_sites: Vec<usize> = Vec::new();
                for (ei, (k, e)) in entries.iter().enumerate() {
                    if let CtorKey::Const { slot, .. } = k
                        && let Some(&child) = self.lattice.sites.get(&e.id())
                        && matches!(e, Expr::TableCtor { .. })
                    {
                        self.lattice
                            .site_slots
                            .entry(id)
                            .or_default()
                            .insert(*slot, child);
                    }
                    if let CtorKey::Expr(ke) = k {
                        let (kt, _, _) = self.infer_expr(rec, ke)?;
                        if matches!(kt, Flt | Bool) {
                            continue;
                        }
                        self.pin_int_use(rec, ke, &kt);
                        if rec.on() {
                            self.check_key_threshold(
                                rec,
                                const_key_value(ke, self.surface.index_base()),
                                &BTreeSet::from([id]),
                            )?;
                        }
                        match ke {
                            Expr::String { value, .. } => {
                                self.note_nil_write(id, &NilKey::Str(value.clone()));
                            }
                            _ => match const_key_value(ke, self.surface.index_base()) {
                                Some(slot) => self.note_nil_write(id, &NilKey::Int(slot)),
                                None => self.note_nil_dyn(id, &kt),
                            },
                        }
                    } else if let CtorKey::Str(name) = k {
                        self.note_nil_write(id, &NilKey::Str(name.clone()));
                    } else if let CtorKey::Const { slot, .. } = k {
                        if rec.on() {
                            self.check_key_threshold(rec, Some(*slot), &BTreeSet::from([id]))?;
                        }
                        self.note_nil_write(id, &NilKey::Int(*slot));
                    }
                    let (t, esites, elineage) = self.infer_expr(rec, e)?;
                    if matches!(t, Pending)
                        && esites.iter().all(|s| is_root(s) || is_ghost(s))
                        && self.walk.scopes.len() == 1
                    {
                        self.reads.boundary_fed.insert(id);
                    }
                    self.note_nil_escape(esites.iter().copied());
                    if matches!(t, Tbl(_)) {
                        self.reads.tbl_value_stores.insert(id);
                        for s in esites
                            .iter()
                            .copied()
                            .filter(|s| !is_root(s) && !is_ghost(s))
                        {
                            row_sites.push(s);
                        }
                        if let Some(&child_site) = self.lattice.sites.get(&e.id()) {
                            self.lattice
                                .child_sites
                                .entry(id)
                                .or_default()
                                .insert(child_site);
                        }
                        if !matches!(e, Expr::TableCtor { .. }) {
                            let entry_ghosts: Vec<usize> =
                                esites.iter().copied().filter(is_ghost).collect();
                            if !entry_ghosts.is_empty() {
                                for &g in &entry_ghosts {
                                    let Some(&birth) = self.lattice.ghost_site.get(&g) else {
                                        return Err(ShapeError(Diagnostic::lifetime(
                                            "a row read with a dynamic or \
                                             unproven key cannot be stored — its birth \
                                             site is not visible to the lattice; store a \
                                             row read through a literal key instead",
                                        )));
                                    };
                                    if id == birth || self.birth_closure(id).contains(&birth) {
                                        return Err(ShapeError(Diagnostic::lifetime(
                                            "cyclic row store — the row \
                                             read would be stored into a table that \
                                             already contains it (alm's element types are \
                                             finite)",
                                        )));
                                    }
                                    self.check_row_housing(g, e)?;
                                }
                                for &g in &entry_ghosts {
                                    let birth = self.lattice.ghost_site[&g];
                                    self.reads.row_links.entry(id).or_default().insert(birth);
                                    self.record_housed_ghost(g);
                                    if let CtorKey::Const { slot, .. } = k {
                                        self.lattice
                                            .site_slots
                                            .entry(id)
                                            .or_default()
                                            .insert(*slot, g);
                                    }
                                    if rec.on() {
                                        self.own
                                            .ctor_ghost_keeps
                                            .entry(expr.id())
                                            .or_default()
                                            .push((ei, g));
                                    }
                                }
                            } else if esites.iter().all(is_root) && !elineage.is_empty() {
                                return Err(ShapeError(Diagnostic::lifetime(
                                    "a row read cannot be stored — borrows \
                                     hold no ownership, and cells own exactly the headers \
                                     they are given",
                                )));
                            }
                            self.own.stored_ctor_parents.insert(id);
                            let proj_values: Vec<usize> = esites
                                .iter()
                                .copied()
                                .filter_map(|c| self.proj_node(c))
                                .collect();
                            for c in proj_values {
                                self.reads.row_links.entry(id).or_default().insert(c);
                            }
                        }
                    }
                    match first_elem_ty {
                        None => {
                            first_elem_ty = Some(t.clone());
                        }
                        Some(ref expected) => {
                            let joined = join_ty(expected, &t);
                            if joined == Conflict {
                                if self.lattice.site_elem[id] != Conflict {
                                    self.lattice.site_elem[id] = Conflict;
                                    self.walk.changed = true;
                                }
                            } else {
                                if let Some(kind) = first_any_flip(expected, &t) {
                                    self.note_adopt(id, self.ctor_lines[id], kind);
                                }
                                if joined != *expected {
                                    first_elem_ty = Some(joined);
                                }
                            }
                        }
                    }
                    if matches!(t, Conflict) {
                        crate::alm_dbgln!(
                            "[ctor] site {id} line {:?}: cell value is Conflict",
                            self.ctor_lines[id]
                        );
                    }
                    self.decide(rec, id, &t);
                }
                let resolved = if self.lattice.site_elem[id] != Pending {
                    self.lattice.site_elem[id].clone()
                } else {
                    first_elem_ty.unwrap_or(Pending)
                };
                if let Tbl(inner) = &resolved
                    && contains_any(inner)
                {
                    for s in std::mem::take(&mut row_sites) {
                        if self.lattice.site_elem[s] != **inner
                            && !self.fn_body_sites.contains(&s)
                            && !self.fn_param_sites.contains(&s)
                        {
                            self.note_adopt(s, self.ctor_lines[id], AdoptKind::Propagate);
                            self.decide(rec, s, inner);
                        }
                    }
                }
                Ok((
                    Tbl(Box::new(resolved)),
                    BTreeSet::from([id]),
                    BTreeMap::new(),
                ))
            }
            Expr::Index { obj, key, .. } => {
                let (kt, _, _) = self.infer_expr(rec, key)?;
                if matches!(kt, Flt | Bool) {
                    crate::alm_dbgln!("[idx] bad key ty={:?}", kt);
                    self.infer_expr(rec, obj)?;
                    return Ok((Conflict, BTreeSet::new(), BTreeMap::new()));
                }
                let base = self.infer_expr(rec, obj)?;
                self.infer_cell_read(rec, expr, obj, base, Some((key.as_ref(), &kt)), None)
            }
            Expr::Identifier { name, id, .. } => {
                let (depth, bind) = self.resolve(name)?;
                let _ = depth;
                if let Some(key) = self.binding_key(name) {
                    self.holds.ref_keys.insert(*id, key.clone());
                    self.holds.stmt_refs.insert(*id, key);
                }
                // a value-position read of a fn binding escapes the fn's
                // symbol as an address (an argument, an initializer, a
                // store value, a return, a capture) — the callee
                // position never reaches this arm (the call arm resolves
                // its callee by name), so this is exactly the
                // address-taken face (F7 Stage 2b-1: an addr-taken fn
                // can never gain hidden borrower arguments)
                if let Some((_, bind)) = self.walk.binding_at(name)
                    && let Some(ptr) = bind.fn_ptr
                {
                    self.addr_taken.insert(ptr);
                }
                if matches!(bind.ty, Conflict) {
                    crate::alm_dbgln!(
                        "[ident] '{name}' resolves to Conflict aliases={:?}",
                        bind.aliases
                    );
                }
                Ok((bind.ty, bind.aliases.clone(), bind.lineage.clone()))
            }
            Expr::BinaryOp {
                op, left, right, ..
            } => {
                let (lt, _, _) = self.infer_expr(rec, left)?;
                let (rt, _, _) = self.infer_expr(rec, right)?;
                match op {
                    BinOp::And | BinOp::Or => {
                        self.pin_bool_use(rec, left, &lt);
                        self.pin_bool_use(rec, right, &rt);
                    }
                    BinOp::Add
                    | BinOp::Sub
                    | BinOp::Mul
                    | BinOp::IntDiv
                    | BinOp::Mod
                    | BinOp::Div
                    | BinOp::LessThan
                    | BinOp::GreaterThan
                    | BinOp::LessEq
                    | BinOp::GreaterEq => {
                        self.pin_numeric_pair(rec, left, &lt, right, &rt);
                        for e in [left, right] {
                            if matches!(**e, Expr::Index { .. } | Expr::Field { .. }) {
                                self.reads.trap_read_candidates.insert(e.id());
                            }
                        }
                    }
                    BinOp::Equal | BinOp::NotEqual => {
                        self.pin_scalar_pair(rec, left, &lt, right, &rt);
                        for (e, other) in [(left, right), (right, left)] {
                            if matches!(**e, Expr::Index { .. })
                                && matches!(**other, Expr::Nil { .. })
                            {
                                self.reads.probe_read_candidates.insert(e.id());
                            }
                        }
                        for (e, other, other_ty) in [(left, right, &rt), (right, left, &lt)] {
                            if matches!(**e, Expr::Index { .. })
                                && !matches!(
                                    **other,
                                    Expr::Nil { .. } | Expr::Index { .. } | Expr::Field { .. }
                                )
                                && matches!(other_ty, Int | Flt | Bool | Str | Tbl(_))
                            {
                                self.reads.guarded_eq_read_candidates.insert(e.id());
                            }
                        }
                        if matches!(**left, Expr::Index { .. })
                            && matches!(**right, Expr::Index { .. })
                        {
                            self.reads
                                .two_probe_eq_candidates
                                .insert(expr.id(), (left.id(), right.id()));
                        }
                    }
                    BinOp::Concat => {}
                }
                match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::IntDiv | BinOp::Mod => {
                        if let Some(t) = self.computed_arith_scalar(rec, left, &lt, right, &rt) {
                            return Ok((t, BTreeSet::new(), BTreeMap::new()));
                        }
                    }
                    BinOp::Div => {
                        if let Some(t) = self.computed_div_scalar(rec, left, &lt, right, &rt) {
                            return Ok((t, BTreeSet::new(), BTreeMap::new()));
                        }
                    }
                    _ => {}
                }
                match op {
                    BinOp::Div if matches!(lt, Int | Flt) && matches!(rt, Int | Flt) => {
                        Ok((Flt, BTreeSet::new(), BTreeMap::new()))
                    }
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::IntDiv | BinOp::Mod => {
                        if matches!(arith_ty(lt.clone(), rt.clone()), Conflict) {
                            crate::alm_dbgln!("[arith] {:?} {op:?} {:?} = Conflict", lt, rt);
                        }
                        Ok((arith_ty(lt, rt), BTreeSet::new(), BTreeMap::new()))
                    }
                    BinOp::Concat => Ok((Str, BTreeSet::new(), BTreeMap::new())),
                    _ => Ok((Bool, BTreeSet::new(), BTreeMap::new())),
                }
            }
            Expr::UnaryOp { op, expr, .. } => {
                let (t, _, _) = self.infer_expr(rec, expr)?;
                match op {
                    UnOp::Neg => {
                        self.pin_int_use(rec, expr, &t);
                        if matches!(**expr, Expr::Index { .. } | Expr::Field { .. }) {
                            self.reads.trap_read_candidates.insert(expr.id());
                        }
                        if let Some(k) = self.computed_neg_scalar(rec, expr, &t) {
                            return Ok((k, BTreeSet::new(), BTreeMap::new()));
                        }
                        Ok((t, BTreeSet::new(), BTreeMap::new()))
                    }
                    UnOp::Not => {
                        self.pin_bool_use(rec, expr, &t);
                        Ok((Bool, BTreeSet::new(), BTreeMap::new()))
                    }
                    UnOp::Len => Ok((Int, BTreeSet::new(), BTreeMap::new())),
                }
            }
            Expr::SysAllocCount { .. } => Ok((Int, BTreeSet::new(), BTreeMap::new())),
            Expr::SysExecCount { .. } => Ok((Int, BTreeSet::new(), BTreeMap::new())),
            Expr::FfiModule { .. } => Ok((Ffi, BTreeSet::new(), BTreeMap::new())),
            Expr::AsyncModule { .. } => Ok((Async, BTreeSet::new(), BTreeMap::new())),
            Expr::Field { obj, name, .. } => {
                let base = self.infer_expr(rec, obj)?;
                self.infer_cell_read(rec, expr, obj, base, None, Some(name))
            }
            Expr::Function { .. } => Ok((Pending, BTreeSet::new(), BTreeMap::new())),
            Expr::Call { callee, args, .. } => {
                let name: String = match callee.as_ref() {
                    Expr::Field { obj, name, .. } => {
                        if let Some(dotted) = dotted_callee(callee.as_ref())
                            && self.resolve_fn(&dotted).is_some()
                        {
                            dotted
                        } else {
                            return self.infer_module_call(rec, obj, name, args, expr.id());
                        }
                    }
                    Expr::Identifier { name: n, .. } => n.clone(),
                    _ => {
                        return Err(ShapeError(calls_through_fn_var_msg()));
                    }
                };
                let name = name.as_str();
                let Some(fn_ptr) = self.resolve_fn(name) else {
                    for (i, a) in args.iter().enumerate() {
                        if let Expr::Identifier { name: n, .. } = a
                            && let Ok((_, bind)) = self.resolve(n)
                        {
                            let census = self.borrow_census_of(&bind.aliases, Some(n.as_str()));
                            let entry = self
                                .call_site_borrow_census
                                .entry((expr.id(), i))
                                .or_default();
                            entry.0.extend(census.0);
                            entry.1 |= census.1;
                        }
                    }
                    for a in args {
                        let (_, asites, _) = self.infer_expr(rec, a)?;
                        self.note_nil_escape(asites.iter().copied());
                        self.check_uses(rec, a)?;
                    }
                    return Ok((Pending, BTreeSet::new(), BTreeMap::new()));
                };
                let params = self.fn_params.get(&fn_ptr).cloned().unwrap_or_default();
                let stored_params = self.fn_store_params.get(&fn_ptr).cloned();
                // Stage 2b-2b: the param-cell-ghost base extension is
                // gated on stored ∪ forwarded (the Finding-2 ghost set's
                // exact population, functions.rs:298-303) — a
                // forwarded-only param's cell ghost must feed its real
                // bases at the call site or the chained ret-read fiction
                // resolves to nothing
                let forwarded_params = self.fn_forwarded_params.get(&fn_ptr).cloned();
                let ghost_params = {
                    let mut g = stored_params.clone().unwrap_or_default();
                    g.extend(forwarded_params.iter().flatten().cloned());
                    if g.is_empty() { None } else { Some(g) }
                };
                // Stage 2b-2b: a pure-passthrough call's result answers
                // through its grounded argument's effective sites —
                // recorded for the let-bound spellings (`local x =
                // id(a)`) and the chain resolution
                if let Some(i) = self.pure_passthrough_param(fn_ptr)
                    && let Some(sites) = args.get(i).and_then(|a| self.effective_arg_sites(a))
                {
                    self.call_passthrough_sites.insert(expr.id(), sites);
                }
                let moved_params = self.fn_moved_params.get(&fn_ptr).cloned();
                let escape_params = self.fn_temp_escape_params.get(&fn_ptr).cloned();
                let displaced_params = self.fn_displace_params.get(&fn_ptr).cloned();
                let may_displace_params = self.fn_may_displace_params.get(&fn_ptr).cloned();
                let transitive_displace_params =
                    self.fn_transitive_displace_params.get(&fn_ptr).cloned();
                let transitive_may_displace_params =
                    self.fn_transitive_may_displace_params.get(&fn_ptr).cloned();
                let ret_params = self.fn_ret_params.get(&fn_ptr).cloned();
                let mut ret_pinned = false;
                let mut ret_arg_sites: BTreeSet<usize> = BTreeSet::new();
                let mut ret_lineage: RowLineage = BTreeMap::new();
                // Card 3c: the temp-ctor args' inferred sites, captured
                // in the arg loop below so the fiction-read block can
                // ground a temp-ctor mint WITHOUT a second `infer_expr`
                // call
                let mut ctor_arg_sites: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
                if displaced_params.is_some() || may_displace_params.is_some() {
                    self.call_site_borrows
                        .entry((fn_ptr, expr.id()))
                        .or_default();
                    if self.fn_walk.is_empty() && self.loop_scope_entries.is_empty() {
                        self.call_site_once.insert((fn_ptr, expr.id()));
                    }
                }
                let mut claim_upvals: BTreeMap<String, BTreeSet<Option<i64>>> = self
                    .fn_displace_upvals
                    .get(&fn_ptr)
                    .cloned()
                    .unwrap_or_default();
                for (u, keys) in self
                    .fn_may_displace_upvals
                    .get(&fn_ptr)
                    .cloned()
                    .unwrap_or_default()
                {
                    claim_upvals.entry(u).or_default().extend(keys);
                }
                if !claim_upvals.is_empty() {
                    self.call_site_borrows
                        .entry((fn_ptr, expr.id()))
                        .or_default();
                    if self.fn_walk.is_empty() && self.loop_scope_entries.is_empty() {
                        self.call_site_once.insert((fn_ptr, expr.id()));
                    }
                    for (u, keys) in &claim_upvals {
                        // the captured binding's shape (F7 P0 Bug A): a
                        // captured binding that a same-scope re-decl
                        // shadowed out lives in the shadowed-borrower
                        // registry, not in `walk.scopes` — the registry
                        // entry matching the capture's (depth, name,
                        // generation) IS the shape the closure captured;
                        // the scopes lookup only backs unshadowed
                        // captures
                        let claimed = self
                            .fn_capture_depths
                            .get(&fn_ptr)
                            .and_then(|m| m.get(u))
                            .and_then(|d| {
                                let depth = *d;
                                let captured_gen = self
                                    .fn_capture_gens
                                    .get(&fn_ptr)
                                    .and_then(|g| g.get(u))
                                    .copied();
                                captured_gen
                                    .and_then(|generation| {
                                        self.walk.shadowed_borrows.iter().find_map(
                                            |(ed, en, eg, es)| {
                                                (*ed == depth && en == u && *eg == generation)
                                                    .then(|| es.clone())
                                            },
                                        )
                                    })
                                    .or_else(|| {
                                        self.walk
                                            .scopes
                                            .get(depth)
                                            .and_then(|s| s.get(u))
                                            .map(|b| b.shape.clone())
                                    })
                            });
                        let Some(shape) = claimed else {
                            continue;
                        };
                        // the shadowed-out registry can also back this
                        // claim from the BORROWER side: a captured
                        // shadowed binding whose ghosts borrow the
                        // upvalue table's cells is a live observer the
                        // live-scope scan cannot see (F7 P0 Bug A)
                        let upval_shadowed: BTreeSet<Option<i64>> =
                            self.shadowed_cell_borrower_keys(&shape.aliases, keys.iter().copied());
                        for k in &upval_shadowed {
                            self.call_site_shadowed_claims
                                .insert((expr.id(), usize::MAX, *k));
                        }
                        let borrowed: BTreeSet<Option<i64>> = keys
                            .iter()
                            .copied()
                            .filter(|k| {
                                !self
                                    .cell_borrowers(&shape.aliases, [*k], Some(u))
                                    .0
                                    .is_empty()
                                    || upval_shadowed.contains(k)
                            })
                            .collect();
                        self.call_site_borrows
                            .entry((fn_ptr, expr.id()))
                            .or_default()
                            .insert(u.clone(), borrowed);
                        let mut hits: Vec<(String, Option<i64>, usize)> = Vec::new();
                        for k in keys {
                            let (_, ks) = self.cell_borrowers(&shape.aliases, [*k], Some(u));
                            for g in ks {
                                hits.push((u.clone(), *k, g));
                            }
                        }
                        // the shadowed registry's ghost hits ride too
                        // (F7 P0 Bug A): the walk-side keep planner marks
                        // a claimed key's borrower ghosts detached before
                        // a displacement spares them
                        for (k, g) in
                            self.shadowed_cell_borrower_hits(&shape.aliases, keys.iter().copied())
                        {
                            hits.push((u.clone(), k, g));
                        }
                        self.call_site_borrow_ghosts
                            .entry((fn_ptr, expr.id()))
                            .or_default()
                            .extend(hits);
                    }
                }
                for (i, a) in args.iter().enumerate() {
                    // Stage 2b-2b: the claim face accepts a plain
                    // identifier argument AND a verified pure-passthrough
                    // chain (`f(id(a))`, `f(id(id(a)))`) — the chain
                    // resolves to its underlying identifier, the claim
                    // records against the base's effective sites, and the
                    // (call, pos) marker tells the Checker the face was
                    // chain-verified
                    let arg_ident: Option<String> = match a {
                        Expr::Identifier { name, .. } => Some(name.clone()),
                        _ => {
                            let chain = self.passthrough_chain_of(a);
                            if chain.is_some() {
                                self.passthrough_claim_sites.insert((expr.id(), i));
                            }
                            chain.map(|(base, _)| base)
                        }
                    };
                    if let Some(arg_ident) = arg_ident {
                        let n: &str = arg_ident.as_str();
                        if ghost_params
                            .as_ref()
                            .is_some_and(|s| params.get(i).is_some_and(|p| s.contains(p)))
                        {
                            let arg_aliases: BTreeSet<usize> = self
                                .walk
                                .resolve_binding(n)
                                .map(|(_, b)| {
                                    let mut s: BTreeSet<usize> =
                                        b.shape.aliases.iter().copied().collect();
                                    s.extend(b.passthrough_sites.iter().copied());
                                    s.retain(|site| !is_root(site));
                                    s
                                })
                                .unwrap_or_default();
                            let p_name = params.get(i).cloned().unwrap_or_default();
                            let g = self.param_cell_ghost(fn_ptr, &p_name);
                            // the extension never adds the ghost to its own
                            // bases: on a self-recursive edge the passed
                            // argument IS the stored param, so its aliases
                            // contain the callee's param-cell ghost — adding
                            // it would make the bases graph cyclic and the
                            // next fixpoint pass loop `ghost_row_elem`
                            // forever (the §2d stack overflow). The self-base
                            // is a tautology anyway (elem(g) contributes
                            // elem(g) to itself), so skipping it drops no
                            // fact; every other alias still extends.
                            self.lattice
                                .ghost_mints
                                .entry(g)
                                .or_insert(GhostMint {
                                    bases: BTreeSet::new(),
                                    key: None,
                                })
                                .bases
                                .extend(arg_aliases.iter().copied().filter(|&s| s != g));
                        }
                        let moves_it = moved_params
                            .as_ref()
                            .is_some_and(|m| params.get(i).is_some_and(|p| m.contains(p)));
                        if moves_it {
                            let cur = self
                                .fn_walk
                                .last()
                                .map(|(fp, ps)| (*fp, ps.iter().any(|p| p == n)));
                            if let Some((cur_fn, is_param)) = cur
                                && is_param
                            {
                                self.fn_moved_params
                                    .entry(cur_fn)
                                    .or_default()
                                    .insert(n.to_string());
                            }
                            if let Ok((_, bind)) = self.resolve(n)
                                && bind.aliases.contains(&BOUNDARY_ROOT)
                            {
                                let p = params.get(i).cloned().unwrap_or_default();
                                return Err(ShapeError(Diagnostic::lifetime(format!(
                                    "'{name}' moves its parameter '{p}' \
                                     into another table or binding — the pinned table \
                                     '{n}' may not be passed to it (the host owns the \
                                     boundary header)"
                                ))));
                            }
                        }
                        // Card 3b: the narrowed escape set propagates the
                        // same way the broad move set does — a caller
                        // passing its own param (or a local aliasing it)
                        // into a position the callee genuinely escapes
                        // escapes through the caller too.
                        let escapes_it = escape_params
                            .as_ref()
                            .is_some_and(|m| params.get(i).is_some_and(|p| m.contains(p)));
                        if escapes_it {
                            self.record_escape_names([n]);
                        }
                        let displaced_keys = displaced_params
                            .as_ref()
                            .and_then(|m| params.get(i).and_then(|p| m.get(p)));
                        let mut claim_keys: BTreeSet<Option<i64>> = BTreeSet::new();
                        if let Some(keys) = displaced_keys {
                            claim_keys.extend(keys.iter().copied());
                        }
                        if let Some(keys) = may_displace_params
                            .as_ref()
                            .and_then(|m| params.get(i).and_then(|p| m.get(p)))
                        {
                            claim_keys.extend(keys.iter().copied());
                        }
                        if !claim_keys.is_empty()
                            && let Ok((_, arg_bind_full)) = self.walk.resolve_binding(n)
                        {
                            // the claim reads the argument's EFFECTIVE
                            // sites: `aliases ∪ passthrough_sites` — a
                            // let-bound passthrough local (`local x =
                            // id(a); f(x)`) answers through its base
                            let mut arg_bind = arg_bind_full.shape;
                            arg_bind
                                .aliases
                                .extend(arg_bind_full.passthrough_sites.iter().copied());
                            let p_name = params.get(i).cloned().unwrap_or_default();
                            // the shadowed-out registry's backing (F7 P0
                            // Finding 1): keys a captured shadowed binding
                            // borrows are refusal-only — they ride the
                            // borrowed set so the walls fire, and the lift
                            // gate refuses any of them outright
                            let shadowed: BTreeSet<Option<i64>> = self.shadowed_cell_borrower_keys(
                                &arg_bind.aliases,
                                claim_keys.iter().copied(),
                            );
                            for k in &shadowed {
                                self.call_site_shadowed_claims.insert((expr.id(), i, *k));
                            }
                            let borrowed: BTreeSet<Option<i64>> = claim_keys
                                .iter()
                                .copied()
                                .filter(|k| {
                                    !self
                                        .cell_borrowers(&arg_bind.aliases, [*k], Some(n))
                                        .0
                                        .is_empty()
                                        || shadowed.contains(k)
                                })
                                .collect();
                            // the borrower identities behind the claim:
                            // per key, every live binding whose aliases
                            // borrow that key of the argument's table
                            // (F7 Stage 2b-1's caller-borrower plan)
                            for k in &claim_keys {
                                let (keyed, _) =
                                    self.cell_borrowers_keyed(&arg_bind.aliases, [*k], Some(n));
                                self.call_site_key_borrowers
                                    .entry((expr.id(), i, *k))
                                    .or_default()
                                    .extend(keyed);
                            }
                            self.call_site_borrows
                                .entry((fn_ptr, expr.id()))
                                .or_default()
                                .insert(p_name.clone(), borrowed);
                            let mut hits: Vec<(String, Option<i64>, usize)> = Vec::new();
                            for k in &claim_keys {
                                let (_, ks) = self.cell_borrowers(&arg_bind.aliases, [*k], Some(n));
                                for g in ks {
                                    hits.push((p_name.clone(), *k, g));
                                }
                            }
                            // the shadowed registry's ghost hits ride too
                            // (F7 P0 Bug A): the walk-side keep planner
                            // marks a claimed key's borrower ghosts
                            // detached before a displacement spares them —
                            // a shadowed-backed key without its ghost
                            // would detach incompletely
                            for (k, g) in self.shadowed_cell_borrower_hits(
                                &arg_bind.aliases,
                                claim_keys.iter().copied(),
                            ) {
                                hits.push((p_name.clone(), k, g));
                            }
                            self.call_site_borrow_ghosts
                                .entry((fn_ptr, expr.id()))
                                .or_default()
                                .extend(hits);
                        }
                        let mut tr_keys: BTreeSet<Option<i64>> = BTreeSet::new();
                        if let Some(m) = transitive_displace_params.as_ref()
                            && let Some(p) = params.get(i)
                            && let Some(ks) = m.get(p)
                        {
                            tr_keys.extend(ks.iter().copied());
                        }
                        if let Some(m) = transitive_may_displace_params.as_ref()
                            && let Some(p) = params.get(i)
                            && let Some(ks) = m.get(p)
                        {
                            tr_keys.extend(ks.iter().copied());
                        }
                        if !tr_keys.is_empty()
                            && let Ok((_, arg_bind)) = self.resolve(n)
                        {
                            let p_name = params.get(i).cloned().unwrap_or_default();
                            // the shadowed-out registry's backing on the
                            // transitive channel (F7 P0 Finding 1, Bug A):
                            // identical wiring to the direct claim block —
                            // refusal-only keys ride the borrowed set so
                            // `w1_claim_hits` fires the wall through
                            // `transitive_call_site_borrows`, and the
                            // marker records them
                            let tr_shadowed: BTreeSet<Option<i64>> = self
                                .shadowed_cell_borrower_keys(
                                    &arg_bind.aliases,
                                    tr_keys.iter().copied(),
                                );
                            for k in &tr_shadowed {
                                self.call_site_shadowed_claims.insert((expr.id(), i, *k));
                            }
                            let borrowed: BTreeSet<Option<i64>> = tr_keys
                                .iter()
                                .copied()
                                .filter(|k| {
                                    !self
                                        .cell_borrowers(&arg_bind.aliases, [*k], Some(n))
                                        .0
                                        .is_empty()
                                        || tr_shadowed.contains(k)
                                })
                                .collect();
                            for k in &tr_keys {
                                let (keyed, _) =
                                    self.cell_borrowers_keyed(&arg_bind.aliases, [*k], Some(n));
                                self.call_site_key_borrowers
                                    .entry((expr.id(), i, *k))
                                    .or_default()
                                    .extend(keyed);
                            }
                            self.transitive_call_site_borrows
                                .entry((fn_ptr, expr.id()))
                                .or_default()
                                .entry(p_name)
                                .or_default()
                                .extend(borrowed);
                        }
                        if let Some(outer_fn) = self.fn_walk.last().map(|(f, _)| *f)
                            && let Some(roots) = self
                                .fn_passthrough_sites
                                .get(&expr.id())
                                .and_then(|m| m.get(&i))
                                .cloned()
                            && !roots.is_empty()
                        {
                            let own_disp = displaced_keys.cloned().unwrap_or_default();
                            let own_may = may_displace_params
                                .as_ref()
                                .and_then(|m| params.get(i).and_then(|p| m.get(p)))
                                .cloned()
                                .unwrap_or_default();
                            let tr_disp = transitive_displace_params
                                .as_ref()
                                .and_then(|m| params.get(i).and_then(|p| m.get(p)))
                                .cloned()
                                .unwrap_or_default();
                            let tr_may = transitive_may_displace_params
                                .as_ref()
                                .and_then(|m| params.get(i).and_then(|p| m.get(p)))
                                .cloned()
                                .unwrap_or_default();
                            if !(own_disp.is_empty()
                                && own_may.is_empty()
                                && tr_disp.is_empty()
                                && tr_may.is_empty())
                            {
                                let demote = self.walk.arm_depth != 0;
                                let mut disp_into: BTreeSet<Option<i64>> = BTreeSet::new();
                                let mut may_into: BTreeSet<Option<i64>> = own_may;
                                if demote {
                                    may_into.extend(own_disp.iter().copied());
                                    may_into.extend(tr_disp.iter().copied());
                                } else {
                                    disp_into.extend(own_disp.iter().copied());
                                    disp_into.extend(tr_disp.iter().copied());
                                }
                                may_into.extend(tr_may.iter().copied());
                                for param in roots {
                                    if !disp_into.is_empty() {
                                        let set = self
                                            .fn_transitive_displace_params
                                            .entry(outer_fn)
                                            .or_default()
                                            .entry(param.clone())
                                            .or_default();
                                        let before = set.len();
                                        set.extend(disp_into.iter().copied());
                                        if set.len() != before {
                                            self.walk.changed = true;
                                        }
                                    }
                                    if !may_into.is_empty() {
                                        let set = self
                                            .fn_transitive_may_displace_params
                                            .entry(outer_fn)
                                            .or_default()
                                            .entry(param)
                                            .or_default();
                                        let before = set.len();
                                        set.extend(may_into.iter().copied());
                                        if set.len() != before {
                                            self.walk.changed = true;
                                        }
                                    }
                                }
                            }
                        }
                        if ret_params.as_ref().is_some_and(|r| r.contains(&i))
                            && let Ok((_, bind)) = self.resolve(n)
                            && bind.aliases.contains(&BOUNDARY_ROOT)
                        {
                            ret_pinned = true;
                        }
                    }
                    let (arg_ty, sites, arg_lineage) = self.infer_expr(rec, a)?;
                    self.note_nil_escape(sites.iter().copied());
                    if matches!(a, Expr::TableCtor { .. }) {
                        ctor_arg_sites.insert(i, sites.clone());
                    }
                    if let Some(p) = params.get(i)
                        && let Some(stored) = &stored_params
                        && stored.contains(p)
                    {
                        if self.compiled_fns.contains(&fn_ptr)
                            && matches!(arg_ty, Tbl(_))
                            && self.fn_walk.is_empty()
                        {
                            let mut flagged: BTreeSet<usize> = sites
                                .iter()
                                .copied()
                                .filter_map(|s| self.proj_node(s))
                                .collect();
                            if let Expr::TableCtor { .. } = a
                                && let Some(&site) = self.lattice.sites.get(&a.id())
                            {
                                flagged.insert(site);
                            }
                            for s in sites.iter() {
                                if is_ghost(s)
                                    && let Some(&site) = self.lattice.row_ghost_origins.get(s)
                                {
                                    flagged.insert(site);
                                }
                            }
                            flagged.extend(
                                arg_lineage
                                    .keys()
                                    .copied()
                                    .filter_map(|s| self.proj_node(s)),
                            );
                            if flagged.is_empty() {
                                self.ledger.diagnostics.push(Diagnostic::ty(format!(
                                    "the compiled fn '{name}' stores into \
                                     the table argument '{p}' — its mint site \
                                     cannot be flagged for the child-row \
                                     reclamation (pass a locally \
                                     constructed table)"
                                )));
                            } else {
                                for s in flagged {
                                    self.own.contains_tables_forced.insert(s);
                                }
                            }
                        }
                        self.fn_param_sites.extend(
                            sites
                                .iter()
                                .copied()
                                .filter(|s| !is_root(s) && !is_ghost(s)),
                        );
                    }
                    if ret_params.as_ref().is_some_and(|r| r.contains(&i))
                        && !matches!(a, Expr::Identifier { .. })
                    {
                        ret_arg_sites.extend(sites.iter().copied().filter(|s| !is_root(s)));
                        for (origin, val) in &arg_lineage {
                            match ret_lineage.entry(*origin) {
                                std::collections::btree_map::Entry::Vacant(v) => {
                                    v.insert(val.clone());
                                }
                                std::collections::btree_map::Entry::Occupied(mut o) => {
                                    if val.1 > o.get().1 {
                                        o.get_mut().1 = val.1;
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(shape) = self.fn_ret_shapes.get(&fn_ptr).cloned() {
                    let mut aliases = shape.aliases.clone();
                    aliases.extend(ret_arg_sites);
                    if ret_pinned {
                        aliases.insert(BOUNDARY_ROOT);
                    }
                    let mut lineage = shape.lineage.clone();
                    for (origin, (name, d)) in ret_lineage {
                        match lineage.entry(origin) {
                            std::collections::btree_map::Entry::Vacant(v) => {
                                v.insert((name, d));
                            }
                            std::collections::btree_map::Entry::Occupied(mut o) => {
                                if d > o.get().1 {
                                    o.get_mut().1 = d;
                                }
                            }
                        }
                    }
                    let mut fiction_ty: Option<Ty> = None;
                    // Card 3e Family C: the `fn_ret_read_impure` gate is
                    // gone here — a mixed-return callee with at least
                    // one param-read path still mints its fiction ghosts
                    // at the call site, and the caller's death contract
                    // for the call result comes from the per-edge
                    // `ArmSplit` (the call join tag), not from skipping
                    // the mint. `ret_origin.rs` is untouched: the
                    // compiled lane keeps its exact `W_RET_PATHS`
                    // refusals.
                    if let Some(ret_reads) = self.fn_ret_reads.get(&fn_ptr).cloned() {
                        // Card 3d: the reads clone out of `self` so the
                        // mint helper can take `&mut self` (the lattice,
                        // the ghost registries, the aliases and the
                        // lineage all mutate per path)
                        for (p, paths) in &ret_reads {
                            let Some(pos) = params.iter().position(|x| x == p) else {
                                continue;
                            };
                            // Card 3c: the temp-ctor fiction face — a
                            // DYING ctor argument whose rows the return
                            // channel reads out (`g({ b })` against
                            // `return t[0]`). The mint grounds in the
                            // argument's own captured sites — the same
                            // vocabulary as the identifier path, with
                            // one extra gate: a scalar row joins
                            // `fiction_ty` ONLY (no ghost, no lineage —
                            // a scalar result never enters the keeps or
                            // the exit frees), a table row mints the
                            // ghost so the result's binding shows up as
                            // the shell's borrower and the temp planner
                            // spares the row for it.
                            if let Some(Expr::TableCtor { .. }) = args.get(pos) {
                                let Some(arg_sites) = ctor_arg_sites.get(&pos) else {
                                    continue;
                                };
                                let bases: BTreeSet<usize> =
                                    arg_sites.iter().copied().filter(|s| !is_root(s)).collect();
                                if bases.is_empty() || bases.iter().all(is_ghost) {
                                    continue;
                                }
                                for path in paths {
                                    self.mint_ret_read_path_fiction(
                                        expr.id(),
                                        pos,
                                        &bases,
                                        path,
                                        true,
                                        None,
                                        &mut fiction_ty,
                                        &mut aliases,
                                        &mut lineage,
                                    );
                                }
                                continue;
                            }
                            let ret_arg: Option<String> = match args.get(pos) {
                                Some(Expr::Identifier { name, .. }) => Some(name.clone()),
                                Some(a) => {
                                    // Stage 2b-2b: the fiction-read mint
                                    // accepts a pure-passthrough chain
                                    // argument (`r = g(id(a))`) — the
                                    // ghost grounds in the chain-resolved
                                    // base's effective sites
                                    self.passthrough_chain_of(a).map(|(base, _)| base)
                                }
                                None => None,
                            };
                            let Some(n) = ret_arg else {
                                continue;
                            };
                            let Ok((_, arg_bind_full)) = self.walk.resolve_binding(&n) else {
                                continue;
                            };
                            let mut arg_bind = arg_bind_full.shape;
                            arg_bind
                                .aliases
                                .extend(arg_bind_full.passthrough_sites.iter().copied());
                            let bases: BTreeSet<usize> = arg_bind
                                .aliases
                                .iter()
                                .copied()
                                .filter(|s| !is_root(s))
                                .collect();
                            if bases.is_empty() {
                                continue;
                            }
                            // Stage 2b-2b: the fiction mint grounds only
                            // when the bases reach REAL sites. An
                            // all-ghost bases set (a forwarded param's
                            // cell ghost with no birth) has no birth site
                            // to register — the minted ghost would present
                            // the result as a row the lattice cannot see,
                            // and parking it trips the unproven-key wall
                            // ahead of the ret-summary verdict. The
                            // chain's precision is not lost: the
                            // forwarding-propagated read paths re-ground
                            // the mint at the ROOT call, where the bases
                            // are the caller's real sites.
                            if bases.iter().all(is_ghost) {
                                continue;
                            }
                            for path in paths {
                                self.mint_ret_read_path_fiction(
                                    expr.id(),
                                    pos,
                                    &bases,
                                    path,
                                    false,
                                    Some(&n),
                                    &mut fiction_ty,
                                    &mut aliases,
                                    &mut lineage,
                                );
                            }
                        }
                    }
                    // Card 3e Family C: materialize the call site's
                    // return edges — a param-read edge's aliases become
                    // the caller's minted fiction ghost(s) (the callee's
                    // own read never ghosted: its param carries no cell
                    // ghost) and its lineage carries the call's arg
                    // grounding (`arm_defers` reads it: a live-local
                    // arg's origin is still housed by the donor — defer;
                    // a dying temp arg's origin is housed by nobody —
                    // Fire), a fresh edge keeps its raw shape — so
                    // `plan_mixed`'s `Prov::Call` union check matches
                    // the caller's aliases.
                    if let Some(details) = self.fn_ret_edge_detail_map.get(&fn_ptr) {
                        let mut edges: Vec<(NodeId, TableShape)> = Vec::new();
                        for (ret_stmt, edge_shape, reads) in details {
                            // the raw edge's own aliases ride along (a
                            // fresh edge keeps its ctor site; a read edge
                            // whose param carries a cell ghost keeps it)
                            let mut aliases = edge_shape.aliases.clone();
                            let mut edge_lineage = BTreeMap::new();
                            if let Some(reads) = reads {
                                for (p, path) in reads {
                                    if let Some(pos) = params.iter().position(|x| x == p)
                                        && let Some(&g) = self.ret_read_ghosts.get(&(
                                            expr.id(),
                                            pos,
                                            path.clone(),
                                        ))
                                    {
                                        aliases.insert(g);
                                    }
                                }
                                edge_lineage = lineage.clone();
                            }
                            edges.push((
                                *ret_stmt,
                                TableShape {
                                    ty: edge_shape.ty.clone(),
                                    layout: edge_shape.layout,
                                    aliases,
                                    lineage: edge_lineage,
                                },
                            ));
                        }
                        self.call_ret_edge_shapes.insert(expr.id(), edges);
                    }
                    let ty = fiction_ty.unwrap_or_else(|| shape.ty.clone());
                    Ok((ty, aliases, lineage))
                } else {
                    Ok((Pending, BTreeSet::new(), BTreeMap::new()))
                }
            }
        }
    }

    pub(super) fn check_key_threshold(
        &mut self,
        _rec: Gate,
        key: Option<i64>,
        sites: &BTreeSet<usize>,
    ) -> Result<(), ShapeError> {
        if let Some(i) = key {
            if i >= BOUNDS_FAIL_THRESHOLD {
                return Err(ShapeError(Diagnostic::bounds("table index overflow")));
            }
            if i > SPARSE_THRESHOLD {
                for &site in sites {
                    if !is_root(&site) && !is_ghost(&site) {
                        self.layout.verdicts[site] =
                            self.layout.verdicts[site].join(LayoutVerdict::Sparse);
                    }
                }
            }
        }
        Ok(())
    }

    fn binding_key(&self, name: &str) -> Option<BindingKey> {
        self.walk
            .scopes
            .iter()
            .enumerate()
            .rev()
            .find_map(|(depth, s)| {
                s.get(name).and_then(|b| {
                    // DECL_PENDING parity with resolve (mod.rs): a
                    // same-statement pre-bind placeholder is not a value,
                    // so a read inside the RHS keys the binding it
                    // shadows — keying the placeholder itself makes the
                    // own solve tombstone the shadow's cell, and the
                    // real bind erases the tombstone before exit (the
                    // q11b shadow-park face)
                    if b.shape.aliases.contains(&DECL_PENDING) {
                        return None;
                    }
                    Some(BindingKey {
                        depth,
                        name: name.into(),
                        generation: b.binding_gen,
                    })
                })
            })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn detect_fill_loop(
        &mut self,
        rec: Gate,
        while_stmt: NodeId,
        guard: &str,
        guard_key: &BindingKey,
        loop_scopes: &[Scope],
        condition: &Expr,
        body: &[Stmt],
    ) {
        let view = scope_view(loop_scopes);
        let Some((_, bound)) = extract_guard(condition) else {
            return;
        };
        if has_early_exit(body) {
            return;
        }
        if body_has_call(body) {
            return;
        }
        if !guard_provably_nonneg(&self.holds.num_assigns, guard_key) {
            return;
        }
        if !guard_only_ascends(&self.holds.num_assigns, body, guard, &view) {
            return;
        }

        let mutated = self.collect_mutated_names(rec, body);
        let stored = collect_index_assign_bases(body);
        if idents_of(bound)
            .iter()
            .any(|v| mutated.contains(v) || stored.contains(v))
        {
            return;
        }

        let mut fills = BTreeSet::new();
        let mut nested_fills = BTreeSet::new();

        fn collect_fills(
            stmts: &[Stmt],
            guard: &str,
            index_base: i64,
            mutated: &BTreeSet<String>,
            fills: &mut BTreeSet<String>,
            nested_fills: &mut BTreeSet<String>,
        ) {
            for stmt in stmts {
                if let Stmt::IndexAssign { obj, key, .. } = stmt
                    && guard_key_shape(key, guard, index_base).is_some()
                    && let Some(table_name) = get_base_identifier(obj)
                    && !mutated.contains(table_name)
                {
                    match obj {
                        Expr::Identifier { .. } => {
                            fills.insert(table_name.clone());
                        }
                        Expr::Index { .. } => {
                            nested_fills.insert(table_name.clone());
                        }
                        _ => {}
                    }
                }
                match stmt {
                    Stmt::While { body, .. } | Stmt::Do { body, .. } => {
                        collect_fills(body, guard, index_base, mutated, fills, nested_fills)
                    }
                    Stmt::If {
                        then_body,
                        else_body,
                        ..
                    } => {
                        collect_fills(then_body, guard, index_base, mutated, fills, nested_fills);
                        collect_fills(else_body, guard, index_base, mutated, fills, nested_fills);
                    }
                    Stmt::LocalDecl { .. }
                    | Stmt::IndexAssign { .. }
                    | Stmt::Assignment { .. }
                    | Stmt::Print { .. }
                    | Stmt::Expr { .. }
                    | Stmt::Return { .. }
                    | Stmt::Break { .. } => {}
                }
            }
        }

        collect_fills(
            body,
            guard,
            self.surface.index_base(),
            &mutated,
            &mut fills,
            &mut nested_fills,
        );

        if fills.is_empty() && nested_fills.is_empty() {
            return;
        }
        let dense_bases: Vec<String> = fills.iter().chain(nested_fills.iter()).cloned().collect();

        let depth = loop_scopes.len();
        let mut base_sites: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        let mut base_keys: BTreeMap<String, BindingKey> = BTreeMap::new();
        for table_name in dense_bases {
            if let Some(key) = view.get(&table_name) {
                base_keys.insert(table_name.clone(), key.clone());
            }
            let site_ids: BTreeSet<usize> = loop_scopes
                .iter()
                .rev()
                .find_map(|s| s.get(&table_name))
                .map(|b| b.shape.aliases.clone())
                .unwrap_or_default();

            if site_ids.is_empty() || !site_ids.iter().all(|s| !is_root(s) && !is_ghost(s)) {
                continue;
            }
            for &site in &site_ids {
                if self.layout.verdicts[site] == LayoutVerdict::Growing {
                    self.layout.verdicts[site] = LayoutVerdict::Dense;
                }
            }

            self.layout
                .name_dense
                .insert((table_name.clone(), depth), true);
            base_sites.insert(table_name, site_ids);
        }

        let depth = loop_scopes.len();
        let dense_here = |name: &str| {
            self.layout
                .name_dense
                .get(&(name.to_string(), depth))
                .copied()
                .unwrap_or(false)
        };
        let tbl_of_tbl = |name: &str| {
            loop_scopes
                .iter()
                .rev()
                .find_map(|s| s.get(name))
                .is_some_and(
                    |bind| matches!(bind.shape.ty, Tbl(ref inner) if matches!(**inner, Tbl(_))),
                )
        };
        let all_real_sites = |name: &str| {
            loop_scopes
                .iter()
                .rev()
                .find_map(|s| s.get(name))
                .is_some_and(|b| {
                    !b.shape.aliases.is_empty()
                        && b.shape.aliases.iter().all(|s| !is_root(s) && !is_ghost(s))
                })
        };
        let pre_header: Vec<PlanBase> = fills
            .iter()
            .filter_map(|n| {
                let key = base_keys.get(n)?;
                if !dense_here(n) {
                    return None;
                }
                Some(PlanBase {
                    key: key.clone(),
                    sites: base_sites.get(n).cloned().unwrap_or_default(),
                })
            })
            .collect();
        let mut nested: Vec<BindingKey> = pre_header
            .iter()
            .filter(|pb| tbl_of_tbl(&pb.key.name))
            .map(|pb| pb.key.clone())
            .collect();
        nested.extend(
            nested_fills
                .iter()
                .filter_map(|n| {
                    let key = base_keys.get(n)?;
                    if !tbl_of_tbl(&key.name) || !all_real_sites(n) {
                        return None;
                    }
                    Some(key.clone())
                })
                .collect::<Vec<_>>(),
        );
        if !pre_header.is_empty() || !nested_fills.is_empty() {
            self.layout.reserve_plans.insert(
                while_stmt,
                ReservePlan {
                    pre_header,
                    pre_satisfied: BTreeSet::new(),
                    nested,
                    guard_key: guard_key.clone(),
                    ctor_reserves: BTreeSet::new(),
                    key_offset: None,
                },
            );
        }
    }

    pub(super) fn collect_mutated_names(&self, _rec: Gate, stmts: &[Stmt]) -> BTreeSet<String> {
        struct Mutated {
            out: BTreeSet<String>,
        }
        impl crate::visit::Visitor for Mutated {
            type Break = std::convert::Infallible;
            fn visit_assignment(
                &mut self,
                name: &str,
                expr: &Expr,
                _loc: crate::ast::Loc,
                _id: NodeId,
            ) -> Result<(), Self::Break> {
                self.out.insert(name.to_string());
                let _ = crate::visit::walk_expr(self, expr);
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
        let mut v = Mutated {
            out: BTreeSet::new(),
        };
        let _ = crate::visit::walk_stmts(&mut v, stmts);
        v.out
    }
}

struct IdentsOf {
    out: BTreeSet<String>,
}

impl crate::visit::Visitor for IdentsOf {
    type Break = std::convert::Infallible;

    fn visit_identifier(&mut self, name: &str, _id: NodeId) -> Result<(), Self::Break> {
        self.out.insert(name.to_string());
        Ok(())
    }

    fn visit_field(&mut self, _obj: &Expr, _name: &str, _id: NodeId) -> Result<(), Self::Break> {
        Ok(())
    }
}

fn idents_of(expr: &Expr) -> BTreeSet<String> {
    let mut v = IdentsOf {
        out: BTreeSet::new(),
    };
    let _ = crate::visit::walk_expr(&mut v, expr);
    v.out
}

struct IndexAssignBases {
    out: BTreeSet<String>,
}

impl crate::visit::Visitor for IndexAssignBases {
    type Break = std::convert::Infallible;

    fn visit_index_assign(
        &mut self,
        obj: &Expr,
        key: &Expr,
        value: &Expr,
        _loc: crate::ast::Loc,
        _id: NodeId,
    ) -> Result<(), Self::Break> {
        if let Some(base) = get_base_identifier(obj) {
            self.out.insert(base.clone());
        }
        let _ = crate::visit::walk_expr(self, obj);
        let _ = crate::visit::walk_expr(self, key);
        let _ = crate::visit::walk_expr(self, value);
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

fn collect_index_assign_bases(stmts: &[Stmt]) -> BTreeSet<String> {
    let mut v = IndexAssignBases {
        out: BTreeSet::new(),
    };
    let _ = crate::visit::walk_stmts(&mut v, stmts);
    v.out
}

struct HasCall(bool);

impl crate::visit::Visitor for HasCall {
    type Break = std::convert::Infallible;

    fn visit_call(&mut self, callee: &Expr, args: &[Expr], _id: NodeId) -> Result<(), Self::Break> {
        self.0 = true;
        let _ = crate::visit::walk_expr(self, callee);
        for a in args {
            let _ = crate::visit::walk_expr(self, a);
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

pub(super) fn body_has_call(stmts: &[Stmt]) -> bool {
    let mut v = HasCall(false);
    let _ = crate::visit::walk_stmts(&mut v, stmts);
    v.0
}

impl Analyzer {
    /// the effective sites an argument answers through (Stage 2b-2b):
    /// an identifier contributes `aliases ∪ passthrough_sites`, a pure
    /// passthrough call chain contributes its chain-resolved sites,
    /// root-filtered. Anything else resolves to nothing.
    pub(super) fn effective_arg_sites(&self, arg: &Expr) -> Option<BTreeSet<usize>> {
        match arg {
            Expr::Identifier { name, .. } => {
                let (_, bind) = self.walk.resolve_binding(name).ok()?;
                let mut sites: BTreeSet<usize> = bind.shape.aliases.iter().copied().collect();
                sites.extend(bind.passthrough_sites.iter().copied());
                sites.retain(|s| !is_root(s));
                Some(sites)
            }
            call => self.passthrough_chain_of(call).map(|(_, s)| s),
        }
    }

    /// the pure-passthrough chain resolution (F7 Stage 2b-2b):
    /// `id(a)` and `id(id(a))` resolve to the underlying identifier
    /// plus its effective sites. Cycle-safe by construction: every hop
    /// must be a call whose callee passes `pure_passthrough_param`, and
    /// the recursion follows the expression tree downward (bounded by
    /// the AST itself).
    pub(super) fn passthrough_chain_of(&self, arg: &Expr) -> Option<(String, BTreeSet<usize>)> {
        let Expr::Call { callee, args, .. } = arg else {
            return None;
        };
        let Expr::Identifier { name: cname, .. } = callee.as_ref() else {
            return None;
        };
        let fn_ptr = self.resolve_fn(cname)?;
        let i = self.pure_passthrough_param(fn_ptr)?;
        let inner = args.get(i)?;
        match inner {
            Expr::Identifier { name, .. } => {
                let (_, bind) = self.walk.resolve_binding(name).ok()?;
                let mut sites: BTreeSet<usize> = bind.shape.aliases.iter().copied().collect();
                sites.extend(bind.passthrough_sites.iter().copied());
                sites.retain(|s| !is_root(s));
                Some((name.clone(), sites))
            }
            nested => self.passthrough_chain_of(nested),
        }
    }
}
