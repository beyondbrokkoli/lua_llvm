use super::*;
use crate::ast::has_early_exit;
use crate::shape::facts::NilKey;

#[derive(Clone, Debug, PartialEq)]
pub(super) enum NumExpr {
    Lit(i64),
    // Card 47: a variable reference names the BINDING it resolved to
    // at the reference — resolved through the scope stack when the
    // shape was recorded — so a shadow can never speak for the
    // binding it displaced.
    Var(BindingKey),
    Add(Box<NumExpr>, Box<NumExpr>),
    Mul(Box<NumExpr>, Box<NumExpr>),
    Other,
}

// Card 47: the numeric shape of an expr with its variable references
// keyed through the live scopes. A name no scope resolves is Other
// (the keyed reader fails it exactly where the by-name reader's
// missing entry failed it).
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

// Card 47: the binding each visible name resolved to at this point —
// the scope view. The innermost scope wins; the reverse walk makes
// the first hit innermost.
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

// Card 47: the numeric shape of a raw expr with its variable
// references keyed through a pre-built scope view (the loop-point
// binding each visible name resolved to). A name the view does not
// hold is Other.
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

// Card 47: the ascent form-check stays name-shaped (an assignment to
// the guard's NAME anywhere in the body must be the canonical
// increment); the right operand's nonneg proof resolves its variable
// references through the loop-point scope view.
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
        _rec: Gate,
        expr: &Expr,
        out: &mut Vec<(usize, String)>,
    ) -> Result<(), ShapeError> {
        if let Expr::TableCtor { entries, .. } = expr {
            for (_, e) in entries {
                if let Expr::Identifier { name: n, .. } = e {
                    let (d, bind) = self.resolve(n)?;
                    self.record_moved_param(n);
                    self.check_boundary_pin(&bind, n)?;
                    if matches!(bind.ty, Tbl(_)) && !out.iter().any(|(_, m)| m == n) {
                        out.push((d, n.clone()));
                    }
                } else {
                    self.collect_entry_moves(_rec, e, out)?;
                }
            }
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
                // the ffi/async surfaces take tables too — an unescaped
                // table here would prove absence past an FFI boundary
                self.note_nil_escape(asites.iter().copied());
            }
            if module && name == "new" {
                for a in args {
                    let (_, asites, _) = self.infer_expr(rec, a)?;
                    self.note_nil_escape(asites.iter().copied());
                }
                if let Some(&site) = self.lattice.sites.get(&call_id) {
                    // Card 13d polish (the Gemini pass, 12-07): the mint
                    // zero-initializes its memory — C semantics — so every
                    // cell holds a zero from birth and none is ever
                    // absent. The Absent fact must never ride a mint site:
                    // `local t = ffi.new("int[8]")` leaves slot 2 unwritten
                    // and unescaped, which would prove absence over a cell
                    // that holds 0 (print would say nil, the fold would
                    // answer false about a zero). The mint escapes here, at
                    // the only place the walk mints one — every other
                    // escape surface already covers the table-shaped
                    // allocations.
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
                // the ffi/async surfaces take tables too — an unescaped
                // table here would prove absence past an FFI boundary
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
                // the ffi/async surfaces take tables too — an unescaped
                // table here would prove absence past an FFI boundary
                self.note_nil_escape(asites.iter().copied());
            }
            return Ok((Pending, BTreeSet::new(), BTreeMap::new()));
        }
        Err(ShapeError(Diagnostic::scope(format!(
            "'{base}' is not the ffi module, a loaded library, or the async \
             module — '.' is the module surfaces', tables use '[]'"
        ))))
    }

    fn refuse_displaced_arg(
        &self,
        rec: Gate,
        callee: &str,
        param: &str,
        arg: &str,
        keys: &BTreeSet<Option<i64>>,
        fn_ptr: NodeId,
    ) -> Result<(), ShapeError> {
        if !rec.on() {
            return Ok(());
        }
        let Ok((_, bind)) = self.resolve(arg) else {
            return Ok(());
        };
        for k in keys {
            if self
                .fn_keeps_displace
                .contains(&(fn_ptr, param.to_string(), *k))
            {
                continue;
            }
            let (borrowers, _) = self.cell_borrowers(&bind.aliases, [*k], Some(arg));
            let Some(b) = borrowers.first() else {
                continue;
            };
            return Err(ShapeError(Diagnostic::lifetime(format!(
                "'{callee}' displaces its parameter '{param}' — the row read into '{b}' is \
                 housed in the record passed to it and the callee cannot spare it"
            ))));
        }
        Ok(())
    }

    fn refuse_displaced_upval(
        &self,
        rec: Gate,
        fn_ptr: NodeId,
        callee: &str,
        upval: &str,
        keys: &BTreeSet<Option<i64>>,
    ) -> Result<(), ShapeError> {
        if !rec.on() {
            return Ok(());
        }
        let claimed = self
            .fn_capture_depths
            .get(&fn_ptr)
            .and_then(|m| m.get(upval))
            .and_then(|d| self.walk.scopes.get(*d))
            .and_then(|s| s.get(upval))
            .map(|b| b.shape.clone());
        let Some(shape) = claimed else {
            return Ok(());
        };
        for k in keys {
            if self
                .fn_keeps_displace
                .contains(&(fn_ptr, upval.to_string(), *k))
            {
                continue;
            }
            let (borrowers, _) = self.cell_borrowers(&shape.aliases, [*k], Some(upval));
            let Some(b) = borrowers.first() else {
                continue;
            };
            return Err(ShapeError(Diagnostic::lifetime(format!(
                "'{callee}' displaces cells of '{upval}' — the row read into '{b}' is \
                 housed there and the callee cannot spare it"
            ))));
        }
        Ok(())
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
        if !matches!(t, Tbl(_)) {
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
        // Card 13d polish (the Gemini pass, 12-07): the base must be
        // a name. The grammar lets any postfix expression index — the
        // parser's primary accepts a table constructor, so
        // `({ side() })[2]` parses and carries a real site — and a
        // non-name base lowers with effects the Absent consume would
        // drop: the lowerer's early return mints load_any_nil without
        // touching obj, and the constructor's entries (side()'s call)
        // would never run. A name lowers as a register read,
        // effect-free; every other Tbl-typed base either carries no
        // resolvable sites (a call's return escapes them at the return,
        // a stored table escapes at the store, a row fails the Tbl
        // filter below) or is the constructor itself, so the exclusion
        // costs no proof the walk could actually make.
        // The Field consume micro-card (D1 exit criterion 3, closed —
        // A1-nil-design.md, retired off-repo 12-11)
        // widened the consume to dot reads — the checker's Field arm
        // types the proven-absent read Any and the lowerer's Field arm
        // mints load_any_nil — so the old second exclusion (only
        // bracket reads record) is gone: a dot read records alongside
        // a bracket read and the universe stays equal to the consume.
        // A closure-field read never reaches here (the walk's base for
        // a closure value is not Tbl, the early return above), and the
        // field's name lands in the Str lane — the same lane the ctor's
        // string entries and the `a.y = v` desugar write, so a written
        // field never proves absent.
        if self.nil_gate()
            && matches!(obj, Expr::Identifier { .. })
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
        // Card 9 (S15): a bracket read through the param's cell yields
        // the cell's CONTENT — the record's elem face (a row). The cell
        // ghost's mint carries the record's own sites, so the face is
        // their elem join; ghost_row_elem would answer one layer down
        // (the record's inner), which is the type of a read through the
        // ROW the cell holds, not of the row itself.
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
        // Card 9 (S15): a read through a stored param mints a borrower
        // ghost chained to the param's cell ghost — unless a call-site
        // claim already covers (param, key): a caller-side borrower
        // exists for the cell, the call-site machinery owns the row's
        // release (the slot keep's hits), and a second borrower's
        // release would free the row under it.
        // Card 10 (S16): the gate rides param_cell_of, so the alias
        // route (a read through an alias of the stored param) is gated
        // exactly like the direct read.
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
                    g
                }
            };
            let bases: BTreeSet<usize> = sites.iter().copied().filter(|s| !is_root(s)).collect();
            self.lattice.ghost_mints.insert(
                ghost,
                GhostMint {
                    bases,
                    key: const_key.clone(),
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
                    // the entry's table now lives inside this row — every
                    // absence proof on it dies (Card 13c). Unconditional:
                    // an entry can carry sites while its type is still
                    // Pending/Unknown, and a skipped escape is a missed kill.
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
                                    self.lattice.housed_ghosts.insert(g);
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
                // Card 48: the walk's own resolution, recorded — the
                // lane's frames and the checker's mint_caps read this
                // instead of re-deriving scope identity. The record is
                // the walk's answer at this very reference, so a
                // shadow's store never answers for the binding it
                // displaced.
                if let Some(key) = self.binding_key(name) {
                    self.holds.ref_keys.insert(*id, key.clone());
                    self.holds.stmt_refs.insert(*id, key);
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
                        // Tier 3a: a bracket read under a numeric pair
                        // is a trap candidate — the runtime arbitrates
                        // its presence at the guarded load (the trap
                        // fires exactly where the plain get
                        // zero-fills, so no present cell ever traps).
                        // Equality stays out: it is the nil-probe
                        // row, not the trap row. Gate only: the
                        // --nil=zero escape hatch keeps the zero-render
                        // law untouched (the default surface records —
                        // --nil=minimal, D1's flip).
                        if self.nil_gate() {
                            for e in [left, right] {
                                if matches!(**e, Expr::Index { .. }) {
                                    self.reads.trap_read_candidates.insert(e.id());
                                }
                            }
                        }
                    }
                    BinOp::Equal | BinOp::NotEqual => {
                        self.pin_scalar_pair(rec, left, &lt, right, &rt);
                        // Tier 3b-i: a bracket read beside the nil literal
                        // is a probe candidate — the comparison needs a
                        // PRESENCE answer from the runtime, not the cell's
                        // value (A1 F2, the unboxed faces: no value test
                        // for nil there; Card 25 narrows F2 — the Any
                        // face's stored nil carries the NaN64 tag and the
                        // lowerer's diamond inspects it, this record is
                        // unchanged). The
                        // evaluation subtracts nil_reads: a proven-absent
                        // operand folds at the checker (13d extended —
                        // absent == nil is true), so its entry would
                        // collide with the fold ruling. Field stays out:
                        // the str lane's key-lane check eats a dot read;
                        // an absent dot read folds through nil_reads
                        // alone. Gate only: the --nil=zero escape hatch
                        // keeps the release-only nil-literal law
                        // untouched (the default surface opens it for
                        // the probe's union — --nil=minimal, D1's flip).
                        if self.nil_gate() {
                            for (e, other) in [(left, right), (right, left)] {
                                if matches!(**e, Expr::Index { .. })
                                    && matches!(**other, Expr::Nil { .. })
                                {
                                    self.reads.probe_read_candidates.insert(e.id());
                                }
                            }
                        }
                        // Tier 3b: the guarded value's eq-scalar face —
                        // a bracket read beside a NON-READ scalar-or-table
                        // under == / ~= is a guarded-eq candidate: the
                        // comparison consumes the read's VALUE, so the
                        // zero-fill miss would answer the comparison (0 ==
                        // 0's true where the Luas answer nil == 0's false).
                        // The sibling gate is the soundness law: the
                        // diamond's absent path bakes "nil OP sibling",
                        // which is a constant only when the sibling is
                        // never nil at runtime — a pinned scalar or a
                        // table value; an Any/Unknown/Pending sibling can
                        // BE nil (nil == nil is true where the diamond
                        // would bake false), so it keeps the plain path.
                        // The Nil sibling is the probe's record above
                        // (byte-identical); an Index or Field sibling is a
                        // READ whose own zero-fill would poison the
                        // comparison — the 2-probe tree is Card 21's own
                        // record below (the fold's read-sibling residual
                        // closed there). Field stays out
                        // everywhere (the str lane). Gate only: the
                        // --nil=zero escape hatch keeps the zero-render
                        // law untouched (the default surface records —
                        // --nil=minimal, D1's flip).
                        if self.nil_gate() {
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
                        }
                        // Tier 3b (Card 21): the two-probe comparison —
                        // BOTH operands bracket reads. The comparison
                        // consumes BOTH reads' presences (and, both
                        // present, both values): the plain path's
                        // zero-fill misses would answer it (0 == 0's
                        // true where the Luas answer nil == 0's false —
                        // measured live on both lanes before the card).
                        // The evaluation consults nil_reads: both
                        // operands proven absent stays out (the 13d
                        // fold's own arm — nil == nil is true, a
                        // constant); the both-Indeterminate tree and the
                        // mixed reduction (exactly one absent — the
                        // absent side IS the nil value, 13d's law) are
                        // the card's shapes. Field stays out (the str
                        // lane). Gate only: the --nil=zero escape hatch
                        // keeps the zero-render law untouched (the
                        // default surface records — --nil=minimal,
                        // D1's flip).
                        if self.nil_gate()
                            && matches!(**left, Expr::Index { .. })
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
                        // Tier 3b-iv: the trap's unary face — a bracket
                        // read under unary negation is a trap
                        // candidate: -t[j] is arithmetic on the read,
                        // the crash consumer class the numeric pairs
                        // own (the runtime's NIL_ARITH wording is
                        // already Lua-exact for -nil). The record keys
                        // on the read's own node id — the evaluation
                        // subtracts nil_reads (a proven-absent operand
                        // types Any and refuses at the checker) and the
                        // lowerer's Index arm consumes trap_reads
                        // regardless of which consumer recorded the
                        // node. Only the direct operand records:
                        // -f(t[j]) is a Call, not an Index — f(nil) is
                        // legal Lua that may return a number without
                        // arithmetic on its arg. Field stays out
                        // everywhere (the str lane). Gate only: the
                        // --nil=zero escape hatch keeps the zero-render
                        // law untouched (the default surface records —
                        // --nil=minimal, D1's flip).
                        if self.nil_gate() && matches!(**expr, Expr::Index { .. }) {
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
                    for a in args {
                        let (_, asites, _) = self.infer_expr(rec, a)?;
                        // unconditional: scalar args carry no sites, and a
                        // Pending-typed arg with sites is still an escape
                        self.note_nil_escape(asites.iter().copied());
                        self.check_uses(rec, a)?;
                    }
                    return Ok((Pending, BTreeSet::new(), BTreeMap::new()));
                };
                let params = self.fn_params.get(&fn_ptr).cloned().unwrap_or_default();
                let stored_params = self.fn_store_params.get(&fn_ptr).cloned();
                let moved_params = self.fn_moved_params.get(&fn_ptr).cloned();
                let displaced_params = self.fn_displace_params.get(&fn_ptr).cloned();
                let may_displace_params = self.fn_may_displace_params.get(&fn_ptr).cloned();
                let ret_params = self.fn_ret_params.get(&fn_ptr).cloned();
                let mut ret_pinned = false;
                let mut ret_arg_sites: BTreeSet<usize> = BTreeSet::new();
                let mut ret_lineage: RowLineage = BTreeMap::new();
                if displaced_params.is_some() || may_displace_params.is_some() {
                    self.call_site_borrows
                        .entry((fn_ptr, expr.id()))
                        .or_default();
                    if self.fn_walk.is_empty() && self.loop_scope_entries.is_empty() {
                        self.call_site_once.insert((fn_ptr, expr.id()));
                    }
                }
                // the claim's upvalue set: the recorded displacing
                // upvals plus the may-displace ones (arm-gated stores).
                // Both form claims; only the recorded set is ever
                // refused on.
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
                        let claimed = self
                            .fn_capture_depths
                            .get(&fn_ptr)
                            .and_then(|m| m.get(u))
                            .and_then(|d| self.walk.scopes.get(*d))
                            .and_then(|s| s.get(u))
                            .map(|b| b.shape.clone());
                        let Some(shape) = claimed else {
                            continue;
                        };
                        let borrowed: BTreeSet<Option<i64>> = keys
                            .iter()
                            .copied()
                            .filter(|k| {
                                !self
                                    .cell_borrowers(&shape.aliases, [*k], Some(u))
                                    .0
                                    .is_empty()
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
                        self.call_site_borrow_ghosts
                            .entry((fn_ptr, expr.id()))
                            .or_default()
                            .extend(hits);
                    }
                }
                for (i, a) in args.iter().enumerate() {
                    if let Expr::Identifier { name: n, .. } = a {
                        // Card 9 (S15): the param's cell ghost borrows the
                        // argument's aliases — the ret-read fiction's twin.
                        // The callee's reads through the param chain their
                        // borrower ghosts through this base, so the row's
                        // walk type is the record's elem face and the root
                        // keep path matches the callee's own borrowers.
                        if stored_params
                            .as_ref()
                            .is_some_and(|s| params.get(i).is_some_and(|p| s.contains(p)))
                        {
                            let arg_aliases: BTreeSet<usize> = self
                                .resolve(n)
                                .map(|(_, b)| {
                                    b.aliases.iter().copied().filter(|s| !is_root(s)).collect()
                                })
                                .unwrap_or_default();
                            let p_name = params.get(i).cloned().unwrap_or_default();
                            let g = self.param_cell_ghost(fn_ptr, &p_name);
                            self.lattice
                                .ghost_mints
                                .entry(g)
                                .or_insert(GhostMint {
                                    bases: BTreeSet::new(),
                                    key: None,
                                })
                                .bases
                                .extend(arg_aliases);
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
                                    .insert(n.clone());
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
                        // the claim's key set for this param: the
                        // recorded displaced keys plus the may-displace
                        // ones (arm-gated stores). Both form the claim
                        // the slot keep consumes; only the recorded set
                        // is ever refused on.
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
                            && let Ok((_, arg_bind)) = self.resolve(n)
                        {
                            let p_name = params.get(i).cloned().unwrap_or_default();
                            let borrowed: BTreeSet<Option<i64>> = claim_keys
                                .iter()
                                .copied()
                                .filter(|k| {
                                    !self
                                        .cell_borrowers(&arg_bind.aliases, [*k], Some(n))
                                        .0
                                        .is_empty()
                                })
                                .collect();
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
                            self.call_site_borrow_ghosts
                                .entry((fn_ptr, expr.id()))
                                .or_default()
                                .extend(hits);
                        }
                        if let Some(keys) = displaced_keys {
                            self.refuse_displaced_arg(
                                rec,
                                name,
                                params.get(i).map(|p| p.as_str()).unwrap_or(""),
                                n,
                                keys,
                                fn_ptr,
                            )?;
                        }
                        if ret_params.as_ref().is_some_and(|r| r.contains(&i))
                            && let Ok((_, bind)) = self.resolve(n)
                            && bind.aliases.contains(&BOUNDARY_ROOT)
                        {
                            ret_pinned = true;
                        }
                    }
                    let (_, sites, arg_lineage) = self.infer_expr(rec, a)?;
                    // unconditional, as in the fallback loop above
                    self.note_nil_escape(sites.iter().copied());
                    if let Some(p) = params.get(i)
                        && let Some(stored) = &stored_params
                        && stored.contains(p)
                    {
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
                if let Some(upvals) = self.fn_displace_upvals.get(&fn_ptr) {
                    for (u, keys) in upvals {
                        self.refuse_displaced_upval(rec, fn_ptr, name, u, keys)?;
                    }
                }
                if let Some(shape) = self.fn_ret_shapes.get(&fn_ptr) {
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
                    if let Some(ret_reads) = self.fn_ret_reads.get(&fn_ptr)
                        && !self.fn_ret_read_impure.contains(&fn_ptr)
                    {
                        for (p, keys) in ret_reads {
                            let Some(pos) = params.iter().position(|x| x == p) else {
                                continue;
                            };
                            let Some(Expr::Identifier { name: n, .. }) = args.get(pos) else {
                                continue;
                            };
                            let Ok((_, arg_bind)) = self.resolve(n) else {
                                continue;
                            };
                            let bases: BTreeSet<usize> = arg_bind
                                .aliases
                                .iter()
                                .copied()
                                .filter(|s| !is_root(s))
                                .collect();
                            if bases.is_empty() {
                                continue;
                            }
                            let mut row_ty = Pending;
                            for k in keys {
                                let ghost = match self.ret_read_ghosts.entry((expr.id(), pos, *k)) {
                                    std::collections::btree_map::Entry::Occupied(e) => *e.get(),
                                    std::collections::btree_map::Entry::Vacant(e) => {
                                        let g = self.lattice.row_ghost_next;
                                        self.lattice.row_ghost_next += 1;
                                        e.insert(g);
                                        g
                                    }
                                };
                                self.lattice.ghost_mints.entry(ghost).or_insert_with(|| {
                                    GhostMint {
                                        bases: bases.clone(),
                                        key: k.map(GhostKey::Int),
                                    }
                                });
                                for &s in &bases {
                                    row_ty = join_ty(&row_ty, &self.lattice.site_elem[s]);
                                    self.lattice.needed[s] = true;
                                    lineage.entry(s).or_insert((n.clone(), 1));
                                }
                                if let Some(kk) = k {
                                    let real: Vec<usize> = bases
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
                                aliases.insert(ghost);
                            }
                            fiction_ty = Some(match fiction_ty {
                                None => row_ty,
                                Some(t) => join_ty(&t, &row_ty),
                            });
                        }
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

    // Card 48: the walk's own resolution of a name against the LIVE
    // scope stack — the BindingKey the lowerer's archive would name
    // for the same binding. One authority: the lane's frames and the
    // checker's mint_caps read this answer (the recorded ref_keys /
    // bind_keys) instead of re-deriving scope identity.
    fn binding_key(&self, name: &str) -> Option<BindingKey> {
        self.walk
            .scopes
            .iter()
            .enumerate()
            .rev()
            .find_map(|(depth, s)| {
                s.get(name).map(|b| BindingKey {
                    depth,
                    name: name.into(),
                    generation: b.binding_gen,
                })
            })
    }

    // Card 47: called ONLY from the post-convergence re-derivation —
    // the recorded pass records the candidate loops
    // (`holds.fill_loops`) and this re-runs the full gate set on the
    // CONVERGED per-binding facts, so a plan exists only if the gates
    // hold at the end of the walk (no plan survives a later refusal).
    // `guard_key`/`loop_scopes` are the loop-point resolution
    // recorded at the While arm: the binding the guard named, and
    // the scope stack the loop was walked against.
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

        // Card 47: the resolution reads the RECORDED loop-point
        // scopes, not the walk's end state — a base the program later
        // moves-from (or rebinds) still holds its sites at the loop,
        // and the plan's reserve fires before any of that.
        let depth = loop_scopes.len();
        // Card 45: the plan speaks each base's real allocation sites —
        // the same resolution the Dense flip reads, carried beside the
        // name so every table-subject ledger downstream (the claims,
        // the proofs, the sole-writer count) can key by site.
        // Card 48: beside the sites, the base's BINDING key — the
        // loop-point scope stack's own resolution (`view`), the same
        // authority that named the guard's key. A base the view cannot
        // resolve is not visible at the loop point and dies at the
        // visibility filters below.
        let mut base_sites: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
        let mut base_keys: BTreeMap<String, BindingKey> = BTreeMap::new();
        for table_name in dense_bases {
            if let Some(key) = view.get(&table_name) {
                base_keys.insert(table_name.clone(), key.clone());
            }
            let site_ids: BTreeSet<usize> = loop_scopes
                .iter()
                .rev()
                .filter_map(|s| s.get(&table_name))
                .flat_map(|b| b.shape.aliases.iter().copied())
                .collect();

            // Card 44 (the lead's 12-12 ruling): no local allocation,
            // no claim. A base whose binding resolves no REAL lattice
            // site — a parameter — is dropped from the plan: no
            // reserve, no claim, no seal, no proof; its stores ride
            // the checked lane on every surface, where set_core keeps
            // every answer exact and owns every displacement. (Card
            // 52 re-admits parameter fills under a sound regime, with
            // the bridge's removed-arm count as its input. Verifier:
            // an ffi.new mint resolves a real site — measured, the
            // FFI fill family keeps its lane with no exemption.)
            let real: BTreeSet<usize> = site_ids
                .iter()
                .copied()
                .filter(|s| !is_root(s) && !is_ghost(s))
                .collect();
            if real.is_empty() {
                continue;
            }
            for &site in &real {
                if self.layout.verdicts[site] == LayoutVerdict::Growing {
                    self.layout.verdicts[site] = LayoutVerdict::Dense;
                }
            }

            self.layout
                .name_dense
                .insert((table_name.clone(), depth), true);
            base_sites.insert(table_name, real);
        }

        let depth = loop_scopes.len();
        // Card 48: the visibility filter is the loop-point view
        // lookup itself (`base_keys`) — the same stack, keyed.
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
        // Card 44: the nested route answers to the same law — a param
        // base never enters the plan through it either.
        let has_real_site = |name: &str| {
            loop_scopes
                .iter()
                .rev()
                .filter_map(|s| s.get(name))
                .flat_map(|b| b.shape.aliases.iter().copied())
                .any(|s| !is_root(&s) && !is_ghost(&s))
        };
        let pre_header: Vec<PlanBase> = fills
            .iter()
            .filter_map(|n| {
                // Card 48: the visibility filter IS the view lookup —
                // a base with no loop-point key is not visible at the
                // loop point (the old `visible(n)` predicate asked the
                // same stack by name).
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
                    // Card 44: the nested route answers to the same
                    // law — a param base never enters the plan through
                    // it either (the real-site filter here is
                    // `has_real_site`, the same predicate Card 45's
                    // base_sites loop applied to pre_header bases).
                    let key = base_keys.get(n)?;
                    if !tbl_of_tbl(&key.name) || !has_real_site(n) {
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

fn body_has_call(stmts: &[Stmt]) -> bool {
    let mut v = HasCall(false);
    let _ = crate::visit::walk_stmts(&mut v, stmts);
    v.0
}
