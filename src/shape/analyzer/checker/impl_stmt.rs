use super::super::constraints::UnknownStore;
use super::type_helpers::type_name;
use super::{Checker, ReturnCtx, omni};
use crate::ast::{Expr, NodeId, Stmt};
use crate::diag::Diagnostic;
use crate::shape::facts::InstanceId;
use crate::shape::join_ty;
use crate::shape::ty::Ty;

impl Checker {
    pub(crate) fn check_stmt(
        &mut self,
        lat: &mut UnknownStore,
        stmt: &Stmt,
    ) -> Result<(), Diagnostic> {
        self.cur_stmt = Some(stmt.id());
        self.cur_stmt_line = Some(stmt.loc().line as usize);
        omni::note_stmt(stmt.loc().line as usize);
        if self.frames.is_empty() {
            self.cur_decls.clear();
        }
        match stmt {
            Stmt::LocalDecl { names, exprs, .. } => {
                let mut expr_types = Vec::with_capacity(exprs.len());
                for (name, expr) in names.iter().zip(exprs.iter()) {
                    if let Expr::Function { .. } = expr {
                        let ty = self.bind_function(lat, name, expr, false);
                        self.refuse_shared_compiled_captures(expr.id())?;
                        expr_types.push(ty);
                    } else {
                        self.declare_fn_binding(name, None);
                        let ty = self.check_expr(lat, expr)?;
                        Self::reject_face_extraction(expr, &ty)?;
                        expr_types.push(ty);
                    }
                }
                for name in &names[exprs.len()..] {
                    self.declare_fn_binding(name, None);
                }
                for (i, (name, ty)) in names.iter().zip(expr_types.iter()).enumerate() {
                    let key = self.recorded_key(stmt.id(), name);
                    self.declare_var(lat, name.clone(), ty.clone(), key)?;
                    // Card F6b Stage 2b (the audit hygiene): the DECL
                    // binding's fn home stamps AFTER the declaration's
                    // own supersede-clear — the fresh literal is its
                    // binding's first home, and a stale home from a
                    // redeclared slot died with the clear above.
                    if let Some(Expr::Function { .. }) = exprs.get(i) {
                        self.stamp_original_home(name, exprs[i].id());
                    }
                }
                for ((name, expr), ty) in names.iter().zip(exprs.iter()).zip(expr_types.iter()) {
                    self.track_mint_binding(name, expr);
                    // Card F6a round 2 (Ruling 6): a local initialized
                    // from an env capture's table (or from another
                    // such alias) is itself env-borrowed.
                    self.note_env_borrowed_table(lat, name, expr, ty);
                    // Card F6a hardening (compile-diff S3): the
                    // compiled-call fresh-table tracker.
                    self.track_frame_borrow(name, expr, ty);
                }
                for name in &names[exprs.len()..] {
                    let inst = self
                        .instance_stack
                        .first()
                        .copied()
                        .unwrap_or(InstanceId::ROOT);
                    let node = lat.fresh();
                    let id = match node {
                        Ty::Unknown(id) => id,
                        _ => unreachable!("fresh mints an Unknown node"),
                    };
                    self.bare_sites.insert((stmt.id(), inst, name.clone()), id);
                    let key = self.recorded_key(stmt.id(), name);
                    self.declare_var(lat, name.clone(), Ty::Unknown(id), key)?;
                }
            }
            Stmt::Assignment { name, expr, .. } => {
                if let Expr::Function { .. } = expr {
                    // Card F1: a fn literal REBINDING an existing home
                    // inside an arm/loop keeps the pre-F1 silent drop
                    // (bind_function declares into the arm's frame,
                    // end_scope buries it, the outer name keeps its old
                    // binding) — the card's conditional tried the crisp
                    // Tier-2 refusal and the locked corpus FAILED it
                    // (fn_lexical_dead_branch / fn_lexical_while_false
                    // pin the drop's semantics: the dead-branch closure
                    // never materializes and the old fn answers), so
                    // the refusal waits for F4's deliberate relock.
                    // Card F4 (W4): a STRAIGHT-LINE fn-literal rebind
                    // whose literal captures a block-local routes
                    // through the ENV — the lowerer eager-mints at this
                    // assignment and the calls through the name mount
                    // the env face (the old W4 refusal's escape). The
                    // arm/loop faces keep the silent drop above: the
                    // oversight ruling defers divergent fn joins to
                    // F5/F6.
                    // Card F6b Stage 2a (the W6 lift): an ARM/LOOP
                    // fn-literal rebind over a name whose value is a
                    // closure — a VALUE (a `Closure`/`ClosureSet` flow)
                    // or an FN HOME (the literal's Unknown value node;
                    // the name's FIRST fn home names the fn the old
                    // value resolves to) — takes the fat-closure env
                    // route: the join dispatches indirectly and the
                    // runtime phi selects the taken arm's fn. This is
                    // what keeps the live-branch rebind honest
                    // (`f = fn2` answers 2) AND the dead-arm semantics
                    // exact (the dispatch selects fn1 — the sealed
                    // `fn_lexical_*` pins stay 1/0). The straight-line
                    // rebind (cond_depth == 0) keeps its own route
                    // byte-for-byte, and a name with no prior closure
                    // value or home (the bare-decl nil-path shape) keeps
                    // the silent drop.
                    let prev = self.var_type(lat, name).ok();
                    let ty = self.bind_function(lat, name, expr, true);
                    self.refuse_shared_compiled_captures(expr.id())?;
                    let prev_value = match &prev {
                        Some(t @ (Ty::Closure(_) | Ty::ClosureSet(_))) => Some(t.clone()),
                        _ => {
                            // The fn-HOME flow: the pre-construct fn is
                            // the name's FIRST fn home (the decl-time
                            // binding — immutable across the checker's
                            // passes; the current home is the walk's
                            // pre-registered rebind). A name whose FIRST
                            // fn binding IS this literal (the bare-decl
                            // nil-path shape) is not a rebind — the
                            // silent drop stays. Card F6b Stage 2a
                            // polish (Fix C): the home rides the
                            // binding's coordinate.
                            self.original_homes
                                .get(&self.flow_coord_read(name))
                                .filter(|old| **old != expr.id())
                                .map(|old| Ty::Closure(*old))
                        }
                    };
                    if self.cond_depth > 0
                        && let Some(prev_c) = prev_value
                    {
                        let joined = join_ty(&prev_c, &Ty::Closure(expr.id()));
                        // The DIVERGENT FLOW override: the join's type
                        // rides the checker's own pass-stable map — the
                        // dispatch routing (and every read of the name)
                        // sees the set here, ahead of the frames the
                        // interleave's snapshots restore. Card F6b
                        // Stage 2a polish (Fix C): the write rides the
                        // binding's coordinate.
                        self.divergent_flow_tys
                            .insert(self.flow_coord_read(name), joined.clone());
                        // The fn-HOME flow's witness: the join construct
                        // and the pre-construct fn (the lowerer's join
                        // mints the old fn's fn word on the pre edge).
                        if !matches!(
                            prev.as_ref(),
                            Some(Ty::Closure(_)) | Some(Ty::ClosureSet(_))
                        ) && let Ty::Closure(old) = &prev_c
                            && let Some(&construct) = self.cond_constructs.last()
                        {
                            self.divergent_home_joins
                                .entry((construct, name.to_string()))
                                .or_insert(*old);
                        }
                        self.assign_fn_binding(name, Some(expr.id()));
                        self.env_route_rebinds.insert(stmt.id(), expr.id());
                        // The face rides the rebind: the eager mint and
                        // every call through the name read it from here
                        // on.
                        self.stamp_rebind_env_face(lat, expr.id())?;
                        if let Some(frame) = self
                            .frames
                            .iter_mut()
                            .rev()
                            .find(|f| f.types.contains_key(name))
                        {
                            frame.types.insert(name.clone(), joined);
                        } else if !self.frames.is_empty() {
                            self.top.insert(name.clone(), joined);
                        } else {
                            self.top.remove(name);
                        }
                        return Ok(());
                    }
                    if self.cond_depth == 0
                        && self
                            .ctx
                            .fn_capture_depths
                            .get(&expr.id())
                            .is_some_and(|depths| depths.values().any(|&d| d > 0))
                    {
                        self.env_route_rebinds.insert(stmt.id(), expr.id());
                        // The face rides the rebind: the eager mint and
                        // every call through the name read it from here
                        // on.
                        self.stamp_rebind_env_face(lat, expr.id())?;
                    }
                    if let Some(frame) = self
                        .frames
                        .iter_mut()
                        .rev()
                        .find(|f| f.types.contains_key(name))
                    {
                        frame.types.insert(name.clone(), ty);
                    } else if !self.frames.is_empty() {
                        self.top.insert(name.clone(), ty);
                    } else {
                        self.top.remove(name);
                    }
                    return Ok(());
                }
                self.assign_fn_binding(name, None);
                let expected = self.var_type(lat, name)?;
                let env_hit = self.active_env().is_some_and(|f| f.contains_key(name))
                    || self
                        .env_overrides
                        .last()
                        .is_some_and(|o| o.contains_key(name));
                if matches!(expr, Expr::Nil { .. }) {
                    // Card F6a round 2 (Ruling 6): nil releases the
                    // table — the alias verdict dies with it.
                    self.note_env_borrowed_table(lat, name, expr, &expected);
                    if !matches!(expected, Ty::Tbl(_) | Ty::Unknown(_)) {
                        return Err(Diagnostic::ty(format!(
                            "'nil' releases tables — '{}' is of type {}",
                            name,
                            type_name(&expected)
                        )));
                    }
                    self.hold_entry(name, expected);
                    if let Some(key) = self.binds.get(name) {
                        self.mint_caps.remove(key);
                    }
                    return Ok(());
                }
                let actual = self.check_expr(lat, expr)?;
                // Card F6a round 2 (Ruling 6): the assigned value's
                // provenance decides the alias verdict.
                self.note_env_borrowed_table(lat, name, expr, &actual);
                // Card F6a hardening (compile-diff S3): the
                // compiled-call fresh-table tracker.
                self.track_frame_borrow(name, expr, &actual);
                // Card F4: the Tier-1 assign escape guard is LIFTED —
                // a closure assigned to an outer local from inside an
                // arm/loop carries its env through F4's null-phi joins
                // (the merge collapses the surviving mints onto the
                // join register) and the pre-overwrite reclaims. The
                // narrow residual: a CAPTURED (boxed) carrier has no
                // dominating env register for the join — its box slot
                // rewrites per path and the displaced envs' entries
                // cannot fold — those wait for F5/F6 and keep the
                // verbatim refusal. `fn_captures` is the conservative
                // boxing proxy (any fn capturing the name); every
                // shape it refuses was already refused at baseline, so
                // the lift is drift-free by construction.
                if matches!(lat.resolve(&actual), Ty::Closure(_) | Ty::ClosureSet(_))
                    && let Some(&floor) = self.cond_floors.last()
                    && self.name_is_boxed_capture(name)
                {
                    // The declaring frame: the innermost frame holding
                    // the name's type. A name NO frame holds is
                    // declared outside every pushed frame (root-scope
                    // locals ride `top`/the walk snapshot) — with an
                    // arm floor open it is outer by definition.
                    let target_is_outer =
                        match self.frames.iter().rposition(|f| f.types.contains_key(name)) {
                            Some(idx) => idx < floor,
                            None => true,
                        };
                    if target_is_outer {
                        return Err(Diagnostic::ty(format!(
                            "cannot assign a closure to outer local '{name}' \
                             from inside a conditional arm or loop body \
                             (Tier 2 / F4)"
                        )));
                    }
                }
                Self::reject_face_extraction(expr, &actual)?;
                self.track_mint_binding(name, expr);
                if expected != actual {
                    // Card F6b Stage 2a (the W6 lift): two DIFFERENT
                    // closure values meeting at one name join into the
                    // divergent set — the value phi at the join carries
                    // both and the dispatch selects the runtime target
                    // (the old law refused here). The stored flow type
                    // is the JOIN (`join_ty`'s ClosureSet arms); every
                    // other type keeps the lattice's own law verbatim.
                    // A straight-line overwrite also joins (the fat
                    // value it would need does not exist, so a later
                    // dispatch through it refuses at the lowerer — a
                    // refusal where the old law refused too, never a
                    // new acceptance).
                    let exp_resolved = lat.resolve(&expected);
                    let act_resolved = lat.resolve(&actual);
                    let divergent = matches!(&exp_resolved, Ty::Closure(_) | Ty::ClosureSet(_))
                        && matches!(&act_resolved, Ty::Closure(_) | Ty::ClosureSet(_))
                        && exp_resolved != act_resolved;
                    lat.unify(&expected, &actual)?;
                    let resolved = if divergent {
                        join_ty(&exp_resolved, &act_resolved)
                    } else {
                        lat.resolve(&actual)
                    };
                    self.write_back(name, resolved.clone());
                    // Card F6b Stage 2a: the flow override tracks the
                    // straight-line rebind too — the value replaces the
                    // flow (a later witnessed dispatch then refuses at
                    // the lowerer's fat-value guard, never
                    // misdispatches). Card F6b Stage 2a polish (Fix
                    // C): the update rides the binding's coordinate.
                    if let Some(flow) = self.divergent_flow_tys.get_mut(&self.flow_coord_read(name))
                    {
                        *flow = resolved;
                    }
                }
                if env_hit && let Some(o) = self.env_overrides.last_mut() {
                    o.insert(name.to_string(), lat.resolve(&actual));
                }
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                // Card F6a hardening (compile-diff S3): the
                // compiled-call fresh-table store wall (root-stream
                // class; ungated in the check itself — the wall's own
                // doc below carries the law).
                self.refuse_compiled_call_result_store(obj, key)?;
                let (elem, _obj_desc) = self.check_index_base(lat, obj)?;
                let _key_ty = self.check_index_key(lat, key)?;
                self.check_mint_bounds(obj, key)?;

                let val_ty = self.check_expr(lat, value)?;

                if matches!(lat.resolve(&val_ty), Ty::Closure(_) | Ty::ClosureSet(_)) {
                    return Err(Diagnostic::ty(
                        "a closure value enters only a record's literal \
                         fields — computed cells carry scalars and tables",
                    ));
                }

                if matches!(lat.resolve(&elem), Ty::Any) {
                    match lat.resolve(&val_ty) {
                        Ty::Int | Ty::Flt | Ty::Bool | Ty::Str | Ty::Any | Ty::Unknown(_) => {
                            return Ok(());
                        }
                        Ty::Tbl(_) => {
                            return Err(Diagnostic::ty(
                                "an Any table's cells hold scalars — a table value \
                                 cannot enter a dynamic cell",
                            ));
                        }
                        Ty::Ffi | Ty::FfiLib | Ty::Async => {
                            return Err(Diagnostic::ty(
                                "an Any table's cells hold scalars — the ffi \
                                 surface cannot enter a dynamic cell",
                            ));
                        }
                        Ty::Closure(_) | Ty::ClosureSet(_) => {
                            return Err(Diagnostic::ty(
                                "a closure value enters only a record's literal \
                                 fields — computed cells carry scalars and tables",
                            ));
                        }
                        Ty::Pending | Ty::Conflict => {
                            unreachable!("flow state never rides a resolved checker type")
                        }
                    }
                }

                if matches!(elem, Ty::Tbl(_)) && matches!(val_ty, Ty::Tbl(_)) {
                    let expected_inner = match &elem {
                        Ty::Tbl(inner) => inner.as_ref(),
                        _ => unreachable!(),
                    };
                    let actual_inner = match &val_ty {
                        Ty::Tbl(inner) => inner.as_ref(),
                        _ => unreachable!(),
                    };
                    lat.unify(expected_inner, actual_inner)?;
                } else {
                    lat.unify(&elem, &val_ty)?;
                }
            }
            Stmt::While {
                condition, body, ..
            } => {
                self.check_condition(lat, condition, "while")?;
                self.begin_scope();
                self.cond_floors.push(self.frames.len() - 1);
                self.loop_depth += 1;
                self.cond_depth += 1;
                // Card F6b Stage 2a: the open construct's id — the
                // fn-home flow's divergent-join witness keys it.
                self.cond_constructs.push(stmt.id());
                self.check_block(lat, body);
                self.cond_constructs.pop();
                self.cond_depth -= 1;
                self.loop_depth -= 1;
                self.cond_floors.pop();
                self.end_scope();
            }
            Stmt::Break { .. } => {
                if self.loop_depth == 0 {
                    return Err(Diagnostic::ty("'break' outside of loop"));
                }
            }
            Stmt::If {
                condition,
                then_body,
                else_body,
                ..
            } => {
                self.check_condition(lat, condition, "if")?;
                self.begin_scope();
                self.cond_floors.push(self.frames.len() - 1);
                self.cond_depth += 1;
                // Card F6b Stage 2a: the open construct's id spans both
                // arms (the fn-home flow's witness keys it).
                self.cond_constructs.push(stmt.id());
                self.check_block(lat, then_body);
                self.cond_depth -= 1;
                self.cond_floors.pop();
                self.end_scope();
                self.begin_scope();
                self.cond_floors.push(self.frames.len() - 1);
                self.cond_depth += 1;
                self.check_block(lat, else_body);
                self.cond_depth -= 1;
                self.cond_floors.pop();
                self.cond_constructs.pop();
                self.end_scope();
            }
            Stmt::Do { body, .. } => {
                self.begin_scope();
                self.check_block(lat, body);
                self.end_scope();
            }
            Stmt::Print { exprs, .. } => {
                for e in exprs {
                    let ty = self.check_expr(lat, e)?;
                    if matches!(ty, Ty::Tbl(_)) {
                        return Err(Diagnostic::ty(
                            "cannot print a table — print its cells instead",
                        ));
                    }
                    if matches!(ty, Ty::Closure(_) | Ty::ClosureSet(_)) {
                        return Err(Diagnostic::ty(
                            "cannot print a closure — call it, alias it, or \
                             store it in a record field",
                        ));
                    }
                }
            }
            Stmt::Expr { expr, .. } => {
                if matches!(expr, Expr::Call { .. }) {
                    self.stmt_position_call = true;
                }
                if !self.check_ffi_verb(lat, expr)? {
                    let _ = self.check_expr(lat, expr)?;
                }
                self.stmt_position_call = false;
            }
            Stmt::Return { value, .. } => match self.return_ctxs.last().cloned() {
                Some(ReturnCtx::Boundary) => match value {
                    None | Some(Expr::Nil { .. }) => {}
                    Some(expr) => match self.check_expr(lat, expr)? {
                        Ty::Tbl(_) => {
                            if self.carries_closure(expr) {
                                return Err(Diagnostic::ty(
                                    "a closure cannot cross a module boundary — \
                                     the boundary 'return' marshals flat cells only",
                                ));
                            }
                        }
                        other => {
                            return Err(Diagnostic::ty(format!(
                                "'return' hands a value to the host — \
                                     return a table (or nil for null), got {}",
                                type_name(&other)
                            )));
                        }
                    },
                },
                Some(ReturnCtx::Internal(expected)) => {
                    let expr = match value {
                        Some(expr) if !matches!(expr, Expr::Nil { .. }) => expr,
                        _ => {
                            return Err(Diagnostic::ty(
                                "an internal 'return' carries a value — \
                                     the bare and nil forms belong to the script's host \
                                     boundary",
                            ));
                        }
                    };
                    let actual = self.check_expr(lat, expr)?;
                    // Card F6a (Ruling 6): a compiled fn cannot return
                    // an env-borrowed table — the row's housing is the
                    // callee's env, and the caller would share its
                    // ownership across the frame boundary. The
                    // hardening extends the face to ROW reads: `return
                    // cap[k]` returns a row whose housing is the env's
                    // table (measured: the row double-frees at exit in
                    // the compiled twin).
                    if let Some(cfn) = self.checking_compiled
                        && let Some(base) = self.env_borrowed_source(cfn, expr)
                        && matches!(lat.resolve(&actual), Ty::Tbl(_))
                    {
                        return Err(Diagnostic::ty(format!(
                            "'{base}' is an env-borrowed table — a \
                             compiled fn cannot return it (the caller \
                             would share the callee's env housing; F6b \
                             lifts this)"
                        )));
                    }
                    // Card F4: the Tier-1 return escape guard (the
                    // `!pre_arm_closure_val` predicate) is LIFTED — a
                    // closure returned from inside a conditional
                    // arm/loop carries its env on the return edge, and
                    // with more than one real return edge the edges'
                    // envs fold onto the result phi (the one register
                    // that dominates every path past the call); a
                    // single-edge body's mint already dominates the
                    // exit. Every internal return carries a value
                    // (the R15 gate), so an arm return always implies
                    // a second edge — the fold always covers the
                    // arm-minted faces. A boxed carrier cannot reach
                    // here: its assignment was already refused by the
                    // assign face's captured residual.
                    lat.unify(&expected, &actual)?;
                    // Card F6b Stage 2a (the W6 lift): two DIFFERENT
                    // closure values returning from one body join into
                    // the divergent set — the return edges' phi carries
                    // both and the dispatch selects (the old law
                    // refused here). The return context's type is the
                    // JOIN.
                    let exp_resolved = lat.resolve(&expected);
                    let act_resolved = lat.resolve(&actual);
                    let divergent = matches!(&exp_resolved, Ty::Closure(_) | Ty::ClosureSet(_))
                        && matches!(&act_resolved, Ty::Closure(_) | Ty::ClosureSet(_))
                        && exp_resolved != act_resolved;
                    let resolved = if divergent {
                        join_ty(&exp_resolved, &act_resolved)
                    } else {
                        lat.resolve(&actual)
                    };
                    if let Some(ReturnCtx::Internal(ty)) = self.return_ctxs.last_mut() {
                        *ty = resolved;
                    }
                }
                None => unreachable!("new pushes the root return context"),
            },
        }
        Ok(())
    }

    /// Card F6a hardening (compile-diff S3): the fn-home lookup the
    /// tracker uses, WITHOUT the omni resolution telemetry — the
    /// tracker's bookkeeping must not move the census (the F4 law).
    /// Mirrors resolve_fn_binding's frames / creation-chain / root
    /// tiers silently.
    pub(super) fn compiled_fn_home(&self, name: &str) -> Option<NodeId> {
        let base = self.expansion_frame_bases.last().copied().unwrap_or(0);
        self.frames[base..]
            .iter()
            .rev()
            .find_map(|f| f.fns.get(name).copied())
            .flatten()
            .or_else(|| {
                self.inline_stack.last().and_then(|cur| {
                    self.ctx
                        .fn_def_sites
                        .get(cur)
                        .and_then(|chain| chain.get(name).copied())
                        .flatten()
                })
            })
            .or_else(|| self.root_fns.get(name).copied().flatten())
    }

    /// Card F6a hardening (compile-diff S3): the root-stream tracker
    /// for the compiled-call fresh-table return class. A local bound
    /// to a compiled-marked call's table return rides an ownership
    /// contract the per-instance solve cannot model across the
    /// compiled dispatch (no instance exists for it), so a later
    /// store over a slot that a same-frame local row-borrowed refuses
    /// (the pd_escape class). The bookkeeping is mode-independent;
    /// the wall itself fires only under `--compile=compiled`.
    pub(super) fn track_frame_borrow(&mut self, name: &str, expr: &Expr, ty: &Ty) {
        // The claims a binding drops die with the rebind ONLY on a
        // straight-line path: inside a conditional arm the old value
        // may survive, so the row-borrow claims (and the alias
        // verdicts) stand until the join.
        if self.cond_depth == 0 {
            self.call_result_locals.remove(name);
            self.frame_row_borrows.retain(|_, borrowers| {
                borrowers.remove(name);
                !borrowers.is_empty()
            });
            if !matches!(
                expr,
                Expr::Identifier { .. }
                    | Expr::Call { .. }
                    | Expr::Index { .. }
                    | Expr::Field { .. }
            ) {
                self.compiled_fn_aliases.remove(name);
            }
        }
        match expr {
            Expr::Identifier { name: src, .. } => {
                // A fn-value alias of a compiled-marked fn: the alias's
                // calls are compiled dispatches too. A non-compiled
                // rebind clears the alias verdict on the straight-line
                // path.
                let compiled = self
                    .compiled_fn_home(src)
                    .is_some_and(|ptr| self.ctx.compiled_fns.contains(&ptr))
                    || self.compiled_fn_aliases.contains(src);
                if compiled {
                    self.compiled_fn_aliases.insert(name.to_string());
                } else if self.cond_depth == 0 {
                    self.compiled_fn_aliases.remove(name);
                }
            }
            Expr::Call { callee, .. } => {
                if matches!(ty, Ty::Tbl(_))
                    && let Expr::Identifier { name: cn, .. } = callee.as_ref()
                    && (self
                        .compiled_fn_home(cn)
                        .is_some_and(|ptr| self.ctx.compiled_fns.contains(&ptr))
                        || self.compiled_fn_aliases.contains(cn))
                {
                    self.call_result_locals.insert(name.to_string());
                } else if self.cond_depth == 0 {
                    self.compiled_fn_aliases.remove(name);
                }
            }
            Expr::Index { obj, .. } | Expr::Field { obj, .. } => {
                let kspel = match expr {
                    Expr::Index { key, .. } => Self::store_key_spelling(key),
                    Expr::Field { name: fname, .. } => format!("s:{fname}"),
                    _ => unreachable!("the or-pattern bounds one of these two"),
                };
                if matches!(ty, Ty::Tbl(_))
                    && let Expr::Identifier { name: base, .. } = obj.as_ref()
                    && self.call_result_locals.contains(base)
                {
                    self.frame_row_borrows
                        .entry((base.clone(), kspel))
                        .or_default()
                        .insert(name.to_string());
                }
            }
            _ => {}
        }
    }

    fn store_key_spelling(key: &Expr) -> String {
        match key {
            Expr::Integer { value, .. } => format!("{value}"),
            Expr::String { value, .. } => format!("s:{value}"),
            _ => "?".to_string(),
        }
    }

    /// Card F6a hardening (compile-diff S3): the store-side face of
    /// the compiled-call fresh-table tracker — UNGATED on the surface
    /// mode: under `--compile=auto` a compiled-marked (recursive) fn's
    /// dispatch carries the same hole; the wall reads the tracker's
    /// compiled-call bindings, which only exist where a compiled
    /// dispatch produced them.
    pub(super) fn refuse_compiled_call_result_store(
        &self,
        obj: &Expr,
        key: &Expr,
    ) -> Result<(), Diagnostic> {
        if let Expr::Identifier { name: base, .. } = obj
            && self.call_result_locals.contains(base)
        {
            let kspel = Self::store_key_spelling(key);
            let live = self
                .frame_row_borrows
                .keys()
                .any(|(b, k)| b == base && (*k == kspel || *k == "?" || kspel == "?"));
            if live {
                return Err(Diagnostic::ty(format!(
                    "a compiled call's fresh table '{base}' is stored over \
                     while a local of this frame still borrows the row it \
                     held — the displacement's keep verdict is \
                     per-inline-instance and the compiled dispatch mints \
                     none (F7's interprocedural ownership summaries)"
                )));
            }
        }
        Ok(())
    }

    /// Card F6a hardening (compile-diff S3): the env-borrowed source
    /// of a returned expression — the capture (or env-borrowed alias)
    /// whose housing the returned table/row shares. Direct
    /// identifiers ride the existing law; the ROW-READ face (`return
    /// cap[k]`, `return cap.field`) borrows the env's housing too
    /// (measured: the row double-frees at exit in the compiled twin).
    fn env_borrowed_source(&self, cfn: NodeId, expr: &Expr) -> Option<String> {
        let is_borrowed = |n: &str| {
            self.ctx
                .fn_captures
                .get(&cfn)
                .is_some_and(|caps| caps.contains(n))
                || self
                    .compiled_env_aliases
                    .get(&cfn)
                    .is_some_and(|set| set.contains(n))
        };
        match expr {
            Expr::Identifier { name, .. } => is_borrowed(name).then(|| name.clone()),
            Expr::Index { obj, .. } | Expr::Field { obj, .. } => {
                if let Expr::Identifier { name: base, .. } = obj.as_ref()
                    && is_borrowed(base)
                {
                    Some(base.clone())
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Card F6a round 2 (Ruling 6): record or clear the env-borrowed
    /// table verdict for one body local of the compiled fn being
    /// checked. A local whose value IS an env capture's table —
    /// directly, or through a chain of such locals — shares the
    /// capture's env housing, so returning it must refuse exactly
    /// like returning the capture itself (`local alias = cap_tbl;
    /// return alias` can no longer bypass the guard). Any other
    /// initializer (a fresh ctor, a call result, nil) REPLACES the
    /// verdict — the binding no longer rides the env. The tracking is
    /// name-scoped per fn (the direct-alias law this card charters;
    /// scope-shadowed redeclarations of one name stay beyond it). The
    /// hardening adds the ROW-READ face: `local alias = cap[k]` binds
    /// a row of the env's housing — returning it shares the env's
    /// ownership exactly like the table itself.
    fn note_env_borrowed_table(&mut self, lat: &UnknownStore, name: &str, expr: &Expr, ty: &Ty) {
        let Some(cfn) = self.checking_compiled else {
            return;
        };
        if !matches!(lat.resolve(ty), Ty::Tbl(_)) {
            self.compiled_env_aliases
                .entry(cfn)
                .or_default()
                .remove(name);
            return;
        }
        let src: Option<&str> = match expr {
            Expr::Identifier { name, .. } => Some(name.as_str()),
            // the ROW-READ face: `local alias = cap[k]` binds a row of
            // the env's housing — env-borrowed like the table itself.
            Expr::Index { obj, .. } | Expr::Field { obj, .. } => match obj.as_ref() {
                Expr::Identifier { name, .. } => Some(name.as_str()),
                _ => None,
            },
            _ => None,
        };
        let borrowed = src.is_some_and(|src| {
            self.ctx
                .fn_captures
                .get(&cfn)
                .is_some_and(|caps| caps.contains(src))
                || self
                    .compiled_env_aliases
                    .get(&cfn)
                    .is_some_and(|set| set.contains(src))
        });
        if borrowed {
            self.compiled_env_aliases
                .entry(cfn)
                .or_default()
                .insert(name.to_string());
        } else {
            self.compiled_env_aliases
                .entry(cfn)
                .or_default()
                .remove(name);
        }
    }
}
