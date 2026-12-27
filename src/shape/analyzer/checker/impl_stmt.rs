use super::super::constraints::UnknownStore;
use super::type_helpers::type_name;
use super::{Checker, ReturnCtx, omni};
use crate::ast::{Expr, Stmt};
use crate::diag::Diagnostic;
use crate::shape::facts::InstanceId;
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
                        expr_types.push(self.bind_function(lat, name, expr, false));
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
                for (name, ty) in names.iter().zip(expr_types.iter()) {
                    let key = self.recorded_key(stmt.id(), name);
                    self.declare_var(lat, name.clone(), ty.clone(), key)?;
                }
                for ((name, expr), ty) in names.iter().zip(exprs.iter()).zip(expr_types.iter()) {
                    self.track_mint_binding(name, expr);
                    // Card F6a round 2 (Ruling 6): a local initialized
                    // from an env capture's table (or from another
                    // such alias) is itself env-borrowed.
                    self.note_env_borrowed_table(lat, name, expr, ty);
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
                    let ty = self.bind_function(lat, name, expr, true);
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
                if matches!(lat.resolve(&actual), Ty::Closure(_))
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
                    lat.unify(&expected, &actual)?;
                    let resolved = lat.resolve(&actual);
                    self.write_back(name, resolved);
                }
                if env_hit && let Some(o) = self.env_overrides.last_mut() {
                    o.insert(name.to_string(), lat.resolve(&actual));
                }
            }
            Stmt::IndexAssign {
                obj, key, value, ..
            } => {
                let (elem, _obj_desc) = self.check_index_base(lat, obj)?;
                let _key_ty = self.check_index_key(lat, key)?;
                self.check_mint_bounds(obj, key)?;

                let val_ty = self.check_expr(lat, value)?;

                if matches!(lat.resolve(&val_ty), Ty::Closure(_)) {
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
                        Ty::Closure(_) => {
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
                self.check_block(lat, body);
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
                    if matches!(ty, Ty::Closure(_)) {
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
                    // ownership across the frame boundary.
                    if let Some(cfn) = self.checking_compiled
                        && let Expr::Identifier { name, .. } = expr
                        && (self
                            .ctx
                            .fn_captures
                            .get(&cfn)
                            .is_some_and(|caps| caps.contains(name))
                            // Card F6a round 2 (Ruling 6): the alias
                            // law — `local alias = cap_tbl; return
                            // alias` refuses like the direct return.
                            || self
                                .compiled_env_aliases
                                .get(&cfn)
                                .is_some_and(|set| set.contains(name)))
                        && matches!(lat.resolve(&actual), Ty::Tbl(_))
                    {
                        return Err(Diagnostic::ty(format!(
                            "'{name}' is an env-borrowed table — a \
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
                    // assign face's captured residual. The
                    // `resolves_to_fn` probe stays as pure omni
                    // TELEMETRY — the sealed census rows pin its event
                    // stream, and the refusal no longer keys on it.
                    if matches!(lat.resolve(&actual), Ty::Closure(_))
                        && let Some(&floor) = self.cond_floors.last()
                        && floor >= self.fn_base_frames.last().copied().unwrap_or(0)
                        && let Expr::Identifier { name, .. } = expr
                    {
                        let _ = self.resolves_to_fn(name);
                    }
                    lat.unify(&expected, &actual)?;
                    let resolved = lat.resolve(&actual);
                    if let Some(ReturnCtx::Internal(ty)) = self.return_ctxs.last_mut() {
                        *ty = resolved;
                    }
                }
                None => unreachable!("new pushes the root return context"),
            },
        }
        Ok(())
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
    /// scope-shadowed redeclarations of one name stay beyond it).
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
        let Expr::Identifier { name: src, .. } = expr else {
            self.compiled_env_aliases
                .entry(cfn)
                .or_default()
                .remove(name);
            return;
        };
        let src = src.as_str();
        let borrowed = self
            .ctx
            .fn_captures
            .get(&cfn)
            .is_some_and(|caps| caps.contains(src))
            || self
                .compiled_env_aliases
                .get(&cfn)
                .is_some_and(|set| set.contains(src));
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
