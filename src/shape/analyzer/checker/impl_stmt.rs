use super::super::constraints::UnknownStore;
use super::type_helpers::{key_spelling, type_name};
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
                    // Card 3e Family A: classify the fresh binding from
                    // its initializer (the sets were read pre-decl).
                    if let Some(expr) = exprs.get(i) {
                        self.note_param_class(name, expr, true);
                    }
                    if let Some(Expr::Function { .. }) = exprs.get(i) {
                        self.stamp_original_home(name, exprs[i].id());
                    }
                }
                // the compiled-body borrow probe's type feed (F7 P0b):
                // the at-decl types this walk just computed, recorded raw
                // (lattice tys included) and resolved by the probe build
                // after check_block. Inlined callees are excluded — their
                // decls belong to the inline lane, never the caller's map.
                if self.checking_compiled.is_some() && self.inline_stack.is_empty() {
                    for (name, ty) in names.iter().zip(expr_types.iter()) {
                        self.probe_decl_tys
                            .insert((stmt.id(), name.clone()), ty.clone());
                    }
                }
                for ((name, expr), ty) in names.iter().zip(exprs.iter()).zip(expr_types.iter()) {
                    self.track_mint_binding(name, expr);
                    self.note_env_borrowed_table(lat, name, expr, ty);
                    self.track_frame_borrow(name, expr, ty, true);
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
                    // Card 3e Family A: a bare decl is neither a param
                    // alias nor a param-row-read.
                    if let Some(frame) = self.frames.last_mut() {
                        frame.param_row_reads.remove(name);
                        frame.param_aliases.remove(name);
                    }
                    // the probe's feed for the bare decl: the raw lattice
                    // var — the assignment that later unifies it decides
                    // the resolved type the probe build reads
                    if self.checking_compiled.is_some() && self.inline_stack.is_empty() {
                        self.probe_decl_tys
                            .insert((stmt.id(), name.clone()), Ty::Unknown(id));
                    }
                    // the bare-decl face of the same-scope-shadow guard
                    // (F7 P0 Bug C): a bare `local r` re-declares without
                    // retiring (no track_frame_borrow here), so a
                    // CAPTURED shadow's stale entries would mint a keep
                    // onto the bare binding's register — a nil pointer,
                    // which the runtime's keep match can never satisfy:
                    // the row displaces keepless under the capture. An
                    // UNCAPTURED bare shadow retires like every other
                    // decl path: the stale entries would otherwise
                    // survive an arm assignment that unifies the name to
                    // a scalar, and a later store's keep plan would
                    // resolve a Ptr keep onto an Int register (the
                    // repr-law ICE)
                    let depth = self.bind_depth_of(name);
                    if self.name_captured_at_depth(name, depth)
                        && self
                            .frame_row_borrows
                            .values()
                            .any(|vs| vs.contains(&(depth, name.to_string())))
                    {
                        self.captured_shadowed_borrows
                            .insert((depth, name.to_string()));
                    } else {
                        self.call_result_locals.remove(&(depth, name.to_string()));
                        self.frame_row_borrows.retain(|_, borrowers| {
                            borrowers.remove(&(depth, name.to_string()));
                            !borrowers.is_empty()
                        });
                    }
                }
            }
            Stmt::Assignment { name, expr, .. } => {
                if let Expr::Function { .. } = expr {
                    let prev = self.var_type(lat, name).ok();
                    let ty = self.bind_function(lat, name, expr, true);
                    self.refuse_shared_compiled_captures(expr.id())?;
                    let prev_value = match &prev {
                        Some(t @ (Ty::Closure(_) | Ty::ClosureSet(_))) => Some(t.clone()),
                        _ => self
                            .original_homes
                            .get(&self.flow_coord_read(name))
                            .filter(|old| **old != expr.id())
                            .map(|old| Ty::Closure(*old)),
                    };
                    if self.cond_depth > 0
                        && let Some(prev_c) = prev_value
                    {
                        let joined = join_ty(&prev_c, &Ty::Closure(expr.id()));
                        self.divergent_flow_tys
                            .insert(self.flow_coord_read(name), joined.clone());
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
                    self.note_env_borrowed_table(lat, name, expr, &expected);
                    // Card 3e Family A: a released binding is neither a
                    // param alias nor a param-row-read any more — unless
                    // a conditional branch is releasing an outer-scope
                    // binding: the branch may not run, so the outer
                    // classification survives.
                    if let Some((idx, frame)) = self
                        .frames
                        .iter_mut()
                        .enumerate()
                        .rev()
                        .find(|(_, f)| f.types.contains_key(name))
                        && !self.cond_floors.last().is_some_and(|&floor| idx < floor)
                    {
                        frame.param_row_reads.remove(name);
                        frame.param_aliases.remove(name);
                    }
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
                self.note_env_borrowed_table(lat, name, expr, &actual);
                self.track_frame_borrow(name, expr, &actual, false);
                // the probe's feed for the assignment: the post-assignment
                // binding type this walk just computed (raw; resolved by
                // the probe build). Inlined callees are excluded.
                if self.checking_compiled.is_some() && self.inline_stack.is_empty() {
                    self.probe_decl_tys
                        .insert((stmt.id(), name.to_string()), lat.resolve(&actual));
                }
                if matches!(lat.resolve(&actual), Ty::Closure(_) | Ty::ClosureSet(_))
                    && let Some(&floor) = self.cond_floors.last()
                    && self.name_is_boxed_capture(name)
                {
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
                // Card 3e Family A: reclassify the rebound binding from
                // its new value.
                self.note_param_class(name, expr, false);
                if expected != actual {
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
                self.compiled_call_result_store_plan(obj, key, stmt.id())?;
                let (elem, _obj_desc) = self.check_index_base(lat, obj)?;
                let _key_ty = self.check_index_key(lat, key)?;
                self.check_mint_bounds(obj, key)?;

                let val_ty = self.check_expr(lat, value)?;

                // the D5 container guard (Stage 2b-2a): a possibly-detached
                // returned row cannot re-enter a container at a COMPILED
                // call site — the runtime detached bit has no
                // clear-without-free primitive, so the re-insertion would
                // leave two owners on one row. The guard runs AFTER
                // check_expr: the value's dispatches populate the
                // divergent registry, so the helper's unified
                // compiled∪divergent predicate sees them.
                if self.expr_may_be_detached(value) {
                    return Err(Diagnostic::ty(
                        "a compiled call's possibly-detached returned row \
                         re-enters a container — the runtime detached bit \
                         has no clear-without-free primitive (D5); bind the \
                         return to a plain local instead",
                    ));
                }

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
                // Card 3e Family A: a param-row-read value never enters
                // a cell — borrows hold no ownership, and cells own
                // exactly the headers they are given. A bare param alias
                // (`u[0] = t`) is not a row read and stays legal; a
                // scalar param read is gated off by the table-type
                // conjunct.
                if self.is_param_row_read_expr(value)
                    && (matches!(lat.resolve(&val_ty), Ty::Tbl(_))
                        || matches!(lat.resolve(&elem), Ty::Tbl(_)))
                {
                    return Err(Diagnostic::lifetime(
                        "a row read cannot be stored — borrows hold no \
                         ownership, and cells own exactly the headers they are given",
                    ));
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
                Some(ReturnCtx::Internal(expected, _)) => {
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
                    // Card 3e Family A: the inlined body's return faces
                    // OR into the call's `ret_is_param_row_read` — ANY
                    // return path handing back a param-row-read marks
                    // the call, so storing the call result into a
                    // ctor/cell refuses even for mixed-return callees;
                    // plain local bindings (`local r = g(a, c)`) stay
                    // unaffected — their join is the shape lane's
                    // `ArmSplit` machinery.
                    let row_read = self.is_param_row_read_expr(expr);
                    let actual = self.check_expr(lat, expr)?;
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
                    lat.unify(&expected, &actual)?;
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
                    if let Some(ReturnCtx::Internal(ty, param_row_read)) =
                        self.return_ctxs.last_mut()
                    {
                        *ty = resolved;
                        *param_row_read |= row_read;
                    }
                }
                None => unreachable!("new pushes the root return context"),
            },
        }
        Ok(())
    }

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

    pub(super) fn bind_depth_of(&self, name: &str) -> usize {
        self.binds.get(name).map(|k| k.depth).unwrap_or(0)
    }

    /// whether any closure captured a binding of `name` at walk scope
    /// `depth` — the checker-side captured-ness predicate the W7' decl
    /// guard keys on (F7 P0). Depth-keyed: the walk's registry carries
    /// the generation-precise version; here the depth match suffices
    /// because a stale marker without live `frame_row_borrows` entries
    /// is inert (the store's borrower query comes up empty).
    fn name_captured_at_depth(&self, name: &str, depth: usize) -> bool {
        self.ctx
            .fn_capture_depths
            .values()
            .any(|m| m.get(name) == Some(&depth))
    }

    pub(super) fn track_frame_borrow(&mut self, name: &str, expr: &Expr, ty: &Ty, decl: bool) {
        let depth = self.bind_depth_of(name);
        // Oversight fix 1b: the passthrough exemption is a MUST-BE
        // fact — ANY non-passthrough bind retires it unconditionally,
        // regardless of cond_depth and capture/shadow status (a
        // conditional reassignment must not leave a stale exemption the
        // fail-closed guard would honor). The passthrough insert (the
        // Call arm below) re-registers after this retire, so a
        // passthrough rebind keeps its own exemption.
        self.passthrough_locals.remove(&(depth, name.to_string()));
        if decl {
            // the same-scope-shadow guard runs on EVERY decl path (F7 P0
            // Bug C): an arm- or block-nested re-decl must retire-or-mark
            // exactly like a root decl, or the stale entries mint a keep
            // plan onto the re-declared binding's register (the
            // repr-law ICE). Retire-if-uncaptured;
            // keep-and-mark-if-captured. The capture predicate is
            // depth-keyed and complete: a closure declared after the
            // re-decl resolves the name to the NEW binding, so every
            // capturer of an old binding at this depth was walked
            // earlier. Assignments keep the cond_depth gate below: they
            // rebind the cell's content, which the closure observes, and
            // a conditional rebind may not run at all.
            if self.name_captured_at_depth(name, depth)
                && self
                    .frame_row_borrows
                    .values()
                    .any(|vs| vs.contains(&(depth, name.to_string())))
            {
                self.captured_shadowed_borrows
                    .insert((depth, name.to_string()));
            } else {
                self.call_result_locals.remove(&(depth, name.to_string()));
                self.call_result_origins.remove(&(depth, name.to_string()));
                self.frame_row_borrows.retain(|_, borrowers| {
                    borrowers.remove(&(depth, name.to_string()));
                    !borrowers.is_empty()
                });
            }
        } else if self.cond_depth == 0 {
            self.call_result_locals.remove(&(depth, name.to_string()));
            self.call_result_origins.remove(&(depth, name.to_string()));
            self.frame_row_borrows.retain(|_, borrowers| {
                borrowers.remove(&(depth, name.to_string()));
                !borrowers.is_empty()
            });
        }
        if self.cond_depth == 0
            && !matches!(
                expr,
                Expr::Identifier { .. }
                    | Expr::Call { .. }
                    | Expr::Index { .. }
                    | Expr::Field { .. }
            )
        {
            self.compiled_fn_aliases.remove(name);
        }
        match expr {
            Expr::Identifier { name: src, .. } => {
                let compiled = self
                    .compiled_fn_home(src)
                    .is_some_and(|ptr| self.ctx.compiled_fns.contains(&ptr))
                    || self.compiled_fn_aliases.contains(src);
                if compiled {
                    self.compiled_fn_aliases.insert(name.to_string());
                } else if self.cond_depth == 0 {
                    self.compiled_fn_aliases.remove(name);
                }
                // a row-borrow rides an identifier copy: y inherits
                // r's borrower entries at y's own depth, so a store
                // over the copied row still plans its keep
                let src_depth = self.bind_depth_of(src);
                let inherit: Vec<(String, String)> = self
                    .frame_row_borrows
                    .iter()
                    .filter(|(_, vs)| vs.contains(&(src_depth, src.to_string())))
                    .map(|(k, _)| k.clone())
                    .collect();
                for slot in inherit {
                    self.frame_row_borrows
                        .entry(slot)
                        .or_default()
                        .insert((depth, name.to_string()));
                }
                // the D5 container guard's copy-alias propagation (Stage
                // 2b-2a review fix 7): `local w = v` inherits v's recorded
                // return-origin at w's own depth, so a container store of
                // the COPY is guarded exactly like the original
                if let Some(o) = self
                    .call_result_origins
                    .get(&(src_depth, src.to_string()))
                    .copied()
                {
                    let key = (depth, name.to_string());
                    // Stage 2b-2b (hardened D2.3): the copy arm combines
                    // under cond_depth exactly like the call arm — the
                    // may-detach bit never downgrades
                    let combined = if self.cond_depth > 0 {
                        match self.call_result_origins.get(&key) {
                            Some(prev) => {
                                if prev.may_detach() || o.may_detach() {
                                    crate::shape::RetOrigin::ParamRowDisplaced
                                } else {
                                    prev.join(o)
                                }
                            }
                            None => o,
                        }
                    } else {
                        o
                    };
                    self.call_result_origins.insert(key, combined);
                }
            }
            Expr::Call { callee, .. } => {
                if matches!(ty, Ty::Tbl(_))
                    && let Expr::Identifier { name: cn, .. } = callee.as_ref()
                {
                    let compiled_callee = self
                        .compiled_fn_home(cn)
                        .is_some_and(|ptr| self.ctx.compiled_fns.contains(&ptr))
                        || self.compiled_fn_aliases.contains(cn);
                    if compiled_callee {
                        self.call_result_locals
                            .insert((self.bind_depth_of(name), name.to_string()));
                        // Stage 2b-2b: a call result whose callee is a
                        // verified pure passthrough is a tracked
                        // passthrough local — the W1 fail-closed guard
                        // exempts it (its rows answer through the base's
                        // effective sites, chain-verified walk-side).
                        // Oversight fix 1a: the exemption is a MUST-BE
                        // fact, so it only registers on an UNCONDITIONAL
                        // path (a conditional arm's passthrough bind
                        // would leave the exemption on the binding the
                        // other arm rebinding to a non-passthrough call
                        // result cannot revoke), and a divergent
                        // dispatch has no single summary to verify.
                        if self.cond_depth == 0
                            && !self.divergent_calls.contains_key(&expr.id())
                            && self
                                .compiled_fn_home(cn)
                                .is_some_and(|ptr| self.ctx.pure_passthrough.contains_key(&ptr))
                        {
                            self.passthrough_locals
                                .insert((self.bind_depth_of(name), name.to_string()));
                        }
                    } else if self.cond_depth == 0 {
                        self.compiled_fn_aliases.remove(name);
                    }
                    // the D5 container guard's origin record (Stage
                    // 2b-2a): the binding carries its callee's
                    // return-origin.
                    // D2.2 (wip5 review fix): the divergent dispatch
                    // resolves its targets' ret-origins OUTSIDE the
                    // compiled_fn_home gate — a divergent target may
                    // have no compiled home, and the record must still
                    // reach call_result_origins. Any may_detach target
                    // detaches the returned row, and a RetOrigin::join
                    // fold would produce Mixed (whose may_detach() is
                    // false) and downgrade the D5 guard, so a detaching
                    // target records as ParamRowDisplaced. The
                    // non-divergent path is gated on the COMPILED call
                    // site itself — an inlined --compile=auto call
                    // never pollutes call_result_origins.
                    let origin_opt = if let Some(targets) = self.divergent_calls.get(&expr.id()) {
                        if targets.iter().any(|p| {
                            self.ctx
                                .ret_origin
                                .get(p)
                                .copied()
                                .is_some_and(|o| o.may_detach())
                        }) {
                            Some(crate::shape::RetOrigin::ParamRowDisplaced)
                        } else {
                            let mut acc: Option<crate::shape::RetOrigin> = None;
                            for p in targets {
                                let o = self.ctx.ret_origin.get(p).copied();
                                acc = match (acc, o) {
                                    (None, Some(x)) => Some(x),
                                    (Some(a), Some(x)) => Some(a.join(x)),
                                    (a, None) => a,
                                };
                            }
                            acc
                        }
                    } else if self.ctx.compiled_calls.contains(&expr.id()) {
                        self.compiled_fn_home(cn)
                            .and_then(|ptr| self.ctx.ret_origin.get(&ptr).copied())
                    } else {
                        None
                    };
                    if let Some(o) = origin_opt {
                        let key = (self.bind_depth_of(name), name.to_string());
                        // Stage 2b-2b (hardened D2.3): a conditional
                        // overwrite COMBINES with the recorded origin
                        // instead of overwriting — `FreshOwned` +
                        // `ParamRowAttached` lands `Mixed` and the W1
                        // call-result lift refuses. The may-detach bit
                        // never downgrades: either side detaching keeps
                        // the detaching record (the D2.2 convention), so
                        // the D5 container guard stays exact.
                        let combined = if self.cond_depth > 0 {
                            match self.call_result_origins.get(&key) {
                                Some(prev) => {
                                    if prev.may_detach() || o.may_detach() {
                                        crate::shape::RetOrigin::ParamRowDisplaced
                                    } else {
                                        prev.join(o)
                                    }
                                }
                                None => o,
                            }
                        } else {
                            o
                        };
                        self.call_result_origins.insert(key, combined);
                    }
                } else if self.cond_depth == 0 {
                    self.compiled_fn_aliases.remove(name);
                }
            }
            Expr::TableCtor { entries, .. } => {
                // the D5 container guard: a ctor init re-inserting a
                // possibly-detached returned row (the diagnostic is the
                // refusal — track_frame_borrow cannot return Err); the
                // recursive helper covers nested ctors
                for (_, ev) in entries {
                    if self.expr_may_be_detached(ev) {
                        self.diagnostics.push(Diagnostic::ty(
                            "a compiled call's possibly-detached returned \
                             row re-enters a container — the runtime \
                             detached bit has no clear-without-free \
                             primitive (D5); bind the return to a plain \
                             local instead",
                        ));
                    }
                }
            }
            Expr::Index { obj, .. } | Expr::Field { obj, .. } => {
                let kspel = match expr {
                    Expr::Index { key, .. } => key_spelling(key),
                    Expr::Field { name: fname, .. } => format!("s:{fname}"),
                    _ => unreachable!("the or-pattern bounds one of these two"),
                };
                if matches!(ty, Ty::Tbl(_))
                    && let Expr::Identifier { name: base, .. } = obj.as_ref()
                    && self
                        .call_result_locals
                        .contains(&(self.bind_depth_of(base), base.to_string()))
                {
                    let depth = self.binds.get(name).map(|k| k.depth).unwrap_or(0);
                    self.frame_row_borrows
                        .entry((base.clone(), kspel))
                        .or_default()
                        .insert((depth, name.to_string()));
                }
            }
            _ => {}
        }
    }

    /// the D5 container guard's shared recursive predicate (Stage 2b-2a
    /// review fix 7): does this expression carry a possibly-detached
    /// returned row? A Call value gates on the UNIFIED compiled∪divergent
    /// predicate (Architecture Invariant #1) and reads the callee's
    /// ret-origin; an Identifier resolves at its ACTUAL binding depth
    /// (not the current scope stack length) and reads the recorded
    /// origin; ctor entries recurse (the nested ctor face).
    pub(super) fn expr_may_be_detached(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Call { callee, .. } => {
                let compiled_site = self.ctx.compiled_calls.contains(&expr.id())
                    || self.divergent_calls.contains_key(&expr.id());
                if !compiled_site {
                    return false;
                }
                match callee.as_ref() {
                    Expr::Identifier { name: cn, .. } => {
                        // D2.2 (wip5 review fix): the divergent dispatch
                        // resolves its targets' ret-origins FIRST — any
                        // may_detach target detaches the returned row;
                        // the non-divergent path falls back to
                        // compiled_fn_home
                        if let Some(targets) = self.divergent_calls.get(&expr.id()) {
                            return targets.iter().any(|p| {
                                self.ctx
                                    .ret_origin
                                    .get(p)
                                    .copied()
                                    .is_some_and(|o| o.may_detach())
                            });
                        }
                        self.compiled_fn_home(cn)
                            .and_then(|ptr| self.ctx.ret_origin.get(&ptr).copied())
                            .is_some_and(|o| o.may_detach())
                    }
                    _ => false,
                }
            }
            Expr::Identifier { name, .. } => self
                .call_result_origins
                .get(&(self.bind_depth_of(name), name.clone()))
                .copied()
                .is_some_and(|o| o.may_detach()),
            Expr::TableCtor { entries, .. } => {
                entries.iter().any(|(_, ev)| self.expr_may_be_detached(ev))
            }
            _ => false,
        }
    }

    pub(super) fn compiled_call_result_store_plan(
        &mut self,
        obj: &Expr,
        key: &Expr,
        stmt: NodeId,
    ) -> Result<(), Diagnostic> {
        let Some((base, borrowers)) = self.compiled_call_result_borrowers(obj, key) else {
            return Ok(());
        };
        // a captured shadowed borrower is refusal-only (F7 P0): the plan
        // must never mint a keep onto the re-declared binding's register
        let shadowed_hit = borrowers
            .iter()
            .any(|(d, n)| self.captured_shadowed_borrows.contains(&(*d, n.clone())));
        // the ret-summary transfer (Stage 2b-2a): a transferring origin
        // (LocalHousingTransfer / ParamRowDisplaced) owns the returned
        // row's caller-side death via the `$ret#` contract, so the
        // compiled-frame rematch check does not govern the plan
        let ret_origin_transfers = self
            .checking_compiled
            .and_then(|f| self.ctx.ret_origin.get(&f).copied())
            .is_some_and(|o| {
                matches!(
                    o,
                    crate::shape::RetOrigin::LocalHousingTransfer
                        | crate::shape::RetOrigin::ParamRowDisplaced
                )
            });
        // the shadowing guard (Stage 2b-2a review fix 6): a borrower is
        // SHADOWED when its binding's CURRENT depth (the `binds` map —
        // updated by every re-decl) differs from the depth the borrow
        // was registered under — the arm-scoped re-decl (`local r =
        // {99}` inside the if arm) bumps the depth away from the
        // registered one. The root_returned conjunct measured CLEAN for
        // every trigger (the ReturnedCollector skips fn literals) and
        // stays unbypassed. The ret_origin bypass is REMOVED: the
        // shadowing refusal governs every origin — a transferring
        // summary cannot waive it (an arm-scoped shadow inside a
        // LocalHousingTransfer body would otherwise mint a keep onto the
        // shadowing binding and free the row the outer borrower holds).
        let borrowers_ok = borrowers.iter().all(|(d, n)| {
            let shadowed = match self.binds.get(n).map(|k| k.depth) {
                Some(cur) => cur != *d,
                None => false,
            };
            !self.ctx.root_returned.contains(n) && !shadowed
        });
        if !shadowed_hit
            && self.loop_depth == 0
            && self.inline_stack.is_empty()
            && (self.checking_compiled.is_none() || ret_origin_transfers)
            && borrowers_ok
        {
            self.compiled_store_keeps
                .entry(stmt)
                .or_default()
                .extend(borrowers);
            return Ok(());
        }
        Err(Diagnostic::ty(format!(
            "a compiled call's fresh table '{base}' is stored over \
             while a local of this frame still borrows the row it \
             held — the displacement's keep verdict is \
             per-inline-instance and the compiled dispatch mints \
             none (F7's interprocedural ownership summaries)"
        )))
    }

    fn compiled_call_result_borrowers(
        &self,
        obj: &Expr,
        key: &Expr,
    ) -> Option<(String, Vec<(usize, String)>)> {
        let Expr::Identifier { name: base, .. } = obj else {
            return None;
        };
        if !self
            .call_result_locals
            .contains(&(self.bind_depth_of(base), base.to_string()))
        {
            return None;
        }
        let kspel = key_spelling(key);
        let dedup: std::collections::BTreeSet<(usize, String)> = self
            .frame_row_borrows
            .iter()
            .filter(|((b, k), _)| b == base && (*k == kspel || *k == "?" || kspel == "?"))
            .flat_map(|(_, vs)| vs.iter().cloned())
            .collect();
        if dedup.is_empty() {
            return None;
        }
        Some((base.clone(), dedup.into_iter().collect()))
    }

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
