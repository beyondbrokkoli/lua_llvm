use super::collectors::const_of;
use super::*;

impl<'a> IrLowerer<'a> {
    pub(super) fn lower_expr(
        &mut self,
        expr: &Expr,
        target: Option<RegId>,
    ) -> Result<TypedReg, LowerError> {
        let reg = target.unwrap_or_else(|| self.next_reg());

        match expr {
            Expr::Integer { value: val, .. } => {
                self.emit(bridges::load_int(Reg::new(reg), *val));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            Expr::Float { value: val, .. } => {
                self.emit(bridges::load_float(Reg::new(reg), *val));
                Ok(TypedReg {
                    reg: AnyReg::Float(Reg::new(reg)),
                    ty: Ty::Flt,
                })
            }
            Expr::Boolean { value: val, .. } => {
                self.emit(bridges::load_bool(Reg::new(reg), *val));
                Ok(TypedReg {
                    reg: AnyReg::Bool(Reg::new(reg)),
                    ty: Ty::Bool,
                })
            }
            Expr::String { value: val, .. } => {
                self.emit(bridges::load_string(Reg::new(reg), val.clone()));
                Ok(TypedReg {
                    reg: AnyReg::Str(Reg::new(reg)),
                    ty: Ty::Str,
                })
            }
            Expr::Nil { .. } => {
                self.emit(bridges::load_int(Reg::new(reg), 0));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            Expr::SysAllocCount { .. } => {
                self.emit(bridges::sys_alloc_count(Reg::new(reg)));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            Expr::SysExecCount { .. } => {
                self.emit(bridges::sys_exec_count(Reg::new(reg)));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            Expr::FfiModule { .. } => {
                self.emit(bridges::load_null(Reg::new(reg)));
                Ok(TypedReg {
                    reg: AnyReg::Ptr(Reg::new(reg)),
                    ty: Ty::Ffi,
                })
            }
            Expr::AsyncModule { .. } => {
                self.emit(bridges::load_null(Reg::new(reg)));
                Ok(TypedReg {
                    reg: AnyReg::Ptr(Reg::new(reg)),
                    ty: Ty::Async,
                })
            }
            Expr::Function { .. } => {
                self.emit(bridges::load_null(Reg::new(reg)));
                Ok(TypedReg {
                    reg: AnyReg::Ptr(Reg::new(reg)),
                    ty: Ty::Unknown(0),
                })
            }
            Expr::Call { callee, args, .. } => {
                let call_ptr = expr.id();
                // Card F6a: a compiled call lowers as a direct call —
                // BEFORE the instance dispatch, because the checker's
                // zero-instance route never mints kids for a compiled
                // callee and the `kids.is_none()` lanes below would
                // misfile the call into the ffi/builtin faces.
                // Card F6b Stage 2a: a compiled dispatch routes first —
                // and so does a GENUINE divergent dispatch: the site the
                // checker WITNESSED (expand_divergent_call ran — the
                // value's type was the set at the call). `call_fns` is
                // never the witness: it accumulates across inline
                // instances (one AST node, many instances), so a
                // per-instance MONO site can carry a multi-entry set and
                // must keep the instance route below.
                if self.shape.compiled_calls.contains(&call_ptr)
                    || self.shape.divergent_calls.contains_key(&call_ptr)
                {
                    return self.lower_compiled_call(call_ptr, callee.as_ref(), args, reg);
                }
                let owner = self
                    .instance_chain
                    .first()
                    .copied()
                    .unwrap_or(InstanceId::ROOT);
                let kids = self.shape.instances[&owner].children.get(&call_ptr);
                if let Expr::Field { .. } = callee.as_ref()
                    && kids.is_none()
                {
                    return self.lower_ffi_call(expr, args, reg);
                }
                if kids.is_none()
                    && let Some(verb) = self.shape.builtin_verbs.get(&call_ptr).cloned()
                {
                    return self.lower_builtin_call(verb, args, reg);
                }
                let kids = kids.expect(
                    "the checker resolved this call as an expansion — children is the \
                     record view of the resolved call (7b: the fact-site guard's \
                     successor)",
                );
                let first_kid = *kids.iter().next().unwrap();
                let fn_ptr = self.shape.instances[&first_kid]
                    .fn_node
                    .expect("a minted instance names its callee (7b)");
                let call_env: Option<Reg<Ptr>> = match callee.as_ref() {
                    Expr::Identifier { name: n, .. } => match self.read_var(n) {
                        Ok(local) if matches!(local.ty, Ty::Closure(_) | Ty::ClosureSet(_)) => {
                            Some(ptr_of(local.reg)?)
                        }
                        _ => None,
                    },
                    Expr::Field { obj, name, .. }
                        if self.shape.instances[&owner]
                            .closure_calls
                            .contains(&call_ptr) =>
                    {
                        let t_any = self.lower_expr(obj, None)?.reg;
                        let t_reg = ptr_of(t_any)?;
                        let k = self.next_reg();
                        self.emit(bridges::str_key_const(
                            Reg::new(k),
                            crate::abi::str_key_of_bytes(name.as_bytes()),
                        ));
                        let cell = self.next_reg();
                        self.emit(bridges::table_get::<Ptr>(
                            Reg::new(cell),
                            t_reg,
                            TableKey::Str(Reg::new(k)),
                        ));
                        Some(Reg::new(cell))
                    }
                    _ => None,
                };
                if self
                    .instance_chain
                    .iter()
                    .any(|i| self.shape.instances[i].fn_node == Some(fn_ptr))
                {
                    panic!(
                        "recursive inlining — the checker refuses it before \
                         any compile reaches the lowerer; the call graph is \
                         a DAG on every compile that gets here"
                    );
                }
                let def = self.shape.fn_defs.get(&fn_ptr).cloned().expect(
                    "a call site names a function with no body — fn_defs \
                     feeds every resolver; the checker records every \
                     accepted call's literal",
                );
                let call_ret = self.shape.instances[&first_kid].ret.clone().expect(
                    "a call site with no resolved return — the mint's \
                         ret fills at the expansion's exit, before the \
                         lowerer ever sees the kid",
                );
                let scope_key = self.shape.fn_scope_keys.get(&fn_ptr).copied();
                let body = def.body();

                let mut arg_regs = Vec::with_capacity(args.len());
                for a in args {
                    let tr = self.lower_expr(a, None)?;
                    let layout = self.lookup_layout_for(a)?;
                    arg_regs.push((tr, layout));
                }

                let k = *self.event_cursor.entry((owner, call_ptr)).or_insert(0);
                let kid = *kids.iter().nth(k).expect(
                    "the cursor outran its pair's minted events — \
                     one minter, pre-order consumption, and visits to \
                     one (owner, expr) never interleave: the cursor \
                     cannot run past its mints (7b)",
                );
                *self.event_cursor.get_mut(&(owner, call_ptr)).unwrap() += 1;
                self.instance_chain.push(kid);
                self.return_ctxs.push(ReturnCtx {
                    kind: ReturnKind::Inline {
                        ty: call_ret.clone(),
                    },
                    exit: None,
                    args: Vec::new(),
                });
                let frame_base = self.scopes.len();
                let frame_depth = *self.shape.fn_body_depths.get(&fn_ptr).expect(
                    "an expanded fn has no recorded body-scope walk depth \
                     — the walk stamps every fn literal it accepts: a \
                     structural desync, not a program error",
                );
                self.fn_frames.push(FnFrame {
                    base: frame_base,
                    walk_depth: frame_depth,
                    carrier_deaths: Vec::new(),
                    return_deaths: Vec::new(),
                    return_escape: false,
                });
                self.in_block(|an| {
                    for (p, (tr, layout)) in def.params.iter().zip(arg_regs) {
                        an.declare_var(p.clone(), tr.reg, tr.ty, layout, false)?;
                    }
                    if let Some(env) = call_env {
                        an.enter_env_ctx(env, fn_ptr)?;
                    } else if let Some(depths) = an.shape.fn_capture_depths.get(&fn_ptr) {
                        let gens = an.shape.fn_capture_gens.get(&fn_ptr);
                        let views: Vec<(String, Local)> = depths
                            .iter()
                            .filter(|(n, _)| !def.params.contains(n))
                            .filter_map(|(n, d)| {
                                let binding_gen = gens.and_then(|g| g.get(n)).copied().unwrap_or(0);
                                let owner = an.capture_owner_for_view(n, *d, binding_gen)?;
                                let view = if let Some(cell) = owner.cell {
                                    Local {
                                        reg: owner.reg,
                                        cell: Some(cell),
                                        cell_owns: owner.cell_owns,
                                        capture: None,
                                        decl_fn: owner.decl_fn,
                                        ty: owner.ty,
                                        layout: owner.layout,
                                        binding_gen: owner.binding_gen,
                                        // O2.5 (F1): the view stands for
                                        // the OWNER's binding — its
                                        // declaring depth is the capture
                                        // depth (the same key the walk's
                                        // find-map records).
                                        decl_depth: *d,
                                        // Card P3b: the cell view STANDS
                                        // FOR the owner's boxed binding
                                        // (its reg IS the owner's box
                                        // register) — its lifetime
                                        // belongs to the owner's scope,
                                        // so a death keyed through the
                                        // view lands on the OWNER's
                                        // scope index, never on the
                                        // callee's expansion scope
                                        // (freeing a live owner's row
                                        // mid-call).
                                        scope_idx: owner.scope_idx,
                                        // Card P3c: the view-of-view
                                        // inherits the env PROVENANCE
                                        // — a non-escaped inner
                                        // closure's capture of an
                                        // env-mounted face stays
                                        // env-owned (its keep-death
                                        // defers to the env teardown,
                                        // never to this expansion's
                                        // pop, and its stand-in
                                        // verification reads the same
                                        // env's holder list).
                                        env_origin: owner.env_origin,
                                    }
                                } else {
                                    Local {
                                        reg: owner.reg,
                                        cell: None,
                                        cell_owns: false,
                                        capture: Some(*d),
                                        decl_fn: owner.decl_fn,
                                        ty: owner.ty,
                                        layout: owner.layout,
                                        binding_gen: owner.binding_gen,
                                        decl_depth: *d,
                                        // Card P3b: the view STANDS FOR
                                        // the owner's binding (reads go
                                        // through the capture chain to
                                        // it), so a death keyed through
                                        // the view lands on the OWNER's
                                        // scope index — the same key the
                                        // owner's own death would use.
                                        scope_idx: owner.scope_idx,
                                        // Card P3c: the view-of-view
                                        // inherits the env PROVENANCE
                                        // — a non-escaped inner
                                        // closure's capture of an
                                        // env-mounted face stays
                                        // env-owned (its keep-death
                                        // defers to the env teardown,
                                        // never to this expansion's
                                        // pop, and its stand-in
                                        // verification reads the same
                                        // env's holder list).
                                        env_origin: owner.env_origin,
                                    }
                                };
                                Some((n.clone(), view))
                            })
                            .collect();
                        let scope = an.scopes.last_mut().expect(
                            "in_block just pushed the expansion's scope — \
                             the capture views cannot outlive it",
                        );
                        for (n, view) in views {
                            scope.insert(n, view);
                        }
                    }
                    for s in body {
                        an.lower_stmt(s)?;
                    }
                    // Card P3e (oversight fix 3): the body close's drain
                    // rides ahead of the exit frees — the housings must
                    // not reach a deferred row first. take == true: the
                    // close is the fall-through's last site out of this
                    // body; it fires the fall-through's copy and retires
                    // the entry (the return arms fired their own copies
                    // and kept it), so the caller's later sites see
                    // nothing.
                    an.emit_detached_cell_frees_from(an.scopes.len() - 1, true, None);
                    match scope_key {
                        // O2-Q3: the fn body's exit point names the fn
                        // node — the suppression map's FnExit key.
                        Some(key) => an.emit_scope_frees(key, PointKey::FnExit(fn_ptr)),
                        None => Ok(()),
                    }
                })?;
                let frame = self
                    .fn_frames
                    .pop()
                    .expect("the expansion's frame is on the stack");
                let result = self.finalize_return_ctx()?.expect(
                    "an inline call produced no value — the minted body \
                     carries a valued return (the checker's R15 gate)",
                );
                // O3.5 Fix #2a: the frame's return-edge rematched deaths
                // ride the call's result register — re-keyed by the
                // ORIGINAL binding key while holding the result register
                // id, so the register-inheritance remaps (declare_var's
                // and update_var's) hand the death to the caller's
                // receiving binding automatically (`local res = h()` /
                // `res = h()`) and the death fires at the receiving
                // binding's scope exit. The unclaimed ones ride
                // `pending_return_deaths` to the enclosing statement's
                // end, which drops the ones a planned free covers and
                // emits the rest.
                //
                // Card P3b: the re-key lands on a COLLISION-PROOF key —
                // the caller's current scope index plus a
                // `$ret#{result}#{idx}` name no user binding can spell —
                // so the entry can never clobber a same-name binding's
                // own death. The register is the call's result (the
                // join phi): the register-inheritance remaps
                // (declare_var / update_var) and the housing-claim drops
                // match by REGISTER id and re-key the death onto the
                // real receiving binding, and a nested `return h(cc)`
                // rematches it by register at the outer edge (the key's
                // scope is `>=` that frame's base). An entry no binding
                // claimed drains at the enclosing statement's end —
                // freed there once, or dropped when a planned free
                // covers it. `walk_depth` is the caller's current walk
                // depth: the `$ret#…` name is never in `captured`, so
                // the value only rides for entries that never re-key.
                let result_id = result.id();
                let caller_scope = self.scopes.len() - 1;
                let ret_walk_depth = self.cur_walk_depth();
                for (idx, (_, _, orphaned, allocs)) in frame.return_deaths.iter().enumerate() {
                    let key = (caller_scope, format!("$ret#{result_id}#{idx}"), 0);
                    self.keep_deaths.insert(
                        key.clone(),
                        PendingDeath {
                            reg: Reg::new(result_id),
                            // $ret# synthetic keys are never in
                            // `self.captured` — the owner is moot here.
                            decl_fn: None,
                            walk_depth: ret_walk_depth,
                            orphaned: *orphaned,
                            displaced_allocs: allocs.clone(),
                        },
                    );
                    self.pending_return_deaths
                        .push((key, result_id, *orphaned, allocs.clone()));
                }
                self.instance_chain.pop();
                Ok(TypedReg {
                    reg: result,
                    ty: call_ret,
                })
            }
            Expr::TableCtor { entries, .. } => {
                let elem = self.shape.elem_of(expr);
                let ctor_site = self.shape.sites.get(&expr.id()).copied();

                let has_closure_fields = entries.iter().any(|(k, _)| match k {
                    CtorKey::Str(n) => ctor_site
                        .is_some_and(|s| self.shape.closure_fields.contains_key(&(s, n.clone()))),
                    _ => false,
                });

                let mut has_inline_tables = false;
                for (_, e) in entries {
                    if matches!(e, Expr::TableCtor { .. }) {
                        has_inline_tables = true;
                    }
                }

                let is_stored_parent =
                    ctor_site.is_some_and(|s| self.shape.stored_ctor_parents.contains(&s));

                // Card F6a (trap 3): a ctor whose table a COMPILED
                // callee stores through (a stored-param position) must
                // carry `contains_tables` — the runtime's child-lane
                // reclaim takes the callee-stored rows down with the
                // housing, since no caller-side register names them.
                // The analyzer flags the arg's mint sites into
                // `contains_tables_forced`; the set rides empty until
                // the Stage-2 marks open.
                let contains_tables_forced =
                    ctor_site.is_some_and(|s| self.shape.contains_tables_forced.contains(&s));
                let contains_tables = matches!(elem, crate::shape::Ty::Tbl(_))
                    && (has_inline_tables || is_stored_parent || contains_tables_forced);

                let mut elem_regs = Vec::with_capacity(entries.len());
                for (key, e) in entries {
                    let TypedReg { reg: r, ty } = self.lower_expr(e, None)?;
                    // Card F2+F3 (audit pass): a closure mounted into a
                    // table literal escapes arbitrarily — the literal
                    // can be returned or stored past every scope
                    // (`return { Poll = Poll }`) — so its env's drain
                    // lifts to the program exit, whatever scope minted
                    // it.
                    if matches!(ty, Ty::Closure(_) | Ty::ClosureSet(_))
                        && let AnyReg::Ptr(val_reg) = r
                    {
                        self.lift_env_drain_scope(val_reg, 0);
                    }
                    let is_closure_field = match key {
                        CtorKey::Str(n) => ctor_site.is_some_and(|s| {
                            self.shape.closure_fields.contains_key(&(s, n.clone()))
                        }),
                        _ => false,
                    };
                    let r = if matches!(elem, Ty::Any) && !is_closure_field {
                        self.pack_any(r)?
                    } else {
                        r
                    };
                    elem_regs.push(r);
                }

                if let Some(pairs) = self.shape.ctor_ghost_keeps.get(&expr.id()) {
                    for &(ei, g) in pairs {
                        if let Some(&r) = elem_regs.get(ei)
                            && let Ok(ptr) = ptr_of(r)
                        {
                            self.ghost_keeps.insert(g, ptr);
                        }
                    }
                }

                let ctor_site = self.shape.sites.get(&expr.id()).copied();
                let len_witness = bridges::choose_len(self.shape, ctor_site, self.surface);
                let flags = NewFlags {
                    sparse: matches!(
                        self.lookup_layout_for(expr)?,
                        crate::shape::LayoutVerdict::Sparse
                    ),
                    contains_tables,
                    len_policy: match len_witness {
                        bridges::LenWitness::Stamp => LenPolicy::Reserve,
                        bridges::LenWitness::Policy(p) => p,
                    },
                };

                let tbl = Reg::<Ptr>::new(reg);
                let record_mint = has_closure_fields && matches!(elem, Ty::Any);
                let new_elem = if has_closure_fields && !record_mint {
                    Ty::Str
                } else {
                    elem.clone()
                };
                let new_tbl = if record_mint {
                    bridges::table_new_record(tbl, new_elem, flags)
                } else {
                    bridges::table_new(tbl, new_elem, flags)
                };
                self.emit(new_tbl);
                if let Some(site) = ctor_site {
                    self.handles.site_regs.insert(site, (tbl, self.ctrl_depth));
                }
                self.reg_len_policies.insert(
                    reg,
                    match len_witness {
                        bridges::LenWitness::Stamp => LenPolicy::Reserve,
                        bridges::LenWitness::Policy(p) => p,
                    },
                );
                let run_law = matches!(len_witness, bridges::LenWitness::Policy(_));
                let mut pos_seen: i64 = 0;
                let mut pos_dirty = false;
                for ((key, _), v_reg) in entries.iter().zip(elem_regs) {
                    if run_law
                        && !matches!(
                            key,
                            CtorKey::Const {
                                positional: true,
                                ..
                            }
                        )
                        && pos_dirty
                    {
                        self.emit(bridges::table_border_set(tbl, pos_seen));
                        pos_dirty = false;
                    }
                    match key {
                        CtorKey::Const { slot, .. } => {
                            let i_reg = self.next_reg();
                            self.emit(bridges::load_int(Reg::new(i_reg), *slot));
                            self.table_set(tbl, TableKey::Int(Reg::new(i_reg)), v_reg, &elem)?;
                            if matches!(
                                key,
                                CtorKey::Const {
                                    positional: true,
                                    ..
                                }
                            ) {
                                pos_seen += 1;
                                pos_dirty = true;
                            }
                        }
                        CtorKey::Str(name) => {
                            let k = self.next_reg();
                            self.emit(bridges::str_key_const(
                                Reg::new(k),
                                crate::abi::str_key_of_bytes(name.as_bytes()),
                            ));
                            let store_face = match ctor_site
                                .and_then(|s| self.shape.closure_fields.get(&(s, name.clone())))
                            {
                                Some(&ptr) => Ty::Closure(ptr),
                                None => elem.clone(),
                            };
                            self.table_set(tbl, TableKey::Str(Reg::new(k)), v_reg, &store_face)?;
                        }
                        CtorKey::Expr(ke) => {
                            let key = self.lower_index_key(ke)?;
                            self.table_set(tbl, key, v_reg, &elem)?;
                        }
                    }
                    // O3.5 Fix #2b's ctor face: a row-valued element
                    // store took ownership — the table literal is now
                    // the stored row's sole owning parent (its teardown
                    // frees the row regardless of the detached flag), so
                    // every pending death riding the stored row's
                    // register drops here (a fired death would free the
                    // re-housed row under its new housing — the same
                    // housing-claim rule the IndexAssign store lanes
                    // apply). Row-valued stores only — the guard is the
                    // value register's own kind (an Any-elem ctor packs
                    // the value first, so handle-faced stores skip).
                    if matches!(elem, Ty::Tbl(_))
                        && let AnyReg::Ptr(row) = v_reg
                    {
                        let housed: Vec<(usize, String, u64)> = self
                            .keep_deaths
                            .iter()
                            .filter(|(_, death)| death.reg.id == row.id)
                            .map(|(k, _)| k.clone())
                            .collect();
                        for key in housed {
                            self.keep_deaths.remove(&key);
                        }
                    }
                }
                if run_law && pos_dirty {
                    self.emit(bridges::table_border_set(tbl, pos_seen));
                }
                Ok(TypedReg {
                    reg: AnyReg::Ptr(tbl),
                    ty: Ty::Tbl(Box::new(elem)),
                })
            }
            Expr::Index { obj, key, .. } => {
                if self.shape.nil_reads.contains(&expr.id()) {
                    self.emit(bridges::load_any_nil(Reg::new(reg)));
                    return Ok(TypedReg {
                        reg: AnyReg::Any(Reg::new(reg)),
                        ty: Ty::Any,
                    });
                }
                if self.shape.boundary_reads.contains(&expr.id()) {
                    let face = self.elem_face_of(obj)?;
                    if matches!(face, Ty::Any) {
                        return self.lower_guarded_read(expr, GuardedConsumer::BoxAny, reg);
                    }
                }
                if self.shape.box_exit_reads.contains(&expr.id()) {
                    let face = self.elem_face_of(obj)?;
                    if pinned_scalar(&face) || matches!(face, Ty::Any) {
                        return self.lower_guarded_read(expr, GuardedConsumer::BoxAny, reg);
                    }
                }
                let t_any = self.lower_expr(obj, None)?.reg;
                let key = self.lower_index_key(key)?;
                let target_ty = self.elem_face_of(obj)?;
                let t_reg = ptr_of(t_any)?;
                if self.shape.probe_reads.contains(&expr.id()) {
                    self.emit(bridges::table_has(Reg::new(reg), t_reg, key));
                    return Ok(TypedReg {
                        reg: AnyReg::Int(Reg::new(reg)),
                        ty: target_ty,
                    });
                }
                let out = if self.shape.trap_store_reads.contains(&expr.id())
                    && matches!(
                        target_ty,
                        Ty::Int | Ty::Flt | Ty::Bool | Ty::Str | Ty::Tbl(_)
                    ) {
                    self.table_get_trap_store(reg, t_reg, key, &target_ty)
                } else if (self.shape.trap_reads.contains(&expr.id())
                    // Card 79: the for stencil's numeric control reads
                    // (the desugared for's init and limit latches) —
                    // the walk records the boundary-row reads only
                    // (boundary_obj's BOUNDARY_ROOT alias check); the
                    // elem is unresolved at the checker, so the numeric
                    // refusals the local twins die at compile never
                    // reach the boundary spelling. The control read
                    // lowers as the trap (die on absent) instead of the
                    // plain read that silently rendered Int(0) and ran
                    // zero iterations where the Luas die "bad 'for'
                    // limit/initial value (number expected)".
                    || self.shape.for_control_reads.contains(&expr.id()))
                    && matches!(target_ty, Ty::Int | Ty::Flt)
                {
                    self.table_get_trap(reg, t_reg, key, &target_ty)
                } else {
                    self.table_get(reg, t_reg, key, &target_ty)
                };
                Ok(TypedReg {
                    reg: out,
                    ty: target_ty,
                })
            }
            Expr::Field { obj, name, .. } => {
                if self.shape.nil_reads.contains(&expr.id()) {
                    self.emit(bridges::load_any_nil(Reg::new(reg)));
                    return Ok(TypedReg {
                        reg: AnyReg::Any(Reg::new(reg)),
                        ty: Ty::Any,
                    });
                }
                let get_reg = if target.is_some() {
                    reg
                } else {
                    self.next_reg()
                };
                let TypedReg { reg: t_any, .. } = self.lower_expr(obj, None)?;
                let k = self.next_reg();
                self.emit(bridges::str_key_const(
                    Reg::new(k),
                    crate::abi::str_key_of_bytes(name.as_bytes()),
                ));
                let target_ty = self.elem_face_of(obj)?;
                let t_reg = ptr_of(t_any)?;
                // Card 50: the dot read joins the trap faces — the key
                // is the literal name's Str key, so the skey trap twins
                // fire on the string-map miss (a hit returns the value).
                // The absent const-key reads never reach here: the
                // nil_reads fold above keeps F1–F5's compile-time faces.
                let key = TableKey::Str(Reg::new(k));
                let out = if self.shape.trap_store_reads.contains(&expr.id())
                    && matches!(
                        target_ty,
                        Ty::Int | Ty::Flt | Ty::Bool | Ty::Str | Ty::Tbl(_)
                    ) {
                    self.table_get_trap_store(get_reg, t_reg, key, &target_ty)
                } else if (self.shape.trap_reads.contains(&expr.id())
                    // Card 79: the Field spelling of the for stencil's
                    // control reads joins the same trap face (the
                    // audit's `for i = 1, arg.n` is live on the plain
                    // read).
                    || self.shape.for_control_reads.contains(&expr.id()))
                    && matches!(target_ty, Ty::Int | Ty::Flt)
                {
                    self.table_get_trap(get_reg, t_reg, key, &target_ty)
                } else {
                    self.table_get(get_reg, t_reg, key, &target_ty)
                };
                Ok(TypedReg {
                    reg: out,
                    ty: target_ty,
                })
            }
            Expr::Identifier { name, .. } => {
                let owner = self
                    .instance_chain
                    .first()
                    .copied()
                    .unwrap_or(InstanceId::ROOT);
                if let Some(&ptr) = self.shape.instances[&owner].creation_envs.get(&expr.id()) {
                    // Card F6b Stage 2b (the R3 return ABI): a compiled
                    // body's `return <capture-free fn>` carries the FN
                    // WORD — the env box the creation route would mint
                    // lives in the callee's isolated frame and would
                    // strand; the caller pairs the fn word with a null
                    // env instead.
                    if self.r3_return_word
                        && self.shape.env_faces.get(&ptr).is_none_or(|f| f.is_empty())
                    {
                        let r = self.next_reg();
                        self.emit(bridges::fn_ptr(
                            Reg::new(r),
                            format!("alm_fn_{}", ptr.raw()),
                        ));
                        return Ok(TypedReg {
                            reg: AnyReg::Ptr(Reg::new(r)),
                            ty: Ty::Closure(ptr),
                        });
                    }
                    let reg = self.mint_env(ptr)?;
                    return Ok(TypedReg {
                        reg: AnyReg::Ptr(reg),
                        ty: Ty::Closure(ptr),
                    });
                }
                // Card F6b Stage 2b round 2 (the R3 fn-word ABI): the
                // return of a closure-VALUED local (a compiled fn's own
                // parameter, `return a` in `Choose(c, a, b)`) carries
                // the fn word the pair recorded — the local's register
                // is the NULL env word, and the edge's value must be
                // the word so the return fold's phi joins fn words.
                if self.r3_return_word
                    && let Ok(local) = self.peek_var(name)
                    && matches!(local.ty, Ty::Closure(_) | Ty::ClosureSet(_))
                    && let crate::ir::AnyReg::Ptr(env_reg) = local.reg
                {
                    if let Some(fnp) = self.fat_fn_of(env_reg) {
                        return Ok(TypedReg {
                            reg: AnyReg::Ptr(fnp),
                            ty: local.ty,
                        });
                    }
                    if let Ty::Closure(node) = &local.ty
                        && self.shape.env_faces.get(node).is_none_or(|f| f.is_empty())
                    {
                        let r = self.next_reg();
                        self.emit(bridges::fn_ptr(
                            Reg::new(r),
                            format!("alm_fn_{}", node.raw()),
                        ));
                        return Ok(TypedReg {
                            reg: AnyReg::Ptr(Reg::new(r)),
                            ty: local.ty,
                        });
                    }
                }
                let local = self.read_var(name)?;
                if target.is_some() && reg != local.reg.id() {
                    let moved = self.emit_move_into(reg, local.reg);
                    Ok(TypedReg {
                        reg: moved,
                        ty: local.ty,
                    })
                } else {
                    Ok(TypedReg {
                        reg: local.reg,
                        ty: local.ty,
                    })
                }
            }
            Expr::BinaryOp {
                op: op @ (BinOp::And | BinOp::Or),
                left,
                right,
                ..
            } => {
                let l_reg = bool_of(self.lower_expr(left, None)?.reg)?;
                self.emit_arm_temp_frees(left);
                let then_block = self.new_block();
                let else_block = self.new_block();
                let join_block = self.new_block();
                self.terminate(Terminator::Branch {
                    cond: l_reg,
                    true_block: then_block,
                    false_block: else_block,
                });
                let and_op = matches!(op, BinOp::And);
                let (value_block, const_block, short_val) = if and_op {
                    (then_block, else_block, false)
                } else {
                    (else_block, then_block, true)
                };

                self.current_block = value_block;
                let v_reg = self.at_depth(|an| an.lower_expr(right, None))?.reg;
                let value_end = self.current_block;
                self.emit_arm_temp_frees(right);
                self.terminate(Terminator::Jump(join_block));

                self.current_block = const_block;
                let c_reg = self.next_reg();
                self.emit(bridges::load_bool(Reg::new(c_reg), short_val));
                let const_end = const_block;
                self.terminate(Terminator::Jump(join_block));

                self.current_block = join_block;
                let (t_end, t_reg, e_end, e_reg) = if and_op {
                    (value_end, v_reg, const_end, AnyReg::Bool(Reg::new(c_reg)))
                } else {
                    (const_end, AnyReg::Bool(Reg::new(c_reg)), value_end, v_reg)
                };
                self.emit(bridges::phi(
                    RegKind::Bool,
                    reg,
                    vec![(t_end, t_reg), (e_end, e_reg)],
                ));
                Ok(TypedReg {
                    reg: AnyReg::Bool(Reg::new(reg)),
                    ty: Ty::Bool,
                })
            }
            Expr::BinaryOp {
                op: op @ (BinOp::Equal | BinOp::NotEqual),
                left,
                right,
                ..
            } if self.shape.guarded_eq_reads.contains(&left.id())
                || self.shape.guarded_eq_reads.contains(&right.id()) =>
            {
                let (read, sibling) = if self.shape.guarded_eq_reads.contains(&left.id()) {
                    (left, right)
                } else {
                    (right, left)
                };
                self.lower_guarded_read(
                    read,
                    GuardedConsumer::EqScalar {
                        sibling,
                        negate: matches!(op, BinOp::NotEqual),
                    },
                    reg,
                )
            }
            Expr::BinaryOp {
                op: op @ (BinOp::Equal | BinOp::NotEqual),
                left,
                right,
                ..
            } if self.shape.two_probe_eqs.contains(&expr.id())
                && !(self.shape.nil_reads.contains(&left.id())
                    && self.shape.nil_reads.contains(&right.id())) =>
            {
                self.lower_two_probe_eq(left, right, matches!(op, BinOp::NotEqual), reg)
            }
            Expr::BinaryOp {
                op: op @ (BinOp::Equal | BinOp::NotEqual),
                left,
                right,
                ..
            } if self.any_cell_probe_eq(left, right) => {
                let read = if matches!(**left, Expr::Nil { .. }) {
                    right
                } else {
                    left
                };
                let negate = matches!(op, BinOp::NotEqual);
                let (t_reg, key, _) = self.lower_read_parts(read)?;
                self.lower_nil_tag_probe(t_reg, key, negate, reg)
            }
            Expr::BinaryOp {
                op, left, right, ..
            } => {
                let TypedReg {
                    reg: l_any,
                    ty: l_ty,
                } = self.lower_expr(left, None)?;
                let TypedReg {
                    reg: r_any,
                    ty: r_ty,
                } = self.lower_expr(right, None)?;
                if let Some(&v) = self.shape.eq_folds.get(&expr.id()) {
                    self.emit(bridges::load_bool(Reg::new(reg), v));
                    return Ok(TypedReg {
                        reg: AnyReg::Bool(Reg::new(reg)),
                        ty: Ty::Bool,
                    });
                }
                match op {
                    BinOp::Concat => {
                        if let (Expr::String { value: lv, .. }, Expr::String { value: rv, .. }) =
                            (left.as_ref(), right.as_ref())
                        {
                            let joined = format!("{lv}{rv}");
                            self.emit(bridges::load_string(Reg::new(reg), joined));
                            return Ok(TypedReg {
                                reg: AnyReg::Str(Reg::new(reg)),
                                ty: Ty::Str,
                            });
                        }
                        let l = str_lane(l_any)?;
                        let r = str_lane(r_any)?;
                        self.emit(bridges::str_concat(Reg::new(reg), l, r));
                        return Ok(TypedReg {
                            reg: AnyReg::Str(Reg::new(reg)),
                            ty: Ty::Str,
                        });
                    }
                    BinOp::Add => match num_pair(l_any, r_any)? {
                        NumPair::II(a, b) => self.num3(bridges::add, reg, a, b),
                        NumPair::FF(a, b) => self.num3(bridges::add, reg, a, b),
                    },
                    BinOp::Sub => match num_pair(l_any, r_any)? {
                        NumPair::II(a, b) => self.num3(bridges::sub, reg, a, b),
                        NumPair::FF(a, b) => self.num3(bridges::sub, reg, a, b),
                    },
                    BinOp::Mul => match num_pair(l_any, r_any)? {
                        NumPair::II(a, b) => self.num3(bridges::mul, reg, a, b),
                        NumPair::FF(a, b) => self.num3(bridges::mul, reg, a, b),
                    },
                    BinOp::Div => {
                        let l_reg = self.promote_to_float(l_any, &l_ty)?;
                        let r_reg = self.promote_to_float(r_any, &r_ty)?;
                        self.emit(bridges::div(Reg::new(reg), l_reg, r_reg));
                    }
                    BinOp::IntDiv => {
                        let rhs_const = const_of(right);
                        match num_pair(l_any, r_any)? {
                            NumPair::II(a, b) => self.num3r(bridges::int_div, reg, a, b, rhs_const),
                            NumPair::FF(a, b) => self.num3r(bridges::int_div, reg, a, b, rhs_const),
                        }
                    }
                    BinOp::Mod => {
                        let rhs_const = const_of(right);
                        match num_pair(l_any, r_any)? {
                            NumPair::II(a, b) => self.num3r(bridges::r#mod, reg, a, b, rhs_const),
                            NumPair::FF(a, b) => self.num3r(bridges::r#mod, reg, a, b, rhs_const),
                        }
                    }
                    BinOp::LessThan => match ord_pair(l_any, r_any)? {
                        OrdPair::II(a, b) => self.cmp3(bridges::less, reg, a, b),
                        OrdPair::FF(a, b) => self.cmp3(bridges::less, reg, a, b),
                        OrdPair::BB(a, b) => self.cmp3(bridges::less, reg, a, b),
                        OrdPair::SS(a, b) => self.cmp3(bridges::less, reg, a, b),
                        OrdPair::PP(a, b) => self.cmp3(bridges::less, reg, a, b),
                        OrdPair::AA(..) => panic!(
                            "an ordering comparison on Any boundary cells — \
                             the checker rejects ordering through the Any \
                             boundary before the lowerer runs"
                        ),
                    },
                    BinOp::GreaterThan => match ord_pair(l_any, r_any)? {
                        OrdPair::II(a, b) => self.cmp3(bridges::less, reg, b, a),
                        OrdPair::FF(a, b) => self.cmp3(bridges::less, reg, b, a),
                        OrdPair::BB(a, b) => self.cmp3(bridges::less, reg, b, a),
                        OrdPair::SS(a, b) => self.cmp3(bridges::less, reg, b, a),
                        OrdPair::PP(a, b) => self.cmp3(bridges::less, reg, b, a),
                        OrdPair::AA(..) => panic!(
                            "an ordering comparison on Any boundary cells — \
                             the checker rejects ordering through the Any \
                             boundary before the lowerer runs"
                        ),
                    },
                    BinOp::LessEq => match ord_pair(l_any, r_any)? {
                        OrdPair::II(a, b) => self.cmp3(bridges::leq, reg, a, b),
                        OrdPair::FF(a, b) => self.cmp3(bridges::leq, reg, a, b),
                        OrdPair::BB(a, b) => self.cmp3(bridges::leq, reg, a, b),
                        OrdPair::SS(a, b) => self.cmp3(bridges::leq, reg, a, b),
                        OrdPair::PP(a, b) => self.cmp3(bridges::leq, reg, a, b),
                        OrdPair::AA(..) => panic!(
                            "an ordering comparison on Any boundary cells — \
                             the checker rejects ordering through the Any \
                             boundary before the lowerer runs"
                        ),
                    },
                    BinOp::GreaterEq => match ord_pair(l_any, r_any)? {
                        OrdPair::II(a, b) => self.cmp3(bridges::geq, reg, a, b),
                        OrdPair::FF(a, b) => self.cmp3(bridges::geq, reg, a, b),
                        OrdPair::BB(a, b) => self.cmp3(bridges::geq, reg, a, b),
                        OrdPair::SS(a, b) => self.cmp3(bridges::geq, reg, a, b),
                        OrdPair::PP(a, b) => self.cmp3(bridges::geq, reg, a, b),
                        OrdPair::AA(..) => panic!(
                            "an ordering comparison on Any boundary cells — \
                             the checker rejects ordering through the Any \
                             boundary before the lowerer runs"
                        ),
                    },
                    BinOp::Equal => match ord_pair(l_any, r_any)? {
                        OrdPair::II(a, b) => self.cmp3(bridges::eq, reg, a, b),
                        OrdPair::FF(a, b) => self.cmp3(bridges::eq, reg, a, b),
                        OrdPair::BB(a, b) => self.cmp3(bridges::eq, reg, a, b),
                        OrdPair::SS(a, b) => self.cmp3(bridges::eq, reg, a, b),
                        OrdPair::PP(a, b) => self.cmp3(bridges::eq, reg, a, b),
                        OrdPair::AA(a, b) => self.cmp3(bridges::eq, reg, a, b),
                    },
                    BinOp::NotEqual => {
                        let e = self.next_reg();
                        match ord_pair(l_any, r_any)? {
                            OrdPair::II(a, b) => self.cmp3(bridges::eq, e, a, b),
                            OrdPair::FF(a, b) => self.cmp3(bridges::eq, e, a, b),
                            OrdPair::BB(a, b) => self.cmp3(bridges::eq, e, a, b),
                            OrdPair::SS(a, b) => self.cmp3(bridges::eq, e, a, b),
                            OrdPair::PP(a, b) => self.cmp3(bridges::eq, e, a, b),
                            OrdPair::AA(a, b) => self.cmp3(bridges::eq, e, a, b),
                        }
                        self.emit(bridges::not(Reg::new(reg), Reg::new(e)));
                    }
                    BinOp::And | BinOp::Or => unreachable!(),
                }
                let ty = match op {
                    BinOp::LessThan
                    | BinOp::GreaterThan
                    | BinOp::LessEq
                    | BinOp::GreaterEq
                    | BinOp::Equal
                    | BinOp::NotEqual => Ty::Bool,
                    BinOp::Div => Ty::Flt,
                    _ => {
                        if matches!(l_ty, Ty::Flt) || matches!(r_ty, Ty::Flt) {
                            Ty::Flt
                        } else {
                            Ty::Int
                        }
                    }
                };
                Ok(TypedReg {
                    reg: repr_of(&ty).reg(reg),
                    ty,
                })
            }
            Expr::UnaryOp { op, expr, .. } => match op {
                UnOp::Neg => {
                    let TypedReg {
                        reg: x_any,
                        ty: x_ty,
                    } = self.lower_expr(expr, None)?;
                    let out = match num_single(x_any)? {
                        NumSingle::I(x) => {
                            self.neg1(reg, x);
                            AnyReg::Int(Reg::new(reg))
                        }
                        NumSingle::F(x) => {
                            self.neg1(reg, x);
                            AnyReg::Float(Reg::new(reg))
                        }
                    };
                    Ok(TypedReg { reg: out, ty: x_ty })
                }
                UnOp::Not => {
                    let x_reg = bool_of(self.lower_expr(expr, None)?.reg)?;
                    self.emit(bridges::not(Reg::new(reg), x_reg));
                    Ok(TypedReg {
                        reg: AnyReg::Bool(Reg::new(reg)),
                        ty: Ty::Bool,
                    })
                }
                UnOp::Len => {
                    if let Expr::String { value: s, .. } = expr.as_ref() {
                        self.emit(bridges::load_int(Reg::new(reg), s.len() as i64));
                        return Ok(TypedReg {
                            reg: AnyReg::Int(Reg::new(reg)),
                            ty: Ty::Int,
                        });
                    }
                    let TypedReg { reg: v, ty } = self.lower_expr(expr, None)?;
                    match ty {
                        Ty::Str => {
                            let s_reg = str_lane(v)?;
                            self.emit(bridges::str_len(Reg::new(reg), s_reg));
                            Ok(TypedReg {
                                reg: AnyReg::Int(Reg::new(reg)),
                                ty: Ty::Int,
                            })
                        }
                        Ty::Any => {
                            let a_reg = any_of(v)?;
                            self.emit(bridges::any_len(Reg::new(reg), a_reg));
                            Ok(TypedReg {
                                reg: AnyReg::Int(Reg::new(reg)),
                                ty: Ty::Int,
                            })
                        }
                        Ty::Tbl(_) | Ty::Unknown(_) => {
                            let t_reg = ptr_of(v)?;
                            self.emit(bridges::table_len(Reg::new(reg), t_reg));
                            Ok(TypedReg {
                                reg: AnyReg::Int(Reg::new(reg)),
                                ty: Ty::Int,
                            })
                        }
                        _ => panic!(
                            "'#' requires a String, table, or Any operand — \
                             the checker rejects every other operand face \
                             before the lowerer runs"
                        ),
                    }
                }
            },
        }
    }
}
