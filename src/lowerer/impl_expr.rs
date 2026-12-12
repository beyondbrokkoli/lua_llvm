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
                // Tier 3b-i: the nil literal reaches the lowerer in
                // exactly two shapes, both under --nil=minimal's
                // eq-probe opening — the checker's release-only law
                // keeps every other position refused, and the `t = nil`
                // release never lowers through here (the assignment
                // path intercepts it). Both shapes are eq operands:
                //   - the folded comparison's operand — t[3] == nil
                //     with t[3] proven absent folds at the checker, and
                //     the eq_folds consume discards both operand mints,
                //     this one included (still total: the reg exists);
                //   - the probe comparison's sibling — t[j] == nil with
                //     t[j] Indeterminate or Present. The probe operand
                //     minted the presence call (alm_tbl_has, an i64
                //     bool) and THIS operand mints the zero it is
                //     compared against: has == 0 IS `== nil`, and the
                //     NotEqual arm's eq-then-not IS `~= nil`. The mint
                //     is the comparator, never a nil VALUE — the
                //     dialect still has none (A1: nil is not a value;
                //     the release law stands).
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
                        Ok(local) if matches!(local.ty, Ty::Closure(_)) => Some(ptr_of(local.reg)?),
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
                self.fn_frames.push((frame_base, frame_depth));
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
                                // the capture reads the binding its closure
                                // pinned at creation (name, depth, binding_gen) —
                                // through the shadow archive when a
                                // Lua-legal redeclaration displaced it
                                let binding_gen = gens.and_then(|g| g.get(n)).copied().unwrap_or(0);
                                let owner = an.capture_owner(n, *d, binding_gen)?;
                                let view = if let Some(cell) = owner.cell {
                                    Local {
                                        reg: owner.reg,
                                        cell: Some(cell),
                                        cell_owns: owner.cell_owns,
                                        capture: None,
                                        ty: owner.ty,
                                        layout: owner.layout,
                                        binding_gen: owner.binding_gen,
                                    }
                                } else {
                                    Local {
                                        reg: owner.reg,
                                        cell: None,
                                        cell_owns: false,
                                        capture: Some(*d),
                                        ty: owner.ty,
                                        layout: owner.layout,
                                        binding_gen: owner.binding_gen,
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
                    match scope_key {
                        Some(key) => an.emit_scope_frees(key),
                        None => Ok(()),
                    }
                })?;
                self.fn_frames.pop();
                let result = self.finalize_return_ctx()?.expect(
                    "an inline call produced no value — the minted body \
                     carries a valued return (the checker's R15 gate)",
                );
                if let Some(classes) = self.shape.call_tags.get(&expr.id()).cloned() {
                    let exit = self.current_block;
                    let edge_blocks: Vec<BlockId> = self.blocks[exit]
                        .instrs
                        .iter()
                        .find_map(|i| match i.view() {
                            Instr::Phi(p) => Some(p.arg_blocks().to_vec()),
                            _ => None,
                        })
                        .unwrap_or_default();
                    if edge_blocks.len() < classes.len() {
                        panic!(
                            "a tagged call's return edges went missing — the \
                             phi carries one edge per tag class"
                        );
                    }
                    let mut tag_args: Vec<(BlockId, AnyReg)> = Vec::new();
                    for (i, &b) in edge_blocks.iter().enumerate() {
                        let class = classes.get(i).copied().unwrap_or(false);
                        let r = self.next_reg();
                        let block = &mut self.blocks[b];
                        block.locs.push(self.cur_loc);
                        block.instrs.push(bridges::load_bool(Reg::new(r), class));
                        tag_args.push((b, AnyReg::Bool(Reg::new(r))));
                    }
                    let tag_reg = self.next_reg();
                    self.emit(bridges::phi(RegKind::Bool, tag_reg, tag_args));
                    self.call_tag_regs.insert(expr.id(), Reg::new(tag_reg));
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

                let contains_tables = matches!(elem, crate::shape::Ty::Tbl(_))
                    && (has_inline_tables || is_stored_parent);

                let mut elem_regs = Vec::with_capacity(entries.len());
                for (key, e) in entries {
                    let TypedReg { reg: r, .. } = self.lower_expr(e, None)?;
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
                let new_elem = if has_closure_fields {
                    Ty::Str
                } else {
                    elem.clone()
                };
                self.emit(bridges::table_new(tbl, new_elem, flags));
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
                // Card 13d: a proven-absent read mints the nil value
                // without touching the table — the cell holds no value on
                // any path, so no access face rides it (the table's own
                // repr is untouched; Reg<Any> carries Ty::Any).
                if self.shape.nil_reads.contains(&expr.id()) {
                    self.emit(bridges::load_any_nil(Reg::new(reg)));
                    return Ok(TypedReg {
                        reg: AnyReg::Any(Reg::new(reg)),
                        ty: Ty::Any,
                    });
                }
                // Tier 3b: box-on-exit (Card 20). The walk recorded this
                // read as a VALUE consumer's read (print's direct arg, or
                // a Table<Any> store's direct RHS — nil_reads subtracted,
                // so a proven-absent read never arrives: it minted the
                // nil value above). The diamond lowers obj and key once,
                // probes presence, and joins the consumer's own output:
                // present packs the plain typed load, absent mints the
                // nil value — the zero-fill miss never leaves the typed
                // world. Present is not a tracked tier: a present read
                // rides the same diamond, the runtime answer is the
                // arbiter. The set is disjoint from the probe/trap/store
                // sets by construction (one node, one parent consumer).
                if self.shape.box_exit_reads.contains(&expr.id()) {
                    let face = self.elem_face_of(obj)?;
                    if pinned_scalar(&face) || matches!(face, Ty::Any) {
                        return self.lower_guarded_read(expr, GuardedConsumer::BoxAny, reg);
                    }
                }
                // a box-exit read whose converged face the diamond cannot
                // carry — a row (Ptr), a byte, an unresolved face —
                // downgrades to the plain path here: the honest miss
                // (Card 19's router law — the diamond packs the typed
                // load into a dynamic cell, and a dynamic cell holds
                // scalars; the record-time face is per-pass, so the
                // converged face at this site is the router, never the
                // walk's record). A pinned scalar packs; an Any cell is
                // ALREADY the packed form (pack_any is the identity on
                // it), so the Any face keeps its route.
                let t_any = self.lower_expr(obj, None)?.reg;
                let key = self.lower_index_key(key)?;
                let target_ty = self.elem_face_of(obj)?;
                let t_reg = ptr_of(t_any)?;
                // Tier 3b-i: the presence probe. The walk recorded this
                // read as a nil-comparison operand (probe_reads —
                // nil_reads subtracted, so a proven-absent operand never
                // arrives: its comparison folded). The probe mints the
                // presence call INSTEAD of the load — the comparison
                // never consumes the cell's value, only its presence (A1
                // F2: no value test for nil on the unboxed faces) — so
                // it rides every elem face and both key lanes,
                // repr-independent. The Any face does NOT arrive here:
                // Card 25 routes it at the eq (the nil-tag diamond — the
                // stored nil's NaN64 tag is testable and presence alone
                // cannot answer). The
                // probe check comes FIRST: the trap set is disjoint by
                // construction (one node cannot sit under both an
                // arithmetic pair and an eq-nil), but the probe is the
                // only branch whose reg is not the value.
                if self.shape.probe_reads.contains(&expr.id()) {
                    self.emit(bridges::table_has(Reg::new(reg), t_reg, key));
                    return Ok(TypedReg {
                        reg: AnyReg::Int(Reg::new(reg)),
                        ty: target_ty,
                    });
                }
                // Tier 3b-iv: the store trap. The walk recorded this
                // read as a store's DIRECT RHS (trap_store_reads —
                // nil_reads subtracted, so a proven-absent RHS never
                // arrives: it types Any and the existing store typing
                // rules refuse; the destination gate rode the
                // evaluation, so a Table<Any> destination never arrives
                // either — its nil RHS is expressible alm, Card 20's
                // box-on-exit owns it). The trap rides an int key and a
                // scalar or ptr face — the faces a homogeneous store
                // consumes (the ptr lane is wired here where the arith
                // trap downgrades: a nil RHS poisons a Table<Str> or
                // row cell exactly as it poisons a scalar cell); the
                // str-KEY store downgrades (no skey trap symbol — Q11's
                // gate), everything else is the plain get, the honest
                // downgrade. The fatal fires on the READ, before any
                // store lands.
                let out = if self.shape.trap_store_reads.contains(&expr.id())
                    && matches!(key, TableKey::Int(_))
                    && matches!(
                        target_ty,
                        Ty::Int | Ty::Flt | Ty::Bool | Ty::Str | Ty::Tbl(_)
                    ) {
                    self.table_get_trap_store(reg, t_reg, key, &target_ty)
                } else if self.shape.trap_reads.contains(&expr.id())
                    && matches!(key, TableKey::Int(_))
                    && matches!(target_ty, Ty::Int | Ty::Flt)
                {
                    // No Bool member: arithmetic on a Boolean refuses at
                    // compile time (numeric_operand's Int/Flt gate — the
                    // and/or strictness law's sibling), so a Bool read can
                    // never sit in trap_reads and the arm was dead. The
                    // store trap's gate keeps its Bool member — the store
                    // consumes a Boolean cell, and a nil RHS landing there
                    // is exactly the poison Card 19's trap exists for.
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
                // The Field consume micro-card (D1 exit criterion 3): a
                // proven-absent dot read mints the nil value without
                // touching the table — the same consume the bracket arm
                // owns (the cell holds no value on any path, so no
                // access face rides it; Reg<Any> carries Ty::Any).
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
                let out = self.table_get(get_reg, t_reg, TableKey::Str(Reg::new(k)), &target_ty);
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
                    let reg = self.mint_env(ptr)?;
                    return Ok(TypedReg {
                        reg: AnyReg::Ptr(reg),
                        ty: Ty::Closure(ptr),
                    });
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
                // Tier 3b: the guarded value's eq-scalar face (Card 20).
                // The walk recorded exactly one operand — a bracket read
                // beside a never-nil scalar-or-table sibling (nil_reads
                // subtracted, so a proven-absent operand never arrives:
                // its comparison folded). The diamond lowers obj, key and
                // the sibling ONCE each before the branch (source order:
                // obj, key, sibling, probe — a side-effecting sibling
                // keeps its effects), probes presence, and joins Bool:
                // present compares the plain typed load, absent bakes the
                // nil comparison's own answer (false for ==, true for
                // ~=). ZERO boxing — the comparison never touches a
                // dynamic cell.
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
                // Tier 3b: the two-probe comparison (Card 21). The walk
                // recorded the eq — both operands bracket reads, and
                // NOT both proven absent (the 13d fold's own arm owns
                // that shape and answers it nil == nil's true). The
                // plain path's zero-fill misses would answer the
                // comparison (0 == 0's true where the Luas answer
                // nil == 0's false — measured live on both lanes before
                // the card), so both presences are probed and the
                // tree/reduction answers from presence first. ZERO new
                // IR variants, ZERO new runtime symbols — the tree is
                // table_has + Branch + the plain typed get, the
                // reduction the probe's own mint.
                self.lower_two_probe_eq(left, right, matches!(op, BinOp::NotEqual), reg)
            }
            Expr::BinaryOp {
                op: op @ (BinOp::Equal | BinOp::NotEqual),
                left,
                right,
                ..
            } if self.any_cell_probe_eq(left, right) => {
                // Tier 3b: the nil-tag probe face (Card 25 — Q6's
                // ruling, nil.md §1). A PRESENT Table<Any> cell
                // can hold the nil VALUE — `a[0] = t[2]` with t[2]
                // proven absent stores ALM_ANY_NIL (the nil_read
                // consume) — and the presence answer cannot see it
                // (the Card 21 residual, measured): the bare
                // `has == 0` mint answered `== nil` false where the
                // Luas answer nil == nil's true. Q6 narrows A1 F2 to
                // UNBOXED cells — the stored nil carries the NaN64 nil
                // tag and IS testable — so the Any face's probe lowers
                // through the guarded diamond: the presence call
                // answers absence, and the present path inspects the
                // loaded cell against ALM_ANY_NIL with alm_any_eq (the
                // Card 15 symbol). ZERO new IR variants, ZERO new
                // runtime symbols. The unboxed faces keep the bare
                // mint below (their cells cannot hold nil — the store
                // typing rules refuse the RHS; presence alone stays
                // exact). The nil operand never lowers: it is the
                // comparator the diamond bakes (absent IS nil == nil's
                // answer; present compares against the minted nil
                // value), and a literal carries no side effects to
                // order.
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
                // Card 13d: the checker folded this comparison onto a
                // constant — one operand is a proven-absent read and the
                // other is a pinned scalar (or both are). Both operands
                // are already lowered, so a side-effecting operand keeps
                // its effects in source order; the constant then
                // discards both regs.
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
