use super::*;

impl<'a> IrLowerer<'a> {
    pub(super) fn lookup_layout_for(&self, expr: &Expr) -> Result<LayoutVerdict, LowerError> {
        match expr {
            Expr::TableCtor { .. } => {
                if let Some(&site_id) = self.shape.sites.get(&expr.id()) {
                    Ok(self.shape.layouts[site_id])
                } else {
                    Ok(LayoutVerdict::default())
                }
            }
            Expr::Identifier { name, .. } => Ok(self.peek_var(name)?.layout),
            Expr::Index { obj, .. } => self.lookup_layout_for(obj),
            _ => Ok(LayoutVerdict::default()),
        }
    }

    pub(super) fn lower_builtin_call(
        &mut self,
        verb: BuiltinVerb,
        args: &[Expr],
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        match verb {
            BuiltinVerb::Assert => {
                let TypedReg { reg: c, .. } = self.lower_expr(&args[0], None)?;
                let cond = bool_of(c)?;
                let msg = if let Some(msg_expr) = args.get(1) {
                    let TypedReg { reg: m, .. } = self.lower_expr(msg_expr, None)?;
                    str_lane(m)?
                } else {
                    let m = self.next_reg();
                    self.emit(bridges::load_string(
                        Reg::new(m),
                        "assertion failed!".to_string(),
                    ));
                    Reg::new(m)
                };
                self.emit(bridges::assert_guard(cond, msg));
                Ok(TypedReg {
                    reg: AnyReg::Bool(cond),
                    ty: Ty::Bool,
                })
            }
            BuiltinVerb::Error => {
                let TypedReg { reg: m, .. } = self.lower_expr(&args[0], None)?;
                let msg = str_lane(m)?;
                self.emit(bridges::error_raise(msg));
                Ok(TypedReg {
                    reg: AnyReg::Str(msg),
                    ty: Ty::Str,
                })
            }
            BuiltinVerb::ToNumber => {
                if let Expr::String { value, .. } = &args[0] {
                    let n: i64 = value
                        .parse()
                        .expect("the checker rejected non-digit literals");
                    self.emit(bridges::load_int(Reg::new(reg), n));
                    return Ok(TypedReg {
                        reg: AnyReg::Int(Reg::new(reg)),
                        ty: Ty::Int,
                    });
                }
                let TypedReg { reg: s, .. } = self.lower_expr(&args[0], None)?;
                let s = str_lane(s)?;
                self.emit(bridges::str_to_number(Reg::new(reg), s));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
        }
    }

    pub(super) fn lower_ffi_call(
        &mut self,
        call: &Expr,
        args: &[Expr],
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        let verb = self.shape.ffi_verbs.get(&call.id()).cloned().expect(
            "a dotted call site carries no resolved verb — the \
                 checker records a verb for every checker-accepted \
                 dotted call",
        );
        match verb {
            FfiVerb::Load => {
                let path = self.lower_expr(&args[0], None)?;
                let path_reg = pooled_ptr_of(path.reg)?;
                self.emit(bridges::ffi_load(Reg::new(reg), path_reg));
                Ok(TypedReg {
                    reg: AnyReg::Ptr(Reg::new(reg)),
                    ty: Ty::FfiLib,
                })
            }
            FfiVerb::ArgKind => {
                let lib = self.lower_expr(&args[0], None)?;
                let lib_reg = pooled_ptr_of(lib.reg)?;
                self.emit(bridges::ffi_arg_kind(Reg::new(reg), lib_reg));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            FfiVerb::Cdef => Ok(TypedReg {
                reg: AnyReg::Int(Reg::new(reg)),
                ty: Ty::Ffi,
            }),
            FfiVerb::New { .. } => {
                let FfiMint { elem, capacity, .. } =
                    self.shape.ffi_mints.get(&call.id()).cloned().expect(
                        "a checker-accepted ffi.new carries its mint fact — \
                         elem and capacity recorded at the choke point",
                    );
                let len_witness = bridges::choose_len(
                    self.shape,
                    self.shape.sites.get(&call.id()).copied(),
                    self.surface,
                );
                self.emit(bridges::table_new(
                    Reg::new(reg),
                    elem.clone(),
                    NewFlags {
                        sparse: false,
                        contains_tables: false,
                        len_policy: match len_witness {
                            bridges::LenWitness::Stamp => LenPolicy::Reserve,
                            bridges::LenWitness::Policy(p) => p,
                        },
                    },
                ));
                self.reg_len_policies.insert(
                    reg,
                    match len_witness {
                        bridges::LenWitness::Stamp => LenPolicy::Reserve,
                        bridges::LenWitness::Policy(p) => p,
                    },
                );
                let cap_reg = self.next_reg();
                self.emit(bridges::load_int(Reg::new(cap_reg), capacity));
                self.emit_table_reserve(Reg::new(reg), Reg::new(cap_reg), None);
                Ok(TypedReg {
                    reg: AnyReg::Ptr(Reg::new(reg)),
                    ty: Ty::Tbl(Box::new(elem)),
                })
            }
            FfiVerb::Sizeof { bytes } => {
                self.emit(bridges::load_int(Reg::new(reg), bytes));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            FfiVerb::AsyncCreate => {
                let lib = self.lower_expr(&args[0], None)?;
                let lib_reg = pooled_ptr_of(lib.reg)?;
                self.emit(bridges::async_create(Reg::new(reg), lib_reg));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            FfiVerb::AsyncResume => {
                let handle = self.lower_expr(&args[0], None)?;
                let handle_reg = int_of(handle.reg)?;
                let tbl = self.lower_expr(&args[1], None)?;
                let tbl_reg = ptr_of(tbl.reg)?;
                self.emit(bridges::async_resume(Reg::new(reg), handle_reg, tbl_reg));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            FfiVerb::AsyncYield => {
                let value = self.lower_expr(&args[0], None)?;
                let value_reg = int_of(value.reg)?;
                self.emit(bridges::async_yield(Reg::new(reg), value_reg));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            FfiVerb::AsyncStatus => {
                let handle = self.lower_expr(&args[0], None)?;
                let handle_reg = int_of(handle.reg)?;
                self.emit(bridges::async_status(Reg::new(reg), handle_reg));
                Ok(TypedReg {
                    reg: AnyReg::Str(Reg::new(reg)),
                    ty: Ty::Str,
                })
            }
            FfiVerb::AsyncClose => {
                let handle = self.lower_expr(&args[0], None)?;
                let handle_reg = int_of(handle.reg)?;
                self.emit(bridges::async_close(Reg::new(reg), handle_reg));
                Ok(TypedReg {
                    reg: AnyReg::Int(Reg::new(reg)),
                    ty: Ty::Int,
                })
            }
            FfiVerb::Drive { base, sym } => {
                let local = self.read_var(&base)?;
                let lib_reg = pooled_ptr_of(local.reg)?;
                let arg = self.lower_expr(&args[0], None)?;
                let arg_reg = ptr_of(arg.reg)?;
                self.emit(bridges::ffi_call(lib_reg, sym, arg_reg));
                self.emit(bridges::load_null(Reg::new(reg)));
                Ok(TypedReg {
                    reg: AnyReg::Ptr(Reg::new(reg)),
                    ty: Ty::Ffi,
                })
            }
        }
    }
}
