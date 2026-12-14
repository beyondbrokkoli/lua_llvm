use super::*;

pub(super) enum GuardedConsumer<'a> {
    EqScalar { sibling: &'a Expr, negate: bool },
    BoxAny,
}

impl<'a> IrLowerer<'a> {
    pub(super) fn lower_read_parts(
        &mut self,
        read: &Expr,
    ) -> Result<(Reg<Ptr>, TableKey, Ty), LowerError> {
        let Expr::Index { obj, key, .. } = read else {
            panic!(
                "the guarded value lowers a bracket read — this path's \
                 read set records Expr::Index only (the trap recorders \
                 admit Field reads since Card 50, but they lower through \
                 the trap faces, never this path)"
            );
        };
        let t_any = self.lower_expr(obj, None)?.reg;
        let key = self.lower_index_key(key)?;
        let target_ty = self.elem_face_of(obj)?;
        let t_reg = ptr_of(t_any)?;
        Ok((t_reg, key, target_ty))
    }

    pub(super) fn lower_guarded_read(
        &mut self,
        read: &Expr,
        consumer: GuardedConsumer<'_>,
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        let (t_reg, key, target_ty) = self.lower_read_parts(read)?;
        let sibling = match &consumer {
            GuardedConsumer::EqScalar { sibling, .. } => Some(self.lower_expr(sibling, None)?.reg),
            GuardedConsumer::BoxAny => None,
        };
        let has = self.next_reg();
        self.emit(bridges::table_has(Reg::new(has), t_reg, key));
        let zero = self.next_reg();
        self.emit(bridges::load_int(Reg::new(zero), 0));
        let cond = self.next_reg();
        self.cmp3(bridges::less::<Int>, cond, Reg::new(zero), Reg::new(has));
        let present_bb = self.new_block();
        let absent_bb = self.new_block();
        let join_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond: Reg::new(cond),
            true_block: present_bb,
            false_block: absent_bb,
        });
        self.current_block = present_bb;
        let load_reg = self.next_reg();
        let load = self.table_get(load_reg, t_reg, key, &target_ty);
        let (present_end, present_val, joined) = match &consumer {
            GuardedConsumer::EqScalar { negate, .. } => {
                let cmp = self.next_reg();
                match ord_pair(
                    load,
                    sibling.expect(
                        "the eq-scalar consumer carries its sibling — the eq \
                     arm built it beside the recorded read",
                    ),
                )? {
                    OrdPair::II(a, b) => self.cmp3(bridges::eq, cmp, a, b),
                    OrdPair::FF(a, b) => self.cmp3(bridges::eq, cmp, a, b),
                    OrdPair::BB(a, b) => self.cmp3(bridges::eq, cmp, a, b),
                    OrdPair::SS(a, b) => self.cmp3(bridges::eq, cmp, a, b),
                    OrdPair::PP(a, b) => self.cmp3(bridges::eq, cmp, a, b),
                    OrdPair::AA(a, b) => self.cmp3(bridges::eq, cmp, a, b),
                }
                let val = if *negate {
                    let n = self.next_reg();
                    self.emit(bridges::not(Reg::new(n), Reg::new(cmp)));
                    AnyReg::Bool(Reg::new(n))
                } else {
                    AnyReg::Bool(Reg::new(cmp))
                };
                (present_bb, val, RegKind::Bool)
            }
            GuardedConsumer::BoxAny => {
                let boxed = self.pack_any(load)?;
                (present_bb, boxed, RegKind::Any)
            }
        };
        self.terminate(Terminator::Jump(join_bb));
        self.current_block = absent_bb;
        let absent_reg = self.next_reg();
        let absent_val = match &consumer {
            GuardedConsumer::EqScalar { negate, .. } => {
                self.emit(bridges::load_bool(Reg::new(absent_reg), *negate));
                AnyReg::Bool(Reg::new(absent_reg))
            }
            GuardedConsumer::BoxAny => {
                self.emit(bridges::load_any_nil(Reg::new(absent_reg)));
                AnyReg::Any(Reg::new(absent_reg))
            }
        };
        self.terminate(Terminator::Jump(join_bb));
        self.current_block = join_bb;
        self.emit(bridges::phi(
            joined,
            reg,
            vec![(present_end, present_val), (absent_bb, absent_val)],
        ));
        Ok(match joined {
            RegKind::Bool => TypedReg {
                reg: AnyReg::Bool(Reg::new(reg)),
                ty: Ty::Bool,
            },
            _ => TypedReg {
                reg: AnyReg::Any(Reg::new(reg)),
                ty: Ty::Any,
            },
        })
    }

    pub(super) fn lower_two_probe_eq(
        &mut self,
        left: &Expr,
        right: &Expr,
        negate: bool,
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        match (
            self.shape.nil_reads.contains(&left.id()),
            self.shape.nil_reads.contains(&right.id()),
        ) {
            (false, false) => self.lower_two_probe_tree(left, right, negate, reg),
            (false, true) => self.lower_nil_sibling_eq(left, right, true, negate, reg),
            (true, false) => self.lower_nil_sibling_eq(right, left, false, negate, reg),
            (true, true) => unreachable!(
                "the evaluator excluded the both-absent eq — the 13d \
                 fold's own arm answers it nil == nil's true"
            ),
        }
    }

    fn lower_two_probe_tree(
        &mut self,
        left: &Expr,
        right: &Expr,
        negate: bool,
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        let (lt_reg, lkey, lty) = self.lower_read_parts(left)?;
        let (rt_reg, rkey, rty) = self.lower_read_parts(right)?;
        let has_l = self.next_reg();
        self.emit(bridges::table_has(Reg::new(has_l), lt_reg, lkey));
        let has_r = self.next_reg();
        self.emit(bridges::table_has(Reg::new(has_r), rt_reg, rkey));
        let same = self.next_reg();
        self.cmp3(bridges::eq::<Int>, same, Reg::new(has_l), Reg::new(has_r));
        let mismatch_bb = self.new_block();
        let same_bb = self.new_block();
        let join_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond: Reg::new(same),
            true_block: same_bb,
            false_block: mismatch_bb,
        });
        self.current_block = mismatch_bb;
        let m = self.next_reg();
        self.emit(bridges::load_bool(Reg::new(m), negate));
        self.terminate(Terminator::Jump(join_bb));
        self.current_block = same_bb;
        let zero = self.next_reg();
        self.emit(bridges::load_int(Reg::new(zero), 0));
        let absent_cond = self.next_reg();
        self.cmp3(
            bridges::eq::<Int>,
            absent_cond,
            Reg::new(has_l),
            Reg::new(zero),
        );
        let absent_bb = self.new_block();
        let present_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond: Reg::new(absent_cond),
            true_block: absent_bb,
            false_block: present_bb,
        });
        self.current_block = absent_bb;
        let a = self.next_reg();
        self.emit(bridges::load_bool(Reg::new(a), !negate));
        self.terminate(Terminator::Jump(join_bb));
        self.current_block = present_bb;
        let ll = self.next_reg();
        let load_l = self.table_get(ll, lt_reg, lkey, &lty);
        let rl = self.next_reg();
        let load_r = self.table_get(rl, rt_reg, rkey, &rty);
        let cmp = self.next_reg();
        match ord_pair(load_l, load_r)? {
            OrdPair::II(x, y) => self.cmp3(bridges::eq, cmp, x, y),
            OrdPair::FF(x, y) => self.cmp3(bridges::eq, cmp, x, y),
            OrdPair::BB(x, y) => self.cmp3(bridges::eq, cmp, x, y),
            OrdPair::SS(x, y) => self.cmp3(bridges::eq, cmp, x, y),
            OrdPair::PP(x, y) => self.cmp3(bridges::eq, cmp, x, y),
            OrdPair::AA(x, y) => self.cmp3(bridges::eq, cmp, x, y),
        }
        let present_val = if negate {
            let n = self.next_reg();
            self.emit(bridges::not(Reg::new(n), Reg::new(cmp)));
            AnyReg::Bool(Reg::new(n))
        } else {
            AnyReg::Bool(Reg::new(cmp))
        };
        self.terminate(Terminator::Jump(join_bb));
        self.current_block = join_bb;
        self.emit(bridges::phi(
            RegKind::Bool,
            reg,
            vec![
                (mismatch_bb, AnyReg::Bool(Reg::new(m))),
                (absent_bb, AnyReg::Bool(Reg::new(a))),
                (present_bb, present_val),
            ],
        ));
        Ok(TypedReg {
            reg: AnyReg::Bool(Reg::new(reg)),
            ty: Ty::Bool,
        })
    }

    fn lower_nil_sibling_eq(
        &mut self,
        read: &Expr,
        absent: &Expr,
        read_is_left: bool,
        negate: bool,
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        let (t_reg, key, face) = if read_is_left {
            let parts = self.lower_read_parts(read)?;
            let _ = self.lower_expr(absent, None)?;
            parts
        } else {
            let _ = self.lower_expr(absent, None)?;
            self.lower_read_parts(read)?
        };
        if matches!(face, Ty::Any) {
            return self.lower_nil_tag_probe(t_reg, key, negate, reg);
        }
        let has = self.next_reg();
        self.emit(bridges::table_has(Reg::new(has), t_reg, key));
        let zero = self.next_reg();
        self.emit(bridges::load_int(Reg::new(zero), 0));
        if negate {
            let eq_reg = self.next_reg();
            self.cmp3(bridges::eq::<Int>, eq_reg, Reg::new(has), Reg::new(zero));
            self.emit(bridges::not(Reg::new(reg), Reg::new(eq_reg)));
        } else {
            self.cmp3(bridges::eq::<Int>, reg, Reg::new(has), Reg::new(zero));
        }
        Ok(TypedReg {
            reg: AnyReg::Bool(Reg::new(reg)),
            ty: Ty::Bool,
        })
    }

    pub(super) fn lower_nil_tag_probe(
        &mut self,
        t_reg: Reg<Ptr>,
        key: TableKey,
        negate: bool,
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        let has = self.next_reg();
        self.emit(bridges::table_has(Reg::new(has), t_reg, key));
        let zero = self.next_reg();
        self.emit(bridges::load_int(Reg::new(zero), 0));
        let cond = self.next_reg();
        self.cmp3(bridges::less::<Int>, cond, Reg::new(zero), Reg::new(has));
        let present_bb = self.new_block();
        let absent_bb = self.new_block();
        let join_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond: Reg::new(cond),
            true_block: present_bb,
            false_block: absent_bb,
        });
        self.current_block = present_bb;
        let load_reg = self.next_reg();
        let load = self.table_get(load_reg, t_reg, key, &Ty::Any);
        let nil_val = self.next_reg();
        self.emit(bridges::load_any_nil(Reg::new(nil_val)));
        let tag = self.next_reg();
        match ord_pair(load, AnyReg::Any(Reg::new(nil_val)))? {
            OrdPair::AA(a, b) => self.cmp3(bridges::eq, tag, a, b),
            _ => unreachable!(
                "the Any face loads an Any cell — the tag compare is \
                 AA by construction"
            ),
        }
        let present_val = if negate {
            let n = self.next_reg();
            self.emit(bridges::not(Reg::new(n), Reg::new(tag)));
            AnyReg::Bool(Reg::new(n))
        } else {
            AnyReg::Bool(Reg::new(tag))
        };
        self.terminate(Terminator::Jump(join_bb));
        self.current_block = absent_bb;
        let absent_reg = self.next_reg();
        self.emit(bridges::load_bool(Reg::new(absent_reg), !negate));
        self.terminate(Terminator::Jump(join_bb));
        self.current_block = join_bb;
        self.emit(bridges::phi(
            RegKind::Bool,
            reg,
            vec![
                (present_bb, present_val),
                (absent_bb, AnyReg::Bool(Reg::new(absent_reg))),
            ],
        ));
        Ok(TypedReg {
            reg: AnyReg::Bool(Reg::new(reg)),
            ty: Ty::Bool,
        })
    }

    pub(super) fn any_cell_probe_eq(&self, left: &Expr, right: &Expr) -> bool {
        let read = match (left, right) {
            (Expr::Nil { .. }, r) if !matches!(r, Expr::Nil { .. }) => r,
            (l, Expr::Nil { .. }) if !matches!(l, Expr::Nil { .. }) => l,
            _ => return false,
        };
        let Expr::Index { obj, .. } = read else {
            return false;
        };
        self.shape.probe_reads.contains(&read.id())
            && self.elem_face_of(obj).is_ok_and(|f| matches!(f, Ty::Any))
    }
}
