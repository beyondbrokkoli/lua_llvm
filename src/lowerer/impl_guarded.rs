//! The guarded value (Card 20 — nil-presence-design §2, the lead's
//! finalized sheet, Q12 CLOSED): ONE pure lowerer helper on existing
//! primitives — `table_has` + `less(0, has)` + `Branch` + the plain
//! `table_get` in `present_bb` + the consumer's absent path in
//! `absent_bb` + `bridges::phi(repr_of(&ty), …)` in `join_bb` (the
//! `Stmt::If` machinery's shape). ZERO new IR variants, ZERO new
//! runtime symbols. The evaluation-order contract is the card's law:
//! `obj` and `key` lower ONCE before the branch (both arms consume
//! them), and an EAGER consumer's sibling lowers before the branch too —
//! obj, key, sibling, probe — so Lua side effects ride source order.
//! Nothing lowers inside the diamond's arms: both consumers mint from
//! already-lowered registers, so the arms carry no scopes, no bindings,
//! and no arm-temp planning of their own (the statement-level frees
//! emit after the join, which dominates both arms).

use super::*;

/// The consumer half of the guarded value: what `present_bb` does with
/// the typed load, what `absent_bb` mints, and the join phi's repr.
/// The phi is the consumer's own output type — Bool for the eq-scalar
/// face (the comparison's answer), Any for the box-on-exit face (the
/// dynamic cell the value crosses as).
pub(super) enum GuardedConsumer<'a> {
    /// eq-scalar (`t[j] == 0` / `t[j] ~= 0`): the sibling lowered
    /// EAGERLY before the branch (source order); present compares the
    /// plain typed load against it; absent bakes the nil comparison's
    /// own answer — false for `==`, true for `~=` — sound because the
    /// sibling is never nil at runtime (the walk's gate: a pinned
    /// scalar or a table value).
    EqScalar { sibling: &'a Expr, negate: bool },
    /// box-on-exit (`print(t[j])`, the `Table<Any>` store's RHS):
    /// present packs the plain typed load (localized to the exit site;
    /// the source table stays 100% unboxed), absent mints the nil value
    /// (ALM_ANY_NIL) — the zero-fill miss never leaves the typed world.
    BoxAny,
}

impl<'a> IrLowerer<'a> {
    /// The read's own prologue, shared by every guarded consumer: obj
    /// and key lower ONCE (both arms consume them, and a second
    /// lowering would double side effects), the elem face comes off the
    /// obj, the table register off its pointer.
    pub(super) fn lower_read_parts(
        &mut self,
        read: &Expr,
    ) -> Result<(Reg<Ptr>, TableKey, Ty), LowerError> {
        let Expr::Index { obj, key, .. } = read else {
            panic!(
                "the guarded value lowers a bracket read — the walk \
                 records Expr::Index only (Field stays out, the str lane)"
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
        // the eager sibling rides source order: obj, key, sibling, probe
        let sibling = match &consumer {
            GuardedConsumer::EqScalar { sibling, .. } => Some(self.lower_expr(sibling, None)?.reg),
            GuardedConsumer::BoxAny => None,
        };
        // the presence call — the probe's own mint (Card 17), an i64
        // bool, repr-independent — and the branch: 0 < has IS present.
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
        // present: the plain typed get — the cell the probe just proved
        // present — and the consumer's present path.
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
        // absent: the consumer's nil answer.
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
        // join: the phi in the consumer's own repr.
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

    /// The two-probe comparison (Card 21 — the lead's finalized sheet,
    /// Q13 CLOSED): an eq/ne whose BOTH operands are bracket reads.
    /// Two shapes, one law:
    ///   - both Indeterminate — the 2-probe tree: both (obj, key) pairs
    ///     lower EAGERLY in source order before any probe, then
    ///     presence parity answers the mixed case (one present, one
    ///     absent is the scalar/nil comparison's own answer), both
    ///     absent bakes nil == nil's true, both present loads and
    ///     compares the plain typed cells — zero boxing, the
    ///     comparison never touches a dynamic cell;
    ///   - exactly one proven absent — the tree's own reduction: the
    ///     absent side IS the nil value (13d's law), so the answer is
    ///     the surviving read's presence alone, has == 0 IS `read ==
    ///     nil` (the Card 17 probe's own mint and ~= face). The absent
    ///     side lowers through its own consume (the nil value; it never
    ///     touches the table) and its mint is discarded — a side
    ///     effect it cannot carry, since the walk's absence record
    ///     requires a name base.
    ///
    /// Both shapes are runtime-arbitrated: the presence call answers,
    /// the present cells compare.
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

    /// The full 2-probe tree.
    fn lower_two_probe_tree(
        &mut self,
        left: &Expr,
        right: &Expr,
        negate: bool,
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        // the eager contract, both sides of it: both (obj, key) pairs
        // lower ONCE, in source order, before any probe
        let (lt_reg, lkey, lty) = self.lower_read_parts(left)?;
        let (rt_reg, rkey, rty) = self.lower_read_parts(right)?;
        // the two probes — the Card 17 mint, repr-independent, both key
        // lanes ride
        let has_l = self.next_reg();
        self.emit(bridges::table_has(Reg::new(has_l), lt_reg, lkey));
        let has_r = self.next_reg();
        self.emit(bridges::table_has(Reg::new(has_r), rt_reg, rkey));
        // presence parity: one present and one absent is the scalar/nil
        // comparison's own answer (false for ==, true for ~=)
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
        // same presence: both absent answers nil == nil, both present
        // loads and compares the plain typed cells (the faces are the
        // checker's compatible pair)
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
        // join: the three answers meet in Bool.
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

    /// The tree's reduction: exactly one operand proven absent. The
    /// absent side IS the nil value, so the surviving read's presence
    /// alone answers — has == 0 IS `read == nil` (the Card 17 probe's
    /// own mint), its negation IS `read ~= nil`. Card 25 carves the
    /// Any face out of that law: a PRESENT Table<Any> cell can hold
    /// the nil VALUE (the nil_read consume stores ALM_ANY_NIL), so the
    /// surviving read's nil-ness is presence AND tag — the reduction
    /// routes through the nil-tag diamond, the unboxed faces keep the
    /// bare mint (their cells cannot hold nil).
    fn lower_nil_sibling_eq(
        &mut self,
        read: &Expr,
        absent: &Expr,
        read_is_left: bool,
        negate: bool,
        reg: RegId,
    ) -> Result<TypedReg, LowerError> {
        // source order: the left operand first, whichever it carries.
        // The absent side lowers through its own consume — the nil
        // value, 13d's law — and the mint is discarded.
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

    /// The nil-tag probe (Card 25 — Q6's ruling, nil.md §1):
    /// the `== nil` / `~= nil` answer for a read whose elem face is
    /// Any. A PRESENT Table<Any> cell can hold the nil VALUE — `a[0] =
    /// t[2]` with t[2] proven absent stores ALM_ANY_NIL — and the
    /// presence answer cannot see it (the Card 21 residual, measured):
    /// the bare `has == 0` mint answered `== nil` false where the Luas
    /// answer nil == nil's true. Q6 narrows A1 F2 to UNBOXED cells —
    /// the stored nil carries the NaN64 nil tag and IS testable — so
    /// the diamond keeps the probe's presence call for absence
    /// (has == 0 IS nil, the Card 17 law) and the present path
    /// inspects the loaded cell against ALM_ANY_NIL with alm_any_eq
    /// (the Card 15 symbol: nil == nil true, cross-tag false) — a
    /// present cell holding the nil value answers exactly as the
    /// absent path does. ZERO new IR variants, ZERO new runtime
    /// symbols. The obj and key lower BEFORE this helper (the caller
    /// owns the eager contract); the diamond itself mints constants
    /// only. The in-span hole retired with Card 34's contiguous-write
    /// law (a jump write parks, so a predicate-present cell is always
    /// a stored span cell or a parked map entry — the "never-written
    /// cell is the zero word" residue is unconstructible; a parked
    /// Table<Any> entry carries its stored NaN64 lane, tag included,
    /// and this diamond's tag check answers it).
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
        // present: the cell's VALUE answers — the tag inspection. The
        // Any face loads the raw NaN64 lane, and nil == nil is true by
        // Card 15's own law, so the compare against the minted nil
        // value is the tag test.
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
        // absent: nil == nil's own answer — true for ==, false for ~=.
        self.current_block = absent_bb;
        let absent_reg = self.next_reg();
        self.emit(bridges::load_bool(Reg::new(absent_reg), !negate));
        self.terminate(Terminator::Jump(join_bb));
        // join: the comparison's own repr.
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

    /// Card 25's route predicate: the eq/ne whose ONE nil-literal
    /// operand sits beside a probe read whose elem face is Any — the
    /// tagged-cell face the bare presence mint cannot answer alone.
    /// The face consult is the last conjunct, so only a read that
    /// reaches the lowerer's plain path today (every probe read does)
    /// ever touches it.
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
