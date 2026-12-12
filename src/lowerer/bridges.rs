use super::{IrLowerer, LowerError};

use crate::abi::LenPolicy;
use crate::ast::NodeId;
use crate::ir::bridges as mint;
use crate::ir::{
    Any, AnyReg, Bool, Byte, CellRepr, CellTy, CmpRepr, Float, Instruction, Int, NumRepr, Ptr, Reg,
    StoreAttrs, TableKey, Terminator, TypedReg,
};
use crate::shape::{KeyShape, LayoutVerdict, ShapeFacts, Ty};
use crate::surface::{LenMode, Surface};

pub(super) use crate::ir::bridges::*;
pub(super) fn int_of(r: AnyReg) -> Result<Reg<Int>, LowerError> {
    match r {
        AnyReg::Int(x) => Ok(x),
        _ => repr_mismatch("an Integer operand position"),
    }
}

pub(super) fn float_of(r: AnyReg) -> Result<Reg<Float>, LowerError> {
    match r {
        AnyReg::Float(x) => Ok(x),
        _ => repr_mismatch("a Float operand position"),
    }
}

pub(super) fn bool_of(r: AnyReg) -> Result<Reg<Bool>, LowerError> {
    match r {
        AnyReg::Bool(x) => Ok(x),
        _ => repr_mismatch("a Bool operand position"),
    }
}

pub(super) fn ptr_of(r: AnyReg) -> Result<Reg<Ptr>, LowerError> {
    match r {
        AnyReg::Ptr(x) => Ok(x),
        _ => {
            crate::alm_dbgln!("[lower] ptr_of got {r:?}");
            repr_mismatch("a table-header operand position")
        }
    }
}

pub(super) fn str_lane(r: AnyReg) -> Result<Reg<crate::ir::Str>, LowerError> {
    match r {
        AnyReg::Str(s) => Ok(s),
        AnyReg::Ptr(p) => Ok(Reg::new(p.id)),
        _ => repr_mismatch("a string operand position"),
    }
}

pub(super) fn pooled_ptr_of(r: AnyReg) -> Result<Reg<Ptr>, LowerError> {
    match r {
        AnyReg::Ptr(p) => Ok(p),
        AnyReg::Str(s) => Ok(Reg::new(s.id)),
        _ => repr_mismatch("a pooled-handle operand position"),
    }
}

pub(super) fn any_of(r: AnyReg) -> Result<Reg<Any>, LowerError> {
    match r {
        AnyReg::Any(x) => Ok(x),
        _ => repr_mismatch("a dynamic-cell operand position"),
    }
}

pub(super) fn string_repr(ty: &Ty, reg: AnyReg) -> AnyReg {
    if ty == &Ty::Str {
        match reg {
            AnyReg::Ptr(p) => AnyReg::Str(Reg::new(p.id)),
            other => other,
        }
    } else {
        reg
    }
}

fn repr_mismatch(where_: &str) -> ! {
    panic!(
        "{where_} received a different repr — the bridge faces and the \
         recorded elem types agree by construction (the repr law)"
    )
}

pub(super) enum NumPair {
    II(Reg<Int>, Reg<Int>),
    FF(Reg<Float>, Reg<Float>),
}

pub(super) fn num_pair(l: AnyReg, r: AnyReg) -> Result<NumPair, LowerError> {
    match (l, r) {
        (AnyReg::Int(a), AnyReg::Int(b)) => Ok(NumPair::II(a, b)),
        (AnyReg::Float(a), AnyReg::Float(b)) => Ok(NumPair::FF(a, b)),
        _ => repr_mismatch("arithmetic on"),
    }
}

pub(super) enum NumSingle {
    I(Reg<Int>),
    F(Reg<Float>),
}

pub(super) fn num_single(r: AnyReg) -> Result<NumSingle, LowerError> {
    match r {
        AnyReg::Int(a) => Ok(NumSingle::I(a)),
        AnyReg::Float(a) => Ok(NumSingle::F(a)),
        _ => repr_mismatch("negation of"),
    }
}

pub(super) enum OrdPair {
    II(Reg<Int>, Reg<Int>),
    FF(Reg<Float>, Reg<Float>),
    BB(Reg<Bool>, Reg<Bool>),
    SS(Reg<crate::ir::Str>, Reg<crate::ir::Str>),
    PP(Reg<Ptr>, Reg<Ptr>),
    AA(Reg<crate::ir::Any>, Reg<crate::ir::Any>),
}

pub(super) fn ord_pair(l: AnyReg, r: AnyReg) -> Result<OrdPair, LowerError> {
    match (l, r) {
        (AnyReg::Int(a), AnyReg::Int(b)) => Ok(OrdPair::II(a, b)),
        (AnyReg::Float(a), AnyReg::Float(b)) => Ok(OrdPair::FF(a, b)),
        (AnyReg::Bool(a), AnyReg::Bool(b)) => Ok(OrdPair::BB(a, b)),
        (AnyReg::Str(a), AnyReg::Str(b)) => Ok(OrdPair::SS(a, b)),
        (AnyReg::Ptr(a), AnyReg::Ptr(b)) => Ok(OrdPair::PP(a, b)),
        (AnyReg::Any(a), AnyReg::Any(b)) => Ok(OrdPair::AA(a, b)),
        (AnyReg::Str(a), AnyReg::Ptr(b)) => Ok(OrdPair::PP(Reg::new(a.id), b)),
        (AnyReg::Ptr(a), AnyReg::Str(b)) => Ok(OrdPair::PP(a, Reg::new(b.id))),
        _ => repr_mismatch("comparison of"),
    }
}

type ArithOp<N> = fn(Reg<N>, Reg<N>, Reg<N>) -> Instruction;

type ArithRhsOp<N> = fn(Reg<N>, Reg<N>, Reg<N>, Option<i64>) -> Instruction;

type CmpOp<T> = fn(Reg<Bool>, Reg<T>, Reg<T>) -> Instruction;

impl IrLowerer<'_> {
    pub(super) fn pack_any(&mut self, v: AnyReg) -> Result<AnyReg, LowerError> {
        if matches!(v, AnyReg::Any(_)) {
            return Ok(v);
        }
        let target = self.next_reg();
        self.emit(mint::any_pack(Reg::new(target), v));
        Ok(AnyReg::Any(Reg::new(target)))
    }

    pub(super) fn num3<N: NumRepr>(
        &mut self,
        op: ArithOp<N>,
        target: crate::ir::RegId,
        l: Reg<N>,
        r: Reg<N>,
    ) {
        self.emit(op(Reg::new(target), l, r));
    }

    pub(super) fn num3r<N: NumRepr>(
        &mut self,
        op: ArithRhsOp<N>,
        target: crate::ir::RegId,
        l: Reg<N>,
        r: Reg<N>,
        rhs_const: Option<i64>,
    ) {
        self.emit(op(Reg::new(target), l, r, rhs_const));
    }

    pub(super) fn neg1<N: NumRepr>(&mut self, target: crate::ir::RegId, source: Reg<N>) {
        self.emit(mint::neg(Reg::new(target), source));
    }

    pub(super) fn cmp3<T: CmpRepr>(
        &mut self,
        op: CmpOp<T>,
        target: crate::ir::RegId,
        l: Reg<T>,
        r: Reg<T>,
    ) {
        self.emit(op(Reg::new(target), l, r));
    }

    pub(super) fn emit_move_into(&mut self, target: crate::ir::RegId, source: AnyReg) -> AnyReg {
        self.emit(mint::r#move(target, source));
        source.at(target)
    }

    pub(super) fn table_get(
        &mut self,
        target: crate::ir::RegId,
        table: Reg<Ptr>,
        index: TableKey,
        elem: &Ty,
    ) -> AnyReg {
        let out = match CellTy::of(elem) {
            CellTy::Int => self.get::<Int>(target, table, index),
            CellTy::Float => self.get::<Float>(target, table, index),
            CellTy::Bool => self.get::<Bool>(target, table, index),
            CellTy::Ptr => self.get::<Ptr>(target, table, index),
            CellTy::Byte => self.get::<Byte>(target, table, index),
            CellTy::Any => self.get::<crate::ir::Any>(target, table, index),
        };
        string_repr(elem, out)
    }

    fn get<E: CellRepr>(
        &mut self,
        target: crate::ir::RegId,
        table: Reg<Ptr>,
        index: TableKey,
    ) -> AnyReg {
        self.emit(mint::table_get::<E>(Reg::new(target), table, index));
        E::any(Reg::new(target))
    }

    // Tier 3a: the guarded load — the trap mint for a scalar face, the
    // plain get for the faces arithmetic cannot consume (the honest
    // downgrade, never a wrong trap).
    pub(super) fn table_get_trap(
        &mut self,
        target: crate::ir::RegId,
        table: Reg<Ptr>,
        index: TableKey,
        elem: &Ty,
    ) -> AnyReg {
        let out = match CellTy::of(elem) {
            CellTy::Int => self.get_trap::<Int>(target, table, index),
            CellTy::Float => self.get_trap::<Float>(target, table, index),
            CellTy::Bool => self.get_trap::<Bool>(target, table, index),
            CellTy::Ptr => self.get::<Ptr>(target, table, index),
            CellTy::Byte => self.get::<Byte>(target, table, index),
            CellTy::Any => self.get::<crate::ir::Any>(target, table, index),
        };
        string_repr(elem, out)
    }

    fn get_trap<E: CellRepr>(
        &mut self,
        target: crate::ir::RegId,
        table: Reg<Ptr>,
        index: TableKey,
    ) -> AnyReg {
        self.emit(mint::table_get_trap::<E>(Reg::new(target), table, index));
        E::any(Reg::new(target))
    }

    // Tier 3b-iv: the store-face trap — the same guarded load with the
    // store-face wording. The store's RHS read is a typed consumer
    // whose zero-fill miss the store would LAND (the poison persists
    // in the destination cell and corrupts its border), so the fatal
    // fires on the READ, before any store. The faces are the store's:
    // Int/Flt/Bool ride the scalar lanes, Str/Tbl ride the esize-8 ptr
    // lane (the trap core is face-agnostic); Byte/Any keep the plain
    // get (the honest downgrade, never a wrong trap — a nil RHS into
    // an Any face cell is expressible alm).
    pub(super) fn table_get_trap_store(
        &mut self,
        target: crate::ir::RegId,
        table: Reg<Ptr>,
        index: TableKey,
        elem: &Ty,
    ) -> AnyReg {
        let out = match CellTy::of(elem) {
            CellTy::Int => self.get_trap_store::<Int>(target, table, index),
            CellTy::Float => self.get_trap_store::<Float>(target, table, index),
            CellTy::Bool => self.get_trap_store::<Bool>(target, table, index),
            CellTy::Ptr => self.get_trap_store::<Ptr>(target, table, index),
            CellTy::Byte => self.get::<Byte>(target, table, index),
            CellTy::Any => self.get::<crate::ir::Any>(target, table, index),
        };
        string_repr(elem, out)
    }

    fn get_trap_store<E: CellRepr>(
        &mut self,
        target: crate::ir::RegId,
        table: Reg<Ptr>,
        index: TableKey,
    ) -> AnyReg {
        self.emit(mint::table_get_trap_store::<E>(
            Reg::new(target),
            table,
            index,
        ));
        E::any(Reg::new(target))
    }

    pub(super) fn emit_table_reserve(
        &mut self,
        table: Reg<Ptr>,
        bound: Reg<Int>,
        offset: Option<Reg<Int>>,
    ) {
        match offset {
            Some(offset) => self.emit(mint::table_reserve_widened(table, bound, offset)),
            None => self.emit(mint::table_reserve(table, bound)),
        }
    }

    pub(super) fn table_set(
        &mut self,
        table: Reg<Ptr>,
        index: TableKey,
        value: AnyReg,
        elem: &Ty,
    ) -> Result<(), LowerError> {
        let value = store_value(value, elem);
        let attrs = StoreAttrs::of(&value);
        self.emit(mint::table_set(table, index, value, attrs));
        Ok(())
    }

    pub(super) fn table_set_keep(
        &mut self,
        table: Reg<Ptr>,
        index: TableKey,
        value: AnyReg,
        elem: &Ty,
        keeps: Vec<Reg<Ptr>>,
    ) -> Result<(), LowerError> {
        let value = store_value(value, elem);
        let attrs = StoreAttrs::of(&value);
        self.emit(mint::table_set_keep(table, index, value, attrs, keeps));
        Ok(())
    }

    pub(super) fn table_set_fast(
        &mut self,
        table: Reg<Ptr>,
        index: Reg<Int>,
        value: AnyReg,
        elem: &Ty,
        layout: LayoutVerdict,
        maintenance: bool,
    ) -> Result<(), LowerError> {
        let value = store_value(value, elem);
        let attrs = StoreAttrs::of(&value);
        let cont = self.new_block();
        self.emit(mint::table_set_fast(
            table,
            index,
            value,
            attrs,
            layout,
            cont,
            maintenance,
        ));
        self.terminate(Terminator::Jump(cont));
        self.current_block = cont;
        Ok(())
    }

    pub(super) fn promote_to_float(
        &mut self,
        reg: AnyReg,
        ty: &Ty,
    ) -> Result<Reg<Float>, LowerError> {
        if matches!(ty, Ty::Int) {
            let source = int_of(reg)?;
            let target = self.next_reg();
            self.emit(mint::sitofp(Reg::new(target), source));
            Ok(Reg::new(target))
        } else {
            float_of(reg)
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum StoreLane {
    Fast(FastProof),
    Checked,
}

#[derive(Clone, Copy)]
pub(super) enum FastProof {
    ReserveEnvelope {
        loop_id: NodeId,
        row_reserve: bool,
        key: KeyShape,
        // Card 29: the claim's loop carries an exit seal — the arm
        // skips the in-store span_len maintenance and the loop's exit
        // stamps the written extent once.
        sealed: bool,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum LenWitness {
    Stamp,
    Policy(LenPolicy),
}

pub(super) fn choose_len(facts: &ShapeFacts, site: Option<usize>, surface: &Surface) -> LenWitness {
    if surface.len_mode() == LenMode::Reserve {
        return LenWitness::Stamp;
    }
    let policy = if surface.index_base() == 1 {
        LenPolicy::RunBase1
    } else {
        LenPolicy::RunBase0
    };
    let proven = (|| {
        let site = site?;
        if facts.layouts.get(site) != Some(&LayoutVerdict::Dense) {
            return None;
        }
        // Card 45: the proof is keyed by ALLOCATION SITE — two tables
        // are the same table exactly when their sites are equal, so a
        // proof minted for one table can never answer a lookup for
        // another (the by-name hop this replaced answered any site
        // whose birth name matched: P3's second table rode the first
        // table's prefix run through the shared name `t`).
        let proof = facts.fill_proofs.get(&site)?;
        proof.prefix_run.then_some(())
    })();
    if proven.is_some() {
        LenWitness::Stamp
    } else {
        LenWitness::Policy(policy)
    }
}

pub(super) fn choose_store_lane(facts: &ShapeFacts, stmt: NodeId, target: LenPolicy) -> StoreLane {
    match facts.fast_stores.get(&stmt) {
        Some(elig) => {
            if matches!(target, LenPolicy::RunBase0 | LenPolicy::RunBase1) {
                return StoreLane::Checked;
            }
            match elig.key {
                KeyShape::Guard | KeyShape::GuardOffset(_) => {
                    // Card 29: the seal rides the (loop, base) claim —
                    // the row_reserve route keeps its in-arm
                    // maintenance (its rows are born per iteration).
                    // Card 48: the seal lookup is keyed — the store's
                    // claim speaks its binding key, the seals are keyed
                    // by the same. No name hop remains.
                    let sealed = !elig.row_reserve
                        && facts
                            .seal_plans
                            .get(&elig.loop_id)
                            .is_some_and(|seals| seals.contains_key(&elig.base));
                    StoreLane::Fast(FastProof::ReserveEnvelope {
                        loop_id: elig.loop_id,
                        row_reserve: elig.row_reserve,
                        key: elig.key,
                        sealed,
                    })
                }
            }
        }
        None => StoreLane::Checked,
    }
}

fn store_value(value: AnyReg, elem: &Ty) -> TypedReg {
    if CellTy::of_reg(value) != CellTy::of(elem) {
        panic!(
            "a stored value's repr disagrees with the table's \\
             element type — the bridge faces agree with the \\
             recorded elem by construction"
        );
    }
    TypedReg {
        reg: value,
        ty: elem.clone(),
    }
}
