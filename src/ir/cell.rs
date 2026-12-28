use super::reg::{
    Any, AnyReg, BlockId, Bool, Byte, Float, Int, Ptr, Reg, RegId, RegKind, Repr, Str, StrKey,
    TypedReg,
};
use crate::shape::Ty;

pub fn repr_of(ty: &Ty) -> RegKind {
    match ty {
        Ty::Int => RegKind::Int,
        Ty::Flt => RegKind::Float,
        Ty::Bool => RegKind::Bool,
        Ty::Any => RegKind::Any,
        Ty::Str | Ty::Tbl(_) | Ty::Unknown(_) => RegKind::Ptr,
        Ty::Ffi | Ty::FfiLib | Ty::Async => RegKind::Ptr,
        Ty::Closure(_) | Ty::ClosureSet(_) => RegKind::Ptr,
        Ty::Pending | Ty::Conflict => unreachable!("flow state never rides the artifact path"),
    }
}

#[derive(Debug, Clone, Copy)]
pub enum PackRegs {
    Int(Reg<Int>),
    Float(Reg<Float>),
    Bool(Reg<Bool>),
    Str(Reg<Str>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CellTy {
    Int,
    Float,
    Bool,
    Ptr,
    Byte,
    Any,
}

impl CellTy {
    pub fn of(ty: &Ty) -> Self {
        match ty {
            Ty::Int => CellTy::Int,
            Ty::Flt => CellTy::Float,
            Ty::Bool => CellTy::Bool,
            Ty::Any => CellTy::Any,
            Ty::Str | Ty::Tbl(_) => CellTy::Ptr,
            Ty::Ffi | Ty::FfiLib | Ty::Async | Ty::Unknown(_) => CellTy::Byte,
            Ty::Closure(_) | Ty::ClosureSet(_) => CellTy::Ptr,
            Ty::Pending | Ty::Conflict => unreachable!("flow state never rides the artifact path"),
        }
    }

    pub fn of_reg(reg: AnyReg) -> Self {
        match reg {
            AnyReg::Int(_) => CellTy::Int,
            AnyReg::Float(_) => CellTy::Float,
            AnyReg::Bool(_) => CellTy::Bool,
            AnyReg::Str(_) | AnyReg::Ptr(_) => CellTy::Ptr,
            AnyReg::Byte(_) => CellTy::Byte,
            AnyReg::Any(_) => CellTy::Any,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            CellTy::Int => "Int",
            CellTy::Float => "Float",
            CellTy::Bool => "Bool",
            CellTy::Ptr => "Ptr",
            CellTy::Byte => "Byte",
            CellTy::Any => "Any",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoreFace {
    Row,
    Handle,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StoreAttrs {
    pub face: Option<StoreFace>,
}

impl StoreAttrs {
    pub fn of(value: &TypedReg) -> Self {
        let face = match value.reg {
            AnyReg::Str(_) | AnyReg::Ptr(_) => Some(if matches!(value.ty, Ty::Tbl(_)) {
                StoreFace::Row
            } else {
                StoreFace::Handle
            }),
            _ => None,
        };
        Self { face }
    }
}

use crate::abi::LenPolicy;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NewFlags {
    pub sparse: bool,
    pub contains_tables: bool,
    pub len_policy: LenPolicy,
}

#[derive(Debug, Clone)]
pub enum MoveRegs {
    Int {
        target: Reg<Int>,
        source: Reg<Int>,
    },
    Float {
        target: Reg<Float>,
        source: Reg<Float>,
    },
    Bool {
        target: Reg<Bool>,
        source: Reg<Bool>,
    },
    Str {
        target: Reg<Str>,
        source: Reg<Str>,
    },
    Ptr {
        target: Reg<Ptr>,
        source: Reg<Ptr>,
    },
    Byte {
        target: Reg<Byte>,
        source: Reg<Byte>,
    },
    Any {
        target: Reg<Any>,
        source: Reg<Any>,
    },
}

#[derive(Debug, Clone, Copy)]
pub enum TableKey {
    Int(Reg<Int>),
    Str(Reg<StrKey>),
}

impl TableKey {
    pub fn id(&self) -> RegId {
        match self {
            TableKey::Int(r) => r.id,
            TableKey::Str(r) => r.id,
        }
    }
}

#[derive(Debug, Clone)]
pub enum CellGet {
    Int {
        target: Reg<Int>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Float {
        target: Reg<Float>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Bool {
        target: Reg<Bool>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Ptr {
        target: Reg<Ptr>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Byte {
        target: Reg<Byte>,
        table: Reg<Ptr>,
        index: TableKey,
    },
    Any {
        target: Reg<Any>,
        table: Reg<Ptr>,
        index: TableKey,
    },
}

#[derive(Debug, Clone)]
pub enum NumRegs {
    Int {
        target: Reg<Int>,
        left: Reg<Int>,
        right: Reg<Int>,
    },
    Float {
        target: Reg<Float>,
        left: Reg<Float>,
        right: Reg<Float>,
    },
}

#[derive(Debug, Clone)]
pub enum NumRegsRhs {
    Int {
        target: Reg<Int>,
        left: Reg<Int>,
        right: Reg<Int>,
        rhs_const: Option<i64>,
    },
    Float {
        target: Reg<Float>,
        left: Reg<Float>,
        right: Reg<Float>,
        rhs_const: Option<i64>,
    },
}

#[derive(Debug, Clone)]
pub enum UnaryNum {
    Int {
        target: Reg<Int>,
        source: Reg<Int>,
    },
    Float {
        target: Reg<Float>,
        source: Reg<Float>,
    },
}

#[derive(Debug, Clone)]
pub enum CmpRegs {
    Int {
        target: Reg<Bool>,
        left: Reg<Int>,
        right: Reg<Int>,
    },
    Float {
        target: Reg<Bool>,
        left: Reg<Float>,
        right: Reg<Float>,
    },
    Bool {
        target: Reg<Bool>,
        left: Reg<Bool>,
        right: Reg<Bool>,
    },
    Str {
        target: Reg<Bool>,
        left: Reg<Str>,
        right: Reg<Str>,
    },
    Ptr {
        target: Reg<Bool>,
        left: Reg<Ptr>,
        right: Reg<Ptr>,
    },
    Any {
        target: Reg<Bool>,
        left: Reg<Any>,
        right: Reg<Any>,
    },
}

#[derive(Debug, Clone)]
pub enum PhiRegs {
    Int {
        target: Reg<Int>,
        args: Vec<(BlockId, Reg<Int>)>,
    },
    Float {
        target: Reg<Float>,
        args: Vec<(BlockId, Reg<Float>)>,
    },
    Bool {
        target: Reg<Bool>,
        args: Vec<(BlockId, Reg<Bool>)>,
    },
    Ptr {
        target: Reg<Ptr>,
        args: Vec<(BlockId, Reg<Ptr>)>,
    },
    Any {
        target: Reg<Any>,
        args: Vec<(BlockId, Reg<Any>)>,
    },
}

impl PhiRegs {
    pub fn target_id(&self) -> RegId {
        match self {
            PhiRegs::Int { target, .. } => target.id,
            PhiRegs::Float { target, .. } => target.id,
            PhiRegs::Bool { target, .. } => target.id,
            PhiRegs::Ptr { target, .. } => target.id,
            PhiRegs::Any { target, .. } => target.id,
        }
    }

    pub fn arg_blocks(&self) -> Vec<BlockId> {
        fn blocks<R: Repr>(args: &[(BlockId, Reg<R>)]) -> Vec<BlockId> {
            args.iter().map(|(b, _)| *b).collect()
        }
        match self {
            PhiRegs::Int { args, .. } => blocks(args),
            PhiRegs::Float { args, .. } => blocks(args),
            PhiRegs::Bool { args, .. } => blocks(args),
            PhiRegs::Ptr { args, .. } => blocks(args),
            PhiRegs::Any { args, .. } => blocks(args),
        }
    }
}

pub trait NumRepr: Repr {
    fn num3(target: Reg<Self>, left: Reg<Self>, right: Reg<Self>) -> NumRegs;
    fn num3r(
        target: Reg<Self>,
        left: Reg<Self>,
        right: Reg<Self>,
        rhs_const: Option<i64>,
    ) -> NumRegsRhs;
    fn num2(target: Reg<Self>, source: Reg<Self>) -> UnaryNum;
}

impl NumRepr for Int {
    fn num3(target: Reg<Self>, left: Reg<Self>, right: Reg<Self>) -> NumRegs {
        NumRegs::Int {
            target,
            left,
            right,
        }
    }
    fn num3r(
        target: Reg<Self>,
        left: Reg<Self>,
        right: Reg<Self>,
        rhs_const: Option<i64>,
    ) -> NumRegsRhs {
        NumRegsRhs::Int {
            target,
            left,
            right,
            rhs_const,
        }
    }
    fn num2(target: Reg<Self>, source: Reg<Self>) -> UnaryNum {
        UnaryNum::Int { target, source }
    }
}

impl NumRepr for Float {
    fn num3(target: Reg<Self>, left: Reg<Self>, right: Reg<Self>) -> NumRegs {
        NumRegs::Float {
            target,
            left,
            right,
        }
    }
    fn num3r(
        target: Reg<Self>,
        left: Reg<Self>,
        right: Reg<Self>,
        rhs_const: Option<i64>,
    ) -> NumRegsRhs {
        NumRegsRhs::Float {
            target,
            left,
            right,
            rhs_const,
        }
    }
    fn num2(target: Reg<Self>, source: Reg<Self>) -> UnaryNum {
        UnaryNum::Float { target, source }
    }
}

pub trait CellRepr: Repr {
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet;
}

impl CellRepr for Int {
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Int {
            target,
            table,
            index,
        }
    }
}

impl CellRepr for Float {
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Float {
            target,
            table,
            index,
        }
    }
}

impl CellRepr for Bool {
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Bool {
            target,
            table,
            index,
        }
    }
}

impl CellRepr for Ptr {
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Ptr {
            target,
            table,
            index,
        }
    }
}

impl CellRepr for Byte {
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Byte {
            target,
            table,
            index,
        }
    }
}

impl CellRepr for Any {
    fn get(target: Reg<Self>, table: Reg<Ptr>, index: TableKey) -> CellGet {
        CellGet::Any {
            target,
            table,
            index,
        }
    }
}

pub trait CmpRepr: Repr {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs;
}

impl CmpRepr for Int {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Int {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Float {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Float {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Bool {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Bool {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Str {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Str {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Ptr {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Ptr {
            target,
            left,
            right,
        }
    }
}

impl CmpRepr for Any {
    fn cmp(target: Reg<Bool>, left: Reg<Self>, right: Reg<Self>) -> CmpRegs {
        CmpRegs::Any {
            target,
            left,
            right,
        }
    }
}

pub trait PhiRepr: Repr {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs;
    fn of(reg: AnyReg) -> Option<Reg<Self>>;
}

impl PhiRepr for Int {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Int { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Int(r) => Some(r),
            _ => None,
        }
    }
}

impl PhiRepr for Float {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Float { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Float(r) => Some(r),
            _ => None,
        }
    }
}

impl PhiRepr for Bool {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Bool { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Bool(r) => Some(r),
            _ => None,
        }
    }
}

impl PhiRepr for Ptr {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Ptr { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Ptr(r) => Some(r),
            AnyReg::Str(r) => Some(Reg::new(r.id)),
            _ => None,
        }
    }
}

impl PhiRepr for Any {
    fn phi(target: Reg<Self>, args: Vec<(BlockId, Reg<Self>)>) -> PhiRegs {
        PhiRegs::Any { target, args }
    }
    fn of(reg: AnyReg) -> Option<Reg<Self>> {
        match reg {
            AnyReg::Any(r) => Some(r),
            _ => None,
        }
    }
}
