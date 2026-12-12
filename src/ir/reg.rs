use crate::shape::Ty;
use std::marker::PhantomData;

pub type BlockId = usize;

pub type RegId = u32;

#[derive(Debug, Clone, Copy)]
pub struct Int;
#[derive(Debug, Clone, Copy)]
pub struct Float;
#[derive(Debug, Clone, Copy)]
pub struct Bool;
#[derive(Debug, Clone, Copy)]
pub struct Str;
#[derive(Debug, Clone, Copy)]
pub struct Ptr;
#[derive(Debug, Clone, Copy)]
pub struct Byte;
#[derive(Debug, Clone, Copy)]
pub struct Any;
#[derive(Debug, Clone, Copy)]
pub struct StrKey;

#[derive(Debug, Clone, Copy)]
pub struct Reg<R: Repr + ?Sized> {
    pub id: RegId,
    _repr: PhantomData<R>,
}

impl<R: Repr> Reg<R> {
    pub fn new(id: RegId) -> Self {
        Self {
            id,
            _repr: PhantomData,
        }
    }
}

pub trait Repr {
    fn llvm() -> &'static str;
    fn storage() -> &'static str {
        Self::llvm()
    }
    fn esize() -> u32 {
        8
    }
    const IS_PACKED: bool = false;
    const IS_FLOAT: bool = false;
    const REG_FACE: bool = false;
    fn emit_move(target: &Reg<Self>, source: &Reg<Self>, code: &mut String);
    fn any(reg: Reg<Self>) -> AnyReg;
}

impl Repr for Int {
    fn llvm() -> &'static str {
        "i64"
    }
    fn emit_move(target: &Reg<Self>, source: &Reg<Self>, code: &mut String) {
        code.push_str(&format!("  %v{} = add i64 %v{}, 0\n", target.id, source.id));
    }
    fn any(reg: Reg<Self>) -> AnyReg {
        AnyReg::Int(reg)
    }
}

impl Repr for StrKey {
    fn llvm() -> &'static str {
        "i64"
    }
    fn emit_move(target: &Reg<Self>, source: &Reg<Self>, code: &mut String) {
        code.push_str(&format!("  %v{} = add i64 %v{}, 0\n", target.id, source.id));
    }
    fn any(reg: Reg<Self>) -> AnyReg {
        AnyReg::Int(Reg::new(reg.id))
    }
}

impl Repr for Float {
    fn llvm() -> &'static str {
        "double"
    }
    const IS_FLOAT: bool = true;
    fn emit_move(target: &Reg<Self>, source: &Reg<Self>, code: &mut String) {
        code.push_str(&format!(
            "  %v{} = fadd double %v{}, -0.0\n",
            target.id, source.id
        ));
    }
    fn any(reg: Reg<Self>) -> AnyReg {
        AnyReg::Float(reg)
    }
}

impl Repr for Bool {
    fn llvm() -> &'static str {
        "i1"
    }
    fn storage() -> &'static str {
        "i8"
    }
    fn esize() -> u32 {
        1
    }
    const IS_PACKED: bool = true;
    fn emit_move(target: &Reg<Self>, source: &Reg<Self>, code: &mut String) {
        code.push_str(&format!("  %v{} = or i1 %v{}, 0\n", target.id, source.id));
    }
    fn any(reg: Reg<Self>) -> AnyReg {
        AnyReg::Bool(reg)
    }
}

impl Repr for Str {
    fn llvm() -> &'static str {
        "ptr"
    }
    fn emit_move(target: &Reg<Self>, source: &Reg<Self>, code: &mut String) {
        code.push_str(&format!(
            "  %v{} = getelementptr i8, ptr %v{}, i64 0\n",
            target.id, source.id
        ));
    }
    fn any(reg: Reg<Self>) -> AnyReg {
        AnyReg::Str(reg)
    }
}

impl Repr for Ptr {
    fn llvm() -> &'static str {
        "ptr"
    }
    fn emit_move(target: &Reg<Self>, source: &Reg<Self>, code: &mut String) {
        code.push_str(&format!(
            "  %v{} = getelementptr i8, ptr %v{}, i64 0\n",
            target.id, source.id
        ));
    }
    fn any(reg: Reg<Self>) -> AnyReg {
        AnyReg::Ptr(reg)
    }
}

impl Repr for Byte {
    fn llvm() -> &'static str {
        "i8"
    }
    fn esize() -> u32 {
        1
    }
    fn emit_move(target: &Reg<Self>, source: &Reg<Self>, code: &mut String) {
        code.push_str(&format!("  %v{} = or i8 %v{}, 0\n", target.id, source.id));
    }
    fn any(reg: Reg<Self>) -> AnyReg {
        AnyReg::Byte(reg)
    }
}

impl Repr for Any {
    fn llvm() -> &'static str {
        // NaN64: the cell is one 64-bit word — the tagged value itself,
        // not a 16-byte tag/payload pair.
        "i64"
    }
    fn esize() -> u32 {
        8
    }
    const REG_FACE: bool = true;
    fn emit_move(target: &Reg<Self>, source: &Reg<Self>, code: &mut String) {
        code.push_str(&format!("  %v{} = add i64 %v{}, 0\n", target.id, source.id));
    }
    fn any(reg: Reg<Self>) -> AnyReg {
        AnyReg::Any(reg)
    }
}

#[derive(Debug, Clone, Copy)]
pub enum AnyReg {
    Int(Reg<Int>),
    Float(Reg<Float>),
    Bool(Reg<Bool>),
    Str(Reg<Str>),
    Ptr(Reg<Ptr>),
    Byte(Reg<Byte>),
    Any(Reg<Any>),
}

impl AnyReg {
    pub fn kind(&self) -> RegKind {
        match self {
            AnyReg::Int(_) => RegKind::Int,
            AnyReg::Float(_) => RegKind::Float,
            AnyReg::Bool(_) => RegKind::Bool,
            AnyReg::Str(_) | AnyReg::Ptr(_) | AnyReg::Byte(_) => RegKind::Ptr,
            AnyReg::Any(_) => RegKind::Any,
        }
    }

    pub fn id(&self) -> RegId {
        match self {
            AnyReg::Int(r) => r.id,
            AnyReg::Float(r) => r.id,
            AnyReg::Bool(r) => r.id,
            AnyReg::Str(r) => r.id,
            AnyReg::Ptr(r) => r.id,
            AnyReg::Byte(r) => r.id,
            AnyReg::Any(r) => r.id,
        }
    }

    pub fn at(self, id: RegId) -> Self {
        match self {
            AnyReg::Int(_) => AnyReg::Int(Reg::new(id)),
            AnyReg::Float(_) => AnyReg::Float(Reg::new(id)),
            AnyReg::Bool(_) => AnyReg::Bool(Reg::new(id)),
            AnyReg::Str(_) => AnyReg::Str(Reg::new(id)),
            AnyReg::Ptr(_) => AnyReg::Ptr(Reg::new(id)),
            AnyReg::Byte(_) => AnyReg::Byte(Reg::new(id)),
            AnyReg::Any(_) => AnyReg::Any(Reg::new(id)),
        }
    }
}

#[derive(Debug, Clone)]
pub struct TypedReg {
    pub reg: AnyReg,
    pub ty: Ty,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegKind {
    Int,
    Float,
    Bool,
    Ptr,
    Any,
}

impl RegKind {
    pub fn reg(self, id: RegId) -> AnyReg {
        match self {
            RegKind::Int => AnyReg::Int(Reg::new(id)),
            RegKind::Float => AnyReg::Float(Reg::new(id)),
            RegKind::Bool => AnyReg::Bool(Reg::new(id)),
            RegKind::Ptr => AnyReg::Ptr(Reg::new(id)),
            RegKind::Any => AnyReg::Any(Reg::new(id)),
        }
    }
}
