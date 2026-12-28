use super::cell::{
    CellGet, CmpRegs, MoveRegs, NumRegs, NumRegsRhs, PackRegs, PhiRegs, StoreAttrs, TableKey,
    UnaryNum,
};
use super::reg::{
    Any, AnyReg, BlockId, Bool, Float, Int, Ptr, Reg, RegId, RegKind, Str, StrKey, TypedReg,
};
use crate::shape::{LayoutVerdict, Ty};

pub mod bridges;

#[derive(Debug, Clone)]
pub enum Terminator {
    Jump(BlockId),
    Branch {
        cond: Reg<Bool>,
        true_block: BlockId,
        false_block: BlockId,
    },
    Halt,
    Return(Reg<Ptr>),
    /// Card F6a: a compiled fn's typed return — the value register
    /// leaves the fn's frame for its caller. The boundary `Return`
    /// (ptr-typed, the args-table hand-off) is the root body's alone.
    ReturnVal(AnyReg),
}

#[derive(Debug, Clone)]
pub enum Instr {
    LoadInt {
        target: Reg<Int>,
        val: i64,
    },
    StrKey {
        target: Reg<StrKey>,
        s: Reg<Str>,
    },
    StrKeyConst {
        target: Reg<StrKey>,
        val: i64,
    },
    LoadFloat {
        target: Reg<Float>,
        val: f64,
    },
    LoadBool {
        target: Reg<Bool>,
        val: bool,
    },
    LoadAnyZero {
        target: Reg<Any>,
    },
    LoadAnyNil {
        target: Reg<Any>,
    },
    LoadString {
        target: Reg<Str>,
        val: String,
    },
    StrLen {
        target: Reg<Int>,
        s: Reg<Str>,
    },
    StrConcat {
        target: Reg<Str>,
        l: Reg<Str>,
        r: Reg<Str>,
    },
    AssertGuard {
        cond: Reg<Bool>,
        msg: Reg<Str>,
    },
    ErrorRaise {
        msg: Reg<Str>,
    },
    StrToNumber {
        target: Reg<Int>,
        s: Reg<Str>,
    },
    AnyLen {
        target: Reg<Int>,
        source: Reg<Any>,
    },
    TableLen {
        target: Reg<Int>,
        table: Reg<Ptr>,
    },
    AnyPack {
        target: Reg<Any>,
        source: PackRegs,
    },
    LoadNull {
        target: Reg<Ptr>,
    },
    BindArgs {
        target: Reg<Ptr>,
    },
    Move(MoveRegs),

    TableNew {
        target: Reg<Ptr>,
        elem: Ty,
        flags: u8,
        elem_kind: u8,
    },
    TableBorderSet {
        target: Reg<Ptr>,
        count: i64,
    },
    TableGet(CellGet),
    TableGetTrap(CellGet),
    TableGetTrapStore(CellGet),
    TableHas {
        target: Reg<Int>,
        table: Reg<Ptr>,
        key: TableKey,
    },
    TableReserve {
        table: Reg<Ptr>,
        bound: Reg<Int>,
    },
    TableReserveWidened {
        table: Reg<Ptr>,
        bound: Reg<Int>,
        offset: Reg<Int>,
    },
    TableSetFast {
        table: Reg<Ptr>,
        key: Reg<Int>,
        value: TypedReg,
        attrs: StoreAttrs,
        layout: LayoutVerdict,
        cont: BlockId,
        maintenance: bool,
    },
    TableSet {
        table: Reg<Ptr>,
        key: TableKey,
        value: TypedReg,
        attrs: StoreAttrs,
        keeps: Vec<Reg<Ptr>>,
    },
    TableSpanSeal {
        table: Reg<Ptr>,
        extent: Reg<Int>,
        entered: Reg<Bool>,
    },
    TableBorderSeal {
        table: Reg<Ptr>,
        border: Reg<Int>,
        entered: Reg<Bool>,
    },
    TableFree {
        table: Reg<Ptr>,
    },
    TableFreeExcept {
        table: Reg<Ptr>,
        keeps: Vec<Reg<Ptr>>,
    },
    TableFreeDetached {
        table: Reg<Ptr>,
    },
    TableFreeDetachedKeep {
        table: Reg<Ptr>,
        keeps: Vec<Reg<Ptr>>,
    },

    SysAllocCount {
        target: Reg<Int>,
    },

    SysExecCount {
        target: Reg<Int>,
    },

    AsyncCreate {
        target: Reg<Int>,
        lib: Reg<Ptr>,
    },
    AsyncResume {
        target: Reg<Int>,
        handle: Reg<Int>,
        args: Reg<Ptr>,
    },
    AsyncYield {
        target: Reg<Int>,
        value: Reg<Int>,
    },
    AsyncStatus {
        target: Reg<Str>,
        handle: Reg<Int>,
    },
    AsyncClose {
        target: Reg<Int>,
        handle: Reg<Int>,
    },

    FfiLoad {
        target: Reg<Ptr>,
        path: Reg<Ptr>,
    },
    FfiArgKind {
        target: Reg<Int>,
        lib: Reg<Ptr>,
    },
    FfiCall {
        lib: Reg<Ptr>,
        sym: String,
        arg: Reg<Ptr>,
    },

    Add(NumRegs),
    Sub(NumRegs),
    Mul(NumRegs),
    Sitofp {
        target: Reg<Float>,
        source: Reg<Int>,
    },
    Div {
        target: Reg<Float>,
        left: Reg<Float>,
        right: Reg<Float>,
    },
    IntDiv(NumRegsRhs),
    Mod(NumRegsRhs),
    Neg(UnaryNum),
    Less(CmpRegs),
    Leq(CmpRegs),
    Geq(CmpRegs),
    Eq(CmpRegs),
    Not {
        target: Reg<Bool>,
        source: Reg<Bool>,
    },

    Phi(PhiRegs),

    /// Card F6a: a direct call into a compiled function — `target`
    /// receives the callee's typed return, `env` is always the first
    /// actual (parameter 0 of the callee's define, the F6b hook), and
    /// `args` are the monomorphic typed parameters. The callee symbol
    /// rides the instruction (`alm_fn_<id>`), so the artifact text is
    /// self-describing without a shape lookup.
    CallDirect {
        target: AnyReg,
        symbol: String,
        env: Reg<Ptr>,
        args: Vec<AnyReg>,
    },

    /// Card F6b Stage 1: materialize one compiled fn's code pointer —
    /// the fat closure's fn word. `symbol` is the callee's
    /// `alm_fn_<id>`; the backend spells this module's own internal
    /// define's address as an opaque pointer. Dormant under the
    /// Stage-1 guards: no lowerer path emits it yet.
    FnPtr {
        target: Reg<Ptr>,
        symbol: String,
    },

    /// Card F6b Stage 1: the fat-closure indirect dispatch — `fnp` is
    /// the callee's code pointer (the fat value's fn word, invoked
    /// directly: under opaque pointers the register stands alone in
    /// the callee position, no `ptr` token), `env` the callee's
    /// parameter 0 (the fat value's env word — possibly the null
    /// register for a capture-free callee, which ignores it), `args`
    /// the monomorphic typed parameters. `target` is `None` only for
    /// a value-discarding dispatch; the checker guarantees every
    /// compiled callee returns a value, so `None` is the Stage-2
    /// statement-position spelling. Dormant under the Stage-1 guards:
    /// no lowerer path emits it yet.
    CallIndirect {
        target: Option<AnyReg>,
        fnp: Reg<Ptr>,
        env: Reg<Ptr>,
        args: Vec<AnyReg>,
    },

    Print {
        operands: Vec<(RegId, Ty)>,
        float_mode: u8,
    },
}

#[derive(Debug, Clone)]
pub struct Instruction(Instr);

impl Instruction {
    pub fn view(&self) -> &Instr {
        &self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct SourceLoc {
    pub line: u32,
    pub col: u32,
}

#[derive(Debug, Clone)]
pub struct DbgBind {
    pub after: usize,
    pub name: String,
    pub reg: RegId,
    pub kind: RegKind,
    pub loc: Option<SourceLoc>,
    pub param: Option<u32>,
}
