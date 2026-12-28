use super::{Instr, Instruction};
use crate::abi::{LenPolicy, TABLE_FLAG_BASE1, TABLE_FLAG_LEN_RUN};
use crate::ir::cell::{
    CellRepr, CmpRepr, MoveRegs, NewFlags, NumRepr, PackRegs, PhiRegs, PhiRepr, StoreAttrs,
    StoreFace, TableKey,
};
use crate::ir::reg::{
    Any, AnyReg, BlockId, Bool, Float, Int, Ptr, Reg, RegId, RegKind, Str, StrKey, TypedReg,
};
use crate::shape::{LayoutVerdict, Ty};

fn repr_mismatch(where_: &str) -> ! {
    panic!(
        "{where_} received a different repr — the bridge faces and the \
         recorded elem types agree by construction (the repr law)"
    )
}

pub fn load_int(target: Reg<Int>, val: i64) -> Instruction {
    Instruction(Instr::LoadInt { target, val })
}

pub fn load_float(target: Reg<Float>, val: f64) -> Instruction {
    Instruction(Instr::LoadFloat { target, val })
}

pub fn load_bool(target: Reg<Bool>, val: bool) -> Instruction {
    Instruction(Instr::LoadBool { target, val })
}

pub fn load_any_zero(target: Reg<Any>) -> Instruction {
    Instruction(Instr::LoadAnyZero { target })
}

pub fn load_any_nil(target: Reg<Any>) -> Instruction {
    Instruction(Instr::LoadAnyNil { target })
}

pub fn load_null(target: Reg<Ptr>) -> Instruction {
    Instruction(Instr::LoadNull { target })
}

pub fn load_string(target: Reg<Str>, val: String) -> Instruction {
    Instruction(Instr::LoadString { target, val })
}

pub fn str_key(target: Reg<StrKey>, s: Reg<Str>) -> Instruction {
    Instruction(Instr::StrKey { target, s })
}

pub fn str_key_const(target: Reg<StrKey>, val: i64) -> Instruction {
    Instruction(Instr::StrKeyConst { target, val })
}

pub fn str_len(target: Reg<Int>, s: Reg<Str>) -> Instruction {
    Instruction(Instr::StrLen { target, s })
}

pub fn str_concat(target: Reg<Str>, l: Reg<Str>, r: Reg<Str>) -> Instruction {
    Instruction(Instr::StrConcat { target, l, r })
}

pub fn str_to_number(target: Reg<Int>, s: Reg<Str>) -> Instruction {
    Instruction(Instr::StrToNumber { target, s })
}

pub fn any_len(target: Reg<Int>, source: Reg<Any>) -> Instruction {
    Instruction(Instr::AnyLen { target, source })
}

pub fn table_len(target: Reg<Int>, table: Reg<Ptr>) -> Instruction {
    Instruction(Instr::TableLen { target, table })
}

pub fn any_pack(target: Reg<Any>, source: AnyReg) -> Instruction {
    let source = match source {
        AnyReg::Int(r) => PackRegs::Int(r),
        AnyReg::Float(r) => PackRegs::Float(r),
        AnyReg::Bool(r) => PackRegs::Bool(r),
        AnyReg::Str(r) => PackRegs::Str(r),
        AnyReg::Ptr(_) | AnyReg::Byte(_) => {
            panic!(
                "a dynamic cell holds scalars — a table value cannot \
                 be packed into one"
            )
        }
        AnyReg::Any(_) => unreachable!("an Any register is already the packed form"),
    };
    Instruction(Instr::AnyPack { target, source })
}

pub fn bind_args(target: Reg<Ptr>) -> Instruction {
    Instruction(Instr::BindArgs { target })
}

pub fn assert_guard(cond: Reg<Bool>, msg: Reg<Str>) -> Instruction {
    Instruction(Instr::AssertGuard { cond, msg })
}

pub fn error_raise(msg: Reg<Str>) -> Instruction {
    Instruction(Instr::ErrorRaise { msg })
}

pub fn r#move(target: RegId, source: AnyReg) -> Instruction {
    let m = match source {
        AnyReg::Int(source) => MoveRegs::Int {
            target: Reg::new(target),
            source,
        },
        AnyReg::Float(source) => MoveRegs::Float {
            target: Reg::new(target),
            source,
        },
        AnyReg::Bool(source) => MoveRegs::Bool {
            target: Reg::new(target),
            source,
        },
        AnyReg::Str(source) => MoveRegs::Str {
            target: Reg::new(target),
            source,
        },
        AnyReg::Ptr(source) => MoveRegs::Ptr {
            target: Reg::new(target),
            source,
        },
        AnyReg::Byte(source) => MoveRegs::Byte {
            target: Reg::new(target),
            source,
        },
        AnyReg::Any(source) => MoveRegs::Any {
            target: Reg::new(target),
            source,
        },
    };
    Instruction(Instr::Move(m))
}

pub fn add<N: NumRepr>(target: Reg<N>, left: Reg<N>, right: Reg<N>) -> Instruction {
    Instruction(Instr::Add(N::num3(target, left, right)))
}

pub fn sub<N: NumRepr>(target: Reg<N>, left: Reg<N>, right: Reg<N>) -> Instruction {
    Instruction(Instr::Sub(N::num3(target, left, right)))
}

pub fn mul<N: NumRepr>(target: Reg<N>, left: Reg<N>, right: Reg<N>) -> Instruction {
    Instruction(Instr::Mul(N::num3(target, left, right)))
}

pub fn sitofp(target: Reg<Float>, source: Reg<Int>) -> Instruction {
    Instruction(Instr::Sitofp { target, source })
}

pub fn div(target: Reg<Float>, left: Reg<Float>, right: Reg<Float>) -> Instruction {
    Instruction(Instr::Div {
        target,
        left,
        right,
    })
}

pub fn int_div<N: NumRepr>(
    target: Reg<N>,
    left: Reg<N>,
    right: Reg<N>,
    rhs_const: Option<i64>,
) -> Instruction {
    Instruction(Instr::IntDiv(N::num3r(target, left, right, rhs_const)))
}

pub fn r#mod<N: NumRepr>(
    target: Reg<N>,
    left: Reg<N>,
    right: Reg<N>,
    rhs_const: Option<i64>,
) -> Instruction {
    Instruction(Instr::Mod(N::num3r(target, left, right, rhs_const)))
}

pub fn neg<N: NumRepr>(target: Reg<N>, source: Reg<N>) -> Instruction {
    Instruction(Instr::Neg(N::num2(target, source)))
}

pub fn less<T: CmpRepr>(target: Reg<Bool>, left: Reg<T>, right: Reg<T>) -> Instruction {
    Instruction(Instr::Less(T::cmp(target, left, right)))
}

pub fn leq<T: CmpRepr>(target: Reg<Bool>, left: Reg<T>, right: Reg<T>) -> Instruction {
    Instruction(Instr::Leq(T::cmp(target, left, right)))
}

pub fn geq<T: CmpRepr>(target: Reg<Bool>, left: Reg<T>, right: Reg<T>) -> Instruction {
    Instruction(Instr::Geq(T::cmp(target, left, right)))
}

pub fn eq<T: CmpRepr>(target: Reg<Bool>, left: Reg<T>, right: Reg<T>) -> Instruction {
    Instruction(Instr::Eq(T::cmp(target, left, right)))
}

pub fn not(target: Reg<Bool>, source: Reg<Bool>) -> Instruction {
    Instruction(Instr::Not { target, source })
}

pub fn phi(kind: RegKind, target: RegId, arms: Vec<(BlockId, AnyReg)>) -> Instruction {
    fn narrow<K: PhiRepr>(target: RegId, arms: Vec<(BlockId, AnyReg)>) -> PhiRegs {
        let mut typed = Vec::with_capacity(arms.len());
        for (block, reg) in arms {
            let reg = K::of(reg).unwrap_or_else(|| repr_mismatch("a join phi input position"));
            typed.push((block, reg));
        }
        K::phi(Reg::new(target), typed)
    }
    let phi = match kind {
        RegKind::Int => narrow::<Int>(target, arms),
        RegKind::Float => narrow::<Float>(target, arms),
        RegKind::Bool => narrow::<Bool>(target, arms),
        RegKind::Ptr => narrow::<Ptr>(target, arms),
        RegKind::Any => narrow::<Any>(target, arms),
    };
    Instruction(Instr::Phi(phi))
}

pub fn phi_push(instr: &mut Instruction, target: RegId, block: BlockId, reg: AnyReg) -> bool {
    fn push<K: PhiRepr>(args: &mut Vec<(BlockId, Reg<K>)>, block: BlockId, reg: AnyReg) {
        let reg = K::of(reg).unwrap_or_else(|| repr_mismatch("a join phi input position"));
        args.push((block, reg));
    }
    let Instr::Phi(phi) = &mut instr.0 else {
        return false;
    };
    if phi.target_id() != target {
        return false;
    }
    match phi {
        PhiRegs::Int { args, .. } => push::<Int>(args, block, reg),
        PhiRegs::Float { args, .. } => push::<Float>(args, block, reg),
        PhiRegs::Bool { args, .. } => push::<Bool>(args, block, reg),
        PhiRegs::Ptr { args, .. } => push::<Ptr>(args, block, reg),
        PhiRegs::Any { args, .. } => push::<Any>(args, block, reg),
    }
    true
}

pub fn table_new(target: Reg<Ptr>, elem: Ty, flags: NewFlags) -> Instruction {
    let kind = crate::abi::elem_kind_code(&elem);
    table_new_with_kind(target, elem, flags, kind)
}

pub fn table_new_record(target: Reg<Ptr>, elem: Ty, flags: NewFlags) -> Instruction {
    table_new_with_kind(target, elem, flags, crate::abi::ALM_ELEM_RECORD)
}

fn table_new_with_kind(target: Reg<Ptr>, elem: Ty, flags: NewFlags, elem_kind: u8) -> Instruction {
    let mut byte = ((flags.contains_tables as u8) << 7) | (flags.sparse as u8);
    byte |= match flags.len_policy {
        LenPolicy::Reserve => 0,
        LenPolicy::RunBase0 => TABLE_FLAG_LEN_RUN,
        LenPolicy::RunBase1 => TABLE_FLAG_LEN_RUN | TABLE_FLAG_BASE1,
    };
    Instruction(Instr::TableNew {
        target,
        elem,
        flags: byte,
        elem_kind,
    })
}

pub fn table_border_set(target: Reg<Ptr>, count: i64) -> Instruction {
    Instruction(Instr::TableBorderSet { target, count })
}

pub fn table_get<E: CellRepr>(target: Reg<E>, table: Reg<Ptr>, key: TableKey) -> Instruction {
    Instruction(Instr::TableGet(E::get(target, table, key)))
}

pub fn table_get_trap<E: CellRepr>(target: Reg<E>, table: Reg<Ptr>, key: TableKey) -> Instruction {
    Instruction(Instr::TableGetTrap(E::get(target, table, key)))
}

pub fn table_get_trap_store<E: CellRepr>(
    target: Reg<E>,
    table: Reg<Ptr>,
    key: TableKey,
) -> Instruction {
    Instruction(Instr::TableGetTrapStore(E::get(target, table, key)))
}

pub fn table_has(target: Reg<Int>, table: Reg<Ptr>, key: TableKey) -> Instruction {
    Instruction(Instr::TableHas { target, table, key })
}

pub fn table_set(
    table: Reg<Ptr>,
    key: TableKey,
    value: TypedReg,
    attrs: StoreAttrs,
) -> Instruction {
    Instruction(Instr::TableSet {
        table,
        key,
        value,
        attrs,
        keeps: Vec::new(),
    })
}

pub fn table_set_keep(
    table: Reg<Ptr>,
    key: TableKey,
    value: TypedReg,
    attrs: StoreAttrs,
    keeps: Vec<Reg<Ptr>>,
) -> Instruction {
    assert!(
        !keeps.is_empty(),
        "a keep store with no keeps — the plain table_set is the mint for that"
    );
    assert!(
        attrs.face == Some(StoreFace::Row),
        "a keep store displaces a row — only a row store carries the keep"
    );
    Instruction(Instr::TableSet {
        table,
        key,
        value,
        attrs,
        keeps,
    })
}

pub fn table_set_fast(
    table: Reg<Ptr>,
    key: Reg<Int>,
    value: TypedReg,
    attrs: StoreAttrs,
    layout: LayoutVerdict,
    cont: BlockId,
    maintenance: bool,
) -> Instruction {
    Instruction(Instr::TableSetFast {
        table,
        key,
        value,
        attrs,
        layout,
        cont,
        maintenance,
    })
}

pub fn table_span_seal(table: Reg<Ptr>, extent: Reg<Int>, entered: Reg<Bool>) -> Instruction {
    Instruction(Instr::TableSpanSeal {
        table,
        extent,
        entered,
    })
}

pub fn table_border_seal(table: Reg<Ptr>, border: Reg<Int>, entered: Reg<Bool>) -> Instruction {
    Instruction(Instr::TableBorderSeal {
        table,
        border,
        entered,
    })
}

pub fn table_reserve(table: Reg<Ptr>, bound: Reg<Int>) -> Instruction {
    Instruction(Instr::TableReserve { table, bound })
}

pub fn table_reserve_widened(table: Reg<Ptr>, bound: Reg<Int>, offset: Reg<Int>) -> Instruction {
    Instruction(Instr::TableReserveWidened {
        table,
        bound,
        offset,
    })
}

pub fn table_free(table: Reg<Ptr>) -> Instruction {
    Instruction(Instr::TableFree { table })
}

pub fn table_free_except(table: Reg<Ptr>, keeps: Vec<Reg<Ptr>>) -> Instruction {
    Instruction(Instr::TableFreeExcept { table, keeps })
}

pub fn table_free_detached(table: Reg<Ptr>) -> Instruction {
    Instruction(Instr::TableFreeDetached { table })
}

pub fn table_free_detached_keep(table: Reg<Ptr>, keeps: Vec<Reg<Ptr>>) -> Instruction {
    Instruction(Instr::TableFreeDetachedKeep { table, keeps })
}

pub fn sys_alloc_count(target: Reg<Int>) -> Instruction {
    Instruction(Instr::SysAllocCount { target })
}

pub fn sys_exec_count(target: Reg<Int>) -> Instruction {
    Instruction(Instr::SysExecCount { target })
}

pub fn async_create(target: Reg<Int>, lib: Reg<Ptr>) -> Instruction {
    Instruction(Instr::AsyncCreate { target, lib })
}

pub fn async_resume(target: Reg<Int>, handle: Reg<Int>, args: Reg<Ptr>) -> Instruction {
    Instruction(Instr::AsyncResume {
        target,
        handle,
        args,
    })
}

pub fn async_yield(target: Reg<Int>, value: Reg<Int>) -> Instruction {
    Instruction(Instr::AsyncYield { target, value })
}

pub fn async_status(target: Reg<Str>, handle: Reg<Int>) -> Instruction {
    Instruction(Instr::AsyncStatus { target, handle })
}

pub fn async_close(target: Reg<Int>, handle: Reg<Int>) -> Instruction {
    Instruction(Instr::AsyncClose { target, handle })
}

pub fn ffi_load(target: Reg<Ptr>, path: Reg<Ptr>) -> Instruction {
    Instruction(Instr::FfiLoad { target, path })
}

pub fn ffi_arg_kind(target: Reg<Int>, lib: Reg<Ptr>) -> Instruction {
    Instruction(Instr::FfiArgKind { target, lib })
}

pub fn ffi_call(lib: Reg<Ptr>, sym: String, arg: Reg<Ptr>) -> Instruction {
    Instruction(Instr::FfiCall { lib, sym, arg })
}

pub fn print(operands: Vec<(RegId, Ty)>, float_mode: u8) -> Instruction {
    Instruction(Instr::Print {
        operands,
        float_mode,
    })
}

/// Card F6a: the direct call into a compiled fn — `env` is the callee's
/// parameter 0, `args` the monomorphic typed parameters.
pub fn call_direct(
    target: AnyReg,
    symbol: String,
    env: Reg<Ptr>,
    args: Vec<AnyReg>,
) -> Instruction {
    Instruction(Instr::CallDirect {
        target,
        symbol,
        env,
        args,
    })
}

/// Card F6b Stage 1: the fat closure's fn word — the code pointer of
/// one compiled fn (`alm_fn_<id>`), the companion of the env word the
/// value already carries. Dormant under the Stage-1 guards: no
/// lowerer path mints it yet.
pub fn fn_ptr(target: Reg<Ptr>, symbol: String) -> Instruction {
    Instruction(Instr::FnPtr { target, symbol })
}

/// Card F6b Stage 1: the fat-closure indirect dispatch — `fnp` carries
/// the callee's code pointer (the fat value's fn word), `env` the
/// callee's parameter 0 (the fat value's env word, possibly null),
/// `args` the monomorphic typed parameters. A `None` target is the
/// value-discarding dispatch. Dormant under the Stage-1 guards: no
/// lowerer path emits it yet.
pub fn call_indirect(
    target: Option<AnyReg>,
    fnp: Reg<Ptr>,
    env: Reg<Ptr>,
    args: Vec<AnyReg>,
) -> Instruction {
    Instruction(Instr::CallIndirect {
        target,
        fnp,
        env,
        args,
    })
}
