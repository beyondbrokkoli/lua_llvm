use super::cell::{
    CellGet, CellTy, CmpRegs, MoveRegs, NumRegs, NumRegsRhs, PackRegs, PhiRegs, StoreAttrs,
    StoreFace, UnaryNum,
};
use super::instr::{Instr, Instruction, Terminator};
use super::program::{CompiledFn, EntryKind, IrProgram};
use super::reg::{BlockId, RegId, TypedReg};
use crate::abi::{AlmElem, elem_size};
use crate::shape::{LayoutVerdict, Ty};
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// The root body's label speller — `b{id}`, the sealed dump text.
fn root_label(block: BlockId) -> String {
    format!("b{block}")
}

impl IrProgram {
    pub fn render(&self) -> String {
        let mut out = String::new();
        out.push_str("program: entry ");
        match self.entry {
            EntryKind::Lib => out.push_str("lib"),
            EntryKind::Exe { args } => {
                let _ = write!(out, "exe · takes-arg {args}");
            }
        }
        if let Some(boundary) = self.boundary_elem {
            let _ = write!(out, " · boundary {}", boundary_name(boundary));
        }
        out.push('\n');

        let mut mints: BTreeSet<u32> = BTreeSet::new();
        let mut nulls: BTreeSet<u32> = BTreeSet::new();
        for block in &self.blocks {
            for instr in &block.instrs {
                match instr.view() {
                    Instr::LoadString { target, .. } => {
                        mints.insert(target.id);
                    }
                    Instr::LoadNull { target } => {
                        nulls.insert(target.id);
                    }
                    _ => {}
                }
            }
        }
        for f in &self.fns {
            for block in &f.blocks {
                for instr in &block.instrs {
                    match instr.view() {
                        Instr::LoadString { target, .. } => {
                            mints.insert(target.id);
                        }
                        Instr::LoadNull { target } => {
                            nulls.insert(target.id);
                        }
                        _ => {}
                    }
                }
            }
        }

        for block in &self.blocks {
            let _ = writeln!(out, "block b{}", block.id);
            let mut next_bind = 0usize;
            let mut terminated = false;
            for (i, instr) in block.instrs.iter().enumerate() {
                if let Instr::TableSetFast { cont, .. } = instr.view() {
                    assert!(
                        i + 1 == block.instrs.len(),
                        "a fast store must end its block (b{})",
                        block.id
                    );
                    match &block.terminator {
                        Some(Terminator::Jump(b)) if *b == *cont => {}
                        other => panic!(
                            "a fast store's block must jump to its own \
                             continuation — block b{} ends in {other:?} but \
                             the store continues to b{}",
                            block.id, cont
                        ),
                    }
                    write_instr(&mut out, instr, &mints, &nulls, &root_label);
                    while next_bind < block.dbg_values.len()
                        && block.dbg_values[next_bind].after == i
                    {
                        write_dbg(&mut out, &block.dbg_values[next_bind]);
                        next_bind += 1;
                    }
                    terminated = true;
                    break;
                }
                write_instr(&mut out, instr, &mints, &nulls, &root_label);
                while next_bind < block.dbg_values.len() && block.dbg_values[next_bind].after == i {
                    write_dbg(&mut out, &block.dbg_values[next_bind]);
                    next_bind += 1;
                }
            }
            if !terminated {
                write_term(&mut out, &block.terminator, &root_label);
            }
        }

        // Card F6a: the compiled bodies render after the root stream.
        // Empty on every compile that marks no fns — the sealed dump
        // text is byte-identical then.
        for (fi, f) in self.fns.iter().enumerate() {
            render_fn(&mut out, fi, f, &mints, &nulls);
        }
        out
    }
}

/// Card F6a: one compiled fn's dump section — a `fn` header naming the
/// symbol, the return face, the env parameter, and the typed params,
/// then the body blocks under fn-scoped labels (`fn<i>_b<n>`). The
/// per-block work mirrors the root loop (fast-store-last assertion,
/// interleaved dbg binds) with the fn label map in place of `b{}`.
fn render_fn(
    out: &mut String,
    fi: usize,
    f: &CompiledFn,
    mints: &BTreeSet<u32>,
    nulls: &BTreeSet<u32>,
) {
    let _ = write!(
        out,
        "fn {} ret {} env %v{}",
        f.symbol,
        ty_name(&f.ret),
        f.env_reg.id
    );
    for p in &f.params {
        let _ = write!(
            out,
            ", %v{}:{}",
            p.reg.id(),
            cell_elem_name(CellTy::of_reg(p.reg).name())
        );
    }
    out.push('\n');

    let mut labels: BTreeMap<BlockId, String> = BTreeMap::new();
    for (i, block) in f.blocks.iter().enumerate() {
        labels.insert(block.id, format!("fn{fi}_b{i}"));
    }
    let label_of = |block: BlockId| -> String {
        labels.get(&block).cloned().expect(
            "a compiled fn's CFG references only its own blocks — \
             the body lowering never jumps across frames",
        )
    };

    for block in &f.blocks {
        let _ = writeln!(out, "block {}", labels[&block.id]);
        let mut next_bind = 0usize;
        let mut terminated = false;
        for (i, instr) in block.instrs.iter().enumerate() {
            if let Instr::TableSetFast { cont, .. } = instr.view() {
                assert!(
                    i + 1 == block.instrs.len(),
                    "a fast store must end its block (fn{} b{})",
                    fi,
                    block.id
                );
                match &block.terminator {
                    Some(Terminator::Jump(b)) if *b == *cont => {}
                    other => panic!(
                        "a fast store's block must jump to its own \
                         continuation — fn{} b{} ends in {other:?} but \
                         the store continues to b{}",
                        fi, block.id, cont
                    ),
                }
                write_instr(out, instr, mints, nulls, &label_of);
                while next_bind < block.dbg_values.len() && block.dbg_values[next_bind].after == i {
                    write_dbg(out, &block.dbg_values[next_bind]);
                    next_bind += 1;
                }
                terminated = true;
                break;
            }
            write_instr(out, instr, mints, nulls, &label_of);
            while next_bind < block.dbg_values.len() && block.dbg_values[next_bind].after == i {
                write_dbg(out, &block.dbg_values[next_bind]);
                next_bind += 1;
            }
        }
        if !terminated {
            write_term(out, &block.terminator, &label_of);
        }
    }
}

fn boundary_name(elem: AlmElem) -> &'static str {
    match elem {
        AlmElem::Integer => "Int",
        AlmElem::Float => "Float",
        AlmElem::Boolean => "Bool",
        AlmElem::String => "String",
        AlmElem::Any => "Any",
    }
}

fn ty_name(ty: &Ty) -> String {
    match ty {
        Ty::Pending | Ty::Conflict => {
            unreachable!("flow state never rides the artifact path")
        }
        Ty::Int => "Int".to_string(),
        Ty::Flt => "Float".to_string(),
        Ty::Bool => "Bool".to_string(),
        Ty::Str => "Str".to_string(),
        Ty::Tbl(elem) => format!("Tbl {}", ty_name(elem)),
        Ty::Ffi => "Ffi".to_string(),
        Ty::FfiLib => "FfiLib".to_string(),
        Ty::Async => "Async".to_string(),
        Ty::Any => "Any".to_string(),
        Ty::Closure(_) | Ty::ClosureSet(_) => "Closure".to_string(),
        Ty::Unknown(_) => "Unknown".to_string(),
    }
}

fn cell_elem_name(repr: &str) -> &str {
    repr
}

fn face_name(attrs: &StoreAttrs) -> Option<&'static str> {
    match attrs.face {
        Some(StoreFace::Row) => Some("row"),
        Some(StoreFace::Handle) => Some("handle"),
        None => None,
    }
}

fn write_store_row(
    out: &mut String,
    lane: &str,
    table: RegId,
    key: RegId,
    value: &TypedReg,
    attrs: &StoreAttrs,
    tail: &str,
) {
    let elem = cell_elem_name(CellTy::of_reg(value.reg).name());
    out.push_str(&format!(
        "  table-set{lane} %v{table}[%v{key}] = %v{} : elem {elem}",
        value.reg.id()
    ));
    if let Some(face) = face_name(attrs) {
        out.push_str(&format!(" face {face}"));
    }
    out.push_str(tail);
    out.push('\n');
}

fn escape_string(val: &str, out: &mut String) {
    for c in val.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => {
                let _ = write!(out, "\\x{:02X}", c as u32);
            }
            c => out.push(c),
        }
    }
}

fn write_instr(
    out: &mut String,
    instr: &Instruction,
    mints: &BTreeSet<u32>,
    nulls: &BTreeSet<u32>,
    labels: &dyn Fn(BlockId) -> String,
) {
    match instr.view() {
        Instr::BindArgs { target } => {
            let _ = writeln!(out, "  %v{} = bind-args", target.id);
        }
        Instr::LoadInt { target, val } => {
            let _ = writeln!(out, "  %v{} = load-int {}", target.id, val);
        }
        Instr::LoadFloat { target, val } => {
            let _ = writeln!(out, "  %v{} = load-float {:?}", target.id, val);
        }
        Instr::LoadBool { target, val } => {
            let _ = writeln!(out, "  %v{} = load-bool {}", target.id, val);
        }
        Instr::LoadNull { target } => {
            let _ = writeln!(out, "  %v{} = load-null", target.id);
        }
        Instr::LoadAnyZero { target } => {
            let _ = writeln!(out, "  %v{} = load-any-zero", target.id);
        }
        Instr::LoadAnyNil { target } => {
            let _ = writeln!(out, "  %v{} = load-any-nil", target.id);
        }
        Instr::LoadString { target, val } => {
            out.push_str(&format!("  %v{} = load-string \"", target.id));
            escape_string(val, out);
            out.push_str("\"\n");
        }
        Instr::StrKeyConst { target, val } => {
            let _ = writeln!(out, "  %v{} = str-key-const {}", target.id, val);
        }
        Instr::StrKey { target, s } => {
            let _ = writeln!(out, "  %v{} = str-key %v{}", target.id, s.id);
        }
        Instr::StrLen { target, s } => {
            let _ = writeln!(out, "  %v{} = str-len %v{}", target.id, s.id);
        }
        Instr::StrConcat { target, l, r } => {
            let _ = writeln!(out, "  %v{} = str-concat %v{} %v{}", target.id, l.id, r.id);
        }
        Instr::StrToNumber { target, s } => {
            let _ = writeln!(out, "  %v{} = str-tonumber %v{}", target.id, s.id);
        }
        Instr::AnyLen { target, source } => {
            let _ = writeln!(out, "  %v{} = any-len %v{}", target.id, source.id);
        }
        Instr::TableLen { target, table } => {
            let _ = writeln!(out, "  %v{} = tbl-len %v{}", target.id, table.id);
        }
        Instr::TableHas { target, table, key } => {
            let _ = writeln!(
                out,
                "  %v{} = table-has %v{}[%v{}]",
                target.id,
                table.id,
                key.id()
            );
        }
        Instr::AnyPack { target, source } => {
            let (reg, elem) = match source {
                PackRegs::Int(r) => (r.id, "Int"),
                PackRegs::Float(r) => (r.id, "Float"),
                PackRegs::Bool(r) => (r.id, "Bool"),
                PackRegs::Str(r) => (r.id, "Str"),
            };
            let _ = writeln!(
                out,
                "  %v{} = any-pack %v{} : elem {}",
                target.id,
                reg,
                cell_elem_name(elem)
            );
        }
        Instr::Move(m) => {
            let (target, source) = match m {
                MoveRegs::Int { target, source } => (target.id, source.id),
                MoveRegs::Float { target, source } => (target.id, source.id),
                MoveRegs::Bool { target, source } => (target.id, source.id),
                MoveRegs::Str { target, source } => (target.id, source.id),
                MoveRegs::Ptr { target, source } => (target.id, source.id),
                MoveRegs::Byte { target, source } => (target.id, source.id),
                MoveRegs::Any { target, source } => (target.id, source.id),
            };
            let _ = writeln!(out, "  %v{} = move %v{}", target, source);
        }
        Instr::Add(n) => write_num_regs(out, "add", n),
        Instr::Sub(n) => write_num_regs(out, "sub", n),
        Instr::Mul(n) => write_num_regs(out, "mul", n),
        Instr::Sitofp { target, source } => {
            let _ = writeln!(out, "  %v{} = sitofp %v{}", target.id, source.id);
        }
        Instr::Div {
            target,
            left,
            right,
        } => {
            let _ = writeln!(out, "  %v{} = div %v{} %v{}", target.id, left.id, right.id);
        }
        Instr::IntDiv(n) => write_num_regs_rhs(out, "int-div", n),
        Instr::Mod(n) => write_num_regs_rhs(out, "mod", n),
        Instr::Neg(u) => {
            let (target, source, face) = match u {
                UnaryNum::Int { target, source } => (target.id, source.id, "Int"),
                UnaryNum::Float { target, source } => (target.id, source.id, "Float"),
            };
            let _ = writeln!(out, "  %v{} = neg %v{} : {}", target, source, face);
        }
        Instr::Less(c) => write_cmp_regs(out, "less", c),
        Instr::Leq(c) => write_cmp_regs(out, "leq", c),
        Instr::Geq(c) => write_cmp_regs(out, "geq", c),
        Instr::Eq(c) => write_cmp_regs(out, "eq", c),
        Instr::Not { target, source } => {
            let _ = writeln!(out, "  %v{} = not %v{}", target.id, source.id);
        }
        Instr::TableBorderSet { target, count } => {
            let _ = writeln!(out, "  table-border-set %v{}, {count}", target.id);
        }
        Instr::TableNew {
            target,
            elem,
            flags,
            elem_kind,
        } => {
            if *elem_kind == crate::abi::elem_kind_code(elem) {
                let _ = writeln!(
                    out,
                    "  %v{} = table-new elem {} esize {} flags 0x{:02X}",
                    target.id,
                    ty_name(elem),
                    elem_size(elem),
                    flags
                );
            } else {
                let _ = writeln!(
                    out,
                    "  %v{} = table-new elem {} esize {} flags 0x{:02X} kind {}",
                    target.id,
                    ty_name(elem),
                    elem_size(elem),
                    flags,
                    elem_kind
                );
            }
        }
        Instr::TableGetTrap(g) => {
            let (target, table, key, elem) = match g {
                CellGet::Int {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Int"),
                CellGet::Float {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Float"),
                CellGet::Bool {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Bool"),
                CellGet::Ptr {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Ptr"),
                CellGet::Byte {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Byte"),
                CellGet::Any {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Any"),
            };
            let _ = writeln!(
                out,
                "  %v{} = table-get-trap %v{}[%v{}] : elem {}",
                target,
                table,
                key.id(),
                cell_elem_name(elem)
            );
        }
        Instr::TableGetTrapStore(g) => {
            let (target, table, key, elem) = match g {
                CellGet::Int {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Int"),
                CellGet::Float {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Float"),
                CellGet::Bool {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Bool"),
                CellGet::Ptr {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Ptr"),
                CellGet::Byte {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Byte"),
                CellGet::Any {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Any"),
            };
            let _ = writeln!(
                out,
                "  %v{} = table-get-trap-store %v{}[%v{}] : elem {}",
                target,
                table,
                key.id(),
                cell_elem_name(elem)
            );
        }
        Instr::TableGet(g) => {
            let (target, table, key, elem) = match g {
                CellGet::Int {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Int"),
                CellGet::Float {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Float"),
                CellGet::Bool {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Bool"),
                CellGet::Ptr {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Ptr"),
                CellGet::Byte {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Byte"),
                CellGet::Any {
                    target,
                    table,
                    index,
                } => (target.id, table.id, index, "Any"),
            };
            let _ = writeln!(
                out,
                "  %v{} = table-get %v{}[%v{}] : elem {}",
                target,
                table,
                key.id(),
                cell_elem_name(elem)
            );
        }
        Instr::TableSet {
            table,
            key,
            value,
            attrs,
            keeps,
        } => {
            let mut tail = String::new();
            if !keeps.is_empty() {
                tail.push_str(" keep");
                for keep in keeps {
                    let _ = write!(tail, " %v{},", keep.id);
                }
                tail.pop();
            }
            write_store_row(out, "", table.id, key.id(), value, attrs, &tail);
        }
        Instr::TableSetFast {
            table,
            key,
            value,
            attrs,
            layout,
            cont,
            maintenance,
        } => {
            let layout = match layout {
                LayoutVerdict::Dense => "dense",
                LayoutVerdict::Sparse => "sparse",
                LayoutVerdict::Growing | LayoutVerdict::BoundsFail => panic!(
                    "a fast store on a {layout:?} layout has no corpus \
                     witness — the growing split's labels are unpinned"
                ),
            };
            let tail = format!(
                " layout {layout} cont {} extent {}",
                labels(*cont),
                if *maintenance { "maintained" } else { "sealed" }
            );
            write_store_row(out, "-fast", table.id, key.id, value, attrs, &tail);
        }
        Instr::TableSpanSeal {
            table,
            extent,
            entered,
        } => {
            let _ = writeln!(
                out,
                "  table-span-seal %v{}, extent %v{}, entered %v{}",
                table.id, extent.id, entered.id
            );
        }
        Instr::TableBorderSeal {
            table,
            border,
            entered,
        } => {
            let _ = writeln!(
                out,
                "  table-border-seal %v{}, border %v{}, entered %v{}",
                table.id, border.id, entered.id
            );
        }
        Instr::TableReserve { table, bound } => {
            let _ = writeln!(out, "  table-reserve %v{}, %v{}", table.id, bound.id);
        }
        Instr::TableReserveWidened {
            table,
            bound,
            offset,
        } => {
            let _ = writeln!(
                out,
                "  table-reserve-widened %v{}, %v{}, %v{}",
                table.id, bound.id, offset.id
            );
        }
        Instr::TableFree { table } => {
            let _ = writeln!(out, "  table-free %v{}", table.id);
        }
        Instr::TableFreeExcept { table, keeps } => {
            assert!(
                !keeps.is_empty(),
                "a TableFreeExcept with no keeps — a plain TableFree is \
                 the instruction for that"
            );
            out.push_str(&format!("  table-free %v{} keep", table.id));
            for keep in keeps {
                let _ = write!(out, " %v{},", keep.id);
            }
            out.pop();
            out.push('\n');
        }
        Instr::TableFreeDetached { table } => {
            let _ = writeln!(out, "  table-free-detached %v{}", table.id);
        }
        Instr::TableFreeDetachedKeep { table, keeps } => {
            assert!(
                !keeps.is_empty(),
                "a TableFreeDetachedKeep with no keeps — a plain \
                 TableFreeDetached is the instruction for that"
            );
            out.push_str(&format!("  table-free-detached %v{} keep", table.id));
            for keep in keeps {
                let _ = write!(out, " %v{},", keep.id);
            }
            out.pop();
            out.push('\n');
        }
        Instr::SysAllocCount { target } => {
            let _ = writeln!(out, "  %v{} = sys-alloc-count", target.id);
        }
        Instr::SysExecCount { target } => {
            let _ = writeln!(out, "  %v{} = sys-exec-count", target.id);
        }
        Instr::AsyncCreate { target, lib } => {
            let _ = writeln!(out, "  %v{} = async-create %v{}", target.id, lib.id);
        }
        Instr::AsyncResume {
            target,
            handle,
            args,
        } => {
            let _ = writeln!(
                out,
                "  %v{} = async-resume %v{} %v{}",
                target.id, handle.id, args.id
            );
        }
        Instr::AsyncYield { target, value } => {
            let _ = writeln!(out, "  %v{} = async-yield %v{}", target.id, value.id);
        }
        Instr::AsyncStatus { target, handle } => {
            let _ = writeln!(out, "  %v{} = async-status %v{}", target.id, handle.id);
        }
        Instr::AsyncClose { target, handle } => {
            let _ = writeln!(out, "  %v{} = async-close %v{}", target.id, handle.id);
        }
        Instr::FfiLoad { target, path } => {
            let _ = writeln!(out, "  %v{} = ffi-load %v{}", target.id, path.id);
        }
        Instr::FfiArgKind { target, lib } => {
            let _ = writeln!(out, "  %v{} = ffi-arg-kind %v{}", target.id, lib.id);
        }
        Instr::FfiCall { lib, sym, arg } => {
            out.push_str(&format!("  ffi-call %v{} \"", lib.id));
            escape_string(sym, out);
            let _ = writeln!(out, "\" %v{}", arg.id);
        }
        Instr::AssertGuard { cond, msg } => {
            if mints.contains(&msg.id) {
                let _ = writeln!(out, "  assert-guard %v{}, %v{}", cond.id, msg.id);
            } else if nulls.contains(&msg.id) {
                let _ = writeln!(out, "  assert-guard %v{}", cond.id);
            } else {
                panic!(
                    "assert-guard's message register %v{} is neither a \
                     string mint nor the null register — a shape the \
                     lowerer does not mint, failing loudly, never guessed",
                    msg.id
                );
            }
        }
        Instr::ErrorRaise { msg } => {
            let _ = writeln!(out, "  error-raise %v{}", msg.id);
        }
        Instr::Phi(p) => {
            let mut line = String::new();
            match p {
                PhiRegs::Int { target, args } => {
                    phi_line(&mut line, target.id, "int", args, labels)
                }
                PhiRegs::Float { target, args } => {
                    phi_line(&mut line, target.id, "float", args, labels)
                }
                PhiRegs::Bool { target, args } => {
                    phi_line(&mut line, target.id, "bool", args, labels)
                }
                PhiRegs::Ptr { target, args } => {
                    phi_line(&mut line, target.id, "ptr", args, labels)
                }
                PhiRegs::Any { target, args } => {
                    phi_line(&mut line, target.id, "any", args, labels)
                }
            }
            out.push_str(&line);
        }
        Instr::CallDirect {
            target,
            symbol,
            env,
            args,
        } => {
            let _ = write!(
                out,
                "  %v{} = call-direct @{} env %v{}",
                target.id(),
                symbol,
                env.id
            );
            if !args.is_empty() {
                out.push_str(" (");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let _ = write!(out, "%v{}", a.id());
                }
                out.push(')');
            }
            out.push('\n');
        }
        Instr::FnPtr { target, symbol } => {
            let _ = writeln!(out, "  %v{} = fn-ptr @{}", target.id, symbol);
        }
        Instr::CallIndirect {
            target,
            fnp,
            env,
            args,
        } => {
            match target {
                Some(t) => {
                    let _ = write!(
                        out,
                        "  %v{} = call-indirect %v{} env %v{}",
                        t.id(),
                        fnp.id,
                        env.id
                    );
                }
                None => {
                    let _ = write!(out, "  call-indirect void %v{} env %v{}", fnp.id, env.id);
                }
            }
            if !args.is_empty() {
                out.push_str(" (");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let _ = write!(out, "%v{}", a.id());
                }
                out.push(')');
            }
            out.push('\n');
        }
        Instr::Print {
            operands,
            float_mode,
        } => {
            assert!(
                !operands.is_empty(),
                "a print with no operands — the checker refuses it"
            );
            out.push_str("  print ");
            for (i, (reg, ty)) in operands.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "%v{}:{}", reg, ty_name(ty));
            }
            if *float_mode != 0 {
                let _ = write!(out, " mode {}", float_mode);
            }
            out.push('\n');
        }
    }
}

fn phi_line<R: super::reg::Repr>(
    out: &mut String,
    target: u32,
    repr: &str,
    args: &[(super::reg::BlockId, super::reg::Reg<R>)],
    labels: &dyn Fn(BlockId) -> String,
) {
    assert!(!args.is_empty(), "phi %v{target} with no incoming pairs");
    let _ = write!(out, "  %v{target} = phi {repr} [");
    for (i, (block, reg)) in args.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{}: %v{}", labels(*block), reg.id);
    }
    out.push_str("]\n");
}

fn write_num_regs(out: &mut String, family: &str, n: &NumRegs) {
    let (target, l, r, face) = match n {
        NumRegs::Int {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Int"),
        NumRegs::Float {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Float"),
    };
    let _ = writeln!(
        out,
        "  %v{} = {} %v{} %v{} : {}",
        target, family, l, r, face
    );
}

fn write_num_regs_rhs(out: &mut String, family: &str, n: &NumRegsRhs) {
    let (target, l, r, face, rhs_const) = match n {
        NumRegsRhs::Int {
            target,
            left,
            right,
            rhs_const,
        } => (target.id, left.id, right.id, "Int", *rhs_const),
        NumRegsRhs::Float {
            target,
            left,
            right,
            rhs_const,
        } => (target.id, left.id, right.id, "Float", *rhs_const),
    };
    match rhs_const {
        Some(k) => {
            let _ = writeln!(
                out,
                "  %v{} = {} %v{} %v{} : {} #{}",
                target, family, l, r, face, k
            );
        }
        None => {
            let _ = writeln!(
                out,
                "  %v{} = {} %v{} %v{} : {}",
                target, family, l, r, face
            );
        }
    }
}

fn write_cmp_regs(out: &mut String, family: &str, c: &CmpRegs) {
    let (target, l, r, face) = match c {
        CmpRegs::Int {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Int"),
        CmpRegs::Float {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Float"),
        CmpRegs::Bool {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Bool"),
        CmpRegs::Str {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Str"),
        CmpRegs::Ptr {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Ptr"),
        CmpRegs::Any {
            target,
            left,
            right,
        } => (target.id, left.id, right.id, "Any"),
    };
    let _ = writeln!(
        out,
        "  %v{} = {} %v{} %v{} : {}",
        target, family, l, r, face
    );
}

fn write_term(out: &mut String, term: &Option<Terminator>, labels: &dyn Fn(BlockId) -> String) {
    match term {
        Some(Terminator::Jump(b)) => {
            let _ = writeln!(out, "  jump {}", labels(*b));
        }
        Some(Terminator::Branch {
            cond,
            true_block,
            false_block,
        }) => {
            let _ = writeln!(
                out,
                "  br %v{} ? {} : {}",
                cond.id,
                labels(*true_block),
                labels(*false_block)
            );
        }
        Some(Terminator::Return(v)) => {
            let _ = writeln!(out, "  ret %v{}", v.id);
        }
        Some(Terminator::ReturnVal(v)) => {
            let _ = writeln!(
                out,
                "  ret-val %v{} : {}",
                v.id(),
                CellTy::of_reg(*v).name()
            );
        }
        Some(Terminator::Halt) | None => {
            out.push_str("  ret null\n");
        }
    }
}

fn write_dbg(out: &mut String, bind: &super::instr::DbgBind) {
    match bind.param {
        Some(param) => {
            let _ = writeln!(
                out,
                "  dbg {} %v{} pos {} param {}",
                bind.name, bind.reg, bind.after, param
            );
        }
        None => {
            let _ = writeln!(out, "  dbg {} %v{} pos {}", bind.name, bind.reg, bind.after);
        }
    }
}
