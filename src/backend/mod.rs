mod debug;
pub mod decls;
mod ops;
mod seams;
mod table;

use crate::abi::{self, ALM_ARG_NONE};
use crate::diag::Diagnostic;
use crate::ir::{DbgBind, EntryKind, Instr, IrProgram, PackRegs, PhiRegs, Terminator};
use crate::shape::Ty;
use debug::{DebugMeta, attach_dbg, flush_binds, llvm_bytes};
use decls::{ANCHOR_GAPS, ASYNC, PRINTS, SymId, Used, decl};
use ops::{cmp_regs, emit_phi, floor_div_regs, math_regs, mod_regs, neg_regs};
use seams::{assert_labels_closed, plan_seams};
use std::collections::HashMap;
use table::{
    emit_cell_get, emit_cell_get_trap, emit_cell_get_trap_store, emit_cell_set, emit_cell_set_fast,
    emit_move, emit_table_border_seal, emit_table_span_seal,
};

pub fn generate_llvm_ir(program: &IrProgram) -> Result<String, Vec<Diagnostic>> {
    let mut globals = String::new();
    let mut dbg = DebugMeta::new(&program.source_file);
    let mut str_pool: HashMap<&str, (String, u32)> = HashMap::new();
    let mut str_order: Vec<String> = Vec::new();
    let mut str_idx = 0;
    let mut decls = Used::default();
    let mut needs_hdr_md = false;
    let mut ks = 0usize;
    let seam_plan = plan_seams(program);

    let mut allocas = String::new();
    let mut code = String::new();

    for block in &program.blocks {
        for instr in &block.instrs {
            if let Instr::LoadString { val, .. } = instr.view()
                && !str_pool.contains_key(val.as_str())
            {
                let g = format!("@.str.{}", str_idx);
                str_idx += 1;
                str_order.push(g.clone());
                globals.push_str(&format!(
                    "{} = private unnamed_addr constant [{} x i8] c\"{}\\00\"\n",
                    g,
                    val.len() + 1,
                    llvm_bytes(val.as_bytes())
                ));
                str_pool.insert(val.as_str(), (g, (str_order.len() - 1) as u32));
            }
        }
    }
    for block in &program.blocks {
        for instr in &block.instrs {
            if let Instr::FfiCall { sym, .. } = instr.view()
                && !str_pool.contains_key(sym.as_str())
            {
                let g = format!("@.str.{}", str_idx);
                str_idx += 1;
                str_order.push(g.clone());
                globals.push_str(&format!(
                    "{} = private unnamed_addr constant [{} x i8] c\"{}\\00\"\n",
                    g,
                    sym.len() + 1,
                    llvm_bytes(sym.as_bytes())
                ));
                str_pool.insert(sym.as_str(), (g, u32::MAX));
            }
        }
    }

    for block in &program.blocks {
        code.push_str(&format!("\nb{}:\n", block.id));

        let mut pending_binds: Vec<&DbgBind> = Vec::new();

        for (ii, instr) in block.instrs.iter().enumerate() {
            if !matches!(instr.view(), Instr::Phi(_)) {
                flush_binds(&mut code, &mut decls, &mut dbg, &mut pending_binds);
            }
            let start = code.len();
            match instr.view() {
                Instr::LoadInt { target, val } => {
                    code.push_str(&format!("  %v{} = add i64 0, {}\n", target.id, val))
                }
                Instr::StrKeyConst { target, val } => {
                    code.push_str(&format!("  %v{} = add i64 0, {}\n", target.id, val))
                }
                Instr::LoadFloat { target, val } => {
                    assert!(
                        !(*val == 0.0 && val.is_sign_negative()),
                        "LoadFloat(-0.0): the literal identity is fadd 0.0, X, which answers +0.0 — a negated zero lowers through neg_op"
                    );
                    code.push_str(&format!(
                        "  %v{} = fadd double 0.0, {}\n",
                        target.id,
                        spell_double(*val)
                    ))
                }
                Instr::LoadBool { target, val } => code.push_str(&format!(
                    "  %v{} = or i1 0, {}\n",
                    target.id,
                    if *val { 1 } else { 0 }
                )),
                Instr::LoadAnyZero { target } => {
                    code.push_str(&format!("  %v{} = add i64 0, 0\n", target.id))
                }
                Instr::LoadAnyNil { target } => code.push_str(&format!(
                    "  %v{} = add i64 {}, 0\n",
                    target.id,
                    abi::ALM_ANY_NIL
                )),
                Instr::LoadString { target, val } => {
                    let slot = match str_pool.get(val.as_str()) {
                        Some(entry) => entry.1,
                        None => unreachable!("LoadString content missed by the strtab pre-pass"),
                    };
                    let f = ks;
                    ks += 1;
                    code.push_str(&format!(
                        "  %ts{f}.slot = getelementptr inbounds [{n} x ptr], ptr @.alm_strtab, i64 0, i64 {slot}\n\
                         %v{t} = load ptr, ptr %ts{f}.slot\n",
                        f = f,
                        n = str_order.len(),
                        slot = slot,
                        t = target.id
                    ));
                }
                Instr::StrLen { target, s } => {
                    decls.need(SymId::StrLen);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_str_len(ptr %v{})\n",
                        target.id, s.id
                    ));
                }
                Instr::StrConcat { target, l, r } => {
                    decls.need(SymId::StrConcat);
                    code.push_str(&format!(
                        "  %v{} = call ptr @alm_str_concat(ptr %v{}, ptr %v{})\n",
                        target.id, l.id, r.id
                    ));
                }
                Instr::AssertGuard { cond, msg } => {
                    decls.need(SymId::AssertGuard);
                    let f = ks;
                    ks += 1;
                    code.push_str(&format!(
                        "  %ts{f}.wide = zext i1 %v{c} to i64\n  call void @alm_assert_guard(i64 %ts{f}.wide, ptr %v{m})\n",
                        f = f,
                        c = cond.id,
                        m = msg.id
                    ));
                }
                Instr::ErrorRaise { msg } => {
                    decls.need(SymId::ErrorRaise);
                    code.push_str(&format!("  call void @alm_error_raise(ptr %v{})\n", msg.id));
                }
                Instr::StrToNumber { target, s } => {
                    decls.need(SymId::StrToNumber);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_str_tonumber(ptr %v{})\n",
                        target.id, s.id
                    ));
                }
                Instr::StrKey { target, s } => {
                    decls.need(SymId::StrKey);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_str_key(ptr %v{})\n",
                        target.id, s.id
                    ));
                }
                Instr::AnyLen { target, source } => {
                    decls.need(SymId::AnyLen);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_any_len(i64 %v{})\n",
                        target.id, source.id
                    ));
                }
                Instr::TableLen { target, table } => {
                    decls.need(SymId::TblLen);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_tbl_len(ptr %v{})\n",
                        target.id, table.id
                    ));
                }
                // Tier 3b-i: the presence probe — the call result IS the
                // i64 bool (1 present, 0 absent), so the register takes
                // it directly, TableLen's shape: no alloca, no dst slot,
                // and no seam number (the seam plan numbers the table
                // accesses that carry one; a call-returning probe is
                // not one).
                Instr::TableHas { target, table, key } => {
                    decls.need(SymId::TblHas);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_tbl_has(ptr %v{}, i64 %v{})\n",
                        target.id,
                        table.id,
                        key.id()
                    ));
                }
                Instr::AnyPack { target, source } => match source {
                    PackRegs::Int(s) => {
                        decls.need(SymId::AnyFromInt);
                        code.push_str(&format!(
                            "  %v{} = call i64 @alm_any_from_int(i64 %v{})\n",
                            target.id, s.id
                        ));
                    }
                    PackRegs::Float(s) => {
                        decls.need(SymId::AnyFromFloat);
                        code.push_str(&format!(
                            "  %v{} = call i64 @alm_any_from_float(double %v{})\n",
                            target.id, s.id
                        ));
                    }
                    PackRegs::Bool(s) => {
                        decls.need(SymId::AnyFromBool);
                        code.push_str(&format!(
                            "  %v{t}.bz = zext i1 %v{src} to i8\n  %v{t} = call i64 \
                             @alm_any_from_bool(i8 %v{t}.bz)\n",
                            t = target.id,
                            src = s.id
                        ));
                    }
                    PackRegs::Str(s) => {
                        decls.need(SymId::AnyFromStr);
                        code.push_str(&format!(
                            "  %v{} = call i64 @alm_any_from_str(ptr %v{})\n",
                            target.id, s.id
                        ));
                    }
                },
                Instr::Move(m) => emit_move(m, &mut code),
                Instr::LoadNull { target } => {
                    code.push_str(&format!("  %v{} = inttoptr i64 0 to ptr\n", target.id));
                }
                Instr::BindArgs { target } => {
                    code.push_str(&format!(
                        "  %v{} = getelementptr i8, ptr %args, i64 0\n",
                        target.id
                    ));
                }

                Instr::TableNew {
                    target,
                    elem,
                    flags,
                } => {
                    decls.need(SymId::TblNew);
                    needs_hdr_md = true;

                    code.push_str(&format!(
                        "  %v{} = call ptr @alm_tbl_new(i64 {}, i8 {})\n",
                        target.id,
                        abi::elem_size(elem),
                        flags | (abi::elem_kind_code(elem) << 1)
                    ));
                }
                Instr::TableGet(g) => {
                    emit_cell_get(
                        g,
                        &mut allocas,
                        &mut code,
                        seam_plan.number(block.id, ii),
                        &mut decls,
                    );
                }
                Instr::TableGetTrap(g) => {
                    emit_cell_get_trap(
                        g,
                        &mut allocas,
                        &mut code,
                        seam_plan.number(block.id, ii),
                        &mut decls,
                    );
                }
                Instr::TableGetTrapStore(g) => {
                    emit_cell_get_trap_store(
                        g,
                        &mut allocas,
                        &mut code,
                        seam_plan.number(block.id, ii),
                        &mut decls,
                    );
                }
                Instr::TableBorderSet { target, count } => {
                    decls.need(SymId::TblBorderSet);
                    code.push_str(&format!(
                        "  call void @alm_tbl_border_set(ptr %v{}, i64 {count})\n",
                        target.id
                    ));
                }
                Instr::TableReserve { table, bound } => {
                    decls.need(SymId::TblReserve);
                    code.push_str(&format!(
                        "  call void @alm_tbl_reserve(ptr %v{}, i64 %v{})\n",
                        table.id, bound.id
                    ));
                }

                Instr::TableReserveWidened {
                    table,
                    bound,
                    offset,
                } => {
                    decls.need(SymId::TblReserveWidened);
                    code.push_str(&format!(
                        "  call void @alm_tbl_reserve_widened(ptr %v{}, i64 %v{}, i64 %v{})\n",
                        table.id, bound.id, offset.id
                    ));
                }

                Instr::TableSetFast {
                    table,
                    key,
                    value,
                    attrs,
                    layout,
                    cont,
                    maintenance,
                } => emit_cell_set_fast(
                    table,
                    key,
                    value,
                    attrs,
                    layout,
                    *cont,
                    *maintenance,
                    &mut allocas,
                    &mut code,
                    seam_plan.number(block.id, ii),
                    &mut needs_hdr_md,
                    &mut decls,
                ),
                Instr::TableSpanSeal {
                    table,
                    extent,
                    entered,
                } => emit_table_span_seal(
                    table,
                    extent,
                    entered,
                    seam_plan.number(block.id, ii),
                    &mut code,
                ),
                Instr::TableBorderSeal {
                    table,
                    border,
                    entered,
                } => emit_table_border_seal(
                    table,
                    border,
                    entered,
                    seam_plan.number(block.id, ii),
                    &mut code,
                ),
                Instr::TableSet {
                    table,
                    key,
                    value,
                    attrs,
                    keeps,
                } => emit_cell_set(
                    table,
                    key,
                    value,
                    attrs,
                    keeps,
                    &mut allocas,
                    &mut code,
                    seam_plan.number(block.id, ii),
                    &mut ks,
                    &mut decls,
                ),
                Instr::TableFree { table } => {
                    decls.need(SymId::TblFree);
                    code.push_str(&format!("  call void @alm_tbl_free(ptr %v{})\n", table.id));
                }
                Instr::TableFreeDetached { table } => {
                    decls.need(SymId::TblFreeDetached);
                    code.push_str(&format!(
                        "  call void @alm_tbl_free_detached(ptr %v{})\n",
                        table.id
                    ));
                }
                Instr::TableFreeDetachedKeep { table, keeps } => {
                    assert!(
                        !keeps.is_empty(),
                        "a TableFreeDetachedKeep with no keeps — a plain \
                         TableFreeDetached is the instruction for that"
                    );
                    decls.need(SymId::TblFreeDetachedKeep);
                    let f = ks;
                    ks += 1;
                    allocas.push_str(&format!(
                        "  %kf{f} = alloca [{n} x ptr]\n",
                        f = f,
                        n = keeps.len()
                    ));
                    for (i, k) in keeps.iter().enumerate() {
                        code.push_str(&format!(
                            "  %kf{f}.s{i} = getelementptr inbounds [{n} x ptr], ptr %kf{f}, i64 0, i64 {i}\n",
                            f = f,
                            n = keeps.len(),
                            i = i
                        ));
                        code.push_str(&format!(
                            "  store ptr %v{k}, ptr %kf{f}.s{i}\n",
                            k = k.id,
                            f = f,
                            i = i
                        ));
                    }
                    code.push_str(&format!(
                        "  call void @alm_tbl_free_detached_keep(ptr %v{t}, ptr %kf{f}, i64 {n})\n",
                        t = table.id,
                        f = f,
                        n = keeps.len()
                    ));
                }
                Instr::TableFreeExcept { table, keeps } => {
                    if keeps.len() == 1 {
                        decls.need(SymId::TblFreeExcept);
                        code.push_str(&format!(
                            "  call void @alm_tbl_free_except(ptr %v{}, ptr %v{})\n",
                            table.id, keeps[0].id
                        ));
                    } else {
                        decls.need(SymId::TblFreeExceptN);
                        let f = ks;
                        ks += 1;
                        allocas.push_str(&format!(
                            "  %kf{f} = alloca [{n} x ptr]\n",
                            f = f,
                            n = keeps.len()
                        ));
                        for (i, k) in keeps.iter().enumerate() {
                            code.push_str(&format!(
                                "  %kf{f}.s{i} = getelementptr inbounds [{n} x ptr], ptr %kf{f}, i64 0, i64 {i}\n",
                                f = f,
                                n = keeps.len(),
                                i = i
                            ));
                            code.push_str(&format!(
                                "  store ptr %v{k}, ptr %kf{f}.s{i}\n",
                                k = k.id,
                                f = f,
                                i = i
                            ));
                        }
                        code.push_str(&format!(
                            "  call void @alm_tbl_free_except_n(ptr %v{t}, ptr %kf{f}, i64 {n})\n",
                            t = table.id,
                            f = f,
                            n = keeps.len()
                        ));
                    }
                }
                Instr::SysAllocCount { target } => {
                    decls.need(SymId::SysAllocCount);
                    code.push_str(&format!(
                        "  %v{} = call i64 @sys_alloc_count()\n",
                        target.id
                    ));
                }
                Instr::SysExecCount { target } => {
                    decls.need(SymId::SysExecCount);
                    code.push_str(&format!("  %v{} = call i64 @sys_exec_count()\n", target.id));
                }
                Instr::AsyncCreate { target, lib } => {
                    decls.need_all(&ASYNC);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_async_create(ptr %v{})\n",
                        target.id, lib.id
                    ));
                }
                Instr::AsyncResume {
                    target,
                    handle,
                    args,
                } => {
                    decls.need_all(&ASYNC);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_async_resume(i64 %v{}, ptr %v{})\n",
                        target.id, handle.id, args.id
                    ));
                }
                Instr::AsyncYield { target, value } => {
                    decls.need_all(&ASYNC);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_async_yield(i64 %v{})\n",
                        target.id, value.id
                    ));
                }
                Instr::AsyncStatus { target, handle } => {
                    decls.need_all(&ASYNC);
                    code.push_str(&format!(
                        "  %v{} = call ptr @alm_async_status(i64 %v{})\n",
                        target.id, handle.id
                    ));
                }
                Instr::AsyncClose { target, handle } => {
                    decls.need_all(&ASYNC);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_async_close(i64 %v{})\n",
                        target.id, handle.id
                    ));
                }
                Instr::FfiLoad { target, path } => {
                    decls.need(SymId::FfiLoad);
                    code.push_str(&format!(
                        "  %v{} = call ptr @alm_ffi_load(ptr %v{})\n",
                        target.id, path.id
                    ));
                }
                Instr::FfiArgKind { target, lib } => {
                    decls.need(SymId::FfiArgKind);
                    code.push_str(&format!(
                        "  %v{} = call i64 @alm_ffi_arg_kind(ptr %v{})\n",
                        target.id, lib.id
                    ));
                }
                Instr::FfiCall { lib, sym, arg } => {
                    decls.need(SymId::FfiCall);
                    let g = match str_pool.get(sym.as_str()) {
                        Some((name, _)) => name.clone(),
                        None => unreachable!("ffi symbol missed by the strtab pre-pass"),
                    };
                    code.push_str(&format!(
                        "  call void @alm_ffi_call(ptr %v{}, ptr {}, ptr %v{})\n",
                        lib.id, g, arg.id
                    ));
                }
                Instr::Add(n) => math_regs(n, "add", "fadd", &mut code),
                Instr::Sub(n) => math_regs(n, "sub", "fsub", &mut code),
                Instr::Mul(n) => math_regs(n, "mul", "fmul", &mut code),
                Instr::Div {
                    target,
                    left,
                    right,
                } => {
                    code.push_str(&format!(
                        "  %v{} = fdiv double %v{}, %v{}\n",
                        target.id, left.id, right.id
                    ));
                }
                Instr::Sitofp { target, source } => {
                    code.push_str(&format!(
                        "  %v{} = sitofp i64 %v{} to double\n",
                        target.id, source.id
                    ));
                }
                Instr::IntDiv(n) => floor_div_regs(n, &mut code, &mut decls),
                Instr::Mod(n) => mod_regs(n, &mut code, &mut decls),
                Instr::Neg(u) => neg_regs(u, &mut code),
                Instr::Less(c) => cmp_regs(c, "slt", "olt", &mut code, &mut decls),
                Instr::Leq(c) => cmp_regs(c, "sle", "ole", &mut code, &mut decls),
                Instr::Geq(c) => cmp_regs(c, "sge", "oge", &mut code, &mut decls),
                Instr::Eq(c) => cmp_regs(c, "eq", "oeq", &mut code, &mut decls),
                Instr::Not { target, source } => {
                    code.push_str(&format!("  %v{} = xor i1 %v{}, 1\n", target.id, source.id));
                }
                Instr::Phi(PhiRegs::Int { target, args }) => emit_phi(target, args, &mut code),
                Instr::Phi(PhiRegs::Float { target, args }) => emit_phi(target, args, &mut code),
                Instr::Phi(PhiRegs::Bool { target, args }) => emit_phi(target, args, &mut code),
                Instr::Phi(PhiRegs::Ptr { target, args }) => emit_phi(target, args, &mut code),
                Instr::Phi(PhiRegs::Any { target, args }) => emit_phi(target, args, &mut code),
                Instr::Print { operands } => {
                    for (i, (r, ty)) in operands.iter().enumerate() {
                        if i > 0 {
                            code.push_str("  call void @alm_print_sep()\n");
                        }
                        let (r, ty) = (*r, ty);
                        match ty {
                            Ty::Int => {
                                code.push_str(&format!("  call void @alm_print_int(i64 %v{})\n", r))
                            }
                            Ty::Flt => code.push_str(&format!(
                                "  call void @alm_print_float(double %v{})\n",
                                r
                            )),
                            Ty::Bool => {
                                code.push_str(&format!("  call void @alm_print_bool(i1 %v{})\n", r))
                            }
                            Ty::Str => code
                                .push_str(&format!("  call void @alm_print_string(ptr %v{})\n", r)),
                            Ty::Any => {
                                decls.need(SymId::AnyPrint);
                                code.push_str(&format!(
                                    "  call void @alm_any_print(i64 %v{})\n",
                                    r
                                ));
                            }
                            Ty::Tbl(_) => {
                                return Err(vec![Diagnostic::ty("tables cannot be printed")]);
                            }
                            Ty::Ffi | Ty::FfiLib | Ty::Async => {
                                return Err(vec![Diagnostic::ty(
                                    "the module surfaces cannot be printed",
                                )]);
                            }
                            Ty::Closure(_) => {
                                return Err(vec![Diagnostic::ty("closures cannot be printed")]);
                            }
                            Ty::Unknown(_) => code.push_str("  call void @alm_print_int(i64 0)\n"),
                            Ty::Pending | Ty::Conflict => {
                                unreachable!("flow state never rides the artifact path")
                            }
                        }
                    }
                    code.push_str("  call void @alm_print_nl()\n");
                }
            }
            if let Some(loc) = block.locs.get(ii).copied().flatten()
                && let Some(d) = &mut dbg
            {
                let node = d.loc_node(loc);
                attach_dbg(&mut code, start, node);
            }
            pending_binds.extend(block.dbg_values.iter().filter(|b| b.after == ii));
        }

        if let Some(Instr::TableSetFast { cont, .. }) = block.instrs.last().map(|i| i.view()) {
            let cont = *cont;
            assert!(
                matches!(block.terminator, Some(Terminator::Jump(b)) if b == cont),
                "a fast store's block must jump to its own continuation — \
                 block {} ends in a fast store but does not jump to b{}",
                block.id,
                cont
            );
            assert!(
                pending_binds.is_empty(),
                "a bind banked past a fast store would emit past its \
                 terminator — block {}",
                block.id
            );
        } else {
            flush_binds(&mut code, &mut decls, &mut dbg, &mut pending_binds);
            let term_start = code.len();
            match &block.terminator {
                Some(Terminator::Jump(b)) => code.push_str(&format!("  br label %b{}\n", b)),
                Some(Terminator::Branch {
                    cond,
                    true_block,
                    false_block,
                }) => code.push_str(&format!(
                    "  br i1 %v{}, label %b{}, label %b{}\n",
                    cond.id, true_block, false_block
                )),
                Some(Terminator::Return(val)) => {
                    code.push_str(&format!("  ret ptr %v{}\n", val.id))
                }
                Some(Terminator::Halt) | None => code.push_str("  ret ptr null\n"),
            }
            if let Some(loc) = block.term_loc
                && let Some(d) = &mut dbg
            {
                let node = d.loc_node(loc);
                attach_dbg(&mut code, term_start, node);
            }
        }
    }

    let mut out = String::new();
    for id in PRINTS {
        out.push_str(decl(id));
        out.push('\n');
    }
    out.push('\n');
    out.push_str(if dbg.is_some() {
        "define ptr @alm_exec(ptr %args) !dbg !5 {\nentry:\n"
    } else {
        "define ptr @alm_exec(ptr %args) {\nentry:\n"
    });
    out.push_str(&allocas);
    out.push_str("  br label %b0\n");
    out.push_str(&code);
    out.push_str("}\n");

    let arg_kind = match program.boundary_elem {
        Some(elem) => elem.kind(),
        None => ALM_ARG_NONE,
    };
    out.push_str(&format!(
        "\ndefine i32 @alm_arg_kind() {{\n\
         entry:\n\
           ret i32 {arg_kind}\n\
         }}\n"
    ));

    if let EntryKind::Exe { args } = program.entry {
        if args {
            out.push_str(&format!(
                "\ndefine i32 @main(i32 %argc, ptr %argv) {{\n\
                 entry:\n\
                   %rc = call i32 @alm_exec_main(i32 %argc, ptr %argv, i32 {arg_kind}, ptr @alm_exec)\n\
                   ret i32 %rc\n\
                 }}\n"
            ));
            decls.need(SymId::ExecMain);
        } else {
            out.push_str(
                "\ndefine i32 @main() {\n\
                 entry:\n\
                   %r = call ptr @alm_exec(ptr null)\n\
                   call void @alm_tbl_free(ptr %r)\n\
                   ret i32 0\n\
                 }\n",
            );
            decls.need(SymId::TblFree);
        }
    }

    let mut registry = String::new();
    if !str_order.is_empty() {
        let ptrs: Vec<String> = str_order.iter().map(|g| format!("ptr {g}")).collect();
        registry.push_str(&format!(
            "@.alm_strtab = global [{} x ptr] [{}]\n",
            ptrs.len(),
            ptrs.join(", ")
        ));
        registry.push_str(&format!(
            "\ndefine internal void @.alm_strreg() {{\n\
             entry:\n\
               call void @alm_str_register(ptr @.alm_strtab, i64 {})\n\
               ret void\n\
             }}\n\
             @llvm.global_ctors = appending global \
             [1 x {{ i32, ptr, ptr }}] \
             [{{ i32, ptr, ptr }} {{ i32 65535, ptr @.alm_strreg, ptr null }}]\n",
            ptrs.len()
        ));
    }

    if !str_order.is_empty() {
        decls.need(SymId::StrRegister);
    }
    let head = decls.head();

    let mut anchor = String::new();
    if matches!(program.entry, EntryKind::Lib) {
        for id in ANCHOR_GAPS {
            if !decls.has(id) {
                anchor.push_str(decl(id));
                anchor.push('\n');
            }
        }
        anchor.push_str(decl(SymId::StrIntern));
        anchor.push('\n');
        anchor.push_str(concat!(
            "@.alm_rt_anchor = internal constant [5 x i64] [\n",
            "  i64 ptrtoint (ptr @alm_tbl_new to i64),\n",
            "  i64 ptrtoint (ptr @alm_tbl_set to i64),\n",
            "  i64 ptrtoint (ptr @alm_tbl_get to i64),\n",
            "  i64 ptrtoint (ptr @alm_tbl_free to i64),\n",
            "  i64 ptrtoint (ptr @alm_str_intern to i64)\n",
            "]\n",
            "@llvm.compiler.used = appending global [1 x ptr] [ptr @.alm_rt_anchor], section \"llvm.metadata\"\n",
        ));
    }

    let md = if needs_hdr_md {
        "\n!0 = !{!1}\n\
         !1 = distinct !{!\"alm_table_header\", !2}\n\
         !2 = distinct !{!\"alm_table\"}\n"
            .to_string()
    } else {
        String::new()
    };
    let dbg_tail = dbg.map(|d| d.tail()).unwrap_or_default();
    let ir = format!(
        "{}{}{}{}{}{}{}",
        globals, registry, head, anchor, out, md, dbg_tail
    );
    assert_labels_closed(&ir);
    Ok(ir)
}

pub fn spell_double(val: f64) -> String {
    if val.is_nan() {
        return "0x7FF8000000000000".to_string();
    }
    if val.is_infinite() {
        return if val.is_sign_positive() {
            "0x7FF0000000000000".to_string()
        } else {
            "0xFFF0000000000000".to_string()
        };
    }
    let mut s = format!("{val:?}");
    if let Some(at) = s.find('e')
        && !s.contains('.')
    {
        s.insert_str(at, ".0");
    }
    s
}
