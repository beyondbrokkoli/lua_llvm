mod debug;
pub mod decls;
mod ops;
mod seams;
mod table;

use crate::abi::{self, ALM_ARG_NONE};
use crate::diag::Diagnostic;
use crate::ir::{
    CompiledFn, DbgBind, EntryKind, Instr, IrProgram, PackRegs, PhiRegs, RegKind, Terminator,
};
use crate::shape::Ty;
use debug::{DI_SP, DebugMeta, attach_dbg, flush_binds, flush_binds_in, llvm_bytes};
use decls::{ANCHOR_GAPS, ASYNC, PRINTS, SymId, Used, decl};
use ops::{cmp_regs, emit_phi, floor_div_regs, math_regs, mod_regs, neg_regs};
use seams::{SeamPlan, assert_labels_closed, plan_seams};
use std::collections::{BTreeMap, HashMap};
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
    // Card F6a: the compiled bodies join the same string pool, after
    // the root's sweep — the mint order stays deterministic. Empty on
    // every compile that marks no fns.
    for f in &program.fns {
        for block in &f.blocks {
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
    for f in &program.fns {
        for block in &f.blocks {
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
    }

    let root_labels = |block: crate::ir::BlockId| -> String { format!("b{block}") };
    for block in &program.blocks {
        code.push_str(&format!("\nb{}:\n", block.id));

        let mut pending_binds: Vec<&DbgBind> = Vec::new();

        for (ii, instr) in block.instrs.iter().enumerate() {
            if !matches!(instr.view(), Instr::Phi(_)) {
                flush_binds(&mut code, &mut decls, &mut dbg, &mut pending_binds);
            }
            let start = code.len();
            emit_instr(
                instr.view(),
                block.id,
                ii,
                &mut code,
                &mut allocas,
                &mut ks,
                &seam_plan,
                &str_pool,
                str_order.len(),
                &root_labels,
                &mut needs_hdr_md,
                &mut decls,
            )?;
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
            emit_terminator(&block.terminator, &root_labels, &mut code);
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

    // Card F6a: the compiled defines ride between @alm_exec and the
    // wrappers. Every compiled fn carries its own allocas buffer (its
    // entry splices them — never into @alm_exec's entry), its own
    // fn-scoped block labels, and its own DISubprogram. With no marked
    // fns this loop is empty and the module text is byte-identical.
    //
    // Stage-1 audit fix 2 (receipt): every runtime-declaration source
    // covers the compiled bodies. The strtab pre-passes above scan
    // `program.fns[].blocks` (LoadString and FfiCall symbols); every
    // other `decls.need` fires inside the SHARED `emit_instr` — which
    // fn bodies traverse like the root — and the print family
    // (`PRINTS`) emits unconditionally, so `print()` inside a compiled
    // fn declares its runtime even when the root never prints. The
    // registry (`@.alm_strtab`) and the `StrRegister` gate read
    // `str_order`, which already carries fn-body strings.
    for (fi, f) in program.fns.iter().enumerate() {
        out.push_str(&emit_compiled_fn(
            f,
            fi,
            &seam_plan,
            &str_pool,
            str_order.len(),
            &mut decls,
            &mut needs_hdr_md,
            &mut dbg,
        )?);
    }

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

/// One instruction's text — the shared emitter for the root body and
/// every compiled fn body. The root's bytes are exactly the sealed
/// ones (its label speller names `b{id}`); a compiled fn passes its
/// fn-scoped label map instead.
#[allow(clippy::too_many_arguments)]
fn emit_instr(
    instr: &Instr,
    block: crate::ir::BlockId,
    ii: usize,
    code: &mut String,
    allocas: &mut String,
    ks: &mut usize,
    seam_plan: &SeamPlan,
    str_pool: &HashMap<&str, (String, u32)>,
    strtab_len: usize,
    labels: &dyn Fn(crate::ir::BlockId) -> String,
    needs_hdr_md: &mut bool,
    decls: &mut Used,
) -> Result<(), Vec<Diagnostic>> {
    match instr {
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
            let f = *ks;
            *ks += 1;
            code.push_str(&format!(
                "  %ts{f}.slot = getelementptr inbounds [{n} x ptr], ptr @.alm_strtab, i64 0, i64 {slot}\n\
                 %v{t} = load ptr, ptr %ts{f}.slot\n",
                f = f,
                n = strtab_len,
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
            let f = *ks;
            *ks += 1;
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
        Instr::Move(m) => emit_move(m, code),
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
            elem_kind,
        } => {
            decls.need(SymId::TblNew);
            *needs_hdr_md = true;

            code.push_str(&format!(
                "  %v{} = call ptr @alm_tbl_new(i64 {}, i8 {})\n",
                target.id,
                abi::elem_size(elem),
                flags | (elem_kind << 1)
            ));
        }
        Instr::TableGet(g) => {
            emit_cell_get(g, allocas, code, seam_plan.number(block, ii), decls);
        }
        Instr::TableGetTrap(g) => {
            emit_cell_get_trap(g, allocas, code, seam_plan.number(block, ii), decls);
        }
        Instr::TableGetTrapStore(g) => {
            emit_cell_get_trap_store(g, allocas, code, seam_plan.number(block, ii), decls);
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
            &labels(*cont),
            *maintenance,
            allocas,
            code,
            seam_plan.number(block, ii),
            needs_hdr_md,
            decls,
        ),
        Instr::TableSpanSeal {
            table,
            extent,
            entered,
        } => emit_table_span_seal(table, extent, entered, seam_plan.number(block, ii), code),
        Instr::TableBorderSeal {
            table,
            border,
            entered,
        } => emit_table_border_seal(table, border, entered, seam_plan.number(block, ii), code),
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
            allocas,
            code,
            seam_plan.number(block, ii),
            ks,
            decls,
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
            let f = *ks;
            *ks += 1;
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
                let f = *ks;
                *ks += 1;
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
        Instr::Add(n) => math_regs(n, "add", "fadd", code),
        Instr::Sub(n) => math_regs(n, "sub", "fsub", code),
        Instr::Mul(n) => math_regs(n, "mul", "fmul", code),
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
        Instr::IntDiv(n) => floor_div_regs(n, code, decls),
        Instr::Mod(n) => mod_regs(n, code, decls),
        Instr::Neg(u) => neg_regs(u, code),
        Instr::Less(c) => cmp_regs(c, "slt", "olt", code, decls),
        Instr::Leq(c) => cmp_regs(c, "sle", "ole", code, decls),
        Instr::Geq(c) => cmp_regs(c, "sge", "oge", code, decls),
        Instr::Eq(c) => cmp_regs(c, "eq", "oeq", code, decls),
        Instr::Not { target, source } => {
            code.push_str(&format!("  %v{} = xor i1 %v{}, 1\n", target.id, source.id));
        }
        Instr::Phi(PhiRegs::Int { target, args }) => emit_phi(target, args, code, labels),
        Instr::Phi(PhiRegs::Float { target, args }) => emit_phi(target, args, code, labels),
        Instr::Phi(PhiRegs::Bool { target, args }) => emit_phi(target, args, code, labels),
        Instr::Phi(PhiRegs::Ptr { target, args }) => emit_phi(target, args, code, labels),
        Instr::Phi(PhiRegs::Any { target, args }) => emit_phi(target, args, code, labels),
        Instr::CallDirect {
            target,
            symbol,
            env,
            args,
        } => {
            // Card F6a: the direct call into a compiled fn — env is
            // the callee's parameter 0, the typed params follow. No
            // runtime declare rides this: the callee is defined in
            // this module.
            code.push_str(&format!(
                "  %v{t} = call {ret} @{sym}(ptr %v{e}",
                t = target.id(),
                ret = reg_kind_llvm(target.kind()),
                sym = symbol,
                e = env.id
            ));
            for a in args {
                code.push_str(&format!(", {} %v{}", reg_kind_llvm(a.kind()), a.id()));
            }
            code.push_str(")\n");
        }
        Instr::FnPtr { target, symbol } => {
            // Card F6b Stage 1: the fat closure's fn word — the code
            // pointer of this module's own internal define,
            // materialized through the opaque-pointer convention (a
            // same-type bitcast over the global's address), never a
            // bare `%v = ptr @sym` assignment. No runtime declare
            // rides this: the callee is defined in this module.
            code.push_str(&format!(
                "  %v{} = bitcast ptr @{sym} to ptr\n",
                target.id,
                sym = symbol
            ));
        }
        Instr::CallIndirect {
            target,
            fnp,
            env,
            args,
        } => {
            // Card F6b Stage 1: the fat-closure indirect dispatch —
            // the callee pointer is the fat value's fn word (the
            // register stands alone in the callee position under
            // opaque pointers, no `ptr` token), env is the callee's
            // parameter 0, the typed params follow. No runtime
            // declare rides this: the callee is defined in this
            // module.
            match target {
                Some(t) => code.push_str(&format!(
                    "  %v{t} = call {ret} %v{f}(ptr %v{e}",
                    t = t.id(),
                    ret = reg_kind_llvm(t.kind()),
                    f = fnp.id,
                    e = env.id
                )),
                None => code.push_str(&format!(
                    "  call void %v{f}(ptr %v{e}",
                    f = fnp.id,
                    e = env.id
                )),
            }
            for a in args {
                code.push_str(&format!(", {} %v{}", reg_kind_llvm(a.kind()), a.id()));
            }
            code.push_str(")\n");
        }
        Instr::Print {
            operands,
            float_mode,
        } => {
            for (i, (r, ty)) in operands.iter().enumerate() {
                if i > 0 {
                    code.push_str("  call void @alm_print_sep()\n");
                }
                let (r, ty) = (*r, ty);
                match ty {
                    Ty::Int => code.push_str(&format!("  call void @alm_print_int(i64 %v{})\n", r)),
                    Ty::Flt => code.push_str(&format!(
                        "  call void @alm_print_float(double %v{}, i8 {})\n",
                        r, float_mode
                    )),
                    Ty::Bool => {
                        code.push_str(&format!("  call void @alm_print_bool(i1 %v{})\n", r))
                    }
                    Ty::Str => {
                        code.push_str(&format!("  call void @alm_print_string(ptr %v{})\n", r))
                    }
                    Ty::Any => {
                        decls.need(SymId::AnyPrint);
                        code.push_str(&format!(
                            "  call void @alm_any_print(i64 %v{}, i8 {})\n",
                            r, float_mode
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
                    Ty::Closure(_) | Ty::ClosureSet(_) => {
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
    Ok(())
}

/// A terminator's text — shared by the root body and the compiled fns
/// (`labels` spells the branch targets).
fn emit_terminator(
    term: &Option<Terminator>,
    labels: &dyn Fn(crate::ir::BlockId) -> String,
    code: &mut String,
) {
    match term {
        Some(Terminator::Jump(b)) => code.push_str(&format!("  br label %{}\n", labels(*b))),
        Some(Terminator::Branch {
            cond,
            true_block,
            false_block,
        }) => code.push_str(&format!(
            "  br i1 %v{}, label %{}, label %{}\n",
            cond.id,
            labels(*true_block),
            labels(*false_block)
        )),
        Some(Terminator::Return(val)) => code.push_str(&format!("  ret ptr %v{}\n", val.id)),
        Some(Terminator::ReturnVal(val)) => code.push_str(&format!(
            "  ret {} %v{}\n",
            reg_kind_llvm(val.kind()),
            val.id()
        )),
        Some(Terminator::Halt) | None => code.push_str("  ret ptr null\n"),
    }
}

/// Card F6a: one compiled fn's define — its own entry (splicing its
/// own allocas), fn-scoped block labels (`fn<i>_b<n>`), its own
/// `ks` counter (value names are function-scoped in LLVM), and its
/// own DISubprogram when debug info rides along.
#[allow(clippy::too_many_arguments)]
fn emit_compiled_fn(
    f: &CompiledFn,
    fi: usize,
    seam_plan: &SeamPlan,
    str_pool: &HashMap<&str, (String, u32)>,
    strtab_len: usize,
    decls: &mut Used,
    needs_hdr_md: &mut bool,
    dbg: &mut Option<DebugMeta>,
) -> Result<String, Vec<Diagnostic>> {
    let sp = dbg.as_mut().map(|d| d.fn_subprogram(&f.symbol));
    let mut label_map: BTreeMap<crate::ir::BlockId, String> = BTreeMap::new();
    for (i, block) in f.blocks.iter().enumerate() {
        label_map.insert(block.id, format!("fn{fi}_b{i}"));
    }
    let labels = |block: crate::ir::BlockId| -> String {
        label_map.get(&block).cloned().expect(
            "a compiled fn's CFG references only its own blocks — \
             the body lowering never jumps across frames",
        )
    };
    let entry_label = format!("fn{fi}_entry");

    let mut allocas = String::new();
    let mut code = String::new();
    let mut ks = 0usize;

    let mut params_text = format!("ptr %v{}", f.env_reg.id);
    for p in &f.params {
        params_text.push_str(&format!(
            ", {} %v{}",
            reg_kind_llvm(p.reg.kind()),
            p.reg.id()
        ));
    }

    for block in &f.blocks {
        code.push_str(&format!("\n{}:\n", labels(block.id)));

        let mut pending_binds: Vec<&DbgBind> = Vec::new();

        for (ii, instr) in block.instrs.iter().enumerate() {
            if !matches!(instr.view(), Instr::Phi(_)) {
                flush_binds_in(
                    &mut code,
                    decls,
                    dbg,
                    &mut pending_binds,
                    sp.unwrap_or(DI_SP),
                );
            }
            let start = code.len();
            emit_instr(
                instr.view(),
                block.id,
                ii,
                &mut code,
                &mut allocas,
                &mut ks,
                seam_plan,
                str_pool,
                strtab_len,
                &labels,
                needs_hdr_md,
                decls,
            )?;
            if let Some(loc) = block.locs.get(ii).copied().flatten()
                && let Some(d) = dbg.as_mut()
            {
                let node = d.loc_node_in(sp.unwrap_or(DI_SP), loc);
                attach_dbg(&mut code, start, node);
            }
            pending_binds.extend(block.dbg_values.iter().filter(|b| b.after == ii));
        }

        if let Some(Instr::TableSetFast { cont, .. }) = block.instrs.last().map(|i| i.view()) {
            let cont = *cont;
            assert!(
                matches!(block.terminator, Some(Terminator::Jump(b)) if b == cont),
                "a fast store's block must jump to its own continuation — \
                 fn{} b{} ends in a fast store but does not jump to {}",
                fi,
                block.id,
                labels(cont)
            );
            assert!(
                pending_binds.is_empty(),
                "a bind banked past a fast store would emit past its \
                 terminator — fn{} b{}",
                fi,
                block.id
            );
        } else {
            flush_binds_in(
                &mut code,
                decls,
                dbg,
                &mut pending_binds,
                sp.unwrap_or(DI_SP),
            );
            let term_start = code.len();
            emit_terminator(&block.terminator, &labels, &mut code);
            if let Some(loc) = block.term_loc
                && let Some(d) = dbg.as_mut()
            {
                let node = d.loc_node_in(sp.unwrap_or(DI_SP), loc);
                attach_dbg(&mut code, term_start, node);
            }
        }
    }

    let mut out = String::new();
    let ret_llvm = reg_kind_llvm(crate::ir::repr_of(&f.ret));
    out.push_str(&if dbg.is_some() {
        format!(
            "define internal {ret_llvm} @{}({params_text}) !dbg !{} {{\n{entry_label}:\n",
            f.symbol,
            sp.expect("the fn's subprogram was just minted"),
        )
    } else {
        format!(
            "define internal {ret_llvm} @{}({params_text}) {{\n{entry_label}:\n",
            f.symbol,
        )
    });
    out.push_str(&allocas);
    let first_block = f
        .blocks
        .first()
        .expect("a compiled fn lowers at least its entry block");
    out.push_str(&format!("  br label %{}\n", labels(first_block.id)));
    out.push_str(&code);
    out.push_str("}\n");
    Ok(out)
}

fn reg_kind_llvm(kind: RegKind) -> &'static str {
    match kind {
        RegKind::Int => "i64",
        RegKind::Float => "double",
        RegKind::Bool => "i1",
        RegKind::Ptr => "ptr",
        RegKind::Any => "i64",
    }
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

/// Card F6b Stage 1: the two fat-closure instructions' exact text —
/// the rendered IR dump and the emitted LLVM IR. Dormant instructions:
/// no lowerer path emits them under the Stage-1 guards, so these pins
/// are the only live producers and the Stage-2 emitters' oracle.
#[cfg(test)]
mod f6b_fat_closure_pins {
    use super::*;
    use crate::ir::bridges as ir_bridges;
    use crate::ir::{AnyReg, BasicBlock, Ptr, Reg};
    use std::path::PathBuf;

    fn seam_plan_empty() -> SeamPlan {
        plan_seams(&IrProgram {
            blocks: Vec::new(),
            fns: Vec::new(),
            boundary_elem: None,
            entry: EntryKind::Lib,
            source_file: PathBuf::new(),
        })
    }

    fn emit_one(instr: &Instr) -> String {
        let mut code = String::new();
        let mut allocas = String::new();
        let mut ks = 0usize;
        let mut needs_hdr_md = false;
        let mut decls = Used::default();
        let labels = |b: crate::ir::BlockId| format!("b{b}");
        emit_instr(
            instr,
            0,
            0,
            &mut code,
            &mut allocas,
            &mut ks,
            &seam_plan_empty(),
            &HashMap::new(),
            0,
            &labels,
            &mut needs_hdr_md,
            &mut decls,
        )
        .expect("the Stage-1 fat-closure instructions emit cleanly");
        code
    }

    #[test]
    fn fn_ptr_spells_the_internal_define_as_an_opaque_pointer() {
        let instr = ir_bridges::fn_ptr(Reg::<Ptr>::new(7), "alm_fn_7".to_string());
        assert_eq!(
            emit_one(instr.view()),
            "  %v7 = bitcast ptr @alm_fn_7 to ptr\n"
        );
    }

    #[test]
    fn call_indirect_non_void_null_env_typed_args() {
        // The env word is the register a `load_null` mints (the
        // capture-free fast path); the typed args follow it — a table
        // row and an int, each spelled in its own register kind.
        let mut code = emit_one(&ir_bridges::load_null(Reg::<Ptr>::new(6)).view());
        let call = ir_bridges::call_indirect(
            Some(AnyReg::Int(Reg::new(9))),
            Reg::<Ptr>::new(5),
            Reg::<Ptr>::new(6),
            vec![AnyReg::Ptr(Reg::new(8)), AnyReg::Int(Reg::new(10))],
        );
        code.push_str(&emit_one(call.view()));
        assert_eq!(
            code,
            "  %v6 = inttoptr i64 0 to ptr\n  %v9 = call i64 %v5(ptr %v6, ptr %v8, i64 %v10)\n"
        );
    }

    #[test]
    fn call_indirect_void_discards_the_result() {
        let call =
            ir_bridges::call_indirect(None, Reg::<Ptr>::new(5), Reg::<Ptr>::new(6), Vec::new());
        assert_eq!(emit_one(call.view()), "  call void %v5(ptr %v6)\n");
    }

    #[test]
    fn the_rendered_ir_dump_spells_both_instructions() {
        let mut block = BasicBlock::new(0);
        block.instrs.push(ir_bridges::fn_ptr(
            Reg::<Ptr>::new(1),
            "alm_fn_3".to_string(),
        ));
        block.instrs.push(ir_bridges::load_null(Reg::<Ptr>::new(2)));
        block.instrs.push(ir_bridges::call_indirect(
            Some(AnyReg::Ptr(Reg::new(4))),
            Reg::<Ptr>::new(1),
            Reg::<Ptr>::new(2),
            vec![AnyReg::Int(Reg::new(5))],
        ));
        block.instrs.push(ir_bridges::call_indirect(
            None,
            Reg::<Ptr>::new(1),
            Reg::<Ptr>::new(2),
            Vec::new(),
        ));
        let program = IrProgram {
            blocks: vec![block],
            fns: Vec::new(),
            boundary_elem: None,
            entry: EntryKind::Lib,
            source_file: PathBuf::new(),
        };
        assert_eq!(
            program.render(),
            "program: entry lib\n\
             block b0\n\
             \x20 %v1 = fn-ptr @alm_fn_3\n\
             \x20 %v2 = load-null\n\
             \x20 %v4 = call-indirect %v1 env %v2 (%v5)\n\
             \x20 call-indirect void %v1 env %v2\n\
             \x20 ret null\n"
        );
    }
}
