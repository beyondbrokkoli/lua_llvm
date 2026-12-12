use crate::abi::{ALM_TABLE_BORDER_OFFSET, ALM_TABLE_LEN_OFFSET, ALM_TABLE_MODE_OFFSET};
use crate::backend::decls::{SymId, Used};
use crate::ir::{
    AnyReg, BlockId, Bool, CellGet, Int, MoveRegs, Ptr, Reg, Repr, StoreAttrs, StoreFace, TableKey,
    TypedReg,
};
use crate::shape::LayoutVerdict;

pub(super) fn emit_move(m: &MoveRegs, code: &mut String) {
    match m {
        MoveRegs::Int { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Float { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Bool { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Str { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Ptr { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Byte { target, source } => Repr::emit_move(target, source, code),
        MoveRegs::Any { target, source } => Repr::emit_move(target, source, code),
    }
}
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_cell_get(
    g: &CellGet,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    match g {
        CellGet::Int {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Float {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Bool {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Ptr {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Byte {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Any {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
    }
}

// Tier 3a: the trap variant of emit_cell_get. The trap mint carries a
// scalar target face (the lowerer only mints it for Int/Flt/Bool —
// arithmetic on Str/Ptr refuses, so a ptr-face trap read is
// unreachable); a ptr-face arrival here falls back to the plain get,
// which zero-fills — the honest downgrade, never a wrong trap.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_cell_get_trap(
    g: &CellGet,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    match g {
        CellGet::Int {
            target,
            table,
            index,
        } => emit_table_get_trap(target, table, index, allocas, code, seam, decls),
        CellGet::Float {
            target,
            table,
            index,
        } => emit_table_get_trap(target, table, index, allocas, code, seam, decls),
        CellGet::Bool {
            target,
            table,
            index,
        } => emit_table_get_trap(target, table, index, allocas, code, seam, decls),
        CellGet::Ptr {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Byte {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Any {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
    }
}

// Tier 3b-iv: the store-face twin of emit_cell_get_trap. The faces are
// the store's: the ptr face rides (Str/Tbl cells live on the esize-8
// lane and the trap core is face-agnostic), so the Ptr arm mints the
// store trap where the arith trap's Ptr arm downgrades. Byte/Any keep
// the plain get (the honest downgrade — a nil RHS into an Any face
// cell is expressible alm, the zero-render/box-on-exit law's
// jurisdiction).
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_cell_get_trap_store(
    g: &CellGet,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    match g {
        CellGet::Int {
            target,
            table,
            index,
        } => emit_table_get_trap_store(target, table, index, allocas, code, seam, decls),
        CellGet::Float {
            target,
            table,
            index,
        } => emit_table_get_trap_store(target, table, index, allocas, code, seam, decls),
        CellGet::Bool {
            target,
            table,
            index,
        } => emit_table_get_trap_store(target, table, index, allocas, code, seam, decls),
        CellGet::Ptr {
            target,
            table,
            index,
        } => emit_table_get_trap_store(target, table, index, allocas, code, seam, decls),
        CellGet::Byte {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
        CellGet::Any {
            target,
            table,
            index,
        } => emit_table_get(target, table, index, allocas, code, seam, decls),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_cell_set(
    table: &Reg<Ptr>,
    key: &TableKey,
    value: &TypedReg,
    attrs: &StoreAttrs,
    keeps: &[Reg<Ptr>],
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    ks: &mut usize,
    decls: &mut Used,
) {
    let row_symbol = attrs.face == Some(StoreFace::Row);
    macro_rules! store {
        ($value:expr) => {
            emit_table_set(
                table, key, $value, row_symbol, keeps, allocas, code, seam, ks, decls,
            )
        };
    }
    match &value.reg {
        AnyReg::Int(v) => store!(v),
        AnyReg::Float(v) => store!(v),
        AnyReg::Bool(v) => store!(v),
        AnyReg::Str(v) => store!(v),
        AnyReg::Ptr(v) => store!(v),
        AnyReg::Byte(v) => store!(v),
        AnyReg::Any(v) => store!(v),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_cell_set_fast(
    table: &Reg<Ptr>,
    key: &Reg<Int>,
    value: &TypedReg,
    attrs: &StoreAttrs,
    layout: &LayoutVerdict,
    cont: BlockId,
    maintenance: bool,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    needs_hdr_md: &mut bool,
    decls: &mut Used,
) {
    let row_symbol = attrs.face == Some(StoreFace::Row);
    macro_rules! store {
        ($value:expr) => {
            emit_table_set_fast(
                table,
                key,
                $value,
                row_symbol,
                layout,
                cont,
                maintenance,
                allocas,
                code,
                seam,
                needs_hdr_md,
                decls,
            )
        };
    }
    match &value.reg {
        AnyReg::Int(v) => store!(v),
        AnyReg::Float(v) => store!(v),
        AnyReg::Bool(v) => store!(v),
        AnyReg::Str(v) => store!(v),
        AnyReg::Ptr(v) => store!(v),
        AnyReg::Byte(v) => store!(v),
        AnyReg::Any(v) => store!(v),
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_table_get<E: Repr>(
    target: &Reg<E>,
    table: &Reg<Ptr>,
    index: &TableKey,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    let (sym, flag) = match (E::REG_FACE, index) {
        (true, TableKey::Int(_)) => ("alm_tbl_get_any", SymId::TblGetAny),
        (true, TableKey::Str(_)) => ("alm_tbl_get_any_skey", SymId::TblGetAnySkey),
        (false, TableKey::Int(_)) => ("alm_tbl_get", SymId::TblGet),
        (false, TableKey::Str(_)) => ("alm_tbl_get_skey", SymId::TblGetSkey),
    };
    decls.need(flag);
    if E::REG_FACE {
        code.push_str(&format!(
            "  %v{target} = call i64 @{sym}(ptr %v{table}, i64 %v{index})\n",
            target = target.id,
            sym = sym,
            table = table.id,
            index = index.id()
        ));
        return;
    }
    let ety = E::storage();
    let f = seam;

    allocas.push_str(&format!("  %ts{f}.dst = alloca {ety}\n", f = f, ety = ety));

    code.push_str(&format!(
        "  call void @{sym}(ptr %v{table}, i64 %v{index}, ptr %ts{f}.dst, i64 {esize})\n",
        sym = sym,
        f = f,
        table = table.id,
        index = index.id(),
        esize = E::esize()
    ));

    if E::IS_PACKED {
        code.push_str(&format!(
            "  %ts{f}.c = load i8, ptr %ts{f}.dst\n\
               %v{target} = icmp ne i8 %ts{f}.c, 0\n",
            f = f,
            target = target.id
        ));
    } else {
        code.push_str(&format!(
            "  %v{target} = load {ety}, ptr %ts{f}.dst\n",
            target = target.id,
            ety = ety,
            f = f
        ));
    }
}

// Tier 3a: the trap variant of the ptr-face get — the same call shape
// as emit_table_get's ptr path, with the runtime's zero-fill misses
// swapped for the Lua-worded fatal (alm_tbl_get_trap). The trap mint
// carries a scalar target face (the lowerer only mints it for
// Int/Flt/Bool — arithmetic on Str/Ptr refuses at the checker), which
// is the ptr face; the Ptr/Byte/Any CellGet arms above fall back to
// the plain get, the honest downgrade — never a wrong trap.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_table_get_trap<E: Repr>(
    target: &Reg<E>,
    table: &Reg<Ptr>,
    index: &TableKey,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    emit_table_get_trap_sym(
        SymId::TblGetTrap,
        target,
        table,
        index,
        allocas,
        code,
        seam,
        decls,
    )
}

// Tier 3b-iv: the store-face twin — the same call shape, the store
// fatal (alm_tbl_get_trap_store). The faces are the store's: the ptr
// face rides too (Str/Tbl cells live on the esize-8 lane and the trap
// core is face-agnostic), so the CellGet::Ptr arm mints the store trap
// where the arith trap's Ptr arm downgrades — a nil RHS would poison a
// Table<Str> or row cell exactly as it poisons a scalar cell.
#[allow(clippy::too_many_arguments)]
pub(super) fn emit_table_get_trap_store<E: Repr>(
    target: &Reg<E>,
    table: &Reg<Ptr>,
    index: &TableKey,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    emit_table_get_trap_sym(
        SymId::TblGetTrapStore,
        target,
        table,
        index,
        allocas,
        code,
        seam,
        decls,
    )
}

#[allow(clippy::too_many_arguments)]
fn emit_table_get_trap_sym<E: Repr>(
    sym: SymId,
    target: &Reg<E>,
    table: &Reg<Ptr>,
    index: &TableKey,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    decls: &mut Used,
) {
    let ety = E::storage();
    let f = seam;

    decls.need(sym);

    allocas.push_str(&format!("  %ts{f}.dst = alloca {ety}\n", f = f, ety = ety));

    code.push_str(&format!(
        "  call void @{sym}(ptr %v{table}, i64 %v{index}, ptr %ts{f}.dst, i64 {esize})\n",
        sym = sym.name(),
        f = f,
        table = table.id,
        index = index.id(),
        esize = E::esize()
    ));

    if E::IS_PACKED {
        code.push_str(&format!(
            "  %ts{f}.c = load i8, ptr %ts{f}.dst\n\
               %v{target} = icmp ne i8 %ts{f}.c, 0\n",
            f = f,
            target = target.id
        ));
    } else {
        code.push_str(&format!(
            "  %v{target} = load {ety}, ptr %ts{f}.dst\n",
            target = target.id,
            ety = ety,
            f = f
        ));
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_table_set_fast<E: Repr>(
    table: &Reg<Ptr>,
    index: &Reg<Int>,
    value: &Reg<E>,
    row_symbol: bool,
    layout: &LayoutVerdict,
    cont: BlockId,
    maintenance: bool,
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    needs_hdr_md: &mut bool,
    decls: &mut Used,
) {
    *needs_hdr_md = true;
    let ety = E::storage();
    let f = seam;

    let cast_var = format!("%ts{}.c", f);

    let val_cast = if E::IS_PACKED {
        format!(
            "  {cv} = zext i1 %v{value} to i8\n",
            cv = cast_var,
            value = value.id
        )
    } else {
        String::new()
    };
    let val_use = if E::IS_PACKED {
        cast_var
    } else {
        format!("%v{value}", value = value.id)
    };

    if !E::REG_FACE {
        allocas.push_str(&format!("  %ts{f}.valp = alloca {ety}\n", f = f, ety = ety));
    }

    match layout {
        LayoutVerdict::Dense => {
            code.push_str(&format!(
                "{val_cast}\
                   {dense_store}\
                   br label %b{cont}\n",
                val_cast = val_cast,
                dense_store = inline_dense_store(f, table, index, ety, &val_use, maintenance),
                cont = cont
            ));
        }
        LayoutVerdict::Sparse => {
            code.push_str(&format!(
                "{val_cast}\
                   {checked}\
                   br label %b{cont}\n",
                val_cast = val_cast,
                checked = checked_store::<E>(f, table, index, &val_use, ety, row_symbol, decls),
                cont = cont
            ));
        }
        _ => {
            code.push_str(&format!(
                "{val_cast}\
                   %ts{f}.modep = getelementptr inbounds i8, ptr %v{table}, i64 {mode}\n\
                   %ts{f}.mode = load i8, ptr %ts{f}.modep, !alias.scope !0\n\
                   %ts{f}.is_dense = icmp eq i8 %ts{f}.mode, 0\n\
                   br i1 %ts{f}.is_dense, label %bts{f}dense, label %bts{f}sparse\n\n\
                 bts{f}dense:\n\
                   {dense_store}\
                   br label %b{cont}\n\n\
                 bts{f}sparse:\n\
                   {checked}\
                   br label %b{cont}\n",
                val_cast = val_cast,
                dense_store = inline_dense_store(f, table, index, ety, &val_use, maintenance),
                checked = checked_store::<E>(f, table, index, &val_use, ety, row_symbol, decls),
                mode = ALM_TABLE_MODE_OFFSET,
                f = f,
                table = table.id,
                cont = cont
            ));
        }
    }
}

// The fast store's inline dense arm (Card 28, runtime.md §4 — the
// cap/span_len split): the
// cell write PLUS the written-extent maintenance. `len` is span_len —
// the highest written dense index + 1, the bound every read predicate
// — and this arm bypasses set_core (the whole point of the envelope
// fast path), so the max-bump rides here: without it a proven fill
// loop would leave span_len trailing its own writes and the reads
// would call just-written cells ABSENT.
//
// Card 29: when the store's (loop, base) claim is sealed, the
// maintenance leaves the arm — the loop's exit stamps the extent once
// (TableSpanSeal) — and the arm returns to the bare three-line dense
// store. The in-arm RMW chain on the len field is a loop-carried
// memory dependence; its presence defeated the fill loops'
// auto-vectorization (the gauntlet: 1.94 s → 9.19 s), its absence
// restores it. The unsealed shapes keep the maintenance.
fn inline_dense_store(
    f: usize,
    table: &Reg<Ptr>,
    index: &Reg<Int>,
    ety: &str,
    val_use: &str,
    maintenance: bool,
) -> String {
    // The lines emit at column 0 — the shape the pre-split arm had
    // (the string-continuation escapes ate the indentation, so
    // attach_dbg never decorated this arm and the locks carry it
    // bare). Keeping the shape makes a lock diff purely additive: the
    // three original lines stay byte-identical, the maintenance lines
    // join them only when the claim is unsealed.
    let bare = format!(
        "%ts{f}.d = load ptr, ptr %v{table}, !alias.scope !0\n\
%ts{f}.s = getelementptr inbounds {ety}, ptr %ts{f}.d, i64 %v{index}\n\
store {ety} {val_use}, ptr %ts{f}.s, !noalias !0\n",
        f = f,
        table = table.id,
        index = index.id,
        ety = ety,
        val_use = val_use,
    );
    if !maintenance {
        return bare;
    }
    format!(
        "{bare}\
%ts{f}.lp = getelementptr inbounds i8, ptr %v{table}, i64 {len_off}\n\
%ts{f}.l = load i64, ptr %ts{f}.lp, !alias.scope !0\n\
%ts{f}.cnd = add i64 %v{index}, 1\n\
%ts{f}.g = icmp sgt i64 %ts{f}.cnd, %ts{f}.l\n\
%ts{f}.n = select i1 %ts{f}.g, i64 %ts{f}.cnd, i64 %ts{f}.l\n\
store i64 %ts{f}.n, ptr %ts{f}.lp, !noalias !0\n",
        bare = bare,
        f = f,
        table = table.id,
        index = index.id,
        len_off = ALM_TABLE_LEN_OFFSET,
    )
}

// Card 29: the loop-exit written-extent seal's lowering — len = the
// max of the current len and the loop's derivable final extent, taken
// only when the loop ran at least one iteration. Column 0, like the
// arm: attach_dbg-bare, the locks carry it undecorated.
pub(super) fn emit_table_span_seal(
    table: &Reg<Ptr>,
    extent: &Reg<Int>,
    entered: &Reg<Bool>,
    seam: usize,
    code: &mut String,
) {
    let f = seam;
    code.push_str(&format!(
        "%ts{f}.xp = getelementptr inbounds i8, ptr %v{table}, i64 {len_off}\n\
%ts{f}.xl = load i64, ptr %ts{f}.xp, !alias.scope !0\n\
%ts{f}.xe = select i1 %v{entered}, i64 %v{extent}, i64 %ts{f}.xl\n\
%ts{f}.xg = icmp sgt i64 %ts{f}.xe, %ts{f}.xl\n\
%ts{f}.xn = select i1 %ts{f}.xg, i64 %ts{f}.xe, i64 %ts{f}.xl\n\
store i64 %ts{f}.xn, ptr %ts{f}.xp, !noalias !0\n",
        f = f,
        table = table.id,
        entered = entered.id,
        extent = extent.id,
        len_off = ALM_TABLE_LEN_OFFSET,
    ));
}

// Card 30: the border seal's lowering — border = the law's own final
// value when the loop ran, 0 when it never ran. A PLAIN assignment
// (the prefix proof justifies writing the contiguous-prefix end
// whole; no max — border under Run is a contiguity law, and a max
// would lie about gaps), so the form is one select against the zero
// constant and one store — no load, the old border never matters.
// Column 0, like the arm and the len seal: attach_dbg-bare, the
// locks carry it undecorated.
pub(super) fn emit_table_border_seal(
    table: &Reg<Ptr>,
    border: &Reg<Int>,
    entered: &Reg<Bool>,
    seam: usize,
    code: &mut String,
) {
    let f = seam;
    code.push_str(&format!(
        "%tb{f}.p = getelementptr inbounds i8, ptr %v{table}, i64 {border_off}\n\
%tb{f}.s = select i1 %v{entered}, i64 %v{border}, i64 0\n\
store i64 %tb{f}.s, ptr %tb{f}.p, !noalias !0\n",
        f = f,
        table = table.id,
        entered = entered.id,
        border = border.id,
        border_off = ALM_TABLE_BORDER_OFFSET,
    ));
}

#[allow(clippy::too_many_arguments)]
fn checked_store<E: Repr>(
    f: usize,
    table: &Reg<Ptr>,
    index: &Reg<Int>,
    val_use: &str,
    ety: &str,
    row_symbol: bool,
    decls: &mut Used,
) -> String {
    if E::REG_FACE {
        decls.need(SymId::TblSetAny);
        format!(
            "  call void @alm_tbl_set_any(ptr %v{table}, i64 %v{index}, i64 {v})\n",
            table = table.id,
            index = index.id,
            v = val_use
        )
    } else {
        let sym = if row_symbol {
            decls.need(SymId::TblSetRow);
            "alm_tbl_set_row"
        } else {
            decls.need(SymId::TblSet);
            "alm_tbl_set"
        };
        format!(
            "  store {ety} {v}, ptr %ts{f}.valp\n\
               call void @{sym}(ptr %v{table}, i64 %v{index}, ptr %ts{f}.valp)\n",
            ety = ety,
            sym = sym,
            v = val_use,
            f = f,
            table = table.id,
            index = index.id
        )
    }
}

fn emit_keep_slots(
    keeps: &[Reg<Ptr>],
    allocas: &mut String,
    code: &mut String,
    ks: &mut usize,
) -> usize {
    let f = *ks;
    *ks += 1;
    let n = keeps.len();
    allocas.push_str(&format!("  %kf{f} = alloca [{n} x ptr]\n", f = f, n = n));
    for (i, k) in keeps.iter().enumerate() {
        code.push_str(&format!(
            "  %kf{f}.s{i} = getelementptr inbounds [{n} x ptr], ptr %kf{f}, i64 0, i64 {i}\n",
            f = f,
            n = n,
            i = i
        ));
        code.push_str(&format!(
            "  store ptr %v{k}, ptr %kf{f}.s{i}\n",
            k = k.id,
            f = f,
            i = i
        ));
    }
    f
}

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_table_set<E: Repr>(
    table: &Reg<Ptr>,
    index: &TableKey,
    value: &Reg<E>,
    row_symbol: bool,
    keeps: &[Reg<Ptr>],
    allocas: &mut String,
    code: &mut String,
    seam: usize,
    ks: &mut usize,
    decls: &mut Used,
) {
    let keep_store = !keeps.is_empty();
    debug_assert!(
        keeps.is_empty() || (row_symbol && !E::REG_FACE),
        "a displacement keep rides a row store of pointer storage — the walk mints it only there"
    );
    let (sym, flag) = match (E::REG_FACE, index) {
        (true, TableKey::Int(_)) => ("alm_tbl_set_any", SymId::TblSetAny),
        (true, TableKey::Str(_)) => ("alm_tbl_set_any_skey", SymId::TblSetAnySkey),
        (false, TableKey::Int(_)) if keep_store => ("alm_tbl_set_row_keep", SymId::TblSetRowKeep),
        (false, TableKey::Int(_)) if row_symbol => ("alm_tbl_set_row", SymId::TblSetRow),
        (false, TableKey::Int(_)) => ("alm_tbl_set", SymId::TblSet),
        (false, TableKey::Str(_)) if keep_store => ("alm_tbl_set_row_keep", SymId::TblSetRowKeep),
        (false, TableKey::Str(_)) if row_symbol => ("alm_tbl_set_row_skey", SymId::TblSetRowSkey),
        (false, TableKey::Str(_)) => ("alm_tbl_set_skey", SymId::TblSetSkey),
    };
    decls.need(flag);
    if E::REG_FACE {
        code.push_str(&format!(
            "  call void @{sym}(ptr %v{table}, i64 %v{index}, i64 %v{value})\n",
            sym = sym,
            table = table.id,
            index = index.id(),
            value = value.id
        ));
        return;
    }
    let ety = E::storage();
    let f = seam;

    allocas.push_str(&format!("  %ts{f}.valp = alloca {ety}\n", f = f, ety = ety));

    if E::IS_PACKED {
        code.push_str(&format!(
            "  %ts{f}.z = zext i1 %v{value} to i8\n\
               store i8 %ts{f}.z, ptr %ts{f}.valp\n",
            f = f,
            value = value.id
        ));
    } else {
        code.push_str(&format!(
            "  store {ety} %v{value}, ptr %ts{f}.valp\n",
            ety = ety,
            value = value.id,
            f = f
        ));
    }
    if keep_store {
        let kf = emit_keep_slots(keeps, allocas, code, ks);
        code.push_str(&format!(
            "  call void @{sym}(ptr %v{table}, i64 %v{index}, ptr %ts{f}.valp, ptr %kf{kf}, i64 {n})\n",
            sym = sym,
            table = table.id,
            index = index.id(),
            f = f,
            kf = kf,
            n = keeps.len()
        ));
        return;
    }
    code.push_str(&format!(
        "  call void @{sym}(ptr %v{table}, i64 %v{index}, ptr %ts{f}.valp)\n",
        sym = sym,
        table = table.id,
        index = index.id(),
        f = f
    ));
}
