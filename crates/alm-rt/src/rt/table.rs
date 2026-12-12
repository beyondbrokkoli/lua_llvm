use std::collections::HashMap;
use std::ptr;
use std::sync::atomic::Ordering;

use super::exec::{alm_leak_check, exec_id, mirror_census};
use super::vm::atexit;
use super::vm::{free_tbl, header_is_sane, span_align, span_grow};
use super::*;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_new(esize: usize, flags: u8) -> *mut AlmTable {
    let contains_tables = (flags & alm_abi::TABLE_FLAG_CONTAINS_TABLES) >> 7;
    let elem_kind =
        (flags >> alm_abi::TABLE_FLAG_ELEM_KIND_SHIFT) & alm_abi::TABLE_FLAG_ELEM_KIND_MASK;
    let is_sparse = (flags & alm_abi::TABLE_FLAG_SPARSE) != 0;
    let len_policy = if flags & alm_abi::TABLE_FLAG_LEN_RUN != 0 {
        if flags & alm_abi::TABLE_FLAG_BASE1 != 0 {
            LenPolicy::RunBase1
        } else {
            LenPolicy::RunBase0
        }
    } else {
        LenPolicy::Reserve
    };

    let hdr = Box::into_raw(Box::new(AlmTable {
        data: std::ptr::null_mut(),
        len: 0,
        reserve: 0,
        esize,
        mode: if is_sparse {
            TableMode::Sparse
        } else {
            TableMode::Dense
        },
        contains_tables,
        elem_kind,
        len_policy,
        detached: 0,
        sparse_map: if is_sparse {
            Box::into_raw(Box::new(HashMap::new()))
        } else {
            std::ptr::null_mut()
        },
        border: 0,
        cap: 0,
    }));
    hdr.expose_provenance();
    ALLOC_COUNT.fetch_add(1, Ordering::Relaxed);
    TOTAL_COUNT.fetch_add(1, Ordering::Relaxed);
    let id = exec_id();
    unsafe { mirror_census(id) };
    if id == -1 {
        LOCAL_LEAK_HOOK.call_once(|| unsafe {
            atexit(alm_leak_check);
        });
    }
    hdr
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_reserve(t: *mut AlmTable, n: i64) {
    if t.is_null() {
        return;
    }
    let raw = unsafe { t.cast::<RawAlmTable>().read() };
    if !header_is_sane(raw.esize, raw.len, raw.mode) {
        alm_fatal!(
            "alm fatal: alm_tbl_reserve called on freed or corrupted AlmTable {:p} (len={}, esize=0x{:x}, mode={})",
            t,
            raw.len,
            raw.esize,
            raw.mode
        );
    }

    let tbl = unsafe { &mut *t };
    if tbl.mode != TableMode::Dense {
        return;
    }

    if matches!(tbl.len_policy, LenPolicy::Reserve) && n > tbl.border {
        tbl.border = n;
    }
    unsafe { span_grow(tbl, n) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_reserve_widened(t: *mut AlmTable, n: i64, k: i64) {
    let Some(widened) = n.checked_add(k) else {
        alm_fatal!("alm fatal: reserve overflow (bound={n}, offset={k})");
    };
    unsafe { alm_tbl_reserve(t, widened) }
}

fn stamp_border(tbl: &mut AlmTable, index: i64) {
    match tbl.len_policy {
        LenPolicy::Reserve => {
            if index.saturating_add(1) > tbl.border {
                tbl.border = index.saturating_add(1);
            }
        }
        LenPolicy::RunBase0 => {
            if tbl.border.checked_add(1) == Some(index) {
                tbl.border = index;
            }
        }
        LenPolicy::RunBase1 => {
            if let Some(lua) = index.checked_add(1)
                && tbl.border.checked_add(1) == Some(lua)
            {
                tbl.border = lua;
            }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_border_set(tbl: *mut AlmTable, n: i64) {
    if tbl.is_null() {
        return;
    }
    let t = unsafe { &mut *tbl };
    if n > t.border {
        t.border = n;
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_len(t: *const AlmTable) -> i64 {
    if t.is_null() {
        return 0;
    }
    unsafe { (*t).border }
}

// Tier 3b-i (nil-presence-design §2, the nil-probe row —
// split-presence): the presence probe. The eq probe's PRESENCE answer,
// read from the runtime, never from the cell (A1 F2, the unboxed
// faces: a never-written cell and a written zero are bit-identical —
// no value test for nil there, and a nil cannot even be stored into a
// homogeneous cell). Card 25 completes the Any face one layer up: the
// stored nil in a Table<Any> cell carries the NaN64 nil tag and IS
// testable — the lowerer's nil-tag diamond adds the alm_any_eq
// inspection on top of this presence answer (zero new runtime symbols;
// this symbol stays value-blind, the runtime stays policy-free).
//
// The predicate is the span's writtenness itself since the
// contiguous-write law (runtime.md §2): every cell in `[0, len)` is
// written (a jump write parks instead of advancing `len`), so
// `0 <= key < len` IS present — consulted BEFORE the overflow map,
// because a parked key below `len` is stale by construction (the fast
// lane's raw stores cover parked keys without evicting; the span cell
// is the newer value). For a str key the string-key map's hit, a map
// miss IS absence. Standalone like alm_tbl_len, NOT via
// define_table_abi!: the esize_dispatch/esize_register_lane machinery
// is for cell faces; presence reads mode/maps/len only. The null-table
// answer is has=false (0): the read zero-fills there
// (null_table_reads_zero), so the probe answers absent — the honest
// complement, documented, not a fatal.
// RATIFIED (the lead's finalized sheet, T3B-rulings.md §3.E, Q14
// CLOSED 12-09): the null-table answer stands as written — has=false,
// no fatal — the exact complement of null_table_reads_zero!, one law
// two faces alongside alm_tbl_len.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_has(t: *const AlmTable, key: i64) -> i64 {
    if t.is_null() {
        return 0;
    }
    let tbl = unsafe { &*t };
    if is_str_key(key) {
        return tbl.string_keys().is_some_and(|m| m.contains_key(&key)) as i64;
    }
    if tbl.mode == TableMode::Sparse {
        return tbl.sparse_entries().is_some_and(|m| m.contains_key(&key)) as i64;
    }
    if key >= 0 && key < tbl.len {
        return 1;
    }
    tbl.dense_overflow().is_some_and(|m| m.contains_key(&key)) as i64
}

mod cell_sealed {
    pub trait Sealed {}
}

pub trait CellRepr: Copy + cell_sealed::Sealed {
    const ESIZE: usize;

    const ALIGN: usize;

    unsafe fn load_slot(slot: *const u8) -> Self;

    fn to_lane(self) -> u64;

    fn from_lane(lane: u64) -> Self;

    unsafe fn store_span(slot: *mut u8, cell: Self);

    unsafe fn load_span(slot: *const u8) -> Self;

    unsafe fn store_dst(cell: Self, dst: *mut u8);
}

impl cell_sealed::Sealed for u8 {}
impl cell_sealed::Sealed for u64 {}

impl CellRepr for u8 {
    const ESIZE: usize = 1;
    const ALIGN: usize = 8;
    unsafe fn load_slot(slot: *const u8) -> Self {
        unsafe { *slot }
    }
    fn to_lane(self) -> u64 {
        u64::from(self)
    }
    fn from_lane(lane: u64) -> Self {
        (lane & 0xff) as u8
    }
    unsafe fn store_span(slot: *mut u8, cell: Self) {
        unsafe { slot.write(cell) };
    }
    unsafe fn load_span(slot: *const u8) -> Self {
        unsafe { slot.read() }
    }
    unsafe fn store_dst(cell: Self, dst: *mut u8) {
        unsafe { dst.write(cell) };
    }
}

impl CellRepr for u64 {
    const ESIZE: usize = 8;
    const ALIGN: usize = 8;
    unsafe fn load_slot(slot: *const u8) -> Self {
        debug_assert!(slot.addr() & 7 == 0, "u64 slot cell not 8-aligned");
        unsafe { (slot as *const u64).read() }
    }
    fn to_lane(self) -> u64 {
        self
    }
    fn from_lane(lane: u64) -> Self {
        lane
    }
    unsafe fn store_span(slot: *mut u8, cell: Self) {
        unsafe { (slot as *mut u64).write(cell) };
    }
    unsafe fn load_span(slot: *const u8) -> Self {
        unsafe { (slot as *const u64).read() }
    }
    unsafe fn store_dst(cell: Self, dst: *mut u8) {
        debug_assert!(dst.addr() & 7 == 0, "u64 dst cell not 8-aligned");
        unsafe { (dst as *mut u64).write(cell) };
    }
}

// NaN64: the u128 CellRepr is deleted — the cell IS the word, the u64
// lane carries the tagged Any cell (design §6.3.1). The register face
// joins the esize-8 lane through `esize_register_lane!` below.

const _: () = assert!(u8::ESIZE == 1 && u64::ESIZE == 8);
const _: () = {
    assert!(u8::ALIGN == 8 && u64::ALIGN == 8);
    assert!(span_align(u8::ESIZE) == u8::ALIGN);
    assert!(span_align(u64::ESIZE) == u64::ALIGN);
};

macro_rules! refuse_null_table {
    ($t:expr) => {
        if $t.is_null() {
            alm_fatal!("alm runtime error: attempt to index a nil value (null table row)");
        }
    };
}

macro_rules! null_table_reads_zero {
    ($t:expr, $dst:expr, $esize:expr) => {
        if $dst.is_null() {
            return;
        }
        if $t.is_null() {
            unsafe { std::ptr::write_bytes($dst, 0, $esize) };
            return;
        }
    };
}

macro_rules! esize_dispatch {
    ($t:expr, $lane:ident ($($args:expr),* $(,)?), $surface:literal) => {
        match unsafe { (&*$t).esize } {
            1 => unsafe { $lane::<u8>($($args),*) },
            8 => unsafe { $lane::<u64>($($args),*) },
            FREE_POISON_ESIZE => alm_fatal!(
                "alm fatal: store through a released row — its housing was already overwritten"
            ),
            other => alm_fatal!(
                concat!("alm runtime error: AlmTable esize {} ", $surface),
                other
            ),
        }
    };
}

macro_rules! esize_register_lane {
    ($t:expr, $body:expr) => {
        match unsafe { (&*$t).esize } {
            8 => {
                // NaN64: the register face requires BOTH the 8-wide lane
                // and the any elem kind — an accidental `_any` call on a
                // homogeneous Table<Int>/Float/Str row is its own failure
                // class, distinct in receipts from the esize one
                // (design §6.3.4). Null-table register loads return 0
                // before this check (the reg-load arm's `t.is_null()`).
                if unsafe { (&*$t).elem_kind } != ALM_ARG_ANY as u8 {
                    alm_fatal!(
                        "alm runtime error: AlmTable elem_kind {} has no register cell face — \
                         the _any register ABI demands an any row",
                        unsafe { (&*$t).elem_kind }
                    );
                }
                $body
            }
            FREE_POISON_ESIZE => alm_fatal!(
                "alm fatal: store through a released row — its housing was already overwritten"
            ),
            other => alm_fatal!(
                "alm runtime error: AlmTable esize {} has no register cell face",
                other
            ),
        }
    };
}

macro_rules! define_table_abi {
    (
        ptr_stores: [ $( $(#[$s_meta:meta])* $s_fn:ident => $s_core:ident ($($s_extra:expr),*) ),* $(,)? ],
        ptr_loads:  [ $( $(#[$l_meta:meta])* $l_fn:ident => $l_core:ident ($($l_extra:expr),*) ),* $(,)? ],
        reg_stores: [ $( $(#[$rs_meta:meta])* $rs_fn:ident => $rs_core:ident ($($rs_extra:expr),*) ),* $(,)? ],
        reg_loads:  [ $( $(#[$rl_meta:meta])* $rl_fn:ident => $rl_core:ident ),* $(,)? ],
    ) => {
        $(
            $(#[$s_meta])*
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $s_fn(t: *mut AlmTable, key: i64, val: *const u8) {
                refuse_null_table!(t);
                unsafe fn lane<C: CellRepr>(t: *mut AlmTable, key: i64, val: *const u8) {
                    unsafe { $s_core::<C>(t, key, C::load_slot(val) $(, $s_extra)*, &[]) }
                }
                esize_dispatch!(t, lane(t, key, val), "has no cell repr");
            }
        )*
        $(
            $(#[$l_meta])*
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $l_fn(t: *mut AlmTable, key: i64, dst: *mut u8, esize: usize) {
                null_table_reads_zero!(t, dst, esize);
                unsafe fn lane<C: CellRepr>(
                    t: *mut AlmTable,
                    key: i64,
                    dst: *mut u8,
                    esize: usize,
                ) {
                    // the ptr_stores mirror: the core is called
                    // directly, the extra args spliced into the call —
                    // the trap cores carry their fatal wording this way
                    let cell = unsafe { $l_core::<C>(t, key $(, $l_extra)*) };
                    debug_assert_eq!(
                        esize,
                        C::ESIZE,
                        "{} caller esize mismatch against AlmTable header",
                        stringify!($l_fn)
                    );
                    unsafe { C::store_dst(cell, dst) };
                }
                esize_dispatch!(t, lane(t, key, dst, esize), "has no cell repr");
            }
        )*
        $(
            $(#[$rs_meta])*
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $rs_fn(t: *mut AlmTable, key: i64, val: i64) {
                refuse_null_table!(t);
                esize_register_lane!(
                    t,
                    unsafe { $rs_core::<u64>(t, key, val as u64 $(, $rs_extra)*, &[]) }
                );
            }
        )*
        $(
            $(#[$rl_meta])*
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $rl_fn(t: *mut AlmTable, key: i64) -> i64 {
                if t.is_null() {
                    return 0;
                }
                esize_register_lane!(t, unsafe { $rl_core::<u64>(t, key) as i64 })
            }
        )*
    };
}

// The two trap wordings, hoisted beside the define_table_abi!
// invocation (the ptr_loads extra-arg pattern passes them into the
// core): the arith/unary faces die Lua's own arithmetic wording
// (Card 16/18), the store face dies the store law's own (Card 19 — a
// homogeneous Table<T> cannot store nil, nil_minimal_refuse_store's
// compile-time law; the trap is that refusal's dynamic-key face).
const NIL_ARITH: &str = "alm runtime error: attempt to perform arithmetic on a nil value";
const NIL_STORE: &str = "alm runtime error: cannot store nil into a typed table";

define_table_abi! {
    ptr_stores: [
                                alm_tbl_set => set_core(CellOwnership::BorrowedHandle),

                                                        alm_tbl_set_row => set_core(CellOwnership::OwnedRow),

                                alm_tbl_set_skey => set_skey_core(CellOwnership::BorrowedHandle),

                                alm_tbl_set_row_skey => set_skey_core(CellOwnership::OwnedRow),
    ],
    ptr_loads: [
        alm_tbl_get => get_core(),
        alm_tbl_get_skey => get_skey_core(),
        alm_tbl_get_trap => get_trap_core(NIL_ARITH),
        alm_tbl_get_trap_store => get_trap_core(NIL_STORE),
    ],
    reg_stores: [
        alm_tbl_set_any => set_core(CellOwnership::BorrowedHandle),
        alm_tbl_set_any_skey => set_skey_core(CellOwnership::BorrowedHandle),
    ],
    reg_loads: [
        alm_tbl_get_any => get_core,
        alm_tbl_get_any_skey => get_skey_core,
    ],
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CellOwnership {
    BorrowedHandle,
    OwnedRow,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_set_row_keep(
    t: *mut AlmTable,
    key: i64,
    val: *const u8,
    keeps: *const *mut AlmTable,
    n: usize,
) {
    refuse_null_table!(t);
    let keeps: &[*mut AlmTable] = if keeps.is_null() {
        &[]
    } else {
        unsafe { std::slice::from_raw_parts(keeps, n) }
    };
    if is_str_key(key) {
        unsafe fn skey_lane<C: CellRepr>(
            t: *mut AlmTable,
            key: i64,
            val: *const u8,
            keeps: &[*mut AlmTable],
        ) {
            unsafe { set_skey_core::<C>(t, key, C::load_slot(val), CellOwnership::OwnedRow, keeps) }
        }
        esize_dispatch!(t, skey_lane(t, key, val, keeps), "has no cell repr");
    } else {
        unsafe fn lane<C: CellRepr>(
            t: *mut AlmTable,
            key: i64,
            val: *const u8,
            keeps: &[*mut AlmTable],
        ) {
            unsafe { set_core::<C>(t, key, C::load_slot(val), CellOwnership::OwnedRow, keeps) }
        }
        esize_dispatch!(t, lane(t, key, val, keeps), "has no cell repr");
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_free_detached(t: *mut AlmTable) {
    if t.is_null() {
        return;
    }
    let raw = unsafe { t.cast::<RawAlmTable>().read() };
    if raw.esize == FREE_POISON_ESIZE {
        alm_fatal!(
            "alm fatal: release of an already released row {:p} — a borrower's \
             death reached a row its housing freed first",
            t
        );
    }
    if raw.detached == 0 {
        return;
    }
    unsafe { (*t).detached = 0 };
    unsafe { free_tbl(t, &[]) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_free_detached_keep(
    t: *mut AlmTable,
    keeps: *const *mut AlmTable,
    n: usize,
) {
    if t.is_null() {
        return;
    }
    let raw = unsafe { t.cast::<RawAlmTable>().read() };
    if raw.esize == FREE_POISON_ESIZE {
        alm_fatal!(
            "alm fatal: release of an already released row {:p} — a borrower's \
             death reached a row its housing freed first",
            t
        );
    }
    if raw.detached == 0 {
        return;
    }
    let keeps: &[*mut AlmTable] = if keeps.is_null() {
        &[]
    } else {
        unsafe { std::slice::from_raw_parts(keeps, n) }
    };
    unsafe { (*t).detached = 0 };
    if !keeps.is_empty() {
        unsafe { mark_kept_descendants(t, keeps) };
    }
    unsafe { free_tbl(t, keeps) };
}

unsafe fn set_core<C: CellRepr>(
    t: *mut AlmTable,
    index: i64,
    cell: C,
    ownership: CellOwnership,
    keeps: &[*mut AlmTable],
) {
    let tbl = unsafe { &mut *t };

    if is_str_key(index) {
        if ownership == CellOwnership::OwnedRow && C::ESIZE == 8 {
            let child = ptr::with_exposed_provenance_mut::<AlmTable>(cell.to_lane() as usize);
            unsafe { free_tbl(child, &[]) };
        }
        return;
    }

    // The contiguous-write law (runtime.md §2, Card 34): a store whose
    // key jumps past the written extent PARKS in the overflow map
    // instead of advancing `len` — previously every in-range store
    // advanced `len` to `index + 1`, and the slots it skipped stayed
    // zeroed-but-unwritten inside `[0, len)` (the `in-span-hole` law's
    // territory, retired with this law). Parked keys are always
    // `>= len`: `len` reaches a parked key only through a store AT it,
    // which evicts below.
    if tbl.mode == TableMode::Sparse || index < 0 || index > tbl.len {
        if index >= 0 {
            stamp_border(tbl, index);
        }
        let map = if tbl.mode == TableMode::Sparse {
            tbl.sparse_entries_mut()
        } else {
            tbl.dense_overflow_mut()
        };
        if let Some(old) = map.insert(index, cell.to_lane())
            && ownership == CellOwnership::OwnedRow
        {
            unsafe { reclaim_displaced_child::<C>(tbl, C::from_lane(old), cell, keeps) };
        }
        return;
    }

    stamp_border(tbl, index);
    unsafe { span_grow(tbl, index.wrapping_add(1)) };
    // `len` is the written dense extent (span_len) — one definition,
    // the highest written dense index + 1. The park branch above took
    // every `index > len`, so this branch sees `index <= len` and the
    // bump fires exactly on the append (`index == len`): every cell in
    // `[0, len)` is written, which is what makes the read predicate
    // `0 <= index < len` presence-exact for integer keys. The growth
    // tail (cap beyond span_len) and the reserve hole (reserve bumps
    // cap only) keep answering ABSENT at the read predicates (Card 28).
    let appended = index == tbl.len;
    if appended {
        tbl.len = index.saturating_add(1);
    }
    let ptr = unsafe { tbl.data.add(index as usize * C::ESIZE) };
    if ownership == CellOwnership::OwnedRow {
        let old = unsafe { C::load_span(ptr) };
        unsafe { reclaim_displaced_child::<C>(tbl, old, cell, keeps) };
    }
    unsafe { C::store_span(ptr, cell) };
    if tbl.dense_overflow().is_some() {
        let parked = tbl.dense_overflow_mut().remove(&index);
        if ownership == CellOwnership::OwnedRow
            && let Some(parked) = parked
        {
            unsafe { reclaim_displaced_child::<C>(tbl, C::from_lane(parked), cell, keeps) };
        }
        if appended {
            unsafe { drain_parked_run::<C>(tbl) };
        }
    }
}

// The catch-up drain (Q3's ruling — runtime.md §3, the reverse and
// out-of-order fill's healer): an append that reached the doorstep of
// a parked run pulls the run's consecutive keys back into the span. A
// reverse fill parks every store above the cursor, then appends at 0 —
// before the drain the whole written extent lived in the map and every
// later read paid a hash lookup; after it the table is one flat span
// again. Pure perf, zero semantic change, rt_abi untouched:
//
// - The map is probed by the EXACT integer key `len`, so the
//   string-key face of the shared map is structurally unreachable —
//   the tag makes str keys a disjoint key space (no is_str_key filter
//   needed on the probe itself).
// - Ownership MOVES with the lane — no reclaim_displaced_child: the
//   parked row is not displaced, it is re-housed. The span slot it
//   lands in sat beyond the written extent (`len` is monotone and the
//   park rule kept every store above it out of the span), so there is
//   no displaced child to free and the lane is the whole cell.
// - `border` stays untouched: the parks stamped it at park time (the
//   park branch's own stamp_border), and the drain adds nothing the
//   parks have not already said — `--len=run`'s `#` semantics are
//   byte-identical.
// - `span_grow` per key is amortized O(1) (it doubles), and `tbl.data`
//   is re-read after every grow.
unsafe fn drain_parked_run<C: CellRepr>(tbl: &mut AlmTable) {
    debug_assert!(matches!(tbl.mode, TableMode::Dense));
    if tbl.sparse_map.is_null() {
        return;
    }
    let mut len = tbl.len;
    // Edition 2024 rescopes the scrutinee's temporaries before the body
    // runs — the map borrow is gone by the time span_grow takes its
    // own &mut AlmTable, so the raw-pointer deref never aliases it
    // (miri's stacked-borrows leg verifies the shape). The checked_add
    // rides BEFORE the remove in the chain: a failed add ends the loop
    // with the map untouched, never a removed lane dropped.
    while let Some(next) = len.checked_add(1)
        && let Some(lane) = (unsafe { (*tbl.sparse_map).remove(&len) })
    {
        unsafe { span_grow(tbl, next) };
        let ptr = unsafe { tbl.data.add(len as usize * C::ESIZE) };
        unsafe { C::store_span(ptr, C::from_lane(lane)) };
        len = next;
        tbl.len = next;
    }
}

pub(crate) unsafe fn lane_child(lane: u64) -> Option<*mut AlmTable> {
    let child = ptr::with_exposed_provenance_mut::<AlmTable>(lane as usize);
    valid_slot_addr(child as usize).then_some(child)
}

pub(crate) unsafe fn reclaim_lane(lane: u64, keeps: &[*mut AlmTable]) {
    if let Some(child) = unsafe { lane_child(lane) } {
        unsafe { free_tbl(child, keeps) };
    }
}

unsafe fn reclaim_displaced_child<C: CellRepr>(
    tbl: &AlmTable,
    old_slot: C,
    new_cell: C,
    keeps: &[*mut AlmTable],
) {
    if C::ESIZE != 8 || tbl.contains_tables == 0 {
        return;
    }
    let old_lane = old_slot.to_lane();
    if old_lane == new_cell.to_lane() {
        return;
    }
    if !keeps.is_empty() && valid_slot_addr(old_lane as usize) {
        let child = ptr::with_exposed_provenance_mut::<AlmTable>(old_lane as usize);
        let raw = unsafe { child.cast::<RawAlmTable>().read() };
        if header_is_sane(raw.esize, raw.len, raw.mode) {
            if keeps.contains(&child) {
                unsafe { mark_detached(child) };
                return;
            }
            unsafe { mark_kept_descendants(child, keeps) };
            unsafe { reclaim_lane(old_lane, keeps) };
            return;
        }
    }
    unsafe { reclaim_lane(old_lane, &[]) };
}

unsafe fn mark_kept_descendants(tbl: *mut AlmTable, keeps: &[*mut AlmTable]) {
    let raw = unsafe { tbl.cast::<RawAlmTable>().read() };
    if !header_is_sane(raw.esize, raw.len, raw.mode) {
        return;
    }
    let tbl = unsafe { &*tbl };
    if tbl.contains_tables == 0 {
        return;
    }
    let visit = |lane: u64| {
        let Some(child) = (unsafe { lane_child(lane) }) else {
            return;
        };
        if keeps.contains(&child) {
            unsafe { mark_detached(child) };
        } else {
            unsafe { mark_kept_descendants(child, keeps) };
        }
    };
    if tbl.mode == TableMode::Dense && !tbl.data.is_null() {
        let lanes = unsafe { std::slice::from_raw_parts(tbl.data.cast::<u64>(), tbl.cap as usize) };
        for &lane in lanes {
            visit(lane);
        }
    }
    if !tbl.sparse_map.is_null() {
        for &lane in unsafe { (&*tbl.sparse_map).values() } {
            visit(lane);
        }
    }
}

unsafe fn mark_detached(child: *mut AlmTable) {
    unsafe { (*child).detached = 1 };
}

pub(crate) fn valid_slot_addr(addr: usize) -> bool {
    #[cfg(all(target_pointer_width = "64", target_arch = "x86_64"))]
    let (raw, is_user_space) = (addr, addr < (1usize << 56));
    #[cfg(all(target_pointer_width = "64", target_arch = "aarch64"))]
    let (raw, is_user_space) = (addr & 0x00FF_FFFF_FFFF_FFFF, (addr & (1usize << 55)) == 0);
    #[cfg(all(
        target_pointer_width = "64",
        not(any(target_arch = "x86_64", target_arch = "aarch64"))
    ))]
    let (raw, is_user_space) = (addr, (addr as isize) >= 0);
    #[cfg(not(target_pointer_width = "64"))]
    let (raw, is_user_space) = (addr, true);

    #[cfg(miri)]
    {
        raw >= 0x1000 && is_user_space && (raw & 7) == 0
    }
    #[cfg(not(miri))]
    {
        raw > 0x0100_0000 && is_user_space && (raw & 7) == 0
    }
}

unsafe fn set_skey_core<C: CellRepr>(
    t: *mut AlmTable,
    key: i64,
    cell: C,
    ownership: CellOwnership,
    keeps: &[*mut AlmTable],
) {
    debug_assert!(is_str_key(key), "skey store outside the reserved range");
    let tbl = unsafe { &mut *t };
    if let Some(old) = tbl.string_keys_mut().insert(key, cell.to_lane())
        && ownership == CellOwnership::OwnedRow
    {
        unsafe { reclaim_displaced_child::<C>(tbl, C::from_lane(old), cell, keeps) };
    }
}

pub(crate) unsafe fn get_core<C: CellRepr>(t: *mut AlmTable, index: i64) -> C {
    let tbl = unsafe { &mut *t };

    if is_str_key(index) {
        return C::from_lane(0);
    }

    if tbl.mode == TableMode::Sparse {
        return match tbl.sparse_entries().and_then(|m| m.get(&index)) {
            Some(&lane) => C::from_lane(lane),
            None => C::from_lane(0),
        };
    }

    // The contiguous-write law (runtime.md §2): every cell in
    // `[0, len)` is written, so the span predicate IS presence — it is
    // consulted BEFORE the overflow map, because a parked key below
    // `len` is stale by construction (the fast lane's raw stores cover
    // parked keys without evicting; the span cell is the newer value).
    if index >= 0 && index < tbl.len {
        let ptr = unsafe { tbl.data.add(index as usize * C::ESIZE) };
        return unsafe { C::load_span(ptr) };
    }
    if let Some(&lane) = tbl.dense_overflow().and_then(|m| m.get(&index)) {
        return C::from_lane(lane);
    }
    C::from_lane(0)
}

// Tier 3a (nil-presence-design §2, the typed-consumer row): the guarded
// load. Verbatim get_core with every miss swapped for the fatal — the
// trap fires EXACTLY where the get would have rendered a zero, so it
// can never fire on a cell the old read would have loaded (no false
// traps, by construction). The wording is the consumer family's own,
// in the runtime's user-death family (alm runtime error:): NIL_ARITH
// for the arithmetic and unary faces (Card 16/18), NIL_STORE for the
// store face (Card 19 — the store would LAND the zero the read
// zero-fills, poisoning the destination). What stays outside the
// trap's universe — documented, not accidental: the null-table zero
// (this entry inherits the macro's null->0, matching get_core). The
// interior dense gap LEFT the trap's universe with the contiguous-
// write law (runtime.md §2): a jump write parks instead of advancing
// `len`, so `[0, len)` is fully written and the span predicate is
// presence-exact — the trap's miss set is exactly the get's miss set,
// both faces of one law. The growth tail and the reserve hole left
// this residual with Card 28's cap/span_len split (runtime.md §4):
// `len` is the written extent, so reads past it die HERE — the tail
// now traps exactly like an out-of-span read. The off-by-one class —
// the loop that reads past the end — is exactly `index >= tbl.len` and
// dies here. The trap's faces are unboxed only — Card 19's router —
// and Card 25's nil-tag check rides the Any face's probe diamond,
// never this trap.
pub(crate) unsafe fn get_trap_core<C: CellRepr>(
    t: *mut AlmTable,
    index: i64,
    nil_msg: &'static str,
) -> C {
    let tbl = unsafe { &mut *t };

    if is_str_key(index) {
        alm_fatal!("{}", nil_msg);
    }

    if tbl.mode == TableMode::Sparse {
        return match tbl.sparse_entries().and_then(|m| m.get(&index)) {
            Some(&lane) => C::from_lane(lane),
            None => alm_fatal!("{}", nil_msg),
        };
    }

    // Span first, mirroring get_core: `[0, len)` is fully written under
    // the contiguous-write law, and a parked key below `len` is stale.
    if index >= 0 && index < tbl.len {
        let ptr = unsafe { tbl.data.add(index as usize * C::ESIZE) };
        return unsafe { C::load_span(ptr) };
    }
    if let Some(&lane) = tbl.dense_overflow().and_then(|m| m.get(&index)) {
        return C::from_lane(lane);
    }
    alm_fatal!("{}", nil_msg)
}

unsafe fn get_skey_core<C: CellRepr>(t: *mut AlmTable, key: i64) -> C {
    debug_assert!(is_str_key(key), "skey read outside the reserved range");
    let tbl = unsafe { &mut *t };
    if let Some(&lane) = tbl.string_keys().and_then(|m| m.get(&key)) {
        return C::from_lane(lane);
    }
    C::from_lane(0)
}
