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
            Box::into_raw(Box::new(TableSide::with_map(HashMap::new()))).cast::<HashMap<i64, u64>>()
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

macro_rules! refuse_released_row {
    ($t:expr, $what:literal) => {
        if unsafe { (*$t).esize } == FREE_POISON_ESIZE {
            alm_fatal!(
                concat!(
                    "alm fatal: ",
                    $what,
                    " on a released row {:p} — its owner freed it before this use"
                ),
                $t
            );
        }
    };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_border_set(tbl: *mut AlmTable, n: i64) {
    if tbl.is_null() {
        return;
    }
    refuse_released_row!(tbl, "border stamp");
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
    refuse_released_row!(t, "length read");
    unsafe { (*t).border }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_has(t: *const AlmTable, key: i64) -> i64 {
    if t.is_null() {
        return 0;
    }
    refuse_released_row!(t, "presence test");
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
    if park_bit_set(tbl.sparse_map.cast::<TableSide>(), key) {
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
    ($t:expr, $lane:ident ($($args:expr),* $(,)?), $op:literal, $surface:literal) => {
        match unsafe { (&*$t).esize } {
            1 => unsafe { $lane::<u8>($($args),*) },
            8 => unsafe { $lane::<u64>($($args),*) },
            FREE_POISON_ESIZE => alm_fatal!(concat!(
                "alm fatal: ",
                $op,
                " through a released row — its housing was already overwritten"
            )),
            other => alm_fatal!(
                concat!("alm runtime error: AlmTable esize {} ", $surface),
                other
            ),
        }
    };
}

macro_rules! esize_register_lane {
    ($t:expr, $op:literal, $body:expr) => {
        match unsafe { (&*$t).esize } {
            8 => {
                if unsafe { (&*$t).elem_kind } != ALM_ARG_ANY as u8 {
                    alm_fatal!(
                        "alm runtime error: AlmTable elem_kind {} has no register cell face — \
                         the _any register ABI demands an any row",
                        unsafe { (&*$t).elem_kind }
                    );
                }
                $body
            }
            FREE_POISON_ESIZE => alm_fatal!(concat!(
                "alm fatal: ",
                $op,
                " through a released row — its housing was already overwritten"
            )),
            other => alm_fatal!(
                "alm runtime error: AlmTable esize {} has no register cell face",
                other
            ),
        }
    };
}

macro_rules! esize_skey_register_lane {
    ($t:expr, $op:literal, $body:expr) => {
        match unsafe { (&*$t).esize } {
            8 => {
                let kind = unsafe { (&*$t).elem_kind };
                if kind != ALM_ARG_ANY as u8 && kind != ALM_ELEM_RECORD {
                    alm_fatal!(
                        "alm runtime error: AlmTable elem_kind {} has no skey register cell face — \
                         the _any_skey register ABI demands an any or record row",
                        kind
                    );
                }
                $body
            }
            FREE_POISON_ESIZE => alm_fatal!(concat!(
                "alm fatal: ",
                $op,
                " through a released row — its housing was already overwritten"
            )),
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
        skey_reg_stores: [ $( $(#[$ks_meta:meta])* $ks_fn:ident => $ks_core:ident ($($ks_extra:expr),*) ),* $(,)? ],
        skey_reg_loads:  [ $( $(#[$kl_meta:meta])* $kl_fn:ident => $kl_core:ident ),* $(,)? ],
    ) => {
        $(
            $(#[$s_meta])*
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $s_fn(t: *mut AlmTable, key: i64, val: *const u8) {
                refuse_null_table!(t);
                unsafe fn lane<C: CellRepr>(t: *mut AlmTable, key: i64, val: *const u8) {
                    unsafe { $s_core::<C>(t, key, C::load_slot(val) $(, $s_extra)*, &[]) }
                }
                esize_dispatch!(t, lane(t, key, val), "store", "has no cell repr");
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
                    let cell = unsafe { $l_core::<C>(t, key $(, $l_extra)*) };
                    debug_assert_eq!(
                        esize,
                        C::ESIZE,
                        "{} caller esize mismatch against AlmTable header",
                        stringify!($l_fn)
                    );
                    unsafe { C::store_dst(cell, dst) };
                }
                esize_dispatch!(t, lane(t, key, dst, esize), "load", "has no cell repr");
            }
        )*
        $(
            $(#[$rs_meta])*
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $rs_fn(t: *mut AlmTable, key: i64, val: i64) {
                refuse_null_table!(t);
                esize_register_lane!(
                    t,
                    "store",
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
                esize_register_lane!(t, "load", unsafe { $rl_core::<u64>(t, key) as i64 })
            }
        )*
        $(
            $(#[$ks_meta])*
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $ks_fn(t: *mut AlmTable, key: i64, val: i64) {
                refuse_null_table!(t);
                esize_skey_register_lane!(
                    t,
                    "store",
                    unsafe { $ks_core::<u64>(t, key, val as u64 $(, $ks_extra)*, &[]) }
                );
            }
        )*
        $(
            $(#[$kl_meta])*
            #[unsafe(no_mangle)]
            pub unsafe extern "C" fn $kl_fn(t: *mut AlmTable, key: i64) -> i64 {
                if t.is_null() {
                    return 0;
                }
                esize_skey_register_lane!(t, "load", unsafe { $kl_core::<u64>(t, key) as i64 })
            }
        )*
    };
}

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
        alm_tbl_get_trap_skey => get_skey_trap_core(NIL_ARITH),
        alm_tbl_get_trap_store_skey => get_skey_trap_core(NIL_STORE),
    ],
    reg_stores: [
        alm_tbl_set_any => set_core(CellOwnership::BorrowedHandle),
    ],
    reg_loads: [
        alm_tbl_get_any => get_core,
    ],
    skey_reg_stores: [
        alm_tbl_set_any_skey => set_skey_core(CellOwnership::BorrowedHandle),
    ],
    skey_reg_loads: [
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
        esize_dispatch!(
            t,
            skey_lane(t, key, val, keeps),
            "store",
            "has no cell repr"
        );
    } else {
        unsafe fn lane<C: CellRepr>(
            t: *mut AlmTable,
            key: i64,
            val: *const u8,
            keeps: &[*mut AlmTable],
        ) {
            unsafe { set_core::<C>(t, key, C::load_slot(val), CellOwnership::OwnedRow, keeps) }
        }
        esize_dispatch!(t, lane(t, key, val, keeps), "store", "has no cell repr");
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

    if tbl.mode == TableMode::Sparse || index < 0 || index > tbl.len {
        if index >= 0 {
            stamp_border(tbl, index);
        }
        if tbl.mode == TableMode::Dense
            && ownership == CellOwnership::BorrowedHandle
            && park_is_resident(tbl, index)
            && unsafe { park_in_span::<C>(tbl, index, cell) }
        {
            return;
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
        if ownership == CellOwnership::OwnedRow {
            unsafe { clear_detached_on_house::<C>(ownership, cell) };
        }
        return;
    }

    stamp_border(tbl, index);
    unsafe { span_grow(tbl, index.wrapping_add(1)) };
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
    if tbl.side().is_some() {
        if tbl.side().is_some_and(|side| !side.park.is_empty()) {
            let side = tbl.side_mut();
            let w = (index as u64 >> 6) as usize;
            if w < side.park.len() {
                side.park[w] &= !(1u64 << ((index & 63) as u32));
            }
        }
        if tbl.side().is_some_and(|side| !side.map.is_empty()) {
            let parked = tbl.dense_overflow_mut().remove(&index);
            if ownership == CellOwnership::OwnedRow
                && let Some(parked) = parked
            {
                unsafe { reclaim_displaced_child::<C>(tbl, C::from_lane(parked), cell, keeps) };
            }
        }
        if appended {
            unsafe { drain_parked_run::<C>(tbl) };
            lift_border_after_drain(tbl);
        }
    }
    if ownership == CellOwnership::OwnedRow {
        // the incoming row is housed now: drop a stale detached mark
        // AFTER every reclaim in the path (a self-promotion store can
        // mark the incoming row as a kept descendant of the displaced
        // one — the clear must win)
        unsafe { clear_detached_on_house::<C>(ownership, cell) };
    }
}

unsafe fn drain_parked_run<C: CellRepr>(tbl: &mut AlmTable) {
    debug_assert!(matches!(tbl.mode, TableMode::Dense));
    let side: *mut TableSide = tbl.sparse_map.cast();
    if side.is_null() {
        return;
    }
    let park: *mut Vec<u64> = unsafe { std::ptr::addr_of_mut!((*side).park) };
    let mut len = tbl.len;
    loop {
        if unsafe { !(*park).is_empty() } {
            let (bits, words) = unsafe { ((*park).as_mut_ptr(), (*park).len()) };
            loop {
                let w = (len as u64 >> 6) as usize;
                if w >= words {
                    break;
                }
                let offset = (len & 63) as u32;
                let run = (unsafe { bits.add(w).read() } >> offset).trailing_ones();
                if run == 0 {
                    break;
                }
                let next = len + i64::from(run);
                unsafe { span_grow(tbl, next) };
                let run_mask = if run == 64 {
                    !0u64
                } else {
                    ((1u64 << run) - 1) << offset
                };
                unsafe { bits.add(w).write(bits.add(w).read() & !run_mask) };
                len = next;
                tbl.len = next;
            }
        }
        let Some(next) = len.checked_add(1) else {
            break;
        };
        let Some(lane) = (unsafe { (*side).map.remove(&len) }) else {
            break;
        };
        unsafe { span_grow(tbl, next) };
        let ptr = unsafe { tbl.data.add(len as usize * C::ESIZE) };
        unsafe { C::store_span(ptr, C::from_lane(lane)) };
        len = next;
        tbl.len = next;
    }
}

const SPAN_PARK_FLOOR: i64 = 1024;

#[inline]
fn park_is_resident(tbl: &AlmTable, index: i64) -> bool {
    index >= 0
        && index
            .checked_add(1)
            .is_some_and(|want| want <= tbl.cap.saturating_mul(2).max(SPAN_PARK_FLOOR))
}

#[inline]
fn park_bit_set(side: *mut TableSide, index: i64) -> bool {
    if side.is_null() {
        return false;
    }
    let park: *mut Vec<u64> = unsafe { std::ptr::addr_of_mut!((*side).park) };
    let w = (index as u64 >> 6) as usize;
    unsafe { w < (*park).len() && ((*park).as_ptr().add(w).read() >> (index & 63)) & 1 != 0 }
}

unsafe fn park_in_span<C: CellRepr>(tbl: &mut AlmTable, index: i64, cell: C) -> bool {
    let Some(want) = index.checked_add(1) else {
        return false;
    };
    if unsafe { span_try_grow(tbl, want).is_err() } {
        return false;
    }
    let data = tbl.data;
    let side = tbl.side_mut();
    let w = (index as u64 >> 6) as usize;
    if w >= side.park.len() {
        let words = (w + 1).max(side.park.len().saturating_mul(2)).max(8);
        side.park.resize(words, 0);
    }
    if !side.map.is_empty() {
        side.map.remove(&index);
    }
    side.park[w] |= 1u64 << ((index & 63) as u32);
    unsafe { C::store_span(data.add(index as usize * C::ESIZE), cell) };
    true
}

fn lift_border_after_drain(tbl: &mut AlmTable) {
    let target = match tbl.len_policy {
        LenPolicy::RunBase0 => tbl.len.saturating_sub(1),
        LenPolicy::RunBase1 => tbl.len,
        LenPolicy::Reserve => return,
    };
    if tbl.border < target {
        tbl.border = target;
    }
}

pub(crate) unsafe fn lane_child(lane: u64) -> Option<*mut AlmTable> {
    let child = ptr::with_exposed_provenance_mut::<AlmTable>(lane as usize);
    valid_slot_addr(child as usize).then_some(child)
}

pub(crate) unsafe fn reclaim_lane(lane: u64, keeps: &[*mut AlmTable]) {
    if let Some(child) = unsafe { lane_child(lane) } {
        // a kept child spared by a housing free must carry the detached
        // bit: its housing died under it, so its borrower's later
        // free_detached is the only death left. free_tbl's own
        // keeps.contains guard spared it SILENTLY (the m6 leak genus —
        // the flag stayed 0 and every later free_detached returned
        // inertly). Check BEFORE any deref: the pointer compare is all
        // that runs until the header read proves the child live.
        if keeps.contains(&child) {
            let raw = unsafe { child.cast::<RawAlmTable>().read() };
            if header_is_sane(raw.esize, raw.len, raw.mode) {
                unsafe { mark_detached(child) };
            }
            return;
        }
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

/// a housing store takes ownership of the incoming row: a row a
/// detached-release plan marked (`detached == 1`) that then re-enters a
/// container must drop the flag, or its next borrower-death
/// free_detached frees a row the housing parent still owns (the
/// return-spared re-house face — the same mechanism banked Probe C
/// exercises). Borrowed handles park nothing they own, so only the
/// OwnedRow lane clears.
unsafe fn clear_detached_on_house<C: CellRepr>(ownership: CellOwnership, cell: C) {
    if ownership != CellOwnership::OwnedRow || C::ESIZE != 8 {
        return;
    }
    let Some(child) = (unsafe { lane_child(cell.to_lane()) }) else {
        return;
    };
    let raw = unsafe { child.cast::<RawAlmTable>().read() };
    if header_is_sane(raw.esize, raw.len, raw.mode) {
        unsafe { (*child).detached = 0 };
    }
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
    let old = tbl.string_keys_mut().insert(key, cell.to_lane());
    if let Some(old) = old
        && ownership == CellOwnership::OwnedRow
    {
        unsafe { reclaim_displaced_child::<C>(tbl, C::from_lane(old), cell, keeps) };
    }
    if ownership == CellOwnership::OwnedRow {
        unsafe { clear_detached_on_house::<C>(ownership, cell) };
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

    if index >= 0 && index < tbl.len {
        let ptr = unsafe { tbl.data.add(index as usize * C::ESIZE) };
        return unsafe { C::load_span(ptr) };
    }
    if park_bit_set(tbl.sparse_map.cast::<TableSide>(), index) {
        let ptr = unsafe { tbl.data.add(index as usize * C::ESIZE) };
        return unsafe { C::load_span(ptr) };
    }
    if let Some(&lane) = tbl.dense_overflow().and_then(|m| m.get(&index)) {
        return C::from_lane(lane);
    }
    C::from_lane(0)
}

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

    if index >= 0 && index < tbl.len {
        let ptr = unsafe { tbl.data.add(index as usize * C::ESIZE) };
        return unsafe { C::load_span(ptr) };
    }
    if park_bit_set(tbl.sparse_map.cast::<TableSide>(), index) {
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

unsafe fn get_skey_trap_core<C: CellRepr>(t: *mut AlmTable, key: i64, nil_msg: &'static str) -> C {
    debug_assert!(is_str_key(key), "skey trap read outside the reserved range");
    let tbl = unsafe { &mut *t };
    if let Some(&lane) = tbl.string_keys().and_then(|m| m.get(&key)) {
        return C::from_lane(lane);
    }
    alm_fatal!("{}", nil_msg)
}
