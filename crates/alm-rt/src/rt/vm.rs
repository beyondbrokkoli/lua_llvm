use std::alloc::{Layout, alloc_zeroed, dealloc, realloc};
use std::ffi::c_void;
use std::ptr;
use std::sync::OnceLock;
use std::sync::atomic::Ordering;

use super::*;

fn bytes_of(len: i64, esize: usize) -> Option<usize> {
    usize::try_from(len).ok().and_then(|l| l.checked_mul(esize))
}

fn elem_layout(len: i64, esize: usize) -> Layout {
    let bytes = bytes_of(len, esize).unwrap_or_else(|| abort_alloc(usize::MAX));
    Layout::from_size_align(bytes, span_align(esize)).unwrap_or_else(|_| abort_alloc(bytes))
}

pub(crate) const fn span_align(_esize: usize) -> usize {
    // NaN64: every cell is 8-wide — the esize-16 special case died with
    // the u128 CellRepr (design §6.3.2). The parameter stays so call
    // sites read unchanged.
    u64::ALIGN
}

#[cold]
#[inline(never)]
fn abort_alloc(bytes: usize) -> ! {
    alm_fatal!("alm: table allocation of {bytes} bytes failed")
}

// The [grow] lines are Card 26's receipt (the growth-tail probe
// exact_grow_probe.lua named by D1 Q4 — the measured receipt in
// growth-tail-design.md (retired off-repo 12-11), the ratified decision
// runtime.md §4): one line per growth, the path named so
// the realloc count is a grep — the O(N²) churn claim is counted, not
// reasoned. ALM_DBG-gated (the Card 27 visibility lane), zero behavior
// change when the env is off; grow_vm and graduate are reached only
// from here, so these four sites are the growth universe.
// Card 28 (runtime.md §4): span_grow owns `cap` — the allocated
// capacity in elements, amortized max(want, cap*2, 8) — and no longer
// touches `len` (the written dense extent, set_core's to maintain).
// The lines report cap.
pub(crate) unsafe fn span_grow(tbl: &mut AlmTable, want: i64) {
    if want < 0 || want <= tbl.cap {
        return;
    }
    let new_cap = want.max(tbl.cap.wrapping_mul(2)).max(8);
    let new_bytes = bytes_of(new_cap, tbl.esize).unwrap_or_else(|| abort_alloc(usize::MAX));
    if tbl.reserve != 0 {
        alm_dbgln!(
            "[grow] tbl {tbl:p} grow_vm want {want} cap {} new {new_cap}",
            tbl.cap
        );
        unsafe { grow_vm(tbl, new_bytes) };
        tbl.cap = new_cap;
        return;
    }
    if new_bytes >= GRADUATE_AT && vm_enabled() {
        alm_dbgln!(
            "[grow] tbl {tbl:p} graduate want {want} cap {} new {new_cap}",
            tbl.cap
        );
        unsafe { graduate(tbl, new_bytes) };
        tbl.cap = new_cap;
        return;
    }
    let new = elem_layout(new_cap, tbl.esize);
    let buf = if tbl.data.is_null() {
        alm_dbgln!(
            "[grow] tbl {tbl:p} alloc_zeroed want {want} cap {} new {new_cap}",
            tbl.cap
        );
        unsafe { alloc_zeroed(new) }
    } else {
        alm_dbgln!(
            "[grow] tbl {tbl:p} realloc want {want} cap {} new {new_cap}",
            tbl.cap
        );
        let old = elem_layout(tbl.cap, tbl.esize);
        let grown = unsafe { realloc(tbl.data.cast(), old, new.size()) };

        if grown.is_null() {
            abort_alloc(new.size());
        }

        unsafe {
            grown
                .byte_offset((tbl.cap * tbl.esize as i64) as isize)
                .write_bytes(0, (new_cap - tbl.cap) as usize * tbl.esize);
        }
        grown
    };
    tbl.data = buf;
    tbl.cap = new_cap;
}

const GRADUATE_AT: usize = 1 << 20;
const RESERVE_FLOOR: usize = 1 << 26;
const PAGE: usize = 4096;

const PROT_NONE: i32 = 0x0;
const PROT_READ: i32 = 0x1;
const PROT_WRITE: i32 = 0x2;
const MAP_PRIVATE: i32 = 0x02;
const MAP_ANONYMOUS: i32 = 0x20;
const MAP_NORESERVE: i32 = 0x4000;
const MREMAP_MAYMOVE: i32 = 1;

unsafe extern "C" {
    fn mmap(addr: *mut c_void, len: usize, prot: i32, flags: i32, fd: i32, off: i64)
    -> *mut c_void;
    fn mprotect(addr: *mut c_void, len: usize, prot: i32) -> i32;
    fn munmap(addr: *mut c_void, len: usize) -> i32;
    fn mremap(addr: *mut c_void, old_len: usize, new_len: usize, flags: i32, ...) -> *mut c_void;
    pub(crate) fn atexit(cb: unsafe extern "C" fn()) -> i32;
}

fn reserve_for(bytes: usize) -> usize {
    bytes
        .max(RESERVE_FLOOR)
        .checked_next_power_of_two()
        .unwrap_or_else(|| abort_alloc(usize::MAX))
}

fn is_map_failed(p: *mut c_void) -> bool {
    p.addr() == usize::MAX
}

fn round_up_page(n: usize) -> usize {
    (n + PAGE - 1) & !(PAGE - 1)
}

fn vm_enabled() -> bool {
    static STATE: OnceLock<bool> = OnceLock::new();
    *STATE.get_or_init(|| !std::env::var_os("ALM_VM").is_some_and(|v| v == "off" || v == "0"))
}

unsafe fn graduate(tbl: &mut AlmTable, new_bytes: usize) {
    let reserve = reserve_for(new_bytes);
    let vm = unsafe {
        mmap(
            ptr::null_mut(),
            reserve,
            PROT_NONE,
            MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE,
            -1,
            0,
        )
    };
    if is_map_failed(vm) {
        abort_alloc(reserve);
    }
    let commit = round_up_page(new_bytes);
    if unsafe { mprotect(vm, commit, PROT_READ | PROT_WRITE) } != 0 {
        unsafe { munmap(vm, reserve) };
        abort_alloc(commit);
    }
    if !tbl.data.is_null() {
        unsafe {
            ptr::copy_nonoverlapping(
                tbl.data,
                vm.cast::<u8>(),
                elem_layout(tbl.cap, tbl.esize).size(),
            );
            dealloc(tbl.data, elem_layout(tbl.cap, tbl.esize));
        }
    }
    tbl.data = vm.cast::<u8>();
    tbl.reserve = reserve;
}

unsafe fn grow_vm(tbl: &mut AlmTable, new_bytes: usize) {
    if new_bytes > tbl.reserve {
        let new_reserve = reserve_for(new_bytes);
        let moved = unsafe { mremap(tbl.data.cast(), tbl.reserve, new_reserve, MREMAP_MAYMOVE) };
        if is_map_failed(moved) {
            abort_alloc(new_reserve);
        }
        tbl.data = moved.cast::<u8>();
        tbl.reserve = new_reserve;
    }
    let commit = round_up_page(new_bytes);
    if unsafe { mprotect(tbl.data.cast(), commit, PROT_READ | PROT_WRITE) } != 0 {
        abort_alloc(commit);
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_free(t: *mut AlmTable) {
    unsafe { free_tbl(t, &[]) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_free_except(t: *mut AlmTable, keep: *mut AlmTable) {
    unsafe { free_tbl(t, &[keep]) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_tbl_free_except_n(
    t: *mut AlmTable,
    keeps: *const *mut AlmTable,
    n: usize,
) {
    if keeps.is_null() {
        unsafe { free_tbl(t, &[]) };
        return;
    }
    let slice = unsafe { std::slice::from_raw_parts(keeps, n) };
    unsafe { free_tbl(t, slice) };
}

pub(crate) const FREE_POISON_ESIZE: usize = 0xDEAD_F8EE_DEAD_F8EE;

pub(crate) fn header_is_sane(esize: usize, len: i64, mode: u8) -> bool {
    // NaN64: esize lives in {1, 8} — the 16 arm died with the u128 lane.
    // Listed twice in the design's inventory on purpose (§6.3.5): it is
    // the easy-to-miss one.
    esize != FREE_POISON_ESIZE && matches!(esize, 1 | 8) && mode <= 1 && len >= 0
}

unsafe fn validate_header_before_free(t: *mut AlmTable, prev_allocs: usize) {
    let raw = unsafe { t.cast::<RawAlmTable>().read() };

    if raw.esize == FREE_POISON_ESIZE {
        alm_fatal!(
            "alm fatal: DOUBLE FREE of AlmTable header {:p} \
             (tcache next/data={:p}, tcache_key/len=0x{:016x} [{}], prev_alloc_count={})",
            t,
            raw.data,
            raw.len as u64,
            raw.len,
            prev_allocs
        );
    }

    let valid_elem_kind = raw.elem_kind <= ALM_ELEM_UNDECIDED;
    let valid_len = bytes_of(raw.len, raw.esize).is_some();
    // Card 28: `len` is the written extent (span_len) and `cap` the
    // allocated capacity — a reserved-but-unwritten table is sane with
    // data live, cap > 0 and len == 0, and the written extent never
    // exceeds the capacity on the dense path.
    let valid_span = (raw.cap == 0 && raw.data.is_null() && raw.len == 0)
        || (raw.cap > 0 && !raw.data.is_null() && raw.len <= raw.cap)
        || raw.mode == 1;

    if prev_allocs == 0
        || !header_is_sane(raw.esize, raw.len, raw.mode)
        || !valid_elem_kind
        || !valid_len
        || !valid_span
    {
        alm_fatal!(
            "alm fatal: corrupted or already-freed AlmTable header at {:p} during free_tbl:\n  \
             prev_alloc_count = {}\n  \
             @0  data            = {:p}\n  \
             @8  len             = {} (0x{:016x})\n  \
             @16 reserve         = {} (0x{:x})\n  \
             @24 esize           = {} (0x{:x})\n  \
             @32 mode            = {}\n  \
             @33 contains_tables = {}\n  \
             @34 elem_kind       = {}\n  \
             @40 sparse_map      = {:p}\n  \
             @48 border          = {}\n  \
             @56 cap             = {}",
            t,
            prev_allocs,
            raw.data,
            raw.len,
            raw.len as u64,
            raw.reserve,
            raw.reserve,
            raw.esize,
            raw.esize,
            raw.mode,
            raw.contains_tables,
            raw.elem_kind,
            raw.sparse_map,
            raw.border,
            raw.cap,
        );
    }
}

pub(crate) unsafe fn free_tbl(t: *mut AlmTable, keeps: &[*mut AlmTable]) {
    if t.is_null() || keeps.contains(&t) {
        return;
    }
    let prev_allocs = ALLOC_COUNT.fetch_sub(1, Ordering::Relaxed);
    unsafe { mirror_census(current_exec_id()) };
    unsafe { validate_header_before_free(t, prev_allocs) };
    let mut tbl = unsafe { Box::from_raw(t) };

    let esize = tbl.esize;
    unsafe { ptr::write_volatile(&mut tbl.esize, FREE_POISON_ESIZE) };

    if tbl.contains_tables != 0 {
        if tbl.mode == TableMode::Dense && !tbl.data.is_null() {
            let lanes =
                unsafe { std::slice::from_raw_parts(tbl.data.cast::<u64>(), tbl.cap as usize) };
            for &lane in lanes {
                unsafe { reclaim_lane(lane, keeps) };
            }
        }
        if !tbl.sparse_map.is_null() {
            for &lane in unsafe { (&*tbl.sparse_map).values() } {
                unsafe { reclaim_lane(lane, keeps) };
            }
        }
    }

    if !tbl.sparse_map.is_null() {
        let _ =
            unsafe { Box::from_raw(tbl.sparse_map.cast::<std::collections::HashMap<i64, u64>>()) };
    }
    if tbl.mode != TableMode::Sparse && !tbl.data.is_null() {
        if tbl.reserve != 0 {
            unsafe { munmap(tbl.data.cast(), tbl.reserve) };
        } else {
            unsafe { dealloc(tbl.data, elem_layout(tbl.cap, esize)) };
        }
    }

    unsafe {
        ptr::write_volatile(&mut tbl.data, ptr::null_mut());
        ptr::write_volatile(&mut tbl.sparse_map, ptr::null_mut());
    }

    // S12 · the net's quarantine (D4 ruled: unbounded, under the
    // oracle's own switch). The header is poisoned above (esize =
    // FREE_POISON_ESIZE), but the Box drop at scope end hands its 64
    // bytes back to malloc, and the next table constructor revalidates
    // the chunk as its own header — a use of the released row then
    // reads or writes the *new* table silently (runtime.md §6, F1's
    // closed record: four
    // shape families, every loud fatal in the corpus one `local z =
    // {…}` away from a silent wrong answer). When the leak oracle is
    // armed, the poisoned header never returns to malloc, so no future
    // constructor can revalidate the chunk: every face checks esize
    // before it touches anything else, and a use of a released row
    // dies on every shape in F1. ALLOC_COUNT was decremented before
    // validation, so the deliberate leak is invisible to the leak
    // oracle. Cost: 80 bytes per freed table for the process life
    // (the 64-byte header in its 80-byte glibc chunk, measured at
    // Card 28 — runtime.md §4),
    // oracle mode only.
    //
    // The oracle's switch, measured: the operating leak oracle is
    // exit_report (alm_tenant.c), installed by install_exit_report on
    // the first successful alm_async_exec_register — not alm_tbl_new's
    // `id == -1` atexit(alm_leak_check), which is the
    // registration-failed path (docs/archive/cards.md, the ledger —
    // Card 2 named that line; the
    // correction is measured — an exe run registers as slot 0).
    // Armed therefore means: an exec registered on this thread at all.
    if current_exec_id() != EXEC_UNREGISTERED {
        std::mem::forget(tbl);
    }
}
