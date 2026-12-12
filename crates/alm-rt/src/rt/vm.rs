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
    u64::ALIGN
}

#[cold]
#[inline(never)]
fn abort_alloc(bytes: usize) -> ! {
    alm_fatal!("alm: table allocation of {bytes} bytes failed")
}

pub(crate) unsafe fn span_grow(tbl: &mut AlmTable, want: i64) {
    if let Err(bytes) = unsafe { span_try_grow(tbl, want) } {
        abort_alloc(bytes);
    }
}

pub(crate) unsafe fn span_try_grow(tbl: &mut AlmTable, want: i64) -> Result<(), usize> {
    if want < 0 || want <= tbl.cap {
        return Ok(());
    }
    let new_cap = want.max(tbl.cap.wrapping_mul(2)).max(8);
    let Some(new_bytes) = bytes_of(new_cap, tbl.esize) else {
        return Err(usize::MAX);
    };
    if tbl.reserve != 0 {
        alm_dbgln!(
            "[grow] tbl {tbl:p} grow_vm want {want} cap {} new {new_cap}",
            tbl.cap
        );
        unsafe { grow_vm(tbl, new_bytes) }?;
        tbl.cap = new_cap;
        return Ok(());
    }
    if new_bytes >= GRADUATE_AT && vm_enabled() {
        alm_dbgln!(
            "[grow] tbl {tbl:p} graduate want {want} cap {} new {new_cap}",
            tbl.cap
        );
        unsafe { graduate(tbl, new_bytes) }?;
        tbl.cap = new_cap;
        return Ok(());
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
            return Err(new.size());
        }

        unsafe {
            grown
                .byte_offset((tbl.cap * tbl.esize as i64) as isize)
                .write_bytes(0, (new_cap - tbl.cap) as usize * tbl.esize);
        }
        grown
    };
    if buf.is_null() {
        return Err(new.size());
    }
    tbl.data = buf;
    tbl.cap = new_cap;
    Ok(())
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

unsafe fn graduate(tbl: &mut AlmTable, new_bytes: usize) -> Result<(), usize> {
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
        return Err(reserve);
    }
    let commit = round_up_page(new_bytes);
    if unsafe { mprotect(vm, commit, PROT_READ | PROT_WRITE) } != 0 {
        unsafe { munmap(vm, reserve) };
        return Err(commit);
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
    Ok(())
}

unsafe fn grow_vm(tbl: &mut AlmTable, new_bytes: usize) -> Result<(), usize> {
    if new_bytes > tbl.reserve {
        let new_reserve = reserve_for(new_bytes);
        let moved = unsafe { mremap(tbl.data.cast(), tbl.reserve, new_reserve, MREMAP_MAYMOVE) };
        if is_map_failed(moved) {
            return Err(new_reserve);
        }
        tbl.data = moved.cast::<u8>();
        tbl.reserve = new_reserve;
    }
    let commit = round_up_page(new_bytes);
    if unsafe { mprotect(tbl.data.cast(), commit, PROT_READ | PROT_WRITE) } != 0 {
        return Err(commit);
    }
    Ok(())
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
        let _ = unsafe { Box::from_raw(tbl.sparse_map.cast::<super::TableSide>()) };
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

    if current_exec_id() != EXEC_UNREGISTERED {
        std::mem::forget(tbl);
    }
}
