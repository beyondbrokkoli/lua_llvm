use std::ffi::c_void;
use std::ptr;

use super::*;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_async_create(lib: *mut c_void) -> i64 {
    let id = unsafe { alm_async_slot_create(lib) };
    id as i64
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_async_resume(co: i64, t: *mut AlmTable) -> i64 {
    let id = co as i32;
    if id < 0 {
        alm_fatal!(
            "alm fatal: async.resume on handle {co} — the async registry \
             was exhausted at create time (all lanes live); test \
             async.create's result before resuming"
        );
    }
    if unsafe { alm_async_slot_status(id) } == 1 && !t.is_null() {
        let esize = unsafe { (&*t).esize };
        // NaN64: the cell IS the word — no truncation. A raw Table<Int>
        // `-1` forwarded verbatim into a kind == 4 row must arrive as the
        // tagged cell, not a low-u64 remnant that decodes as a subnormal
        // Float (NaN64-design.md §6.1).
        let mut lanes = [0u64; 3];
        for (i, lane) in lanes.iter_mut().enumerate() {
            unsafe { alm_tbl_get(t, i as i64, ptr::addr_of_mut!(*lane).cast(), esize) };
        }
        // The spawn table's elem kind rides with the words: the worker
        // boxes homogeneous lanes into the callee's row and refuses a
        // tagged table into a homogeneous boundary (design §6.1).
        let in_kind = unsafe { (*t).elem_kind } as u32;
        unsafe { alm_async_slot_send(id, in_kind, lanes[0], lanes[1], lanes[2]) };
    }
    let mut done: i32 = 0;
    let value = unsafe {
        alm_async_slot_start(id);
        alm_async_slot_pull(id, &mut done)
    };
    if done != 0 {
        ALM_ASYNC_DRAIN as i64
    } else {
        value
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_async_yield(value: i64) -> i64 {
    let r = unsafe { alm_async_slot_yield(value as u64) };
    if r == -2 {
        alm_fatal!(
            "alm fatal: async.yield of {value} — the drain word \
             (0x0005000000000000, a reserved NaN64 cell) is reserved: a \
             drained lane answers it, and only a drained lane, at \
             async.resume; stream any other i64"
        );
    }
    r
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_async_status(co: i64) -> *const u8 {
    let word: &[u8] = match unsafe { alm_async_slot_status(co as i32) } {
        1 => b"suspended",
        2 => b"running",
        _ => b"dead",
    };
    unsafe { alm_str_intern(word.as_ptr(), word.len()) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_async_close(co: i64) -> i64 {
    unsafe { alm_async_slot_join(co as i32) };
    0
}
