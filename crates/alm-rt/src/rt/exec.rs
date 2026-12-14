use std::ffi::c_void;
#[cfg(not(miri))]
use std::ptr;
use std::sync::atomic::Ordering;

use super::any::{any_of_word, cstr_bytes};
use super::*;

#[cfg_attr(miri, allow(dead_code))]
unsafe extern "C" {
    pub(crate) fn alm_async_str_intern(s: *const u8, len: usize) -> *const u8;
    pub(crate) fn alm_async_bigint_intern(v: i64) -> *const i64;
    pub(crate) fn alm_async_str_register(strtab: *mut *const u8, n: usize);
    pub(crate) fn alm_async_exec_register(name: *const i8, flags: u32) -> i32;
    pub(crate) fn alm_async_exec_census_set(id: i32, live: i64, total: i64);
    pub(crate) fn alm_async_exec_state_set(id: i32, state: u32);
    pub(crate) fn alm_async_exec_count() -> i32;
    pub(crate) fn alm_async_slot_create(lib: *mut c_void) -> i32;
    pub(crate) fn alm_async_slot_send(id: i32, in_kind: u32, a: u64, b: u64, c: u64);
    pub(crate) fn alm_async_slot_start(id: i32) -> i32;
    pub(crate) fn alm_async_slot_pull(id: i32, done: *mut i32) -> i64;
    pub(crate) fn alm_async_slot_yield(value: u64) -> i64;
    pub(crate) fn alm_async_slot_status(id: i32) -> u32;
    pub(crate) fn alm_async_slot_join(id: i32);
    fn dladdr(addr: *const c_void, info: *mut DlInfo) -> i32;
}

#[repr(C)]
#[cfg_attr(miri, allow(dead_code))]
struct DlInfo {
    dli_fname: *const i8,
    dli_fbase: *mut c_void,
    dli_sname: *const i8,
    dli_saddr: *mut c_void,
}

#[cfg_attr(miri, allow(dead_code))]
static MODULE_MARK: u8 = 0;

#[inline]
pub(crate) fn current_exec_id() -> i32 {
    EXEC_ID.get().copied().unwrap_or(EXEC_UNREGISTERED)
}

pub(crate) fn exec_id() -> i32 {
    *EXEC_ID.get_or_init(|| unsafe { register_now() })
}

#[cfg(miri)]
pub(crate) unsafe fn register_now() -> i32 {
    0
}

#[cfg(not(miri))]
pub(crate) unsafe fn register_now() -> i32 {
    let mut info: DlInfo = std::mem::zeroed();
    let name: Vec<u8> = if unsafe { dladdr(ptr::addr_of!(MODULE_MARK).cast::<c_void>(), &mut info) }
        != 0
        && !info.dli_fname.is_null()
    {
        let full = unsafe { cstr_bytes(info.dli_fname.cast()) };
        match full.iter().rposition(|&b| b == b'/') {
            Some(at) => full[at + 1..].to_vec(),
            None => full.to_vec(),
        }
    } else {
        b"alm".to_vec()
    };
    let mut nul = name;
    nul.push(0);
    let flags: u32 = if IS_EXE.load(Ordering::Relaxed) {
        0x1
    } else {
        0x2
    };
    unsafe { alm_async_exec_register(nul.as_ptr().cast(), flags) }
}

pub(crate) unsafe fn mirror_census(id: i32) {
    #[cfg(miri)]
    {
        let _ = id;
    }
    #[cfg(not(miri))]
    if id >= 0 {
        unsafe {
            alm_async_exec_census_set(
                id,
                ALLOC_COUNT.load(Ordering::Relaxed) as i64,
                TOTAL_COUNT.load(Ordering::Relaxed) as i64,
            )
        };
    }
}

pub(crate) unsafe extern "C" fn alm_leak_check() {
    let leaked = ALLOC_COUNT.load(Ordering::Relaxed);
    if leaked > 0 {
        eprintln!("alm leak error: {leaked} allocation(s) leaked at exit");
    }
}

unsafe fn set_word(t: *mut AlmTable, i: i64, w: &[u8], kind: i32) -> Result<(), ()> {
    match kind {
        ALM_ARG_INT => {
            let v: i64 = String::from_utf8_lossy(w).parse().map_err(|_| ())?;
            unsafe { alm_tbl_set(t, i, (&v as *const i64).cast()) };
        }
        ALM_ARG_FLOAT => {
            let v: f64 = String::from_utf8_lossy(w).parse().map_err(|_| ())?;
            unsafe { alm_tbl_set(t, i, (&v as *const f64).cast()) };
        }
        ALM_ARG_BOOL => {
            let v = match w {
                b"true" => 1u8,
                b"false" => 0u8,
                _ => return Err(()),
            };
            unsafe { alm_tbl_set(t, i, (&v as *const u8).cast()) };
        }
        ALM_ARG_STRING => {
            let p = unsafe { alm_str_intern(w.as_ptr(), w.len()) };
            unsafe { alm_tbl_set(t, i, (&p as *const *const u8).cast()) };
        }
        ALM_ARG_ANY => {
            let v = unsafe { any_of_word(w) };
            unsafe { alm_tbl_set_any(t, i, v as i64) };
        }
        _ => return Err(()),
    }
    Ok(())
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_exec_main(
    argc: i32,
    argv: *const *const u8,
    kind: i32,
    exec: unsafe extern "C" fn(*mut AlmTable) -> *mut AlmTable,
) -> i32 {
    IS_EXE.store(true, Ordering::Relaxed);
    let id = exec_id();
    let rc = unsafe { exec_main_inner(argc, argv, kind, exec) };
    if id >= 0 {
        unsafe { alm_async_exec_state_set(id, 3) };
    }
    rc
}

unsafe fn exec_main_inner(
    argc: i32,
    argv: *const *const u8,
    kind: i32,
    exec: unsafe extern "C" fn(*mut AlmTable) -> *mut AlmTable,
) -> i32 {
    if kind == ALM_ARG_NONE {
        let result = unsafe { exec(std::ptr::null_mut()) };
        unsafe { alm_tbl_free(result) };
        return 0;
    }
    let mut words: Vec<&[u8]> = Vec::new();
    if !argv.is_null() {
        for i in 1..(argc.max(0) as usize) {
            let p = unsafe { *argv.add(i) };
            if !p.is_null() {
                words.push(unsafe { cstr_bytes(p) });
            }
        }
    }
    let esize = arg_kind_esize(kind);
    let args = unsafe { alm_tbl_new(esize, ((kind as u8) & 0x07) << 1) };
    for (i, w) in words.iter().enumerate() {
        if unsafe { set_word(args, i as i64, w, kind) }.is_err() {
            eprintln!(
                "alm error: boundary args must be {}, got '{}' — the arg table is {}",
                arg_kind_words(kind),
                String::from_utf8_lossy(w),
                arg_kind_table(kind),
            );
            unsafe { alm_tbl_free(args) };
            return 1;
        }
    }
    let result = unsafe { exec(args) };
    unsafe {
        if result != args {
            alm_tbl_free(args);
        }
        alm_tbl_free(result);
    }
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn sys_alloc_count() -> i64 {
    ALLOC_COUNT.load(Ordering::Relaxed) as i64
}

#[unsafe(no_mangle)]
pub extern "C" fn sys_exec_count() -> i64 {
    unsafe { alm_async_exec_count() as i64 }
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_rt_exec_id() -> i32 {
    current_exec_id()
}
