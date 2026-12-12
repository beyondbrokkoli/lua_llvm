use std::ffi::c_void;

use super::any::cstr_bytes;
use super::*;

const RTLD_NOW: i32 = 0x2;
const RTLD_LOCAL: i32 = 0x1;

unsafe extern "C" {
    fn dlopen(filename: *const i8, flags: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const i8) -> *mut c_void;
    fn dlerror() -> *const i8;
}

unsafe fn ffi_open_path(path: *const u8) -> Vec<u8> {
    let bytes = unsafe { cstr_bytes(path) };
    if bytes.contains(&b'/') {
        return Vec::new();
    }
    let mut prefixed = Vec::with_capacity(bytes.len() + 3);
    prefixed.push(b'.');
    prefixed.push(b'/');
    prefixed.extend_from_slice(bytes);
    prefixed.push(0);
    prefixed
}

unsafe fn ffi_dlsym_or_die(lib: *mut c_void, name: *const u8) -> *mut c_void {
    let sym = unsafe { dlsym(lib, name.cast()) };
    if sym.is_null() {
        let shown = if name.is_null() {
            "(null)".to_string()
        } else {
            String::from_utf8_lossy(unsafe { cstr_bytes(name) }).into_owned()
        };
        alm_fatal!("alm fatal: ffi could not find symbol '{shown}' in the loaded module");
    }
    sym
}

unsafe fn ffi_fn<F: Copy>(lib: *mut c_void, sym: *const u8, null_msg: &str) -> F {
    if lib.is_null() {
        alm_fatal!("{null_msg}");
    }
    let raw = unsafe { ffi_dlsym_or_die(lib, sym) };
    unsafe { std::mem::transmute_copy::<*mut c_void, F>(&raw) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_ffi_load(path: *const u8) -> *mut c_void {
    if path.is_null() {
        alm_fatal!("alm fatal: ffi.load called with a null path");
    }
    let prefixed = unsafe { ffi_open_path(path) };
    let direct = prefixed.is_empty();
    let handle = unsafe {
        dlopen(
            if direct {
                path.cast()
            } else {
                prefixed.as_ptr().cast()
            },
            RTLD_NOW | RTLD_LOCAL,
        )
    };
    if handle.is_null() {
        let err = unsafe {
            let e = dlerror();
            if e.is_null() {
                String::new()
            } else {
                String::from_utf8_lossy(cstr_bytes(e.cast())).into_owned()
            }
        };
        alm_fatal!(
            "alm fatal: ffi.load could not open '{}' ({err})",
            String::from_utf8_lossy(unsafe { cstr_bytes(path) }),
        );
    }
    handle
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_ffi_arg_kind(lib: *mut c_void) -> i64 {
    let f = unsafe {
        ffi_fn::<unsafe extern "C" fn() -> i32>(
            lib,
            c"alm_arg_kind".as_ptr().cast(),
            "alm fatal: ffi use of a null library handle",
        )
    };
    unsafe { f() as i64 }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_ffi_call(lib: *mut c_void, sym: *const u8, arg: *mut AlmTable) {
    let exec = unsafe {
        ffi_fn::<unsafe extern "C" fn(*mut AlmTable) -> *mut AlmTable>(
            lib,
            sym,
            "alm fatal: ffi call on a null library handle",
        )
    };
    let result = unsafe { exec(arg) };
    if result.is_null() || result == arg {
        return;
    }
    let free_fn = unsafe {
        ffi_fn::<unsafe extern "C" fn(*mut AlmTable)>(
            lib,
            c"alm_tbl_free".as_ptr().cast(),
            "alm fatal: ffi call on a null library handle",
        )
    };
    unsafe { free_fn(result) };
}
