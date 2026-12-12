use std::ptr;

use super::any::cstr_bytes;
use super::*;

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_str_len(val: *const u8) -> i64 {
    if val.is_null() {
        return 0;
    }
    unsafe { cstr_bytes(val).len() as i64 }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_str_register(ptrs: *const *const u8, n: usize) {
    unsafe { alm_async_str_register(ptrs as *mut *const u8, n) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_str_concat(l: *const u8, r: *const u8) -> *const u8 {
    let l_bytes = if l.is_null() {
        &[][..]
    } else {
        unsafe { cstr_bytes(l) }
    };
    let r_bytes = if r.is_null() {
        &[][..]
    } else {
        unsafe { cstr_bytes(r) }
    };
    let joined: Vec<u8> = [l_bytes, r_bytes].concat();
    unsafe { alm_str_intern(joined.as_ptr(), joined.len()) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_str_tonumber(s: *const u8) -> i64 {
    let bytes = if s.is_null() {
        &[][..]
    } else {
        unsafe { cstr_bytes(s) }
    };
    let parse_failure = || {
        alm_fatal!(
            "alm runtime error: tonumber is a digits-only parse — got '{}'",
            String::from_utf8_lossy(bytes)
        );
    };
    if bytes.is_empty() || !bytes.iter().all(|b| b.is_ascii_digit()) {
        parse_failure();
    }
    match std::str::from_utf8(bytes)
        .ok()
        .and_then(|t| t.parse::<i64>().ok())
    {
        Some(n) => n,
        None => parse_failure(),
    }
}

#[cfg(miri)]
unsafe fn miri_intern(s: *const u8, len: usize) -> *const u8 {
    use std::sync::Mutex;
    static POOL: Mutex<Vec<(usize, Vec<u64>)>> = Mutex::new(Vec::new());
    let bytes = unsafe { std::slice::from_raw_parts(s, len) }.to_vec();
    let mut pool = POOL.lock().unwrap();
    let at = pool.iter().position(|(elen, words)| {
        *elen == len && {
            let raw =
                unsafe { std::slice::from_raw_parts(words.as_ptr().add(1).cast::<u8>(), len) };
            raw == bytes.as_slice()
        }
    });
    let entry = if let Some(at) = at {
        &pool[at].1
    } else {
        let total_bytes = 8 + len + 1;
        let mut words = vec![0u64; total_bytes.div_ceil(8)];
        words[0] = str_key_of_bytes(&bytes) as u64;
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), words.as_mut_ptr().add(1).cast::<u8>(), len);
        }
        pool.push((len, words));
        &pool.last().unwrap().1
    };
    let ptr = unsafe { entry.as_ptr().add(1).cast::<u8>() };
    ptr.expose_provenance();
    ptr
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_str_intern(s: *const u8, len: usize) -> *const u8 {
    if len == 0 {
        return ptr::null();
    }
    #[cfg(miri)]
    {
        return unsafe { miri_intern(s, len) };
    }
    #[cfg(not(miri))]
    unsafe {
        alm_async_str_intern(s, len)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_str_key(s: *const u8) -> i64 {
    if s.is_null() {
        return EMPTY_STR_KEY;
    }
    let key_ptr = unsafe { (s as *const i64).sub(1) };
    debug_assert!(key_ptr.addr() & 7 == 0, "alm_str_key prefix not 8-aligned");
    unsafe { key_ptr.read() }
}
