use std::ffi::c_char;

use super::any::cstr_bytes;
use super::*;

unsafe extern "C" {
    fn snprintf(buf: *mut c_char, len: usize, fmt: *const c_char, ...) -> i32;
}

const FMT_14G: &[u8] = b"%.14g\0";

pub(crate) fn render_float(val: f64, mode: u8) -> String {
    let mut val = val;
    if mode == 2 && val.is_nan() {
        val = f64::from_bits(val.to_bits() & !(1u64 << 63));
    }
    let mut buf = [0u8; 40];
    let n = unsafe {
        snprintf(
            buf.as_mut_ptr().cast::<c_char>(),
            buf.len(),
            FMT_14G.as_ptr().cast::<c_char>(),
            val,
        )
    };
    let n = if n < 0 { 0 } else { n as usize };
    let mut out = buf[..n.min(buf.len())].to_vec();
    if mode == 1
        && !out
            .iter()
            .any(|&b| matches!(b, b'.' | b'e' | b'E' | b'n' | b'N'))
    {
        out.extend_from_slice(b".0");
    }
    String::from_utf8_lossy(&out).into_owned()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_div_zero_guard(rhs: i64) {
    if rhs == 0 {
        alm_fatal!("alm runtime error: attempt to perform 'n/0' (integer division by zero)");
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_print_int(val: i64) {
    print!("{val}");
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_print_float(val: f64, mode: u8) {
    print!("{}", render_float(val, mode));
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_print_bool(val: bool) {
    print!("{val}");
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_print_string(val: *const u8) {
    if val.is_null() {
        return;
    }
    let bytes = unsafe { cstr_bytes(val) };
    print!("{}", String::from_utf8_lossy(bytes));
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_assert_guard(cond: i64, msg: *const u8) {
    if cond == 0 {
        let text = if msg.is_null() {
            String::from("assertion failed!")
        } else {
            String::from_utf8_lossy(unsafe { cstr_bytes(msg) }).into_owned()
        };
        alm_fatal!("alm runtime error: assertion failed! {text}");
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_error_raise(msg: *const u8) {
    let text = if msg.is_null() {
        String::from("(no message)")
    } else {
        String::from_utf8_lossy(unsafe { cstr_bytes(msg) }).into_owned()
    };
    alm_fatal!("alm runtime error: uncaught error: {text}");
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_print_sep() {
    print!("\t");
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_print_nl() {
    println!();
}
