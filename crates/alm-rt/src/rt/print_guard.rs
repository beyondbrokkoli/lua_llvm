use super::any::cstr_bytes;
use super::*;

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
pub extern "C" fn alm_print_float(val: f64) {
    print!("{val}");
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
