use std::ffi::CStr;
use std::ptr;

use super::*;

#[inline]
fn guard_payload_addr(addr: u64) {
    if addr >> 48 != 0 {
        alm_fatal!(
            "alm fatal: NaN64 pointer overflow — {:#x} does not fit the 48-bit payload lane",
            addr
        );
    }
}

fn cell_tag_name(tag: u64) -> &'static str {
    match tag {
        ALM_CELL_INT => "int",
        ALM_CELL_NIL => "nil",
        ALM_CELL_BOOL => "bool",
        ALM_CELL_STR => "string",
        ALM_CELL_BIGINT => "bigint",
        t if t >= NAN64_FLOAT_MIN => "float",
        _ => "reserved",
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_print(v: u64, mode: u8) {
    match v >> 48 {
        ALM_CELL_INT => print!("{}", any_as_int_inline(v)),
        ALM_CELL_NIL => print!("nil"),
        ALM_CELL_BOOL => print!("{}", (v & ALM_CELL_PAYLOAD) != 0),
        ALM_CELL_STR => {
            let p = ptr::with_exposed_provenance::<u8>((v & ALM_CELL_PAYLOAD) as usize);
            if !p.is_null() {
                let bytes = unsafe { cstr_bytes(p) };
                print!("{}", String::from_utf8_lossy(bytes));
            }
        }
        ALM_CELL_BIGINT => {
            let p = ptr::with_exposed_provenance::<i64>((v & ALM_CELL_PAYLOAD) as usize);
            print!("{}", unsafe { *p });
        }
        t if t >= NAN64_FLOAT_MIN => {
            print!(
                "{}",
                super::print_guard::render_float(any_as_float_unchecked(v), mode)
            )
        }
        _ => print!("{v:#x}?"),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_eq(l: u64, r: u64) -> i32 {
    if any_is_float(l) && any_is_float(r) {
        return i32::from(any_as_float_unchecked(l) == any_as_float_unchecked(r));
    }
    i32::from(l == r)
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_len(v: u64) -> i64 {
    match v >> 48 {
        ALM_CELL_STR => {
            let p = ptr::with_exposed_provenance::<u8>((v & ALM_CELL_PAYLOAD) as usize);
            if p.is_null() {
                return 0;
            }
            unsafe { alm_str_len(p) }
        }
        ALM_CELL_NIL => {
            alm_fatal!("alm runtime error: attempt to get length of a nil value")
        }
        k => alm_fatal!(
            "alm runtime error: alm_any_len: '#' demands a string cell, got kind {} ({})",
            k,
            cell_tag_name(k)
        ),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_from_int(v: i64) -> u64 {
    if ((v << 16) >> 16) == v {
        (v as u64) & ALM_CELL_PAYLOAD
    } else {
        let p = unsafe { alm_async_bigint_intern(v) };
        if p.is_null() {
            alm_fatal!("alm fatal: bigint intern failed — the value pool could not grow");
        }
        guard_payload_addr(p as u64);
        any_pack_bigint(p)
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_from_float(v: f64) -> u64 {
    any_pack_float(v)
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_from_bool(v: bool) -> u64 {
    any_pack_bool(v)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn alm_any_from_str(p: *const u8) -> u64 {
    guard_payload_addr(p as u64);
    any_pack_str(p)
}

pub(crate) unsafe fn any_of_word(w: &[u8]) -> u64 {
    match classify_word(w) {
        AnyWord::Int(v) => alm_any_from_int(v),
        AnyWord::Float(v) => alm_any_from_float(v),
        AnyWord::Bool(v) => alm_any_from_bool(v),
        AnyWord::Str => {
            let p = unsafe { alm_str_intern(w.as_ptr(), w.len()) };
            unsafe { alm_any_from_str(p) }
        }
    }
}

#[inline]
pub(crate) unsafe fn cstr_bytes(p: *const u8) -> &'static [u8] {
    unsafe { CStr::from_ptr(p.cast()).to_bytes() }
}
