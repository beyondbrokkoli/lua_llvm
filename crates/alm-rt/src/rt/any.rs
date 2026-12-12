use std::ffi::CStr;
use std::ptr;

use super::*;

// The decode table (NaN64-design.md §4.2) — still the only runtime unpack,
// confined to this module plus the driver's boundary renderer. The tag is
// the cell word's top 16 bits; arg kinds and cell tags are two namespaces
// and never mix in one expression (design §5.2).

/// The named fatal behind the raw-48-bit pointer encoding (design §3): a
/// payload pointer that does not fit the lane would silently mis-decode
/// under LA57 — it fatals loudly instead. Row pointers are not gated by
/// this; `valid_slot_addr` still owns the table-row bits.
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
pub extern "C" fn alm_any_print(v: u64) {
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
            // Content-addressed pool pointer in libalm_async.so — deref
            // and print the value (design §1.1: stable for the process
            // lifetime, which is what makes this deref safe).
            let p = ptr::with_exposed_provenance::<i64>((v & ALM_CELL_PAYLOAD) as usize);
            print!("{}", unsafe { *p });
        }
        t if t >= NAN64_FLOAT_MIN => print!("{}", any_as_float_unchecked(v)),
        // Reserved tags 0x0005..=0x0007 have no consumer: show the raw
        // word rather than guessing (design §12.5) — visible, never silent.
        _ => print!("{v:#x}?"),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn alm_any_eq(l: u64, r: u64) -> i32 {
    // Ruling 2 (NaN64-design.md §2): float vs float is IEEE 754 `==` —
    // NaN == NaN is false (the pre-15 raw i128 compare made
    // identical-payload NaNs true) and -0.0 == +0.0 is true. Everything
    // else stays bitwise: cross-tag Int == Flt stays false, Str and
    // BigInt are interned-pointer equality with value semantics (the
    // pools are content-addressed), nil == nil is true.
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

/// The single i64 -> Any router (Ruling 1, NaN64-design.md §1.3): an
/// inline i48 when the value fits `[-2^47, 2^47-1]`, else an interned
/// BigInt in the process-wide pool. The mint law is by value, so the two
/// representations never hold the same number and `alm_any_eq` needs no
/// cross-representation comparison.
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
    // Every arm rides a mint law: the router for ints (out-of-i48-range
    // CLI words intern into the pool), the canonicalizing pack for
    // floats — a raw to_bits() anywhere is a NaN64 violation (§4.1).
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
