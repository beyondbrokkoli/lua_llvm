use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AlmElem {
    Integer,
    Float,
    Boolean,
    String,
    Any,
}

impl AlmElem {
    pub fn kind(self) -> i32 {
        match self {
            AlmElem::Integer => ALM_ARG_INT,
            AlmElem::Float => ALM_ARG_FLOAT,
            AlmElem::Boolean => ALM_ARG_BOOL,
            AlmElem::String => ALM_ARG_STRING,
            AlmElem::Any => ALM_ARG_ANY,
        }
    }
}

pub const ALM_ARG_NONE: i32 = -1;
pub const ALM_ELEM_TABLE: u8 = 5;
pub const ALM_ELEM_UNDECIDED: u8 = 6;

#[macro_export]
macro_rules! define_alm_kinds {
    ($(
        $const_name:ident = $id:literal => {
            elem: $elem:ident,
            esize: $esize:literal,
            short: $short:literal,
            words: $words:literal,
            table: $table:literal $(,)?
        }
    ),* $(,)?) => {
        $( pub const $const_name: i32 = $id; )*

        pub fn arg_kind_of(elem: &AlmElem) -> i32 {
            match elem {
                $( AlmElem::$elem => $const_name, )*
            }
        }

        pub fn elem_of_kind(kind: i32) -> Option<AlmElem> {
            match kind {
                $( $const_name => Some(AlmElem::$elem), )*
                _ => None,
            }
        }

        pub const fn arg_kind_esize(kind: i32) -> usize {
            match kind {
                $( $const_name => $esize, )*
                _ => 8,
            }
        }

        pub const fn arg_kind_short(kind: i32) -> &'static str {
            match kind {
                $( $const_name => $short, )*
                _ => "unknown",
            }
        }

        pub const fn arg_kind_words(kind: i32) -> &'static str {
            match kind {
                $( $const_name => $words, )*
                _ => "integers (64-bit)",
            }
        }

        pub const fn arg_kind_table(kind: i32) -> &'static str {
            match kind {
                $( $const_name => $table, )*
                _ => "Table<Integer>",
            }
        }
    };
}

define_alm_kinds! {
    ALM_ARG_INT = 0 => {
        elem: Integer,
        esize: 8,
        short: "int",
        words: "integers (64-bit)",
        table: "Table<Integer>",
    },
    ALM_ARG_FLOAT = 1 => {
        elem: Float,
        esize: 8,
        short: "float",
        words: "numbers (64-bit floats)",
        table: "Table<Float>",
    },
    ALM_ARG_BOOL = 2 => {
        elem: Boolean,
        esize: 1,
        short: "bool",
        words: "booleans ('true'/'false')",
        table: "Table<Boolean>",
    },
    ALM_ARG_STRING = 3 => {
        elem: String,
        esize: 8,
        short: "string",
        words: "strings (any word)",
        table: "Table<String>",
    },
    ALM_ARG_ANY = 4 => {
        elem: Any,
        esize: 8,
        short: "any",
        words: "int, float, bool, string, or bigint words",
        table: "Table<Any>",
    },
}

pub const STR_KEY_TAG: i64 = i64::MIN;

pub const EMPTY_STR_KEY: i64 = str_key_of_bytes(b"");

#[inline]
pub fn is_str_key(index: i64) -> bool {
    (index & (3i64 << 62)) == STR_KEY_TAG
}

pub const fn str_key_of_bytes(bytes: &[u8]) -> i64 {
    let mut h: u64 = 14695981039346656037;
    let mut i: usize = 0;
    while i < bytes.len() {
        h ^= bytes[i] as u64;
        h = h.wrapping_mul(1099511628211);
        i += 1;
    }
    (STR_KEY_TAG as u64 | (h & 0x3FFF_FFFF_FFFF_FFFF)) as i64
}

// ---------------------------------------------------------------------------
// NaN64 — the 64-bit boxed value (Card 15)
//
// One cell, one word, one tag nibble. The tag is the top 16 bits of the
// u64 cell word; the payload is the low 48. The eight low tags are
// exactly the XOR-images of the eight negative-NaN top-16 exponents
// (`0xFFF8 ^ 0xFFF8 = 0x0000` = the x86 `0.0/0.0` indefinite → `Int(0)`),
// which is why canonicalizing every NaN *before* the XOR empties the
// collision zone completely: NaNs are the only unencodable bit patterns.
// See NaN64-design.md §4 — the constants below are the locked layout.
// ---------------------------------------------------------------------------

/// The XOR bias between IEEE bits and the encoded float cell.
pub const NAN64_BIAS: u64 = 0xFFF8_0000_0000_0000;
/// The one NaN every float canonicalizes to before the XOR — the
/// positive quiet NaN, sign cleared, payload zero.
pub const NAN64_CANON_NAN: u64 = 0x7FF8_0000_0000_0000;
/// The lowest float tag nibble; the encoded cell `0x0008` decodes to -Inf.
pub const NAN64_FLOAT_MIN: u64 = 0x0008;

/// Cell tags — the top-nibble namespace of the cell word. These are NOT
/// the boundary/header kinds (`ALM_ARG_*`): arg kind 1 is FLOAT, cell tag
/// 0x0001 is Nil. The two namespaces never mix in one expression.
pub const ALM_CELL_INT: u64 = 0x0000;
pub const ALM_CELL_NIL: u64 = 0x0001;
pub const ALM_CELL_BOOL: u64 = 0x0002;
pub const ALM_CELL_STR: u64 = 0x0003;
pub const ALM_CELL_BIGINT: u64 = 0x0004;
// 0x0005..=0x0007 reserved — 0x0005 is the async drain word; renderers
// show any other raw reserved word.
// 0x0008..=0xFFFF float — `(bits ^ NAN64_BIAS)`, canonicalized first.

/// The nil cell — tag NIL, payload 0. The value a read proven absent
/// carries under --nil=minimal. Rewrote once under NaN64 (A1's
/// prediction): it is `2^48`, and the `LoadAnyNil` immediate becomes
/// `add i64 281474976710656, 0`.
pub const ALM_ANY_NIL: u64 = ALM_CELL_NIL << 48;

/// The async drain word — reserved cell tag `0x0005`, payload 0. The
/// tag is one of the three reserved NaN64 tags (`0x0005..=0x0007`),
/// so no encoded value can ever equal this word; `async.yield` refuses
/// it, and `async.resume` answers it, and only it, for a drained lane.
/// (The old sentinel, `i64::MIN`, was the encoding of canonical NaN.)
pub const ALM_ASYNC_DRAIN: u64 = 0x0005_0000_0000_0000;

#[inline]
pub fn any_pack_float(v: f64) -> u64 {
    // Canonicalize BEFORE the XOR — a raw negative NaN would land its
    // top 16 bits in the low-tag collision zone (NaN64-design.md §4.1).
    (if v.is_nan() {
        NAN64_CANON_NAN
    } else {
        v.to_bits()
    }) ^ NAN64_BIAS
}

#[inline]
pub fn any_is_float(v: u64) -> bool {
    (v >> 48) >= NAN64_FLOAT_MIN
}

#[inline]
pub fn any_as_float_unchecked(v: u64) -> f64 {
    f64::from_bits(v ^ NAN64_BIAS)
}

/// The inline i48 payload: sign-extend the low 48 bits.
#[inline]
pub fn any_as_int_inline(v: u64) -> i64 {
    ((v as i64) << 16) >> 16
}

#[inline]
pub fn any_pack_bool(b: bool) -> u64 {
    (ALM_CELL_BOOL << 48) | u64::from(b)
}

#[inline]
pub fn any_pack_str(p: *const u8) -> u64 {
    (ALM_CELL_STR << 48) | p as u64
}

#[inline]
pub fn any_pack_bigint(p: *const i64) -> u64 {
    (ALM_CELL_BIGINT << 48) | p as u64
}

/// The 48-bit payload lane every raw pointer must fit — enforced with a
/// named fatal at the mint sites (`alm_any_from_str`, the BigInt arm of
/// `alm_any_from_int`), never a silent mis-decode (design §3).
pub const ALM_CELL_PAYLOAD: u64 = 0x0000_FFFF_FFFF_FFFF;

pub enum AnyWord {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str,
}

pub fn classify_word(w: &[u8]) -> AnyWord {
    if let Ok(s) = std::str::from_utf8(w) {
        if let Ok(v) = s.parse::<i64>() {
            return AnyWord::Int(v);
        }
        if let Ok(v) = s.parse::<f64>() {
            return AnyWord::Float(v);
        }
        match s {
            "true" => return AnyWord::Bool(true),
            "false" => return AnyWord::Bool(false),
            _ => {}
        }
    }
    AnyWord::Str
}

// Card 28 (runtime.md §1): the header grew 56 → 64 for `cap` — the
// allocated capacity in elements, amortized by `span_grow` via
// max(want, cap*2, 8). `len` is the written dense extent (span_len):
// the read predicates bound on it, `set_core` maintains it, and
// `alm_tbl_reserve` bumps cap only — the growth tail and the reserve
// hole answer ABSENT. Measured: a 56-byte request occupies a 64-byte
// glibc chunk, a 64-byte request an 80-byte one (+16 per table, one
// cache line); 3b (cap_log2 in the 36..40 padding) was pre-verified
// feasible and declined on encoding complexity (D2 §2).
pub const ALM_TABLE_SIZE: usize = 64;
pub const ALM_TABLE_DATA_OFFSET: usize = 0;
pub const ALM_TABLE_LEN_OFFSET: usize = 8;
pub const ALM_TABLE_RESERVE_OFFSET: usize = 16;
pub const ALM_TABLE_ESIZE_OFFSET: usize = 24;
pub const ALM_TABLE_MODE_OFFSET: usize = 32;
pub const ALM_TABLE_CONTAINS_TABLES_OFFSET: usize = 33;
pub const ALM_TABLE_ELEM_KIND_OFFSET: usize = 34;
pub const ALM_TABLE_LEN_POLICY_OFFSET: usize = 35;
pub const ALM_TABLE_DETACHED_OFFSET: usize = 36;
pub const ALM_TABLE_SPARSE_MAP_OFFSET: usize = 40;
pub const ALM_TABLE_BORDER_OFFSET: usize = 48;
pub const ALM_TABLE_CAP_OFFSET: usize = 56;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct RawAlmTable {
    pub data: *mut u8,
    pub len: i64,
    pub reserve: usize,
    pub esize: usize,
    pub mode: u8,
    pub contains_tables: u8,
    pub elem_kind: u8,
    pub len_policy: u8,
    pub detached: u8,
    pub sparse_map: *mut HashMap<i64, u64>,
    pub border: i64,
    pub cap: i64,
}

const _: () = {
    use std::mem::{offset_of, size_of};
    assert!(
        size_of::<RawAlmTable>() == ALM_TABLE_SIZE,
        "AlmTable must stay the 64-byte ABI"
    );

    macro_rules! assert_abi_offsets {
        ($( $field:ident == $off:expr ),* $(,)?) => {
            $( assert!(offset_of!(RawAlmTable, $field) == $off); )*
        };
    }

    assert_abi_offsets! {
        data == ALM_TABLE_DATA_OFFSET,
        len == ALM_TABLE_LEN_OFFSET,
        reserve == ALM_TABLE_RESERVE_OFFSET,
        esize == ALM_TABLE_ESIZE_OFFSET,
        mode == ALM_TABLE_MODE_OFFSET,
        contains_tables == ALM_TABLE_CONTAINS_TABLES_OFFSET,
        elem_kind == ALM_TABLE_ELEM_KIND_OFFSET,
        len_policy == ALM_TABLE_LEN_POLICY_OFFSET,
        detached == ALM_TABLE_DETACHED_OFFSET,
        sparse_map == ALM_TABLE_SPARSE_MAP_OFFSET,
        border == ALM_TABLE_BORDER_OFFSET,
        cap == ALM_TABLE_CAP_OFFSET,
    }
};

pub const TABLE_FLAG_SPARSE: u8 = 0x01;
pub const TABLE_FLAG_ELEM_KIND_SHIFT: u8 = 1;
pub const TABLE_FLAG_ELEM_KIND_MASK: u8 = 0x07;
pub const TABLE_FLAG_CONTAINS_TABLES: u8 = 0x80;
pub const TABLE_FLAG_LEN_RUN: u8 = 0x10;
pub const TABLE_FLAG_BASE1: u8 = 0x20;

#[repr(u8)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum LenPolicy {
    #[default]
    Reserve = 0,
    RunBase0 = 1,
    RunBase1 = 2,
}

pub type AlmExec = unsafe extern "C" fn(args: *mut RawAlmTable) -> *mut RawAlmTable;
pub type AlmTblNew = unsafe extern "C" fn(esize: usize, flags: u8) -> *mut RawAlmTable;
pub type AlmTblSet = unsafe extern "C" fn(t: *mut RawAlmTable, index: i64, val: *const u8);
pub type AlmTblSetAny = unsafe extern "C" fn(t: *mut RawAlmTable, index: i64, val: i64);
pub type AlmTblGet =
    unsafe extern "C" fn(t: *mut RawAlmTable, index: i64, dst: *mut u8, esize: usize);
pub type AlmTblFree = unsafe extern "C" fn(t: *mut RawAlmTable);
pub type AlmStrIntern = unsafe extern "C" fn(s: *const u8, len: usize) -> *const u8;
pub type AlmArgKind = unsafe extern "C" fn() -> i32;
