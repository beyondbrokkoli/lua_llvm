use alm_abi::{
    ALM_ARG_ANY, ALM_ARG_BOOL, ALM_ARG_FLOAT, ALM_ARG_INT, ALM_ARG_NONE, ALM_ARG_STRING,
    ALM_CELL_BIGINT, ALM_CELL_BOOL, ALM_CELL_INT, ALM_CELL_NIL, ALM_CELL_PAYLOAD, ALM_CELL_STR,
    AlmArgKind, AlmExec, AlmStrIntern, AlmTblFree, AlmTblGet, AlmTblNew, AlmTblSet, AlmTblSetAny,
    NAN64_FLOAT_MIN, RawAlmTable, any_as_float_unchecked, any_as_int_inline, any_pack_bool,
    any_pack_float, any_pack_str, arg_kind_table, arg_kind_words, classify_word,
};
use std::ffi::{CString, c_void};
use std::ptr;

enum HostArg {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(Vec<u8>),
    /// kind == ANY: the classified word defers to the store loop, which
    /// owns the dlsym'd mint law — parse_word cannot pack an out-of-i48
    /// int host-side (the pool lives in the loaded .so), mirroring the
    /// Str deferral (design §6.2.3).
    Any(alm_abi::AnyWord),
}

fn parse_word(raw: &str, kind: i32) -> Result<HostArg, ()> {
    match kind {
        ALM_ARG_INT => raw.parse::<i64>().map(HostArg::Int).map_err(|_| ()),
        ALM_ARG_FLOAT => raw.parse::<f64>().map(HostArg::Float).map_err(|_| ()),
        ALM_ARG_BOOL => match raw {
            "true" => Ok(HostArg::Bool(true)),
            "false" => Ok(HostArg::Bool(false)),
            _ => Err(()),
        },
        ALM_ARG_STRING => Ok(HostArg::Str(raw.as_bytes().to_vec())),
        ALM_ARG_ANY => match classify_word(raw.as_bytes()) {
            alm_abi::AnyWord::Str => Ok(HostArg::Str(raw.as_bytes().to_vec())),
            w => Ok(HostArg::Any(w)),
        },
        _ => Err(()),
    }
}

const RTLD_NOW: i32 = 0x2;
const RTLD_LOCAL: i32 = 0x1;

type AlmAnyFromInt = unsafe extern "C" fn(i64) -> u64;

unsafe extern "C" {
    fn dlopen(filename: *const i8, flags: i32) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const i8) -> *mut c_void;
}

unsafe fn resolve_symbol<T>(dylib: *mut c_void, name: &[u8]) -> Result<T, String> {
    let sym = unsafe { dlsym(dylib, name.as_ptr().cast()) };
    if sym.is_null() {
        let sym_name = String::from_utf8_lossy(&name[..name.len() - 1]);
        return Err(format!("dlsym: '{sym_name}' not found"));
    }
    Ok(unsafe { std::mem::transmute_copy::<*mut c_void, T>(&sym) })
}

pub unsafe fn run_boundary(words: &[String], out_path: &str) -> Result<(), String> {
    let dl_path = if out_path.contains('/') {
        out_path.to_string()
    } else {
        format!("./{out_path}")
    };

    let path = CString::new(dl_path).unwrap();
    let dylib = unsafe { dlopen(path.as_ptr(), RTLD_NOW | RTLD_LOCAL) };
    if dylib.is_null() {
        return Err(format!("dlopen: could not load {out_path}"));
    }

    let alm_exec: AlmExec = unsafe { resolve_symbol(dylib, b"alm_exec\0")? };
    let alm_tbl_new: AlmTblNew = unsafe { resolve_symbol(dylib, b"alm_tbl_new\0")? };
    let alm_tbl_set: AlmTblSet = unsafe { resolve_symbol(dylib, b"alm_tbl_set\0")? };
    let alm_tbl_set_any: AlmTblSetAny = unsafe { resolve_symbol(dylib, b"alm_tbl_set_any\0")? };
    let alm_tbl_get: AlmTblGet = unsafe { resolve_symbol(dylib, b"alm_tbl_get\0")? };
    let alm_tbl_free: AlmTblFree = unsafe { resolve_symbol(dylib, b"alm_tbl_free\0")? };
    let alm_str_intern: AlmStrIntern = unsafe { resolve_symbol(dylib, b"alm_str_intern\0")? };
    let alm_arg_kind: AlmArgKind = unsafe { resolve_symbol(dylib, b"alm_arg_kind\0")? };
    // The host cannot mint BigInt payloads itself — the pool lives in the
    // loaded .so — so out-of-i48 CLI ints ride the module's own router
    // (design §1.3, §6.2.3).
    let alm_any_from_int: AlmAnyFromInt = unsafe { resolve_symbol(dylib, b"alm_any_from_int\0")? };

    let kind = unsafe { alm_arg_kind() };
    let mut args = std::ptr::null_mut::<RawAlmTable>();
    if kind != ALM_ARG_NONE {
        let esize = match kind {
            ALM_ARG_BOOL => 1,
            // NaN64: the any row is 8 bytes like every scalar row. The
            // frozen esize pin (design §11.2) is what catches a future
            // host/runtime esize drift.
            ALM_ARG_ANY => 8,
            _ => 8,
        };
        args = unsafe { alm_tbl_new(esize, ((kind as u8) & 0x07) << 1) };
        let mut parsed = Vec::with_capacity(words.len());
        for raw in words {
            match parse_word(raw, kind) {
                Ok(v) => parsed.push(v),
                Err(()) => {
                    eprintln!(
                        "alm host error: boundary args must be {}, got '{raw}' — \
                         the arg table is {}",
                        arg_kind_words(kind),
                        arg_kind_table(kind),
                    );
                    unsafe { alm_tbl_free(args) };
                    std::process::exit(1);
                }
            }
        }
        for (i, v) in parsed.into_iter().enumerate() {
            match v {
                HostArg::Int(x) => unsafe {
                    alm_tbl_set(args, i as i64, (&x as *const i64).cast::<u8>())
                },
                HostArg::Float(x) => unsafe {
                    alm_tbl_set(args, i as i64, (&x as *const f64).cast::<u8>())
                },
                HostArg::Bool(b) => unsafe {
                    alm_tbl_set(args, i as i64, (&u8::from(b) as *const u8).cast::<u8>())
                },
                HostArg::Str(bytes) => unsafe {
                    let p = alm_str_intern(bytes.as_ptr(), bytes.len());
                    if kind == ALM_ARG_ANY {
                        // The host-side mirror of the mint guard: a payload
                        // pointer that does not fit the 48-bit lane dies
                        // loudly here too (design §3, §6.2.3).
                        if (p as u64) >> 48 != 0 {
                            eprintln!(
                                "alm host error: NaN64 pointer overflow — {:#x} does not \
                                 fit the 48-bit payload lane",
                                p as u64
                            );
                            std::process::exit(1);
                        }
                        alm_tbl_set_any(args, i as i64, any_pack_str(p) as i64);
                    } else {
                        alm_tbl_set(args, i as i64, (&p as *const *const u8).cast::<u8>());
                    }
                },
                HostArg::Any(w) => unsafe {
                    let cell: u64 = match w {
                        alm_abi::AnyWord::Int(v) => alm_any_from_int(v),
                        alm_abi::AnyWord::Float(v) => any_pack_float(v),
                        alm_abi::AnyWord::Bool(v) => any_pack_bool(v),
                        // Not reachable through parse_word (strings defer
                        // to HostArg::Str), but the mint law stays total:
                        // an empty intern — NULL encodes the empty string
                        // cell cleanly (design §3).
                        alm_abi::AnyWord::Str => any_pack_str(alm_str_intern(std::ptr::null(), 0)),
                    };
                    alm_tbl_set_any(args, i as i64, cell as i64);
                },
            }
        }
    }

    let result = unsafe { alm_exec(args) };

    if result.is_null() {
        eprintln!("[alm host] boundary: alm_exec returned null");
    } else {
        let report = unsafe { render_boundary(result, 0, alm_tbl_get) };
        eprintln!("[alm host] boundary: alm_exec returned {report}");
    }

    unsafe {
        if result != args {
            alm_tbl_free(args);
        }
        alm_tbl_free(result);
    }
    Ok(())
}

unsafe fn render_boundary(t: *mut RawAlmTable, depth: u32, alm_tbl_get: AlmTblGet) -> String {
    let body = unsafe { render_cells(t, depth, alm_tbl_get) };
    if depth == 0 {
        format!("a table {body}")
    } else {
        format!("row{body}")
    }
}

unsafe fn render_cells(t: *mut RawAlmTable, depth: u32, alm_tbl_get: AlmTblGet) -> String {
    let (len, esize, contains_tables) = unsafe { ((*t).len, (*t).esize, (*t).contains_tables) };
    let elem_kind = unsafe { (*t).elem_kind };
    let rows = contains_tables != 0 && esize == 8;
    let shown = len.clamp(0, if depth == 0 { 8 } else { 4 }) as usize;
    let mut cells = Vec::with_capacity(shown);
    for i in 0..shown as i64 {
        // NaN64: the any row is one 8-byte word like every other row —
        // the cell IS the tagged value. Detection rides elem_kind, not
        // the esize proxy that died with the 16-byte cell (§6.2.1).
        let mut buf = [0u8; 8];
        unsafe { alm_tbl_get(t, i, buf.as_mut_ptr(), esize) };
        if rows {
            let row = usize::from_ne_bytes(buf[..8].try_into().unwrap()) as *mut RawAlmTable;
            cells.push(if row.is_null() {
                "null".to_string()
            } else if !is_plausible_row(row as usize) {
                format!("row@{:#x}?", row as usize)
            } else if depth < 2 {
                unsafe { render_boundary(row, depth + 1, alm_tbl_get) }
            } else {
                "row…".to_string()
            });
        } else if elem_kind == ALM_ARG_ANY as u8 {
            let w = u64::from_ne_bytes(buf);
            cells.push(match w >> 48 {
                ALM_CELL_INT => format!("{}:int", any_as_int_inline(w)),
                ALM_CELL_NIL => "nil".to_string(),
                ALM_CELL_BOOL => format!("{}:bool", (w & ALM_CELL_PAYLOAD) != 0),
                ALM_CELL_STR => format!("{:#x}:string", w & ALM_CELL_PAYLOAD),
                ALM_CELL_BIGINT => {
                    // The pool lives in libalm_async.so and the host has
                    // the module loaded — the pointer is valid in this
                    // address space, deref in-process (§6.2.1).
                    let p = (w & ALM_CELL_PAYLOAD) as usize;
                    let v = unsafe { *(ptr::with_exposed_provenance::<i64>(p)) };
                    format!("{v}:bigint")
                }
                k if k >= NAN64_FLOAT_MIN => format!("{}:float", any_as_float_unchecked(w)),
                // Reserved tags render the raw word with a ? — a bad
                // decode is visible, never silent (§6.2.1, §12.5).
                _ => format!("{w:#x}?"),
            });
        } else if esize == 8 {
            cells.push(i64::from_ne_bytes(buf).to_string());
        } else {
            cells.push((buf[0] != 0).to_string());
        }
    }
    let flag = if rows { ", contains-rows" } else { "" };
    format!("(len={len}, esize={esize}{flag}): [{}]", cells.join(", "))
}

fn is_plausible_row(addr: usize) -> bool {
    #[cfg(all(target_pointer_width = "64", target_arch = "x86_64"))]
    let (raw, is_user_space) = (addr, addr < (1usize << 56));
    #[cfg(all(target_pointer_width = "64", target_arch = "aarch64"))]
    let (raw, is_user_space) = (addr & 0x00FF_FFFF_FFFF_FFFF, (addr & (1usize << 55)) == 0);
    #[cfg(all(
        target_pointer_width = "64",
        not(any(target_arch = "x86_64", target_arch = "aarch64"))
    ))]
    let (raw, is_user_space) = (addr, (addr as isize) >= 0);
    #[cfg(not(target_pointer_width = "64"))]
    let (raw, is_user_space) = (addr, true);
    raw > 0x0100_0000 && is_user_space && (raw & 7) == 0
}
