//! The lock store: its directory and sorted names, the lock-store law
//! `assert_lock_store_census`, the skeleton readers over stored locks,
//! the census's input side (`read_lock_text`), and the lock-text
//! normalization (`normalize_lock_ir`, the exact mirror of
//! `conf.lua`'s `normalize_ir`).

use super::corpus::lockable_cases;
use super::skeleton::{Skeleton, ll_skeleton, ll_skeleton_mode};
use std::path::PathBuf;

/// The nine len-family locks. They are read only by the
/// stale-lock witness, with `lock_skeleton_lenient`, never by the
/// census.
pub const LEN_FAMILY_LOCKS: &[&str] = &[
    "any_adopt_store",
    "ctor_expr_key_len_border",
    "fill_bound_mutated_through_call",
    "index_base1_sparse_threshold",
    "index_base1_stalemin_entry_declines",
    "len_runtime_border",
    "len_sparse_ctor_border",
    "len_store_built_border",
    "len_store_value_border",
];

pub fn locks_dir() -> PathBuf {
    // alm's own lock store — local state by design, deliberately
    // gitignored: `lua reset.lua` mints it from the release build and
    // stamps the minting commit into `.origin`. A fresh clone carries
    // none; the initiation ritual on new ground is
    // `cargo build --release --workspace && lua reset.lua`.
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("lock")
}

/// The lock store's names, sorted: every `.ll` under `locks_dir()`.
pub fn lock_names() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(locks_dir())
        .expect(
            "the lock store lock/ is absent — locks are local by design, \
             never committed: mint them with `cargo build --release \
             --workspace` + `lua reset.lua`, then regrow the goldens with \
             `ALM_BLESS=1 cargo test`",
        )
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x.to_string_lossy() == "ll"))
        .map(|p| {
            p.file_stem()
                .expect("a lock file has a stem")
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    // Every lock's case lives in alm's corpus, so every lock rides
    // the golden walk.
    names
}

/// The lock-store law, stated once: the store's names and the
/// corpus's lockable cases are one set — every lockable case has its
/// lock and every lock belongs to a lockable case — and every
/// len-family lock is one of them. On failure the difference is
/// named — `missing locks: […]`, `stray locks: […]` — never a count:
/// a stray and a missing lock cancel in a size, not in a set. Returns
/// the clean locks — every name outside the len family — in
/// `lock_names`' sorted order.
pub fn assert_lock_store_census(names: &[String]) -> Vec<String> {
    let want: Vec<String> = lockable_cases()
        .into_iter()
        .map(|case| {
            case.strip_suffix(".lua")
                .expect("a lockable case is a .lua file")
                .to_string()
        })
        .collect();
    let missing: Vec<String> = want
        .iter()
        .filter(|case| !names.iter().any(|name| name == *case))
        .cloned()
        .collect();
    let stray: Vec<String> = names
        .iter()
        .filter(|name| !want.iter().any(|case| case == *name))
        .cloned()
        .collect();
    assert!(
        missing.is_empty() && stray.is_empty(),
        "the lock store and the lockable cases disagree —\n  \
         missing locks: {missing:?}\n  stray locks: {stray:?}"
    );
    for name in LEN_FAMILY_LOCKS {
        assert!(
            names.iter().any(|n| n == name),
            "the len-family lock '{name}' is not in the lock store"
        );
    }
    let clean: Vec<String> = names
        .iter()
        .filter(|n| !LEN_FAMILY_LOCKS.contains(&n.as_str()))
        .cloned()
        .collect();
    clean
}

pub fn lock_skeleton(name: &str) -> Skeleton {
    ll_skeleton(&read_lock(name))
}

pub fn lock_skeleton_lenient(name: &str) -> Skeleton {
    ll_skeleton_mode(&read_lock(name), true)
}

fn read_lock(name: &str) -> String {
    let path = locks_dir().join(format!("{name}.ll"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{} unreadable: {e}", path.display()))
}

/// A lock's text, verbatim (the census's input side).
pub fn read_lock_text(name: &str) -> String {
    read_lock(name)
}

/// The lock comparison's one normalization — the exact mirror of
/// `conf.lua`'s `normalize_ir`, two laws:
///
/// 1. every `!DIFile`'s `directory: "..."` becomes
///    `directory: "<CASES_DIR>"`: the compiler truthfully embeds the
///    source's absolute directory, which would make every lock
///    machine-absolute and every differently-named checkout read as
///    drift. The filename stays: it names the case and does not vary.
/// 2. on `!N = !DI...` metadata definition lines only (never on
///    instruction lines — their `!dbg !N` ids and `column:` must
///    stay), the source positions `line: <digits>` and
///    `scopeLine: <digits>` become `<LINE>`: they shift whenever a
///    comment or pin header in the case is edited, without touching
///    semantics.
///
/// Everything else is byte-identical. The law is idempotent, so
/// applying it to both sides of a comparison — a lock passes through
/// unchanged — is a no-op on already-normalized text.
pub fn normalize_lock_ir(text: &str) -> String {
    const KEY: &str = "directory: \"";
    let start = text
        .find(KEY)
        .unwrap_or_else(|| panic!("no `!DIFile` line in the emission:\n{text}"));
    let value = start + KEY.len();
    let end = value
        + text[value..]
            .find('"')
            .expect("the DIFile directory's closing quote");
    let with_dir = format!("{}<CASES_DIR>{}", &text[..value], &text[end..]);
    let mut out = String::with_capacity(with_dir.len());
    for line in with_dir.split_inclusive('\n') {
        if is_di_def(line) {
            out.push_str(&normalize_positions(line));
        } else {
            out.push_str(line);
        }
    }
    out
}

/// A DI metadata *definition* line: `!N = !DI...` or
/// `!N = distinct !DI...` — the only lines whose `line:`/`scopeLine:`
/// fields carry source positions. Instruction lines (which carry
/// `!DIExpression()` and `!dbg !N` ids) never qualify.
fn is_di_def(line: &str) -> bool {
    let Some(rest) = line.trim_start().strip_prefix('!') else {
        return false;
    };
    let digits = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    if digits == 0 {
        return false;
    }
    let Some(rest) = rest[digits..].strip_prefix(" = ") else {
        return false;
    };
    rest.starts_with("!DI") || rest.starts_with("distinct !DI")
}

/// The source positions on one DI definition line: `line: <digits>` →
/// `line: <LINE>` and `scopeLine: <digits>` → `scopeLine: <LINE>`,
/// mirroring Lua's `(%f[%w]line:) %d+` — the key sits at a frontier
/// (the previous byte is not alphanumeric) and is followed by one
/// space and at least one digit.
fn normalize_positions(line: &str) -> String {
    replace_key(&replace_key(line, "line: "), "scopeLine: ")
}

fn replace_key(text: &str, key: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find(key) {
        let frontier = at == 0 || !rest.as_bytes()[at - 1].is_ascii_alphanumeric();
        let after = at + key.len();
        let digits = rest[after..]
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(rest.len() - after);
        if frontier && digits > 0 {
            out.push_str(&rest[..after]);
            out.push_str("<LINE>");
            rest = &rest[after + digits..];
        } else {
            out.push_str(&rest[..after]);
            rest = &rest[after..];
        }
    }
    out.push_str(rest);
    out
}
