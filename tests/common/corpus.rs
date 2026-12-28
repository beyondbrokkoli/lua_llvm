//! The corpus and the binaries under test: the cases directory and
//! its walker, the lockable cases (the lock-store law's corpus side),
//! the module fixtures' root, the two `alm` binary resolvers, the
//! `-- FLAGS:` header readers, the front-refusal catalog, and a
//! case's text and path by lock name.

use alm::presets::Preset;
use alm::surface::{Flag, Surface};
use std::path::{Path, PathBuf};

pub fn cases_dir() -> PathBuf {
    if let Ok(custom) = std::env::var("ALM_CASES_DIR") {
        return PathBuf::from(custom);
    }
    // alm's own corpus is the cases of record — the fuller set, the
    // one file only it carries being len_reserve_default_surface.lua.
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("cases")
}

/// The module tree the corpus's require cases anchor against (the
/// 8 module fixtures live under `cases/modules/`).
pub fn module_root() -> PathBuf {
    cases_dir().join("modules")
}

pub fn collect_lua_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("corpus dir {} unreadable: {e}", dir.display()));
    for entry in entries {
        let path = entry.expect("corpus entry").path();
        if path.is_dir() {
            collect_lua_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "lua") {
            out.push(path);
        }
    }
}

/// The corpus's lockable cases: the top-level `cases/*.lua` that
/// carry no `-- EXPECT_BUILD_FAIL:` pin, sorted. This is the lock
/// store's corpus side — the same set `conf.lua`'s `scan_corpus`
/// calls `positive ∪ panic` on a green tree (a case carrying a
/// build-fail pin together with a panic pin or `EXPECT` pins is a
/// `bad` case, and the battery is red on it before any lock exists).
/// One `read_dir`, no recursion: `scan_corpus` is an `ls`, so the
/// module fixtures under `cases/modules/` are never cases.
pub fn lockable_cases() -> Vec<String> {
    let dir = cases_dir();
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("corpus dir {} unreadable: {e}", dir.display()))
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.is_file() && p.extension().is_some_and(|e| e == "lua"))
        .filter(|p| {
            let text = std::fs::read_to_string(p)
                .unwrap_or_else(|e| panic!("{} unreadable: {e}", p.display()));
            !carries_build_fail_pin(&text)
        })
        .map(|p| {
            p.file_name()
                .expect("a corpus entry has a file name")
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    names
}

/// Whether the case carries a `-- EXPECT_BUILD_FAIL:` pin — the same
/// grammar `conf.lua`'s `parse_pins` reads: after `trim_start`, `--`,
/// optional whitespace, the word, a colon. Both parsers scan every
/// line, so a pin anywhere in the file counts.
fn carries_build_fail_pin(text: &str) -> bool {
    text.lines().any(|line| {
        let Some(rest) = line.trim_start().strip_prefix("--") else {
            return false;
        };
        rest.trim_start().starts_with("EXPECT_BUILD_FAIL:")
    })
}

/// The release binary the judge must judge — `ALM_BIN` overrides,
/// else the workspace's `target/release/alm`.
pub fn alm_bin() -> PathBuf {
    if let Ok(custom) = std::env::var("ALM_BIN") {
        return PathBuf::from(custom);
    }
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/release/alm")
}

/// Whatever cargo built beside the test executable (debug under plain
/// `cargo test`) — a second resolver on purpose: which compiler a test
/// runs is behavior.
pub fn alm_bin_beside_tests() -> PathBuf {
    std::env::current_exe()
        .unwrap()
        .parent()
        .and_then(|p| p.parent())
        .map(|p| p.join("alm"))
        .expect("no alm binary in the test executable's profile dir")
}

/// The case's link mode from its `-- FLAGS:` header — `--exe` arms
/// standalone (exempting the ffi gate), `--lib` or nothing is the
/// default shared-library mode. Last flag wins.
pub fn standalone_of(text: &str) -> bool {
    let mut standalone = false;
    for word in text
        .lines()
        .find_map(|l| l.strip_prefix("-- FLAGS:"))
        .into_iter()
        .flat_map(str::split_whitespace)
    {
        match word {
            "--exe" => standalone = true,
            "--lib" => standalone = false,
            _ => {}
        }
    }
    standalone
}

/// The frozen front-refusal catalog: corpus files the front end (lex +
/// parse + desugar) rejects — stderr byte-exact. Classification is
/// front-truth, not a stderr prefix: the checker also mints
/// `Table Bounds Error` for `exprkey_const_bounds`, `shape_errors`, and
/// `ffi_static_key_over_capacity`, but the front end refuses them
/// first, so prefix matching over-approximates. 24 files — the five
/// `*_luajit_rejected` entries joined in I-42, one per retired
/// `Law::FloorDiv` entry, each refusing only under `--compat=luajit`.
pub const FRONT_REFUSALS: &[&str] = &[
    "assign_target_rejected.lua",
    "continue_rejected.lua",
    "ctor_dup_index_rejected.lua",
    "ctor_dup_key_spellings_rejected.lua",
    "desugar_hygiene_dollar_rejected.lua",
    "div_wrap_guards_luajit_rejected.lua",
    "fixed_math_canary_luajit_rejected.lua",
    "floor_div_neg_one_luajit_rejected.lua",
    "fn_sugar_colon_rejected.lua",
    "fn_varargs_rejected.lua",
    "for_float_bound_rejected.lua",
    "for_step_rejected.lua",
    "for_var_nested_while_rejected.lua",
    "index_base1_ctor_dup_rejected.lua",
    "index_base1_ctor_dup_zero_key_rejected.lua",
    "local_arity_mismatch_rejected.lua",
    "nul_string.lua",
    "parser_depth_ctor_rejected.lua",
    "parser_depth_rejected.lua",
    "parser_syntax_bail.lua",
    "scalar_pillars_luajit_rejected.lua",
    "showcase_luajit_rejected.lua",
    "tuple_count_mismatch_rejected.lua",
    "tuple_name_for_var_rejected.lua",
];

pub fn is_front_refusal(name: &str) -> bool {
    FRONT_REFUSALS.contains(&name)
}

/// The front-end surface flags carried in a case's `-- FLAGS:` header;
/// the other flags are not the front end's to read. Words the surface
/// does not know are skipped, not refused — the corpus pins them for
/// their owners. A `--compat=<preset>` word expands through the same
/// `Flag` law the presets ride (`presets.rs`): the corpus's first
/// compat-carrying cases are the `*_luajit_rejected` front refusals,
/// and the surface their header names is the one that refuses them.
pub fn surface_flags_of(text: &str) -> Surface {
    let mut surface = Surface::default();
    for word in text
        .lines()
        .find_map(|l| l.strip_prefix("-- FLAGS:"))
        .into_iter()
        .flat_map(str::split_whitespace)
    {
        if let Some(raw) = word.strip_prefix("--compat=") {
            if let Ok(preset) = Preset::parse(raw) {
                for flag in preset.flags() {
                    flag.apply(&mut surface);
                }
            }
        } else if let Ok(flag) = Flag::parse(word) {
            flag.apply(&mut surface);
        }
    }
    surface
}

/// A corpus case's source, by lock name.
pub fn case_text_of(name: &str) -> String {
    let path = cases_dir().join(format!("{name}.lua"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{} unreadable: {e}", path.display()))
}

/// The program's `source_file` for a lock's case: the case's real
/// path, the way the CLI resolves it.
pub fn case_path(name: &str) -> String {
    cases_dir()
        .join(format!("{name}.lua"))
        .display()
        .to_string()
}
