//! The registry's pins at the text tier: the law the used-set
//! promises, read back off the emitted modules rather than off its own
//! bookkeeping —
//!
//! 1. no call names an undeclared symbol (every reference is declared
//!    or defined in the module), and
//! 2. no conditional declare lacks a use — with one named family: the
//!    five async symbols are declared together when any one is used
//!    (the registry's `ASYNC`); the pin checks that exception's
//!    precondition too, so nothing else can hide in it —
//!
//! over the locked cases; plus the string-literal law that `declare `
//! text lives in the registry alone. (The code-level single-site seams
//! live in `tests/seam_pins.rs`.)

mod common;

use alm::backend::decls::{ANCHOR_GAPS, ASYNC, PRINTS, RT_ABI, SymId};
use alm::pipeline::Stage;
use common::{case_path, case_text_of, compiled, lock_names};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// Declared whatever the program does: the six print declares in `out`
/// and — in lib mode — the anchor's five, read off the registry itself.
fn always_declared(name: &str) -> bool {
    PRINTS
        .iter()
        .chain(ANCHOR_GAPS.iter())
        .chain(std::iter::once(&SymId::StrIntern))
        .any(|id| id.name() == name)
}

/// The family declared together: any one referenced, all five declared.
fn is_async(name: &str) -> bool {
    ASYNC.iter().any(|id| id.name() == name)
}

#[derive(Debug, Default)]
struct Symbols {
    declared: BTreeSet<String>,
    defined: BTreeSet<String>,
    referenced: BTreeSet<String>,
}

fn is_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$')
}

/// The symbol named after the `@` at `at`.
fn name_at(line: &str, at: usize) -> &str {
    let rest = &line[at + 1..];
    let end = rest.find(|c: char| !is_name_char(c)).unwrap_or(rest.len());
    &rest[..end]
}

/// One module's symbol sets, read line by line. A definition line (a
/// global, a `define`) contributes its own name and nothing else: the
/// rest of a string constant is the program's bytes, not the module's.
fn read(text: &str) -> Symbols {
    let mut s = Symbols::default();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("declare ") {
            let at = rest.find('@').expect("a declare names its symbol");
            s.declared.insert(name_at(rest, at).to_string());
        } else if line.starts_with('@') {
            s.defined.insert(name_at(line, 0).to_string());
        } else if let Some(rest) = line.strip_prefix("define ") {
            let at = rest.find('@').expect("a define names its function");
            s.defined.insert(name_at(rest, at).to_string());
        } else {
            for (at, _) in line.match_indices('@') {
                s.referenced.insert(name_at(line, at).to_string());
            }
        }
    }
    s
}

fn emitted(name: &str) -> String {
    match compiled(case_path(name), case_text_of(name), true) {
        Ok(text) => text,
        Err((Stage::Panicked, msg)) => {
            panic!("{name}: the backend panicked ({msg}) — panics must be 0")
        }
        Err((stage, msg)) => panic!("{name}: a locked case refused at {stage:?}: {msg}"),
    }
}

#[test]
fn every_reference_is_declared_and_every_conditional_declare_is_used() {
    let names = lock_names();
    common::assert_lock_store_census(&names);
    for name in &names {
        let s = read(&emitted(name));
        // Law 1: nothing is called that the module neither declares nor
        // defines.
        let undeclared: Vec<&String> = s
            .referenced
            .iter()
            .filter(|r| !s.declared.contains(*r) && !s.defined.contains(*r))
            .collect();
        assert!(
            undeclared.is_empty(),
            "{name}: references to undeclared symbols: {undeclared:?}"
        );
        // Law 2: nothing conditional is declared that nothing uses —
        // but for the async family, declared five together.
        let unused: Vec<&String> = s
            .declared
            .iter()
            .filter(|d| !s.referenced.contains(*d) && !always_declared(d))
            .collect();
        let outside: Vec<&String> = unused.iter().copied().filter(|d| !is_async(d)).collect();
        assert!(
            outside.is_empty(),
            "{name}: conditional declares no call uses: {outside:?}"
        );
        // The exception's precondition: a declared async symbol with no
        // call of its own is legal only beside a sibling the module calls.
        if let Some(lone) = unused
            .iter()
            .find(|_| !s.referenced.iter().any(|r| is_async(r)))
        {
            panic!("{name}: {lone} is declared and no async symbol is called");
        }
    }
}

fn backend_sources() -> Vec<(String, String)> {
    let dir: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR")).join("src/backend");
    let mut files: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{} unreadable: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "rs"))
        .collect();
    files.sort();
    files
        .into_iter()
        .map(|p| {
            (
                p.file_name().unwrap().to_string_lossy().into_owned(),
                std::fs::read_to_string(&p).unwrap(),
            )
        })
        .collect()
}

/// The declares are derived, never assembled by hand: the only
/// `declare` text in the backend is the registry's rows.
#[test]
fn declare_text_lives_in_the_registry_alone() {
    let files = backend_sources();
    assert_eq!(files.len(), 6, "the backend's module split moved");
    for (name, text) in &files {
        let rows = text.matches("=> \"declare ").count();
        if name == "decls.rs" {
            assert_eq!(rows, RT_ABI.len(), "the registry's rows");
        } else {
            assert_eq!(rows, 0, "{name} carries declare text outside the registry");
            assert_eq!(
                text.matches("\"declare ").count(),
                0,
                "{name} carries a declare string outside the registry"
            );
        }
    }
}

/// The `libalm_rt.a` export-coverage pin (the 8.x4 lesson made law):
/// every non-intrinsic `RT_ABI` symbol — the whole vocabulary a module
/// may declare — must exist as a defined `T` symbol in the built
/// staticlib, or every module that uses it fails at link time. The two
/// `llvm.*` rows are compiler-provided intrinsics the runtime never
/// defines; they are the pin's named exclusion. The archive is the
/// test's own profile's (the test binary sits at
/// `target/<profile>/deps/`, so its grandparent is the workspace's
/// profile dir — never a hand-copied path), and a missing archive is a
/// loud failure, not a skip.
#[test]
fn rt_abi_vocabulary_is_exported_by_the_staticlib() {
    let archive = std::env::current_exe()
        .expect("the test binary's path")
        .parent()
        .and_then(|p| p.parent())
        .expect("deps/ has a parent")
        .join("libalm_rt.a");
    assert!(
        archive.exists(),
        "libalm_rt.a missing at {} — build the workspace first \
         (cargo build --workspace runs before cargo test --workspace)",
        archive.display()
    );

    let out = std::process::Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&archive)
        .output()
        .expect("nm runs");
    assert!(
        out.status.success(),
        "nm failed on {}: {}",
        archive.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let defined: std::collections::BTreeSet<String> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|l| {
            // `<value> T <symbol>` — the defined, exported text symbols.
            let mut parts = l.split_whitespace();
            let _value = parts.next()?;
            let kind = parts.next()?;
            (kind == "T").then(|| parts.next().unwrap_or_default().to_string())
        })
        .filter(|s| !s.is_empty())
        .collect();

    let mut checked = 0usize;
    let mut intrinsics = 0usize;
    let mut missing = Vec::new();
    for (id, _decl) in RT_ABI {
        if id.name().starts_with("llvm.") {
            intrinsics += 1;
            continue;
        }
        checked += 1;
        if !defined.contains(id.name()) {
            missing.push(id.name().to_string());
        }
    }
    assert!(
        missing.is_empty(),
        "libalm_rt.a dropped {} RT_ABI symbol(s) the backend may declare: {} \
         — a dropped #[no_mangle] links every user into an undefined symbol",
        missing.len(),
        missing.join(", ")
    );
    assert_eq!(
        (checked, intrinsics),
        (59, 2),
        "the registry's shape moved: 57 runtime rows + 2 llvm intrinsics is the law"
    );
}
