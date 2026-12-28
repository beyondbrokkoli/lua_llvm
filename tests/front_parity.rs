//! The front-end refusal/acceptance catalog pin and the 452-file front
//! sweep (parse determinism + catalog completeness).
//!
//! Header scanning happens in Rust on purpose: `grep` treats
//! `nul_string.lua` (a raw NUL inside) as binary and silently drops it
//! from `-l` lists; the harness may not lose cases to that.
//!
//! The negative cases run alm's RELEASE binary: the depth guard cases
//! recurse ~10 frames per nesting level to the 1024 limit, and a debug
//! build's frames overflow an 8 MiB stack before the guard can fire.
//! Release frames fit and the guard refuses at exactly the pinned
//! depth.

mod common;

use alm::dump::render_ast;
use common::{alm_bin, cases_dir, collect_lua_files, is_front_refusal, parse_on_big_stack};
use std::path::Path;
use std::process::Command;

/// One negative case: its FLAGS words, read from the `--` header
/// grammar (run.lua `parse_pins` keys).
struct Case {
    path: std::path::PathBuf,
    flags: Vec<String>,
}

impl Case {
    fn name(&self) -> String {
        self.path.file_name().unwrap().to_string_lossy().to_string()
    }

    /// The subset of FLAGS this surface owns; the other flags
    /// (`--exe`, `--module-root`) are not its to take. `--compat=`
    /// rides since I-42: the `*_luajit_rejected` refusals refuse only
    /// under their own preset, so the preset word must reach the CLI.
    fn surface_flags(&self) -> Vec<String> {
        self.flags
            .iter()
            .filter(|f| {
                f.starts_with("--index-base=")
                    || f.starts_with("--for-limit=")
                    || f.starts_with("--compat=")
            })
            .cloned()
            .collect()
    }
}

fn read_negative_cases(root: &Path) -> Vec<Case> {
    let mut cases = Vec::new();
    for entry in std::fs::read_dir(root).expect("corpus root readable") {
        let path = entry.expect("corpus entry").path();
        if path.extension().is_some_and(|e| e == "lua") {
            let text = std::fs::read_to_string(&path).expect("case readable");
            if text.lines().any(|l| l.starts_with("-- EXPECT_BUILD_FAIL:")) {
                let flags = text
                    .lines()
                    .find_map(|l| l.strip_prefix("-- FLAGS:"))
                    .map(|rest| rest.split_whitespace().map(str::to_string).collect())
                    .unwrap_or_default();
                cases.push(Case { path, flags });
            }
        }
    }
    cases.sort_by(|a, b| a.path.cmp(&b.path));
    cases
}

fn run(bin: &Path, args: &[String]) -> std::process::Output {
    let cwd = bin
        .parent()
        .and_then(|p| p.parent())
        .expect("binary two levels deep in its repo");
    Command::new(bin)
        .args(args)
        .current_dir(cwd)
        .env_remove("LD_LIBRARY_PATH")
        .output()
        .unwrap_or_else(|e| panic!("running {} failed: {e}", bin.display()))
}

#[test]
fn front_end_refusals_and_accepts_match_catalog() {
    let mine = alm_bin();
    assert!(
        mine.is_file(),
        "alm release binary {} missing — build it first: \
         cargo build --release (see the module comment for why debug \
         cannot carry the depth guard cases)",
        mine.display(),
    );
    let cases = read_negative_cases(&cases_dir());
    assert!(
        cases.len() >= 120,
        "negative-case inventory shrank to {}",
        cases.len()
    );
    assert!(
        cases.iter().any(|c| c.name() == "nul_string.lua"),
        "nul_string.lua lost from the negative inventory — the harness \
         must read binary-content cases (grep -l drops them)"
    );

    let mut checked = 0;
    for case in &cases {
        let name = case.name();
        if is_front_refusal(&name) {
            checked += 1;
            let mut alm_args = case.surface_flags();
            alm_args.push(case.path.display().to_string());
            let alm = run(&mine, &alm_args);
            assert_eq!(
                Some(1),
                alm.status.code(),
                "{name}: alm front refusal must exit 1"
            );
            assert!(
                alm.stdout.is_empty(),
                "{name}: alm printed to stdout on a refusal"
            );
            let alm_stderr = String::from_utf8_lossy(&alm.stderr);
            assert!(
                !alm_stderr.trim().is_empty(),
                "{name}: alm front refusal printed empty stderr"
            );
            assert!(
                !alm_stderr.contains("panicked at"),
                "{name}: alm ICE'd on front refusal:\n{alm_stderr}"
            );
        } else {
            // A later-tier negative case: the front end must accept it
            // (`--dump-ast` exits 0 with empty stderr).
            let mut alm_args = case.surface_flags();
            alm_args.push("--dump-ast".to_string());
            alm_args.push(case.path.display().to_string());
            let alm = run(&mine, &alm_args);
            assert!(
                alm.status.success() && alm.stderr.is_empty(),
                "{name}: not a front refusal, but alm's front end spoke:\n{}",
                String::from_utf8_lossy(&alm.stderr)
            );
        }
    }
    assert_eq!(
        checked,
        common::FRONT_REFUSALS.len(),
        "not every catalogued front refusal ran"
    );
}

#[test]
fn corpus_front_sweep_parses_clean_outside_catalog() {
    let root = cases_dir();
    let mut files = Vec::new();
    collect_lua_files(&root, &mut files);
    files.sort();
    assert!(
        files.len() >= 440,
        "corpus shrank to {} files — alm's corpus of record is 450",
        files.len(),
    );

    let mut refused: Vec<String> = Vec::new();
    for path in &files {
        let name = path.file_name().unwrap().to_string_lossy().to_string();
        let text = std::fs::read_to_string(path).unwrap();
        let first = parse_on_big_stack(path.clone(), text.clone());
        if !first.diagnostics.is_empty() {
            if !is_front_refusal(&name) {
                refused.push(format!("{name}: {}", first.diagnostics[0].render()));
            }
            continue;
        }
        // Determinism: an identical re-parse dumps byte-identically.
        let again = parse_on_big_stack(path.clone(), text);
        assert_eq!(
            render_ast(&first.ast),
            render_ast(&again.ast),
            "{name}: re-parse diverged"
        );
    }

    assert!(
        refused.is_empty(),
        "{} corpus files refused at the front outside the frozen catalog: {}",
        refused.len(),
        refused.join(" | "),
    );
}
