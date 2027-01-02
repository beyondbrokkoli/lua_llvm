//! Card F7 P0d — the §2d compiler stack overflow: SCC recursion ×
//! param-housing displacement store (reds first, measured at
//! `526e1d3` before the fix).
//!
//! Root cause (Phase 0 recon): a stored param mints a param-cell
//! ghost keyed `(fn_ptr, param)` (`functions.rs`), and the call-arg
//! extension (`infer.rs`) extends that ghost's `bases` with the
//! argument's aliases. On a self-recursive edge passing the stored
//! param through (verbatim, or through an alias), the argument's
//! aliases contain the callee's param-cell ghost itself, so the mint
//! becomes self-referential. The shape walk's fixpoint (`mod.rs`)
//! always runs a second pass, the then-arm read re-resolves through
//! the poisoned ghost, and `ghost_row_elem` (`rows.rs`) recursed into
//! its own bases forever: `fatal runtime error: stack overflow`,
//! rc 134, in every lane, at the analyze stage.
//!
//! RED ledger at `526e1d3` (both lanes `auto`/`compiled` unless
//! noted, before the fix — `_tmp_opencode/f7p0d/red_ledger.txt`):
//! * `s1` (the §2d verbatim), `s2` (scalar store twin), `s3` (do
//!   borrower), `s4` (caller borrower), `s8b` (self-fed permutation),
//!   `s9` (return-channel), `m3b` (param-permuted 2-cycle, both
//!   stored), `m4` (child-row 2-cycle), `m5` (uncalled self-rec),
//!   `m7` (asymmetric-site swap) — rc 134 stack overflow in both
//!   lanes. Ten crash faces, one root cause.
//! * `s5`/`s5b`/`s5c`/`s5d` (mutual) — refused by the standing F6b
//!   table-cycle wall; the mutual ghost cycle cannot even form (the shape
//!   walk resolves callees lexically — Card 3f's root-fn hoist resolves a
//!   later root global, but a cycle's first-walked member still declines, so
//!   both members converge impure and no ghost cycle forms).
//! * `s7` (captured table) / `s8` (permutation, one stored) —
//!   refused by the standing W7/W2 walls.
//! * `i2`/`i3`/`i4` (the P0b isolation trio) — clean at baseline.
//!
//! The fix (one patch, two hunks, zero runtime edits): the call-arg
//! extension never adds the ghost to its own bases (`s != g` — the
//! length-1 self-edge is a tautology, so dropping it drops no fact),
//! and `ghost_row_elem` walks its bases through a visited set (the
//! `ghost_base_closure` pattern). Length-≥2 ghost cycles are
//! intentionally PRESERVED (the variantC NO-GO measured that dropping
//! a cycle-closing edge leaves one SCC member permanently blind to
//! another member's sites); the visited set terminates with exact
//! SCC-collapsed join-fixpoint semantics.
//!
//! Post-fix invariants pinned here (suite count convention: 15 suite
//! tests = 13 `p0d_*` file pins + 2 common riders):
//! * the §2d verbatim and the clean recursive family compile and run
//!   sound in both lanes, zero leaks;
//! * `s3` lifts with the `alm_tbl_set_row_keep` keep receipt and runs
//!   `2` then `5` — the live borrower is spared across the recursive
//!   displacement;
//! * the 2-cycle spellings terminate cleanly into their expected
//!   standing refusal diagnostics — never rc 134;
//! * the uncalled self-recursive stored-param fn compiles and runs in
//!   both lanes on an empty-bases ghost;
//! * the standing one-row-one-owner refusal (`n4`) holds verbatim —
//!   the calibration anchor against any future `same_row` widening;
//! * `s9` compiles with the store lowering cleanly — its runtime
//!   execution is NOT pinned here: it belongs to the banked Stage
//!   2b-2 return-channel family (the no-store twin `n3` — recursive,
//!   read-only param, `return t[1]` — already double-frees at
//!   `526e1d3` in both lanes, so the return channel, not the store,
//!   owns that face).
//! * `s1b` (alias-forwarded recursion, 3-alloc caller-free drop) is
//!   deliberately NOT pinned: its no-store twin already leaks at
//!   `526e1d3`, so the face is pre-existing — banked for the handoff
//!   together with the latent 2-cycle one-level `same_row`
//!   unification exposure (unreachable today: every measured 2-cycle
//!   former is refused during the walk).

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f7_p0d_scc_param_pins")
}

fn write_case(name: &str, program: &str) -> PathBuf {
    let dir = scratch_dir();
    fs::create_dir_all(&dir).expect("scratch dir under target/");
    let p = dir.join(format!("{name}.lua"));
    fs::write(&p, program).expect("write case");
    p
}

struct Run {
    stdout: String,
    stderr: String,
    ok: bool,
}

/// Compile (and, on success, run) a standalone exe through the real
/// driver. Err(compile stderr) on refusal.
fn build_and_run(name: &str, flags: &[&str], program: &str) -> Result<Run, String> {
    let src = write_case(name, program);
    let exe = scratch_dir().join(name);
    let _ = fs::remove_file(&exe);
    let out = Command::new(alm_bin())
        .args(flags)
        .arg("-o")
        .arg(&exe)
        .arg("--exe")
        .arg(&src)
        .output()
        .expect("spawn alm");
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    let run = Command::new(&exe).output().expect("spawn exe");
    Ok(Run {
        stdout: String::from_utf8_lossy(&run.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&run.stderr).into_owned(),
        ok: run.status.success(),
    })
}

fn build_and_run_compiled(name: &str, program: &str) -> Result<Run, String> {
    build_and_run(name, &["--compile=compiled"], program)
}

fn build_and_run_auto(name: &str, program: &str) -> Result<Run, String> {
    build_and_run(name, &["--compile=auto"], program)
}

/// Check-only compile in `--compile=compiled`: Ok(()) or the refusal
/// stderr.
fn compile_compiled(name: &str, program: &str) -> Result<(), String> {
    let src = write_case(name, program);
    let out = Command::new(alm_bin())
        .arg("--compile=compiled")
        .arg(&src)
        .output()
        .expect("spawn alm");
    if out.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).into_owned())
    }
}

fn assert_clean(run: &Run, want_stdout: &str) {
    assert!(run.ok, "the exe exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want_stdout, "stdout drifted");
}

fn assert_refuses(name: &str, program: &str, needle: &str) {
    let err = compile_compiled(name, program).unwrap_err();
    assert!(
        err.contains(needle),
        "{name}: the refusal does not name its wall.\n-- wanted --\n{needle}\n-- got --\n{err}"
    );
    assert!(
        !err.contains("panicked at") && !err.contains("stack overflow"),
        "{name}: the refusal must be a clean named wall, not a crash \
         or an overflow:\n{err}"
    );
}

/// The displacement-keep LLVM receipt: the keep rides
/// `alm_tbl_set_row_keep` (the keep list spares the displaced row and
/// transfers its death to the borrower).
fn dump_llvm_compiled(name: &str, program: &str) -> String {
    let src = write_case(name, program);
    let out = Command::new(alm_bin())
        .arg("--compile=compiled")
        .arg("--dump-llvm")
        .arg(&src)
        .output()
        .expect("spawn alm");
    assert!(
        out.status.success(),
        "the dump must compile clean post-fix: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

const KEEP: &str = "alm_tbl_set_row_keep";
const W2_PARAM_STORE: &str = "stores into its parameter";

// --- the §2d verbatim face ---

const S1: &str = "\
local function f(n, src)
  if n <= 0 then
    src[1] = {5}
    return src[1][0]
  end
  return f(n - 1, src)
end
print(f(1, { {1}, {2} }))
";

#[test]
fn p0d_s1_verbatim_runs_compiled() {
    let run =
        build_and_run_compiled("p0d_s1_verbatim", S1).expect("the §2d verbatim compiles post-fix");
    assert_clean(&run, "5\n");
}

#[test]
fn p0d_s1_verbatim_runs_auto() {
    let run =
        build_and_run_auto("p0d_s1_verbatim_auto", S1).expect("the §2d verbatim compiles (auto)");
    assert_clean(&run, "5\n");
}

// --- the do-borrower face: the keep plan across the recursive
// displacement (the variant-A false-refusal calibration) ---

const S3: &str = "\
local function f(n, src)
  if n <= 0 then
    do
      local r = src[1]
      src[1] = {5}
      print(r[0])
    end
    return src[1][0]
  end
  return f(n - 1, src)
end
print(f(1, { {1}, {2} }))
";

#[test]
fn p0d_s3_do_borrower_keep_runs() {
    let run = build_and_run_compiled("p0d_s3_do_borrower", S3)
        .expect("the recursive displacement with a live borrower compiles");
    assert_clean(&run, "2\n5\n");
}

#[test]
fn p0d_s3_keep_receipt_in_llvm() {
    let ll = dump_llvm_compiled("p0d_s3_keep_ll", S3);
    assert!(
        ll.contains(KEEP),
        "the displacing store through the recursive frame must ride \
         the keep lowering:\n{ll}"
    );
}

// --- the clean recursive family ---

const S2: &str = "\
local function f(n, src)
  if n <= 0 then
    src[1] = 5
    return src[1]
  end
  return f(n - 1, src)
end
print(f(1, {10, 20}))
";

#[test]
fn p0d_s2_scalar_store_runs() {
    let run = build_and_run_compiled("p0d_s2_scalar", S2).expect("the scalar twin compiles");
    assert_clean(&run, "5\n");
}

const S6: &str = "\
local function f(n)
  local src = { {1}, {2} }
  if n <= 0 then
    src[1] = {5}
    return src[1][0]
  end
  return f(n - 1)
end
print(f(1))
";

#[test]
fn p0d_s6_local_housing_rec_runs() {
    let run = build_and_run_compiled("p0d_s6_local_housing", S6)
        .expect("the local-housing recursion compiles");
    assert_clean(&run, "5\n");
}

const S8B: &str = "\
local function f(n, a, b)
  if n <= 0 then
    a[1] = {5}
    return a[1][0]
  end
  return f(n - 1, a, a)
end
print(f(1, { {1}, {2} }, { {3}, {4} }))
";

#[test]
fn p0d_s8b_self_fed_permutation_runs() {
    let run =
        build_and_run_compiled("p0d_s8b_self_fed", S8B).expect("the self-fed permutation compiles");
    assert_clean(&run, "5\n");
}

// --- the 2-cycle spellings: terminate into standing walls, never
// rc 134 (the m3b/m4/m7 faces crash both lanes at `526e1d3`) ---

const M3B: &str = "\
local function f(n, a, b)
  if n <= 0 then
    a[1] = {5}
    b[1] = {6}
    return a[1][0]
  end
  return f(n - 1, b, a)
end
print(f(1, { {1}, {2} }, { {3}, {4} }))
";

#[test]
fn p0d_m3b_param_swap_2cycle_refuses() {
    assert_refuses("p0d_m3b_swap", M3B, W2_PARAM_STORE);
}

const M4: &str = "\
local function f(n, src)
  if n <= 0 then
    src[1] = {5}
    return src[1][0]
  end
  local r = src[1]
  return f(n - 1, r)
end
print(f(1, { { {1} }, { {2} } }))
";

#[test]
fn p0d_m4_child_row_2cycle_refuses() {
    assert_refuses("p0d_m4_child_row", M4, "calls are monomorphic");
}

const M7: &str = "\
local function f(n, a, b)
  if n <= 0 then
    a[1] = {5}
    b[1] = {6}
    return a[1][0]
  end
  return f(n - 1, b, a)
end
local s1 = { {1}, {2} }
local s2 = { {3}, {4} }
print(f(1, s1, s2))
";

#[test]
fn p0d_m7_asymmetric_site_swap_refuses() {
    assert_refuses("p0d_m7_asymmetric", M7, W2_PARAM_STORE);
}

// --- the uncalled self-recursive stored-param fn: the empty-bases
// ghost (the extension's `s != g` skip leaves `bases` empty) must
// carry no hidden non-empty assumption, in every lane ---

const M5: &str = "\
local function f(n, src)
  if n <= 0 then
    src[1] = {5}
    return src[1][0]
  end
  return f(n - 1, src)
end
print(\"done\")
";

#[test]
fn p0d_m5_uncalled_self_rec_runs_both_lanes() {
    let run = build_and_run_compiled("p0d_m5_uncalled_compiled", M5)
        .expect("the uncalled self-recursion compiles (compiled)");
    assert_clean(&run, "done\n");
    let run = build_and_run_auto("p0d_m5_uncalled_auto", M5)
        .expect("the uncalled self-recursion compiles (auto)");
    assert_clean(&run, "done\n");
}

// --- the standing one-row-one-owner refusal: the calibration anchor
// against any future `same_row` widening (the variant-A false
// refusal looked exactly like this law; n4 is the genuine face) ---

const N4: &str = "\
local function f(src)
  local r = src[1]
  local q = src[1]
  src[1] = {5}
  return r[0] + q[0]
end
print(f({ {1}, {2} }))
";

#[test]
fn p0d_n4_double_read_standing_refusal() {
    assert_refuses("p0d_n4_double_read", N4, "already owned by");
}

// --- the return-channel face: compile-only. The §2d crash is gone
// and the store lowers cleanly; the exe is deliberately NOT built or
// run — the runtime face is the banked Stage 2b-2 return-channel
// family (the no-store twin n3 — recursive, read-only param,
// `return t[1]` — already double-frees at `526e1d3` in both lanes,
// so the return channel, not the store, owns that face). ---

const S9: &str = "\
local function f(n, src)
  if n <= 0 then
    src[1] = {5}
    return src[1]
  end
  return f(n - 1, src)
end
print(f(1, { {1}, {2} })[0])
";

#[test]
fn p0d_s9_compiles_no_crash_store_lowers() {
    compile_compiled("p0d_s9_compile_only", S9)
        .expect("the return-channel spelling compiles post-fix (it crashed the compiler pre-fix)");
    let ll = dump_llvm_compiled("p0d_s9_store_ll", S9);
    assert!(
        ll.contains("call void @alm_tbl_set_row("),
        "the displacing store must lower cleanly:\n{ll}"
    );
}
