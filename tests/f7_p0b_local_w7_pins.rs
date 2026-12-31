//! Card F7 P0b — the W7 block-scoped keep-death crash for fn-local
//! housings (reds first, measured at `a96ba84` before the fix).
//!
//! Root cause (Phase 0/0b recon): the compiled lane's displacement-keep
//! planner is the `FrameBorrowProbe`, whose frame model only classified
//! param/capture housings — a fn-local constructor housing classified
//! `FrameKind::Other`, so `local r = src[1]` recorded no borrower, the
//! displacing store lowered keepless (`alm_tbl_set_row`, empty keeps),
//! the runtime reclaimed the displaced row inline (`reclaim_lane` with
//! empty keeps → `FREE_POISON_ESIZE`), and the walk's detached release
//! for the borrower (do-exit / rebind / fn-exit — all walk-level,
//! mode-independent) hit the corpse: rc 134.
//!
//! RED ledger at `a96ba84` (compiled lane, before the fix):
//! * `w7_plain` / `a2` / `a3` / `b_if` / `c_nested_do` / `k1` / `k3` /
//!   `k4` / `k6a` / `k6b` / `k7a` / `m1b` / `m4` / `m5` / `m6(false)` /
//!   `m7b` / `k8b` / `f_early_return` / `h_rebind` — rc 134 (`alm
//!   fatal`), three faces: `release of an already released row`,
//!   `presence test on a released row` (the row dies AT the store — the
//!   §4a teardown guess disproven), `load through a released row`.
//! * `j_scc_w7_local` — the standing default lane (`--compile=auto`)
//!   crashed too, through the SCC marks.
//! * `c_while` / `g_break_while` — rc 134 (loop faces; post-fix they
//!   refuse cleanly on the standing W7 wall).
//!
//! Post-fix invariants pinned here:
//! * every crashing face runs clean (or refuses cleanly where the walk
//!   cannot prove the shape: loops, captured shadows — the k2 wall
//!   precedent); the returned-borrower face itself lifted at Stage
//!   2b-2a (the ret-summary death transfer rematches the keep onto the
//!   caller's receiving binding), so `k8b` below is now a Class-2
//!   sound-run pin in both lanes, with the genuinely non-liftable
//!   conditional param swap kept as its paired negative;
//! * the over-refusal traps hold: `src[1] = fresh` (a local move into a
//!   slot), `{ row }` (a local park), `src = nil` / conditional rebind
//!   of a local housing, and the uncaptured same-scope shadow all stay
//!   accepted exactly as before;
//! * `e_param_housing` / `d_root_w7prime` regress: the param/root keep
//!   plans are untouched;
//! * `m3` stays refused by the pre-existing lifetime layer (table
//!   aliases move — both lanes), `k2` keeps its checker wall.
//!
//! Adjacent pre-existing findings logged, NOT fixed here (their own
//! cards): (a) the compiler stack overflow on recursion + param-housing
//! displacement store (`i1_rec_no_do.lua`, both lanes, pre-existing at
//! `eb24eaf`); (b) `m6`'s 1-allocation leak at exit on the
//! nil-release+store conditional-join face — pre-existing in the auto
//! lane at `a96ba84`, and the compiled lane reaches the same exit state
//! once the crash is fixed; the m6 pin below locks the leak's exact
//! current face so its card flips it loudly.

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f7_p0b_local_w7_pins")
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
        !err.contains("panicked at") && !err.contains("Undeclared variable"),
        "{name}: the refusal must be a clean named wall, not a crash \
         or a bare resolver error:\n{err}"
    );
}

/// the displacement-keep LLVM receipt: the gated store rides
/// `alm_tbl_set_row_keep` (the keep list spares the displaced row and
/// transfers its death to the borrower), never the bare
/// `alm_tbl_set_row` at a borrower-backed displacement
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
        "the dump compiled clean pre-fix; post-fix it must too: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

const W7: &str = "while a local of this frame still borrows";
const W7P: &str = "is stored over while a local of this frame";
const LIFETIME: &str = "may be moved here";

// --- the sealed face: w7_plain.lua (HANDOFF_POST_F7P0.md §4a) ---

const W7_PLAIN: &str = "\
local f = function()
  local src = { {1}, {2} }
  do
    local r = src[1]
    src[1] = {5}
  end
  return src[1][0]
end
print(f())
";

#[test]
fn p0b_w7_plain_do_block_local_housing() {
    // the sealed §4a face: rc 134 (`release of an already released row`)
    // at a96ba84. The fn-local ctor housing must plan its keep exactly
    // like the inline lane's ownership instance does.
    let run = build_and_run_compiled("p0b_w7_plain", W7_PLAIN).expect("the w7_plain face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_w7_plain_llvm_keep_receipt() {
    // the mechanism receipt: the displacement store rides
    // alm_tbl_set_row_keep with the borrower in the keep list, and the
    // death completes through alm_tbl_free_detached — the auto lane's
    // exact runtime-call shape.
    let ll = dump_llvm_compiled("p0b_w7_plain_ll", W7_PLAIN);
    assert!(
        ll.contains("call void @alm_tbl_set_row_keep("),
        "the gated store must ride alm_tbl_set_row_keep:\n{}",
        ll
    );
    assert!(
        ll.contains("call void @alm_tbl_free_detached("),
        "the borrower's death completes through alm_tbl_free_detached:\n{}",
        ll
    );
}

// --- the store-time-death proof shape ---

#[test]
fn p0b_a2_read_after_store_inside_do() {
    // the recon's decisive probe: the borrower is READ after the store,
    // inside the do — pre-fix rc 134 `presence test on a released row`
    // proved the row died at the store (the §4a teardown-ordering guess
    // was wrong). Post-fix the keep spares the row: r reads 2, the
    // housing's slot reads 5.
    let run = build_and_run_compiled(
        "p0b_a2_read_after_store",
        "\
local f = function()
  local src = { {1}, {2} }
  do
    local r = src[1]
    src[1] = {5}
    print(r[0])
  end
  return src[1][0]
end
print(f())
",
    )
    .expect("the read-after-store face compiles");
    assert_clean(&run, "2\n5\n");
}

// --- the unblocked P0 §4a do-pop prune pin ---

#[test]
fn p0b_a3_two_sequential_dos_prune() {
    // HANDOFF_POST_F7P0.md §4a: "This face is why the probe's do-pop
    // prune has no direct pin — any in-body same-depth store-keep shape
    // hits it." With the housing planned, the first do's borrower is
    // retired at its pop (prune_borrowers), the second do's fresh r
    // plans its own keep, and nothing refuses: the prune now has its
    // direct pin.
    let run = build_and_run_compiled(
        "p0b_a3_two_dos",
        "\
local f = function()
  local src = { {1}, {2} }
  do
    local r = src[1]
    print(r[0])
  end
  do
    local r = src[1]
    src[1] = {5}
  end
  return src[1][0]
end
print(f())
",
    )
    .expect("the two-do prune face compiles");
    assert_clean(&run, "2\n5\n");
}

// --- the remaining crash family ---

#[test]
fn p0b_b_if_block() {
    let run = build_and_run_compiled(
        "p0b_b_if_block",
        "\
local f = function()
  local src = { {1}, {2} }
  if true then
    local r = src[1]
    src[1] = {5}
  end
  return src[1][0]
end
print(f())
",
    )
    .expect("the if-block face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_c_nested_do() {
    let run = build_and_run_compiled(
        "p0b_c_nested_do",
        "\
local f = function()
  local src = { {1}, {2} }
  do
    do
      local r = src[1]
      src[1] = {5}
    end
  end
  return src[1][0]
end
print(f())
",
    )
    .expect("the nested-do face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_f_early_return_diverting_exit() {
    // the appendage's diverting-exit probe: the death fires on the
    // return edge against a spared row — no double-fire, no skip.
    let run = build_and_run_compiled(
        "p0b_f_early_return",
        "\
local f = function()
  local src = { {1}, {2} }
  do
    local r = src[1]
    src[1] = {5}
    return 9
  end
end
print(f())
",
    )
    .expect("the early-return face compiles");
    assert_clean(&run, "9\n");
}

#[test]
fn p0b_h_rebind_before_exit() {
    // the appendage's rebind probe: the rebind fires the walk's
    // rebind-release on the old (spared) row; the do-exit release on the
    // re-bound, still-housed row is a detached no-op.
    let run = build_and_run_compiled(
        "p0b_h_rebind_before_exit",
        "\
local f = function()
  local src = { {1}, {2} }
  do
    local r = src[1]
    src[1] = {5}
    r = src[0]
  end
  return src[1][0]
end
print(f())
",
    )
    .expect("the rebind face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_j_scc_default_lane() {
    // the lane-invariance face: once the fn is SCC-marked through
    // recursion, the STANDING default lane crashed too (rc 134). The
    // same probe plan must close it with no mode flag.
    let run = build_and_run_auto(
        "p0b_j_scc_auto",
        "\
local function f(n)
  local src = { {1}, {2} }
  do
    local r = src[1]
    src[1] = {5}
  end
  if n <= 0 then return src[1][0] end
  return f(n - 1)
end
print(f(1))
",
    )
    .expect("the SCC default-lane face compiles");
    assert_clean(&run, "5\n");
}

// --- the sibling local-housing faces (Phase 0b battery) ---

#[test]
fn p0b_k1_same_scope_no_do() {
    // pre-fix: rc 134 `load through a released row` — the hole is not
    // do-specific.
    let run = build_and_run_compiled(
        "p0b_k1_same_scope",
        "\
local f = function()
  local src = { {1}, {2} }
  local r = src[1]
  src[1] = {5}
  return r[0] + src[1][0]
end
print(f())
",
    )
    .expect("the same-scope face compiles");
    assert_clean(&run, "7\n");
}

#[test]
fn p0b_k3_index_derived_housing() {
    // the FrameRow(Local) face: the housing is itself a borrowed row of
    // a local housing. Pre-fix rc 134; post-fix the borrow lands on the
    // housing's root identity and the store plans its keep — matching
    // the auto lane exactly.
    let run = build_and_run_compiled(
        "p0b_k3_nested_row",
        "\
local f = function()
  local g = { { {1}, {2} } }
  local row = g[0]
  do
    local r = row[1]
    row[1] = {5}
  end
  return row[1][0]
end
print(f())
",
    )
    .expect("the index-derived-housing face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_k4_bare_decl_assign() {
    // the assignment path classifies identically to the decl path.
    let run = build_and_run_compiled(
        "p0b_k4_bare_decl",
        "\
local f = function()
  local src
  src = { {1}, {2} }
  do
    local r = src[1]
    src[1] = {5}
  end
  return src[1][0]
end
print(f())
",
    )
    .expect("the bare-decl-assign face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_k6a_cond_displace() {
    // conditional displacement: the true call keeps, the false call
    // never displaces (the detached release no-ops on a housed row).
    let run = build_and_run_compiled(
        "p0b_k6a_cond",
        "\
local f = function(c)
  local src = { {1}, {2} }
  local r = src[1]
  if c then src[1] = {5} end
  return r[0] + src[1][0]
end
print(f(true))
print(f(false))
",
    )
    .expect("the conditional-displace face compiles");
    assert_clean(&run, "7\n4\n");
}

#[test]
fn p0b_k6b_bare_decl_cond_displace() {
    // the P0 bare-decl borrower path under a conditional store.
    let run = build_and_run_compiled(
        "p0b_k6b_bare_cond",
        "\
local f = function(c)
  local r
  local src = { {1}, {2} }
  r = src[1]
  if c then src[1] = {5} end
  return r[0] + src[1][0]
end
print(f(true))
print(f(false))
",
    )
    .expect("the bare-decl conditional face compiles");
    assert_clean(&run, "7\n4\n");
}

#[test]
fn p0b_k7a_rebind_borrower() {
    // the borrower rebinds to another slot, then THAT slot is
    // displaced: the probe retires the old borrow at the rebind and
    // records the new one.
    let run = build_and_run_compiled(
        "p0b_k7a_rebind",
        "\
local f = function()
  local src = { {1}, {2} }
  do
    local r = src[1]
    r = src[0]
    src[0] = {9}
  end
  return src[0][0]
end
print(f())
",
    )
    .expect("the rebind-borrower face compiles");
    assert_clean(&run, "9\n");
}

#[test]
fn p0b_m1b_move_local_with_borrower() {
    // `src[1] = fresh` with a borrower on the displaced row: the move
    // into a local housing's slot must plan its keep, not refuse.
    let run = build_and_run_compiled(
        "p0b_m1b_move_borrower",
        "\
local f = function()
  local src = { {1}, {2} }
  local fresh = {5}
  do
    local r = src[1]
    src[1] = fresh
    print(r[0])
  end
  return src[1][0]
end
print(f())
",
    )
    .expect("the local-move face compiles");
    assert_clean(&run, "2\n5\n");
}

#[test]
fn p0b_m4_do_assign_outer() {
    // the visit_assignment scope-targeting bug's live face: src and r
    // are assigned INSIDE the do but declared outside. Pre-fix the
    // probe wrote the updated kinds into the do's scope (dropped at the
    // pop) — rc 134 `load through a released row`. Post-fix the update
    // lands in the binding's own scope and survives the pop.
    let run = build_and_run_compiled(
        "p0b_m4_do_assign_outer",
        "\
local f = function()
  local src
  local r
  do
    src = { {1}, {2} }
    r = src[1]
  end
  src[1] = {5}
  return r[0] + src[1][0]
end
print(f())
",
    )
    .expect("the do-assign-outer face compiles");
    assert_clean(&run, "7\n");
}

#[test]
fn p0b_m5_cross_alias_nested() {
    // the borrow rides a row of a row: r = row[1] where row = g[0], and
    // the store is spelled g[0][1] — the root identities must unify the
    // two spellings.
    let run = build_and_run_compiled(
        "p0b_m5_cross_nested",
        "\
local f = function()
  local g = { { {1}, {2} } }
  local row = g[0]
  do
    local r = row[1]
    g[0][1] = {5}
  end
  return row[1][0]
end
print(f())
",
    )
    .expect("the cross-spelling face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_m6_cond_nil_join_runs() {
    // the conditional nil-release + store join: the join must keep the
    // tracked kind (never downgrade to Other) and union the roots.
    // Pre-fix: printed 2 then rc 134. Post-fix both calls answer.
    // Card 2 (the detached-ghost leak genus) flipped this pin from the
    // 1-alloc leak face to a clean 0-leak bar: the housing release at
    // `src = nil` now marks the spared borrower ghost into the
    // detached channel (its death is planned at the return) and the
    // runtime marks the spared row detached when the housing free
    // spares it, so the return's free_detached actually frees. Both
    // lanes, both calls, zero leaks, exact output.
    for lane in [
        (
            "auto",
            build_and_run_auto as fn(&str, &str) -> Result<Run, String>,
        ),
        (
            "compiled",
            build_and_run_compiled as fn(&str, &str) -> Result<Run, String>,
        ),
    ] {
        let run = lane.1(
            &format!("p0b_m6_cond_nil_{}", lane.0),
            "\
local f = function(c)
  local src = { {1}, {2} }
  local r = src[1]
  if c then src = nil else src[1] = {5} end
  return r[0]
end
print(f(true))
print(f(false))
",
        )
        .expect("the conditional-nil-join face compiles");
        assert_clean(&run, "2\n2\n");
    }
}

// --- the over-refusal traps: the accepted surface must NOT tighten ---

#[test]
fn p0b_m1a_move_local_into_slot_stays_clean() {
    // `src[1] = fresh` with no borrower: the move-into-slot refuse must
    // stay scoped to Param|Capture values — a local table moves freely.
    let run = build_and_run_compiled(
        "p0b_m1a_move",
        "\
local f = function()
  local src = { {1}, {2} }
  local fresh = {5}
  src[1] = fresh
  return src[1][0]
end
print(f())
",
    )
    .expect("the local-move-no-borrower face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_m2_park_local_in_ctor_stays_clean() {
    // `{ row }` parks a LOCAL table into a fresh ctor — the park refuse
    // must stay scoped to Param|Capture values.
    let run = build_and_run_compiled(
        "p0b_m2_park",
        "\
local f = function()
  local row = {1}
  local t = { row }
  return t[0][0]
end
print(f())
",
    )
    .expect("the local-park face compiles");
    assert_clean(&run, "1\n");
}

#[test]
fn p0b_k5a_housing_overwrite_stays_clean() {
    // the housing itself is re-bound over while a borrower holds its
    // row — sound today through the walk-level rebind keeps; the probe
    // must not start refusing it.
    let run = build_and_run_compiled(
        "p0b_k5a_overwrite",
        "\
local f = function()
  local src = { {1}, {2} }
  local r = src[1]
  src = { {9} }
  return r[0]
end
print(f())
",
    )
    .expect("the housing-overwrite face compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0b_k5b_housing_nil_release_stays_clean() {
    // `src = nil` on a LOCAL housing must stay legal — the release
    // refuse is Param|Capture-only (the nil-release's keeps flow through
    // the walk-level facts).
    let run = build_and_run_compiled(
        "p0b_k5b_nil",
        "\
local f = function()
  local src = { {1}, {2} }
  local r = src[1]
  src = nil
  return r[0]
end
print(f())
",
    )
    .expect("the local-nil-release face compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0b_m7a_shadow_uncaptured_stays_clean() {
    // the uncaptured same-scope shadow: the pre-bind retire drops the
    // old borrower's entries, the store keeps nothing (nobody holds the
    // displaced row), and the fresh binding plans nothing. The P0
    // retire discipline must survive the roots rework.
    let run = build_and_run_compiled(
        "p0b_m7a_shadow",
        "\
local f = function()
  local src = { {1}, {2} }
  local r = src[1]
  local r = src[0]
  src[1] = {5}
  return r[0] + src[1][0]
end
print(f())
",
    )
    .expect("the uncaptured shadow face compiles");
    assert_clean(&run, "6\n");
}

// --- the clean walls (crash -> refusal, the k2 precedent) ---

#[test]
fn p0b_c_while_refuses() {
    // pre-fix rc 134 inside the loop; the loop gate keeps the wall.
    assert_refuses(
        "p0b_c_while",
        "\
local f = function()
  local src = { {1}, {2} }
  local i = 0
  while i < 1 do
    local r = src[1]
    src[1] = {5}
    i = i + 1
  end
  return src[1][0]
end
print(f())
",
        W7,
    );
}

#[test]
fn p0b_g_break_while_refuses() {
    assert_refuses(
        "p0b_g_break_while",
        "\
local f = function()
  local src = { {1}, {2} }
  local i = 0
  while i < 3 do
    local r = src[1]
    src[1] = {5}
    i = i + 1
    if i == 2 then break end
  end
  return src[1][0]
end
print(f())
",
        W7,
    );
}

#[test]
fn p0b_k8b_returned_borrower_runs_sound() {
    // the returned gate LIFTED at Stage 2b-2a: the borrower escapes
    // through the return and the ret-summary death transfer rematches
    // the displaced row's keep onto the caller's receiving binding
    // (`local row = f()`), whose scope exit fires the single free — the
    // returned row is alive at the read. Pre-fix the row was freed
    // keepless and the returned row was a corpse (rc 134 presence-test
    // at the root read); through wip4 the shape refused on the standing
    // W7 wall. Class-2 sound-run pin: both lanes, zero leaks. The
    // genuinely non-liftable conditional param swap stays refused by
    // the per-inline-instance wall in the paired negative below.
    let program = "\
local f = function()
  local src = { {1}, {2} }
  local r = src[1]
  src[1] = {5}
  return r
end
local row = f()
print(row[0])
";
    let run = build_and_run_compiled("p0b_k8b_returned", program)
        .expect("the returned borrower lifts at Stage 2b-2a (compiled)");
    assert_clean(&run, "2\n");
    let run = build_and_run_auto("p0b_k8b_returned_auto", program)
        .expect("the returned borrower runs sound in the default lane");
    assert_clean(&run, "2\n");
}

#[test]
fn p0b_k8b_conditional_param_swap_refuses() {
    // the paired negative: the CONDITIONAL param-row displacement (the
    // swap idiom on a param housing under `if c`) is the genuinely
    // non-liftable returned-borrower shape — the keep verdict is
    // per-inline-instance and a param row's conditional displacement
    // cannot express the arm-scoped scope-exit ownership. The
    // local-housing twin (pd_cond_return_remap) lifts; the param face
    // keeps the W7 wall. (The default lane refuses the same spelling
    // earlier, at the type layer — the joined call result types `?`.)
    assert_refuses(
        "p0b_k8b_cond_param_swap",
        "\
local function f(t, c)
  local old = t[0]
  if c then t[0] = {9} end
  return old
end
local a = { {1} }
print(f(a, 1)[0])
",
        W7,
    );
}

#[test]
fn p0b_m7b_shadow_captured_refuses() {
    // the captured same-scope shadow: the old borrower's entry survives
    // the re-decl and the store refuses (P0's refusal-only mark), where
    // pre-fix the captured row was displaced keepless and g() read the
    // corpse (rc 134).
    assert_refuses(
        "p0b_m7b_shadow_captured",
        "\
local f = function()
  local src = { {1}, {2} }
  local r = src[1]
  local g = function() return r[0] end
  local r = src[0]
  src[1] = {5}
  return r[0] + g() + src[1][0]
end
print(f())
",
        W7,
    );
}

#[test]
fn p0b_k2_call_result_housing_wall_unchanged() {
    // the call-returned housing keeps its checker wall — the P0b rework
    // must not bypass compiled_call_result_store_plan's mint gate.
    assert_refuses(
        "p0b_k2_call_result",
        "\
local make = function() return { {1}, {2} } end
local f = function()
  local src = make()
  do
    local r = src[1]
    src[1] = {5}
  end
  return src[1][0]
end
print(f())
",
        W7P,
    );
}

#[test]
fn p0b_m3_table_alias_lifetime_refusal_unchanged() {
    // table aliases MOVE in this surface (both lanes, pre-existing) —
    // the alias-inherit path is belt-and-suspenders, and the lifetime
    // layer's refusal is the standing law for this spelling.
    let err = compile_compiled(
        "p0b_m3_alias",
        "\
local f = function()
  local src = { {1}, {2} }
  local a = src
  do
    local r = a[1]
    src[1] = {5}
  end
  return src[1][0]
end
print(f())
",
    )
    .unwrap_err();
    assert!(
        err.contains(LIFETIME),
        "the alias move must keep its lifetime refusal:\n{err}"
    );
}

// --- regressions: the previously-sound plans are untouched ---

#[test]
fn p0b_e_param_housing_regression() {
    let run = build_and_run_compiled(
        "p0b_e_param",
        "\
local f = function(src)
  do
    local r = src[1]
    src[1] = {5}
  end
  return src[1][0]
end
local s = { {1}, {2} }
print(f(s))
",
    )
    .expect("the param-housing face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_e_param_housing_llvm_keep_receipt() {
    let ll = dump_llvm_compiled(
        "p0b_e_param_ll",
        "\
local f = function(src)
  do
    local r = src[1]
    src[1] = {5}
  end
  return src[1][0]
end
local s = { {1}, {2} }
print(f(s))
",
    );
    assert!(
        ll.contains("call void @alm_tbl_set_row_keep("),
        "the param-housing keep plan must still ride the gated store:\n{}",
        ll
    );
}

#[test]
fn p0b_d_root_w7prime_regression() {
    // the root-level twin: its keep comes from the ownership builder's
    // root instance, untouched by the probe rework.
    let run = build_and_run_compiled(
        "p0b_d_root",
        "\
local src = { {1}, {2} }
do
  local r = src[1]
  src[1] = {5}
end
print(src[1][0])
",
    )
    .expect("the root W7' twin compiles");
    assert_clean(&run, "5\n");
}

// --- the wip2 type-gate + path-indexed roots battery (reds measured at
// --- wip1: three rc-134 ICEs at bridges.rs:80, five false W7 refusals
// --- on everyday scalar shapes, and the pre-existing param ICE/false
// --- refusals the type-blind probe carried since Stage 2a) ---

#[test]
fn p0b_n1_scalar_straight_runs() {
    // wip1: false W7 refusal (x in return-operand position). The scalar
    // read's recorded register type refuses the borrow outright.
    let run = build_and_run_compiled(
        "p0b_n1_scalar",
        "\
local f = function()
  local t = {10, 20}
  local x = t[0]
  t[0] = x + 1
  return x + t[0]
end
print(f())
",
    )
    .expect("the scalar straight-line face compiles");
    assert_clean(&run, "21\n");
}

#[test]
fn p0b_n1c_scalar_not_returned_runs() {
    // wip1: rc 134 ICE at bridges.rs:80 — the plan carried the integer
    // register into a pointer keep. The borrower's own type gates it.
    let run = build_and_run_compiled(
        "p0b_n1c_scalar",
        "\
local f = function()
  local t = {10, 20}
  local x = t[0]
  t[0] = x + 1
  print(x)
  return t[0] + 100
end
print(f())
",
    )
    .expect("the scalar no-return face compiles");
    assert_clean(&run, "10\n111\n");
}

#[test]
fn p0b_n2_scalar_loop_runs() {
    // wip1: false W7 refusal on an everyday integer-array loop
    // (`t[?]` wildcard spelling). The type gate closes it before the
    // loop gate can fire.
    let run = build_and_run_compiled(
        "p0b_n2_scalar_loop",
        "\
local f = function()
  local t = {1, 2, 3}
  local i = 0
  while i < 3 do
    local x = t[i]
    t[i] = x + 1
    i = i + 1
  end
  return t[0] + t[1] + t[2]
end
print(f())
",
    )
    .expect("the scalar loop face compiles");
    assert_clean(&run, "9\n");
}

#[test]
fn p0b_n3_nested_scalar_row_store_runs() {
    // wip1: false W7 refusal — the flattened spelling recorded the
    // scalar x as a borrower of src's slot 1.
    let run = build_and_run_compiled(
        "p0b_n3_nested_scalar",
        "\
local f = function()
  local src = { {10, 20}, {30, 40} }
  local x = src[0][1]
  src[1] = {50, 60}
  return x + src[1][0]
end
print(f())
",
    )
    .expect("the nested-scalar face compiles");
    assert_clean(&run, "70\n");
}

#[test]
fn p0b_n3c_nested_scalar_not_returned_runs() {
    // wip1: rc 134 ICE (scalar-in-row-keep) — x is an i64 read from
    // src[0]'s cell, and the row store src[1] planned it as a keep.
    let run = build_and_run_compiled(
        "p0b_n3c_nested_scalar",
        "\
local f = function()
  local src = { {10, 20}, {30, 40} }
  local x = src[0][1]
  src[1] = {50, 60}
  print(x)
  return 7
end
print(f())
",
    )
    .expect("the nested-scalar no-return face compiles");
    assert_clean(&run, "20\n7\n");
}

#[test]
fn p0b_n4_field_store_keep_receipt() {
    // the field-store face: at a96ba84 this was a live pre-existing UAF
    // (rc 134); wip1 fixed it and wip2 must hold — the field spelling
    // desugars into IndexAssign with a String key, and the store plans
    // its keep.
    let run = build_and_run_compiled(
        "p0b_n4_field",
        "\
local f = function()
  local src = { a = {1}, b = {2} }
  do
    local r = src.a
    src.a = {5}
  end
  return src.a[0]
end
print(f())
",
    )
    .expect("the field-store face compiles");
    assert_clean(&run, "5\n");
    let ll = dump_llvm_compiled(
        "p0b_n4_field_ll",
        "\
local f = function()
  local src = { a = {1}, b = {2} }
  do
    local r = src.a
    src.a = {5}
  end
  return src.a[0]
end
print(f())
",
    );
    assert!(
        ll.contains("call void @alm_tbl_set_row_keep("),
        "the field store must ride the gated store:\n{}",
        ll
    );
}

#[test]
fn p0b_n5a_row_self_hit_loop_runs() {
    // the row[0] self-hit: wip1's flat root keying made the row hit
    // ITSELF (borrower path == query path), refusing a legal loop
    // store. Path-indexed: the row's own borrower path is a strict
    // ANCESTOR of the store's path — never a hit.
    let run = build_and_run_compiled(
        "p0b_n5a_row_self_loop",
        "\
local f = function()
  local g = { { {1}, {2} } }
  local row = g[0]
  local i = 0
  while i < 1 do
    row[0] = {5}
    i = i + 1
  end
  return row[0][0]
end
print(f())
",
    )
    .expect("the row self-hit loop face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_n5b_row_self_hit_return_runs() {
    let run = build_and_run_compiled(
        "p0b_n5b_row_self_return",
        "\
local f = function()
  local g = { { {1}, {2} } }
  local row = g[0]
  row[0] = {5}
  return row
end
local r = f()
print(r[0][0])
",
    )
    .expect("the row self-hit return face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_n6a_param_scalar_straight_runs() {
    // the PRE-EXISTING false refusal (the probe was type-blind for
    // param housings since Stage 2a): refused at a96ba84, sound in the
    // inline lane all along.
    let run = build_and_run_compiled(
        "p0b_n6a_param_scalar",
        "\
local f = function(t)
  local x = t[0]
  t[0] = x + 1
  return x + t[0]
end
print(f({10, 20}))
",
    )
    .expect("the param scalar face compiles");
    assert_clean(&run, "21\n");
}

#[test]
fn p0b_n6b_param_scalar_loop_runs() {
    // the pre-existing param loop refusal, closed by the same gate.
    let run = build_and_run_compiled(
        "p0b_n6b_param_loop",
        "\
local f = function(t)
  local i = 0
  while i < 3 do
    local x = t[i]
    t[i] = x + 1
    i = i + 1
  end
  return t[0] + t[1] + t[2]
end
print(f({1, 2, 3}))
",
    )
    .expect("the param scalar loop face compiles");
    assert_clean(&run, "9\n");
}

#[test]
fn p0b_n6c_param_scalar_not_returned_runs() {
    // the PRE-EXISTING ICE (rc 134 at bridges.rs:80, measured on the
    // eb24eaf snapshot binary): the param borrower's integer register
    // rode the keep into ptr_of. The checker-recorded type kills it.
    let run = build_and_run_compiled(
        "p0b_n6c_param_scalar",
        "\
local f = function(t)
  local x = t[0]
  t[0] = x + 1
  print(x)
  return t[0] + 100
end
print(f({10, 20}))
",
    )
    .expect("the param scalar no-return face compiles");
    assert_clean(&run, "10\n111\n");
}

#[test]
fn p0b_n7_callresult_self_hit_runs() {
    // the CallResult self-hit: y = x[0] borrowed (call#0, ["0"]) and
    // y[0] = {5} queried the same flat key — the row hit itself. Under
    // path indexing the store's path is a strict descendant.
    let run = build_and_run_compiled(
        "p0b_n7_callresult_self",
        "\
local make = function() return { { {1} } } end
local f = function()
  local x = make()
  local y = x[0]
  local i = 0
  while i < 1 do
    y[0] = {5}
    i = i + 1
  end
  return y
end
local row = f()
print(row[0][0])
",
    )
    .expect("the CallResult self-hit face compiles");
    assert_clean(&run, "5\n");
}

#[test]
fn p0b_n8b_any_cell_borrow_runs() {
    // the Tbl(Any) borrower: an Any-typed register can never survive
    // ptr_of — the recorded scalar-kind type gates the borrow out.
    let run = build_and_run_compiled(
        "p0b_n8b_any_cell",
        "\
local f = function()
  local t = {1, 2.5}
  local x = t[0]
  t[0] = x
  print(x)
  return 7
end
print(f())
",
    )
    .expect("the Any-cell borrow face compiles");
    assert_clean(&run, "1\n7\n");
}

#[test]
fn p0b_n9_strict_descendant_spared() {
    // the recursive-runtime receipt: r borrows g[0][1] and the store
    // displaces the PARENT row g[0] — the keep list carries r, the
    // runtime's mark_kept_descendants spares the descendant inside the
    // freed parent, and r's death completes it. Prints 2 (the spared
    // row) then 9 (the new housing), zero leak.
    let run = build_and_run_compiled(
        "p0b_n9_strict_descendant",
        "\
local f = function()
  local g = { { {1}, {2} } }
  do
    local r = g[0][1]
    g[0] = { {9} }
    print(r[0])
  end
  return g[0][0][0]
end
print(f())
",
    )
    .expect("the strict-descendant face compiles");
    assert_clean(&run, "2\n9\n");
}

#[test]
fn p0b_n10_sibling_rows_loop_runs() {
    // the sibling-row trap: a = g[0] and b = g[1] share the root, and a
    // loop store through b must not hit r's borrow of a's row. The
    // path prefixes diverge at the first component.
    let run = build_and_run_compiled(
        "p0b_n10_sibling_rows",
        "\
local f = function()
  local g = { { {1}, {2} }, { {3}, {4} } }
  local a = g[0]
  local b = g[1]
  local r = a[1]
  local i = 0
  while i < 1 do
    b[1] = {9}
    i = i + 1
  end
  return r[0] + b[1][0]
end
print(f())
",
    )
    .expect("the sibling-row loop face compiles");
    assert_clean(&run, "11\n");
}

#[test]
fn p0b_ret_escape_detached_keep_runs() {
    // the return-escape face: `return inner` escapes a row whose
    // housing's borrower (outer) dies at the fn exit as a detached
    // release. The exit-edge fact plans `keeps: inner` — the return
    // handler's detached branch must carry it (free_detached_keep),
    // never a keep-less free_detached: keep-less deep-frees the
    // returned row's housing (a live UAF the runtime quarantine
    // catches — "presence test on a released row", rc 134), and in the
    // undisplaced arm the shared exit sequence freed the housed row
    // first ("release of an already released row", rc 134). Both
    // booleans, both compile lanes, zero leaks, exact output.
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local function f(c)
  local t = {{ {{ {{1}} }} }}
  local outer = t[0]
  local inner = outer[0]
  if c then t[0] = {{ {{2}} }} end
  return inner
end
local r = {call}
print(r[0])
"
        );
        let auto = build_and_run_auto(&format!("p0b_ret_escape_{tag}_auto"), &program)
            .expect("the return-escape face compiles (auto)");
        assert_clean(&auto, "1\n");
        let compiled = build_and_run_compiled(&format!("p0b_ret_escape_{tag}_compiled"), &program)
            .expect("the return-escape face compiles (compiled)");
        assert_clean(&compiled, "1\n");
    }
}

// --- Card 2: the housing-release detached-ghost genus (the m6 family) ---
//
// Root cause: displacement spares rode `lattice.detached_ghosts`
// (rows.rs `plan_displacement_keep`), but housing releases (`rebind.rs`
// `drop_reference` `!origins_housed` / `rebind_death` `!housed` / the
// exits.rs do-exit site loop) populated `free_keeps`/`rebind_grants`
// and never extended the set — so a conditionally spared borrower
// planned NO death at all and its row leaked. The runtime half:
// `reclaim_lane` spared kept children without `mark_detached` (the
// planned free_detached returned inertly), and housing a marked row
// again never cleared the flag (the Probe C re-house UAF genus).
//
// Pins below: every face runs clean (both compile lanes, both boolean
// arms, zero leaks, exact stdout) unless the D5 container wall refuses
// the compiled lane by design — the wall stays; those pins lock the
// auto-lane clean run and the compiled-lane refusal verbatim.

const D5_REHOUSE: &str = "possibly-detached returned row \
     re-enters a container";

#[test]
fn p0b_m6a_cond_nil_only_runs() {
    // m6a: the conditional nil-release with NO else-arm store — the
    // pure housing-release face. Pre-fix: free_except spared r's row
    // and planned no death for it (1-alloc leak, both lanes).
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local f = function(c)
  local src = {{ {{1}}, {{2}} }}
  local r = src[1]
  if c then src = nil end
  return r[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_m6a_{tag}_auto"), &program)
            .expect("the m6a face compiles (auto)");
        assert_clean(&auto, "2\n");
        let compiled = build_and_run_compiled(&format!("p0b_m6a_{tag}_compiled"), &program)
            .expect("the m6a face compiles (compiled)");
        assert_clean(&compiled, "2\n");
    }
}

#[test]
fn p0b_m6b_cond_rebind_twin_runs() {
    // the non-nil rebind twin: `src = { {9} }` rebinds over the housing
    // — the old housing releases through rebind_grants' free_except,
    // sparing r's row. Same leak genus, same fix, both arms and lanes.
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local f = function(c)
  local src = {{ {{1}}, {{2}} }}
  local r = src[1]
  if c then src = {{ {{9}} }} end
  return r[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_m6b_{tag}_auto"), &program)
            .expect("the rebind-twin face compiles (auto)");
        assert_clean(&auto, "2\n");
        let compiled = build_and_run_compiled(&format!("p0b_m6b_{tag}_compiled"), &program)
            .expect("the rebind-twin face compiles (compiled)");
        assert_clean(&compiled, "2\n");
    }
}

#[test]
fn p0b_nested2_nil_join_both_live_runs() {
    // nested2: the 3-level housing chain (t -> outer -> inner) with the
    // conditional `t = nil`. Pre-fix: free_except_n spared BOTH
    // borrower rows and planned no deaths (2-alloc leak). Post-fix:
    // outer's detached keep-free frees outer's row and spares inner's,
    // inner's detached death frees it. Both arms, both lanes.
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local function f(c)
  local t = {{ {{ {{1}} }} }}
  local outer = t[0]
  local inner = outer[0]
  if c then t = nil end
  return inner[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_nested2_{tag}_auto"), &program)
            .expect("the nested2 face compiles (auto)");
        assert_clean(&auto, "1\n");
        let compiled = build_and_run_compiled(&format!("p0b_nested2_{tag}_compiled"), &program)
            .expect("the nested2 face compiles (compiled)");
        assert_clean(&compiled, "1\n");
    }
}

#[test]
fn p0b_nested3a_inner_dies_in_do_runs() {
    // nested3a: the 3-level housing chain with `t = nil` inside the do
    // — `inner` dies at the do-exit while `outer` survives to the
    // return read `outer[0][0]`. The t=nil housing release spares both
    // borrower rows (free_except_n); outer's detached death at the
    // return frees its row and spares... inner is already dead, so the
    // keep list carries no inner and outer's tree death takes the
    // spared rows with it. Both arms, both lanes, zero leaks.
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local function f(c)
  local t = {{ {{ {{1}} }} }}
  local outer = t[0]
  do
    local inner = outer[0]
    if c then t = nil end
  end
  return outer[0][0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_nested3a_{tag}_auto"), &program)
            .expect("the nested3a face compiles (auto)");
        assert_clean(&auto, "1\n");
        let compiled = build_and_run_compiled(&format!("p0b_nested3a_{tag}_compiled"), &program)
            .expect("the nested3a face compiles (compiled)");
        assert_clean(&compiled, "1\n");
    }
}

#[test]
fn p0b_nested3b_outer_nil_in_do_runs() {
    // nested3b — TRIPWIRE 2, the exact UAF face that blocked Card 2:
    // after the conditional `t = nil` housing release (which spares
    // BOTH borrower rows and marks them detached), the unconditional
    // `outer = nil` must emit `free_detached_keep(outer_row, [inner])`
    // — outer's row was spared-and-detached, its death frees it while
    // SPARING inner's row (the keep) — and `inner`'s own detached
    // death at the return then frees the spared row. Pre-Card 2 the
    // keep-free was planned with no marking channel and the spared row
    // leaked (or worse, freed out of order). Both arms, both lanes,
    // zero leaks, exact output.
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local function f(c)
  local t = {{ {{ {{1}} }} }}
  local outer = t[0]
  local inner = outer[0]
  if c then t = nil end
  outer = nil
  return inner[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_nested3b_{tag}_auto"), &program)
            .expect("the nested3b face compiles (auto)");
        assert_clean(&auto, "1\n");
        let compiled = build_and_run_compiled(&format!("p0b_nested3b_{tag}_compiled"), &program)
            .expect("the nested3b face compiles (compiled)");
        assert_clean(&compiled, "1\n");
    }
}

#[test]
fn p0b_dolocal_housing_spare_runs() {
    // the 2-level do-local housing spare: the do-local housing (outer)
    // conditionally releases while inner (declared outside) survives
    // the do — the do-exit free_except spares inner's row and inner's
    // fn-exit death frees it. This is the face that pins the exits.rs
    // hunk (the do-exit site loop's detached-ghost extend). Both arms,
    // both lanes, zero leaks.
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local function f(c)
  local inner
  do
    local outer = {{ {{1}} }}
    inner = outer[0]
    if c then outer = nil end
  end
  return inner[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_dolocal_spare_{tag}_auto"), &program)
            .expect("the do-local housing face compiles (auto)");
        assert_clean(&auto, "1\n");
        let compiled =
            build_and_run_compiled(&format!("p0b_dolocal_spare_{tag}_compiled"), &program)
                .expect("the do-local housing face compiles (compiled)");
        assert_clean(&compiled, "1\n");
    }
}

#[test]
fn p0b_program_b_do_exit_spare_runs() {
    // the REAL 3-level Program B: the do-local `outer` (a borrower of
    // t's row) dies at the do-exit through the detached-keep channel
    // (`DoExitFree::release_with_keeps(outer, [inner])`) while `inner`
    // — declared outside the do — survives it. On the taken arm the
    // `t = nil` housing release spared both borrower rows and marked
    // them detached, so outer's do-exit free_detached_keep actually
    // frees outer's row and re-marks inner's; inner's fn-exit detached
    // death then frees it. On the untaken arm t still owns the whole
    // tree and every detached free is inert by the flag. Both arms,
    // both lanes, zero leaks, exact output.
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local function f(c)
  local t = {{ {{ {{1}} }} }}
  local inner = {{9}}
  do
    local outer = t[0]
    inner = outer[0]
    if c then t = nil end
  end
  return inner[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_program_b_{tag}_auto"), &program)
            .expect("the Program B face compiles (auto)");
        assert_clean(&auto, "1\n");
        let compiled = build_and_run_compiled(&format!("p0b_program_b_{tag}_compiled"), &program)
            .expect("the Program B face compiles (compiled)");
        assert_clean(&compiled, "1\n");
    }
}

#[test]
fn p0b_multi2_cond_channel_runs() {
    // multi2: two housing channels joined into one borrower (r = t1[0]
    // / t2[0]), then the unconditional `t1 = nil`. On the taken arm the
    // release spares r's row (marked detached); on the other arm r's
    // reg points at t2's row and the detached release is inert by the
    // flag. Both arms, both lanes, zero leaks, exact output.
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local f = function(cond)
  local t1 = {{ {{1}} }}
  local t2 = {{ {{2}} }}
  local r
  if cond then r = t1[0] else r = t2[0] end
  t1 = nil
  return r[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_multi2_{tag}_auto"), &program)
            .expect("the multi2 face compiles (auto)");
        assert_clean(&auto, if tag == "true" { "1\n" } else { "2\n" });
        let compiled = build_and_run_compiled(&format!("p0b_multi2_{tag}_compiled"), &program)
            .expect("the multi2 face compiles (compiled)");
        assert_clean(&compiled, if tag == "true" { "1\n" } else { "2\n" });
    }
}

#[test]
fn p0b_retspare_rehouse_local_runs() {
    // the return-spared row RE-HOUSED into a container in its own
    // frame: r's row is spared by the conditional `t = nil` (marked
    // detached by the runtime's reclaim_lane), then re-housed at
    // `dst[0] = r` / `dst["k"] = r` / `dst = { r }`. The housing store
    // must CLEAR the stale detached bit (clear_detached_on_house) —
    // without the clear the row's death would free a row dst still
    // owns (the banked Probe C mechanism). All three spellings, both
    // arms, both lanes, zero leaks.
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let index_store = format!(
            "\
local function f(c)
  local dst = {{}}
  local t = {{ {{1}} }}
  local r = t[0]
  if c then t = nil end
  dst[0] = r
  local b = dst[0]
  if false then dst[0] = {{2}} end
  return b[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_retspare_idx_{tag}_auto"), &index_store)
            .expect("the index re-house face compiles (auto)");
        assert_clean(&auto, "1\n");
        let compiled =
            build_and_run_compiled(&format!("p0b_retspare_idx_{tag}_compiled"), &index_store)
                .expect("the index re-house face compiles (compiled)");
        assert_clean(&compiled, "1\n");

        let skey_store = format!(
            "\
local function f(c)
  local dst = {{}}
  local t = {{ {{1}} }}
  local r = t[0]
  if c then t = nil end
  dst[\"k\"] = r
  local b = dst[\"k\"]
  if false then dst[\"k\"] = {{2}} end
  return b[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_retspare_skey_{tag}_auto"), &skey_store)
            .expect("the skey re-house face compiles (auto)");
        assert_clean(&auto, "1\n");
        let compiled =
            build_and_run_compiled(&format!("p0b_retspare_skey_{tag}_compiled"), &skey_store)
                .expect("the skey re-house face compiles (compiled)");
        assert_clean(&compiled, "1\n");

        let ctor_park = format!(
            "\
local function f(c)
  local dst
  local t = {{ {{1}} }}
  local r = t[0]
  if c then t = nil end
  dst = {{ r }}
  local b = dst[0]
  if false then dst[0] = {{2}} end
  return b[0]
end
print({call})
"
        );
        let auto = build_and_run_auto(&format!("p0b_retspare_ctor_{tag}_auto"), &ctor_park)
            .expect("the ctor re-house face compiles (auto)");
        assert_clean(&auto, "1\n");
        let compiled =
            build_and_run_compiled(&format!("p0b_retspare_ctor_{tag}_compiled"), &ctor_park)
                .expect("the ctor re-house face compiles (compiled)");
        assert_clean(&compiled, "1\n");
    }
}

#[test]
fn p0b_retspare_call_rehouse_wall_and_auto() {
    // the CROSS-FRAME re-house face (`dst[0] = f()` where f's returned
    // row was spared inside f): the auto lane runs it clean — the
    // housing store clears the row's detached bit. The compiled lane
    // refuses by design: the D5 container wall guards a possibly-
    // detached returned row re-entering a container, and this card
    // leaves the wall untouched (the Probe C wall pin stays green).
    // The self-promotion spelling `dst[0] = dst[0][0]` is invalid in
    // the dialect outright (a {1}-row cannot ride a cell typed for
    // { {1} } rows — the scalar-kind wall refuses both lanes).
    for (tag, call) in [("true", "f(true)"), ("false", "f(false)")] {
        let program = format!(
            "\
local function f(c)
  local t = {{ {{1}} }}
  local r = t[0]
  if c then t = nil end
  return r
end
local dst = {{}}
dst[0] = {call}
local b = dst[0]
if false then dst[0] = {{2}} end
print(b[0])
"
        );
        let auto = build_and_run_auto(&format!("p0b_retspare_call_{tag}_auto"), &program)
            .expect("the cross-frame re-house face compiles (auto)");
        assert_clean(&auto, "1\n");
        assert_refuses(
            &format!("p0b_retspare_call_{tag}_compiled"),
            &program,
            D5_REHOUSE,
        );
    }
}
