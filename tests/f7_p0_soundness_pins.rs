//! Card F7 P0 Soundness Follow-Up — Findings 1 & 2 (Reds First).
//!
//! Two pre-existing holes, measured at `eb24eaf` before any fix:
//!
//! * Finding 1 — the walk's `LocalDecl` pre-bind replaces the scope-map
//!   entry for a same-scope re-decl (`walk.rs:278-282`), so the claim's
//!   borrower scan (`cell_borrowers_keyed`, `rows.rs:481`) loses the
//!   shadowed-out binding: no W1 claim, no wall, keepless displacement.
//!   The captured faces crash at runtime (rc 134, `alm fatal`), the
//!   in-body faces ICE at `bridges.rs:80` / `impl_core.rs:2486`.
//! * Finding 2 — a non-stored table param binds with empty aliases
//!   (`functions.rs:308-317`), so a row read through it mints no
//!   borrower ghost (`infer.rs:492-497`) and a compiled caller passing
//!   its own param never forms a W1 claim — keepless, rc 134.
//!
//! RED receipt (before the implementation): every `assert_refuses` pin
//! below fails because the compile SUCCEEDS (or ICEs — the ICE pins
//! fail the clean-wall check), and every `assert_clean` pin here pins a
//! surface that must NOT tighten. After the fix the refusals fire and
//! the clean faces hold.

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f7_p0_soundness_pins")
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
/// driver in `--compile=compiled`. Err(compile stderr) on refusal.
fn build_and_run_compiled(name: &str, program: &str) -> Result<Run, String> {
    let src = write_case(name, program);
    let exe = scratch_dir().join(name);
    let _ = fs::remove_file(&exe);
    let out = Command::new(alm_bin())
        .arg("--compile=compiled")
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

/// Check-only compile in the standing default lane (`--compile=auto`):
/// Ok(()) or the refusal stderr.
fn compile_auto(name: &str, program: &str) -> Result<(), String> {
    let src = write_case(name, program);
    let out = Command::new(alm_bin())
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

const W1: &str = "stores into its parameter";
const W7: &str = "while a local of this frame still borrows";
const W7P: &str = "is stored over while a local of this frame";

// --- Finding 1: the same-scope shadow family ---

#[test]
fn f1_same_scope_shadow_capture_refuses() {
    // #3 — the old borrower is captured by `g`, then shadowed same-scope;
    // the compiled callee's store displaces the row the capture still
    // reads. MEASURED at eb24eaf: compiles clean, dies at the read with
    // `alm fatal: load through a released row` (rc 134). The claim's
    // borrower scan must see the shadowed-out binding and wall the site.
    assert_refuses(
        "f1_same_scope_shadow_capture",
        "\
local a = { {1} }
local r = a[0]
local g = function() return r[0] end
local f = function(t) t[0] = {9} end
local r = 99
f(a)
print(g())
",
        W1,
    );
}

#[test]
fn f1_same_scope_shadow_uncaptured_stays_clean() {
    // #4 — the false-positive guard: the old borrower is NOT captured and
    // its last read precedes the re-decl, so the row is unobservable and
    // the keepless displacement is sound. The capture-gated registry must
    // leave this face exactly as it is today (compiles clean, runs clean).
    let run = build_and_run_compiled(
        "f1_same_scope_shadow_uncaptured",
        "\
local a = { {1} }
local r = a[0]
print(r[0])
local r = 99
local f = function(t) t[0] = {9} end
f(a)
print(7)
",
    )
    .expect("the uncaptured same-scope shadow stays clean");
    assert_clean(&run, "1\n7\n");
}

#[test]
fn f1_exited_block_capture_refuses() {
    // #5 — no re-decl at all: the borrower is bound inside a `do` block
    // that EXITS before the call, captured by an escaping closure. The
    // claim's scope scan cannot see a popped binding. MEASURED at
    // eb24eaf: the compiled lane ICEs at `impl_core.rs:2486` (the
    // capture's home walk-scope is gone). The registry's exit_scope
    // persistence keeps captured borrowers claimable; the gate's
    // captured-borrower check then refuses.
    assert_refuses(
        "f1_exited_block_capture",
        "\
local a = { {1} }
local f = function(t) t[0] = {9} end
local g
do
  local r = a[0]
  g = function() print(r[0]) end
end
f(a)
g()
",
        W1,
    );
}

#[test]
fn f1_same_scope_divergent_refuses() {
    // #6 — the divergent dispatch reads the census channel
    // (`borrow_census_of`, `infer.rs:913`), which scans the same scope
    // maps, so the same-scope shadow blinds it too. MEASURED at eb24eaf:
    // compiles clean and crashes with the released-row fatal in BOTH the
    // compiled lane and the standing default lane.
    assert_refuses(
        "f1_same_scope_divergent",
        "\
local a = { {1} }
local r = a[0]
local g = function() return r[0] end
local f1 = function(t) t[0] = {9} end
local f2 = function(t) t[0] = {8} end
local h
if #a > 1 then
  h = f1
else
  h = f2
end
local r = 99
h(a)
print(g())
",
        W1,
    );
}

#[test]
fn f1_w7_same_scope_shadow_capture_refuses() {
    // #12 — the W7 face: the store lives INSIDE a compiled body whose
    // frame has the same-scope shadow, and the old borrower is captured.
    // MEASURED at eb24eaf: ICE at `bridges.rs:80` — the probe's stale
    // `(depth, name)` plan resolves the keep onto the NEW binding (the
    // integer). The probe must refuse a captured shadowed borrower
    // instead of planning a keep onto the re-declared name.
    assert_refuses(
        "f1_w7_same_scope_shadow_capture",
        "\
local f = function(t)
  local r = t[0]
  local g = function() return r[0] end
  local r = 99
  t[0] = {9}
  return g()
end
local a = { {1} }
print(f(a))
",
        W7,
    );
}

#[test]
fn f1_w7_same_scope_shadow_uncaptured_stays_clean() {
    // #13 — the W7 retire-if-uncaptured face: the same-scope shadow with
    // NO capture. MEASURED at eb24eaf: the probe's stale borrower plan
    // ICEs at `bridges.rs:80` even here. After the fix the probe retires
    // the dead borrower, the store lowers keepless, and the program is
    // sound (nothing can observe the old row). This pin locks that
    // lift-shaped outcome so the guard never over-refuses.
    let run = build_and_run_compiled(
        "f1_w7_same_scope_uncaptured",
        "\
local f = function(t)
  local r = t[0]
  local r = 99
  t[0] = {9}
  return 0
end
local a = { {1} }
f(a)
print(7)
",
    )
    .expect("the uncaptured in-body same-scope shadow lowers keepless and stays clean");
    assert_clean(&run, "7\n");
}

#[test]
fn f1_w7p_same_scope_shadow_capture_refuses() {
    // #14 — the W7' face: a root-level compiled-call-result store over a
    // same-scope shadowed borrower that a closure still reads. MEASURED
    // at eb24eaf: compiles clean, dies with `alm fatal: presence test on
    // a released row` (rc 134) — `track_frame_borrow`'s rebind removal
    // retires the borrower unconditionally on the decl path, blinding
    // `refuse_compiled_call_result_store`.
    assert_refuses(
        "f1_w7p_same_scope_shadow_capture",
        "\
local make = function() return { {1} } end
local a = make()
local r = a[0]
local g = function() print(r[0]) end
local r = 99
a[0] = {9}
g()
",
        W7P,
    );
}

// --- Finding 2: the fn-param caller claim gap ---

#[test]
fn f2_param_caller_refuses() {
    // #7 — a compiled caller passing its OWN table param to a storing
    // callee never forms the W1 claim: the non-stored param binds with
    // empty aliases, the in-body read mints no borrower ghost. MEASURED
    // at eb24eaf: compiles clean, dies with `alm fatal: presence test on
    // a released row` (rc 134) in the compiled lane.
    assert_refuses(
        "f2_param_caller",
        "\
local a = { {1} }
local f = function(u) u[0] = {9} end
local caller = function(t)
  local r = t[0]
  f(t)
  print(r[0])
end
caller(a)
",
        W1,
    );
}

#[test]
fn f2_param_alias_caller_refuses() {
    // #8 — the alias-of-param face: the pass-through rides `b`'s alias of
    // `t`. The param-cell ghost must reach the claim through the copy
    // (`collect_passthrough_sites` propagates param roots through alias
    // inits). The read precedes the alias so the face reaches the W1
    // wall; with the reverse order (`local b = t` before the read) the
    // move law refuses first — "'t' may be moved here" — which is the
    // standing default lane's own verdict for that spelling, so the
    // compiled lane now converges with it instead of silently
    // compiling (and crashing) as it did at eb24eaf. MEASURED at
    // eb24eaf for this ordering: compiles clean, dies rc 134.
    assert_refuses(
        "f2_param_alias_caller",
        "\
local a = { {1} }
local f = function(u) u[0] = {9} end
local caller = function(t)
  local r = t[0]
  local b = t
  f(b)
  print(r[0])
end
caller(a)
",
        W1,
    );
}

#[test]
fn f2_param_returned_borrower_refuses() {
    // #9 — the returned-borrower face: the caller returns its param-cell
    // borrow. Same empty-alias starvation. MEASURED at eb24eaf: compiles
    // clean, dies rc 134.
    assert_refuses(
        "f2_param_returned_borrower",
        "\
local a = { {1} }
local f = function(u) u[0] = {9} end
local caller = function(t)
  local r = t[0]
  f(t)
  return r
end
local x = caller(a)
print(x[0])
",
        W1,
    );
}

#[test]
fn f2_param_caller_divergent_refuses() {
    // #10 — the divergent face inside a compiled caller: the dispatch
    // reads the census channel (`infer.rs:913`), starved by the same
    // empty param aliases. MEASURED at eb24eaf in `--compile=compiled`:
    // compiles clean, dies rc 134. (The standing default lane ICEs this
    // spelling at `impl_fact_reads.rs:21` pre-existing — an unrelated
    // fact-lane desync — so the auto face rides #11's SCC spelling.)
    assert_refuses(
        "f2_param_caller_divergent",
        "\
local a = { {1} }
local caller = function(t)
  local r = t[0]
  local f1 = function(u) u[0] = {9} end
  local f2 = function(u) u[0] = {8} end
  local h
  if t[1] ~= nil then
    h = f1
  else
    h = f2
  end
  h(t)
  print(r[0])
end
caller(a)
",
        W1,
    );
}

#[test]
fn f2_param_caller_scc_auto_refuses() {
    // #11 — the DEFAULT lane face: a caller marked compiled via the SCC
    // marks (self-recursion) rides the compiled dispatch under
    // `--compile=auto`. MEASURED at eb24eaf: compiles clean and dies rc
    // 134 in the standing default lane. Post-fix the claim forms and the
    // W1 wall refuses inside the compiled caller (root-caller-only).
    let err = compile_auto(
        "f2_param_caller_scc_auto",
        "\
local a = { {1} }
local f = function(u) u[0] = {9} end
local caller = function(t, n)
  local r = t[0]
  if n > 0 then
    caller(t, n - 1)
  end
  if n == 1 then
    f(t)
    print(r[0])
  end
end
caller(a, 1)
",
    )
    .unwrap_err();
    assert!(
        err.contains(W1),
        "f2_param_caller_scc_auto: the refusal does not name its wall.\n-- wanted --\n{W1}\n-- got --\n{err}"
    );
    assert!(
        !err.contains("panicked at"),
        "f2_param_caller_scc_auto: the refusal must be a clean named wall, not a crash:\n{err}"
    );
}

#[test]
fn f1_root_scoped_shadowed_call_refuses() {
    // #2 (Oversight sibling) — the ROOT-scoped callee with a live nested
    // do-shadow: the claim's borrower query FINDS the outer borrower (the
    // nested shadow keeps the binding in `walk.scopes`), the lift gate's
    // frames-based shadowed lock refuses. MEASURED at eb24eaf: refuses
    // today; this pin locks the face so the registry fix cannot loosen
    // it. (The do-block-scoped callee spelling compiles clean because
    // the callee is never marked compiled — root-only call marking — a
    // separate marks surface this card does not touch.)
    assert_refuses(
        "f1_root_scoped_shadowed_call",
        "\
local a = { {1} }
local r = a[0]
local f = function(t) t[0] = {9} end
do
  local r = 99
  f(a)
end
print(r[0])
",
        W1,
    );
}

// --- Oversight wip1 review: Bugs A / C / D ---

#[test]
fn f1_same_scope_shadow_transitive_refuses() {
    // Bug A — the TRANSITIVE claim channel: `outer(t)` forwards to
    // `inner(t)` storing `u[0]`, so the fate riding `outer(a)` is the
    // propagated one and the claim runs through
    // `transitive_call_site_borrows`. The captured same-scope shadow
    // must back that channel too. MEASURED at eb24eaf AND at wip1:
    // compiles clean, dies with `alm fatal: presence test on a released
    // row` (rc 134).
    assert_refuses(
        "f1_same_scope_shadow_transitive",
        "\
local a = { {1} }
local inner = function(u) u[0] = {9} end
local outer = function(t) inner(t) end
local r = a[0]
local g = function() print(r[0]) end
local r = 99
outer(a)
g()
",
        W1,
    );
}

#[test]
fn f1_w7p_same_scope_shadow_arm_refuses() {
    // Bug C(a) — the shadow, the captured borrower, and the store all
    // live inside an `if` arm: the decl happens at cond_depth > 0, so
    // the wip1 guard (cond_depth-gated) never ran and the stale plan
    // minted a keep onto the re-declared binding's register. MEASURED at
    // wip1: ICE at `bridges.rs:80` (the repr law). The decl-path guard
    // must run at every cond_depth.
    assert_refuses(
        "f1_w7p_same_scope_shadow_arm",
        "\
local make = function() return { {1} } end
local a = make()
if true then
  local r = a[0]
  local g2 = function() print(r[0]) end
  local r = 99
  a[0] = {9}
  g2()
end
",
        W7P,
    );
}

#[test]
fn f1_w7p_bare_decl_shadow_refuses() {
    // Bug C(c) — the BARE-decl face: `local r` re-declares without
    // retiring (the checker's bare-decl loop never called
    // track_frame_borrow), so the stale entries minted a keep onto the
    // bare binding's register — a nil pointer the runtime's keep match
    // can never satisfy. MEASURED at eb24eaf AND at wip1: compiles
    // clean, dies with `alm fatal: presence test on a released row`
    // (rc 134).
    assert_refuses(
        "f1_w7p_bare_decl_shadow",
        "\
local make = function() return { {1} } end
local a = make()
local r = a[0]
local g = function() print(r[0]) end
local r
a[0] = {9}
g()
",
        W7P,
    );
}

#[test]
fn f1_w7p_bare_decl_shadow_uncaptured_stays_clean() {
    // Bug C(c), the uncaptured face (wip2 review): a bare `local r` that
    // is NOT captured must RETIRE the stale row-borrow entries like
    // every other decl path. Without the retire the entries survive an
    // arm assignment that unifies the name to a scalar (`if true then
    // r = 99 end`), and the later store's W7' plan resolves a Ptr keep
    // onto the Int register — the repr-law ICE at `bridges.rs:80`.
    // MEASURED at wip2: exactly that ICE. After the retire the store
    // lowers keepless over an unobservable row and the program is sound.
    let run = build_and_run_compiled(
        "f1_w7p_bare_decl_uncaptured",
        "\
local make = function() return { {1} } end
local a = make()
local r = a[0]
local r
if true then
  r = 99
end
a[0] = {9}
print(a[0][0])
",
    )
    .expect("the uncaptured bare-decl shadow retires and the store lowers keepless");
    assert_clean(&run, "9\n");
}

#[test]
fn f1_w7p_nested_do_shadow_refuses() {
    // Bug C(b) — the depth-convention lock: the same-scope shadow and
    // the store live inside a nested `do` block, so the guard's depth
    // (`bind_depth_of` = the walk-space depth of the do's scope) must
    // match the capture's recorded walk depth exactly. MEASURED at
    // wip1: already refuses (the conventions agree — 0-based walk
    // depths on both sides); this pin locks the face so a later
    // depth-space change cannot silently loosen it.
    assert_refuses(
        "f1_w7p_nested_do_shadow",
        "\
local make = function() return { {1} } end
local a = make()
local g
do
  local r = a[0]
  g = function() print(r[0]) end
  local r = 99
  a[0] = {9}
end
g()
",
        W7P,
    );
}

#[test]
fn f1_w7p_shadowed_mark_pruned_sequential_dos() {
    // Bug D — the checker-side mark must die with its scope: block 1
    // marks the captured shadowed borrower, block 2 reuses the name for
    // a fresh, uncaptured borrower whose store must plan its keep. At
    // wip1 (no prune) block 1's stale mark falsely refused block 2's
    // store (MEASURED: `a compiled call's fresh table 'a' is stored
    // over ...` at the block-2 line). The do-local capture here is
    // deliberate: an escaping capture would hit the pre-existing
    // exited-block ICE at `impl_core.rs:2486` (separate card).
    let run = build_and_run_compiled(
        "f1_w7p_mark_pruned_sequential_dos",
        "\
local make = function() return { {1}, {2} } end
local a = make()
do
  local r = a[0]
  local g1 = function() print(r[0]) end
  local r = 99
  g1()
end
do
  local r = a[1]
  a[1] = {5}
end
print(a[1][0])
",
    )
    .expect("block 2's fresh borrower must not inherit block 1's refusal");
    assert_clean(&run, "1\n5\n");
}

#[test]
fn f1_w7_shadowed_mark_swapped_across_arms() {
    // Bug D — the probe-side mark must swap out with the then arm's
    // borrows: the else arm's same-named borrower is fresh and
    // uncaptured, and its store must plan its keep. At wip1 this shape
    // was clean only BY ACCIDENT (the probe's capture map was the
    // checked fn's own captures, so the mark never fired); post-fix the
    // mark fires and the swap is what keeps the else arm clean — drop
    // the swap and this pin reds on a false refusal.
    let run = build_and_run_compiled(
        "f1_w7_mark_swapped_across_arms",
        "\
local f = function()
  local src = { {1}, {2} }
  if true then
    local r = src[0]
    local g1 = function() print(r[0]) end
    local r = 99
    g1()
  else
    local r = src[1]
    src[1] = {5}
  end
  return src[1][0]
end
print(f())
",
    )
    .expect("the else arm's fresh borrower must not inherit the then arm's mark");
    assert_clean(&run, "1\n2\n");
}
