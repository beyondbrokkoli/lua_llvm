//! Card F7 Stage 2b-1 — the caller-borrower lift pins (Reds First).
//!
//! The 8 straight-keep W1 Class-B cases lift: the callee's gated store
//! takes the caller's live borrower row pointers as hidden read-only
//! arguments, the store lowers `table_set_keep` over
//! `[local_borrowers..., hidden_caller_ptrs...]`, and the runtime's
//! pointer identity does the key matching. Every repro here was measured
//! against the `d3a31f5` binary BEFORE the lift landed:
//!
//! * the LIFT class (#1a, #2, #3, #6a) refused with the W1 wall and must
//!   compile, run, match the default lane, and leave the atexit leak
//!   oracle silent after the lift;
//! * the still-walled class (#1b, #4, #5, #6b, #8) refuses today and must
//!   keep refusing — each pins the exact wall that owns it (the W1 face,
//!   the return-channel face, the single-owner lifetime law);
//! * #7 is the zero-drift canary: the ungated fns of the nine
//!   `f7_w1_lift_*` programs define with the pre-lift signature (env +
//!   visible params, zero hidden tail).
//!
//! RED receipt (before the implementation): the lift pins fail because
//! the W1 wall refuses every borrower-carrying call site; the refusal
//! pins pass against the pre-lift walls and stay green through the lift.

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f7_s2b1_lift_pins")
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

// --- the lift class: exactly one live, unshadowed, non-returned caller
// --- borrower of the hitting key; the callee's own store has no local
// --- W7 co-owner of the same row.

#[test]
fn s2b1_lift_shadowed_block_exited_before_call() {
    // #1a — the shadow block exits before the call: at the site the
    // borrower is the outer `r`, unshadowed, single. The lift carries
    // r's row pointer; the callee's store spares it.
    let run = build_and_run_compiled(
        "s2b1_lift_shadow_exited",
        "\
local a = { {1} }
local r = a[0]
do local r = 99 end
local f = function(t) t[0] = {9} end
f(a)
print(r[0])
",
    )
    .expect("the shadow-exited borrower lifts");
    assert_clean(&run, "1\n");
}

#[test]
fn s2b1_shadowed_borrower_compiles_clean_preexisting_hole() {
    // #1b — UPDATED by the P0 Soundness card (Phase 0 recon at eb24eaf).
    // The original comment claimed the shadow suppresses the W1 claim's
    // borrower query and the lane faults at teardown (rc 139); neither
    // reproduces. The measured truth: the callee `f` is bound INSIDE the
    // do-block, and the compile marks resolve root calls through the
    // root scope's fn bindings only (`compile_marks.rs` root_fns), so
    // `f` is never marked compiled — the whole W1 gate never engages and
    // the site falls back to the inline lane, whose keep-aware store
    // spares the row. The program is therefore SOUND end to end: it
    // compiles clean, runs clean, prints 1, and the boundary returns
    // null without a leak. This pin now locks that measured surface
    // (compile-clean AND run-clean) so the hole cannot silently tighten
    // under the lift. The root-only marking note: a root-scoped callee
    // with the same live nested shadow DOES reach the W1 gate and
    // refuses (see the P0 pin suite's `f1_root_scoped_shadowed_call_refuses`);
    // the same-scope borrower-scan faces live in
    // `tests/f7_p0_soundness_pins.rs`. The do-block-scoped-callee
    // marking gap itself is a separate card (do NOT touch
    // `compile_marks.rs` here).
    let run = build_and_run_compiled(
        "s2b1_shadow_live_preexisting_hole",
        "\
local a = { {1} }
local r = a[0]
do
  local r = 99
  local f = function(t) t[0] = {9} end
  f(a)
end
print(r[0])
",
    )
    .expect("the block-scoped callee's inline fallback stays clean");
    assert_clean(&run, "1\n");
}

#[test]
fn s2b1_lift_copy_alias_borrower() {
    // #2 — the borrower reaches the site through a copy-alias (`r2 = r`
    // moves `r`; r2 carries the borrow). The plan must name r2's
    // binding, not r's.
    let run = build_and_run_compiled(
        "s2b1_lift_copy_alias",
        "\
local a = { {1}, {2} }
local r = a[0]
local r2 = r
local f = function(t) t[0] = {9} end
f(a)
print(r2[0])
",
    )
    .expect("the copy-alias borrower lifts");
    assert_clean(&run, "1\n");
}

#[test]
fn s2b1_lift_post_call_borrower_rebind() {
    // #3 — the borrower is rebound AFTER the call: the detached row
    // frees through the rebind death before the overwrite, and the read
    // before the rebind sees its own content.
    let run = build_and_run_compiled(
        "s2b1_lift_post_rebind",
        "\
local a = { {1} }
local r = a[0]
local f = function(t) t[0] = {9} end
f(a)
local keep = r[0]
r = {5}
print(keep)
",
    )
    .expect("the post-call rebind frees through the death path");
    assert_clean(&run, "1\n");
}

#[test]
fn s2b1_walled_returned_borrower_refuses() {
    // #4 — the caller returns its borrower: the return channel is 2b-2
    // territory. MEASURED at the seal: two faces. With the arg riding a
    // moved alias (#4a) the walk suppresses the W1 claim and the
    // refusal comes from the return-channel grammar (`cannot index ?`);
    // with the arg a caller-local fresh table (#4b) the W1 claim FIRES
    // and the returned-borrower gate condition is what must keep the
    // wall up through the lift.
    assert_refuses(
        "s2b1_walled_returned_borrower",
        "\
local a = { {1} }
local function caller()
  local t = a
  local r = t[0]
  local f = function(u) u[0] = {9} end
  f(t)
  return r
end
local x = caller()
print(x[0])
",
        "cannot index",
    );
}

#[test]
fn s2b1_walled_returned_borrower_claim_hit_refuses() {
    // #4b — the returned borrower whose claim DOES form (the arg is a
    // caller-local fresh table): the gate's returned-borrower condition
    // must keep this walled through the lift (the return channel needs
    // the 2b-2 ret summaries; a lift here would hand ownership to a
    // binding the return already carried).
    assert_refuses(
        "s2b1_walled_returned_borrower_claim",
        "\
local function stores(t) t[0] = {9} end
local g = function()
  local a = { {1} }
  local r = a[0]
  stores(a)
  return r
end
local _ = g()
",
        W1,
    );
}

#[test]
fn s2b1_walled_transitive_passthrough_claim_hit_refuses() {
    // #5 — f(t) -> g(t) with a hitting claim at the f site: 2b-1 lifts
    // only the callee's OWN stores (fn_key_stores), so the transitive
    // passthrough stays walled (zero forwarding).
    assert_refuses(
        "s2b1_walled_transitive_passthrough",
        "\
local a = { {1} }
local r = a[0]
local inner = function(q) q[0] = {9} end
local outer = function(p) inner(p) end
outer(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn s2b1_lift_w1_w7_disjoint_key_simultaneous() {
    // #6a — one store whose displaced row the caller borrows (W1,
    // hidden arg) while the callee holds a LOCAL borrower of a
    // different slot (W7): the rows are provably disjoint, the store's
    // local W7 plan is empty, and the keep list is the hidden tail.
    let run = build_and_run_compiled(
        "s2b1_lift_w1_w7_disjoint",
        "\
local a = { {1}, {2} }
local r = a[0]
local f = function(t)
  local s = t[1]
  t[0] = {9, 9}
  print(s[0])
end
f(a)
print(r[0])
",
    )
    .expect("the disjoint-key W1 x W7 store lifts");
    assert_clean(&run, "2\n1\n");
}

#[test]
fn s2b1_walled_w1_w7_same_row_overlap_refuses() {
    // #6b — the callee's gated store has a LOCAL W7 keep on the SAME
    // row the W1 hidden arg would carry: the 1-bit detached flag
    // arbitrates only first-vs-never, and the callee-local death would
    // free the row under the caller's feet. Stays walled.
    assert_refuses(
        "s2b1_walled_w1_w7_same_row",
        "\
local a = { {1} }
local r = a[0]
local f = function(t)
  local s = t[0]
  t[0] = {9}
  print(s[0])
end
f(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn s2b1_walled_multi_borrower_same_key_refuses() {
    // #8 — two live borrowers of one hitting key. MEASURED at the seal:
    // the default lane refuses the spelling with the single-owner
    // lifetime law ("one row has exactly one owning binding",
    // check_row_ownership), while the COMPILED lane's checker reaches
    // the W1 wall first and refuses with it — lane-invariance holds for
    // the refusal, not for the wall that fires it. The 1-bit detached
    // flag cannot arbitrate two borrower deaths across registers, so
    // the gate's single-borrower lock (exactly one live borrower of a
    // hitting key) stays closed. Pins the compiled lane's face.
    assert_refuses(
        "s2b1_walled_multi_borrower",
        "\
local a = { {1} }
local r = a[0]
local r2 = a[0]
local f = function(t) t[0] = {9} end
f(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn s2b1_walled_two_borrower_params_refuses() {
    // Bug 1 regression — f(a, b) with both parameters storing: one plan
    // per call site, so a second hitting parameter can never overwrite
    // the first candidate (the overwritten borrower's row would
    // displace keepless — measured at wip1: `alm fatal: presence test
    // on a released row`, rc 134). Stays walled.
    assert_refuses(
        "s2b1_walled_two_borrower_params",
        "\
local a = { {1} }
local b = { {2} }
local r1 = a[0]
local r2 = b[0]
local f = function(t, u)
  t[0] = {9}
  u[0] = {8}
end
f(a, b)
print(r1[0])
print(r2[0])
",
        W1,
    );
}

#[test]
fn s2b1_walled_same_table_two_params_refuses() {
    // Bug 1 regression — f(a, a) with BOTH parameters storing: the same
    // one-plan-per-site law (the x-position candidate would be
    // overwritten by the y-position one). Stays walled.
    assert_refuses(
        "s2b1_walled_same_table_two_params",
        "\
local a = { {1} }
local r = a[0]
local f = function(x, y)
  x[0] = {9}
  y[0] = {8}
end
f(a, a)
print(r[0])
",
        W1,
    );
}

#[test]
fn s2b1_walled_mixed_direct_dynamic_key_refuses() {
    // Bug 2 regression — one parameter whose fate mixes a constant-key
    // store with a dynamic-key store (`if c then t[0] = ... else t[i]
    // = ... end`): the None wildcard stays refusal-only, and a mixed
    // fate means some displacement the callee can perform is not
    // covered by the concrete keys the tail keeps for. Stays walled.
    assert_refuses(
        "s2b1_walled_mixed_direct_dynamic",
        "\
local a = { {1} }
local r = a[0]
local i = 1
local c = true
local f = function(t)
  if c then t[0] = {9} else t[i] = {8} end
end
f(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn s2b1_walled_mixed_direct_transitive_refuses() {
    // Bug 2 regression — one parameter whose fate mixes a direct store
    // with a transitive passthrough (`if c then t[0] = ... else g(t)
    // end`): the transitive claim never feeds a lift, and any
    // transitive overlap walls the site (the forwarded call's store
    // cannot receive the hidden tail). Stays walled.
    assert_refuses(
        "s2b1_walled_mixed_direct_transitive",
        "\
local a = { {1} }
local r = a[0]
local gg = function(u) u[0] = {8} end
local f = function(t)
  local c = true
  if c then t[0] = {9} else gg(t) end
end
f(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn s2b1_walled_recursive_callee_refuses() {
    // Bug 6 regression — a recursive callee can never gain hidden
    // borrower args: its own self-call site has no caller-borrower plan
    // and would pad the hidden tail with null, so the recursive
    // invocation's gated store would displace the caller's row
    // keepless. The fold bans every SCC member unconditionally (the
    // self-call's passthrough also trips the transitive-overlap wall,
    // so this shape was already walled at wip2 — the SCC ban is the
    // unconditional belt the ruling ordered). Stays walled.
    assert_refuses(
        "s2b1_walled_recursive_callee",
        "\
local a = { {1} }
local r = a[0]
local function f(t, n)
  if n == 0 then t[0] = {9} else f(t, n - 1) end
end
f(a, 1)
print(r[0])
",
        W1,
    );
}

#[test]
fn s2b1_lift_callee_only_inner_call() {
    // Bug 5's shape (the Oversight's probe). MEASURED at wip2 and
    // wip3: this lifts and runs clean — `f` is only ever read in
    // CALLEE position inside `h`, and the callee position never
    // reaches the walk's capture collector (`fn-capture-depths` is
    // empty for this program), so no env face, no fat-join arm, and no
    // `assert_no_hidden_arity` hit exists. The fold nonetheless bans
    // every fn captured into any closure's env (the Bug 5 class guard:
    // env_faces' Ty::Closure entries + fn_captures resolved through
    // fn_def_sites), so any spelling whose symbol DOES reach an env
    // mint refuses instead of ICE-ing.
    let run = build_and_run_compiled(
        "s2b1_lift_callee_only_inner",
        "\
local a = { {1} }
local r = a[0]
local f = function(t) t[0] = {9} end
f(a)
local h = function()
  local b = { {2} }
  f(b)
end
h()
print(r[0])
",
    )
    .expect("the callee-only inner call lifts (no env capture exists)");
    assert_clean(&run, "1\n");
}

#[test]
fn s2b1_walled_captured_fn_value_refuses() {
    // Bug 5 class guard — a lifted fn whose VALUE is captured into a
    // closure's env (`local x = f` inside `h`): the value read marks it
    // addr_taken and the capture puts it in `h`'s env face, so the
    // fold's ban set refuses the site — the fn's symbol could be
    // minted into the env box, and a hidden-arg ABI there would be
    // silent UB. Stays walled.
    assert_refuses(
        "s2b1_walled_captured_fn_value",
        "\
local a = { {1} }
local r = a[0]
local f = function(t) t[0] = {9} end
local h = function()
  local x = f
  return x
end
local _ = h()
f(a)
print(r[0])
",
        W1,
    );
}

// --- the zero-drift canary (#7): the ungated fns of the nine
// --- f7_w1_lift_* programs define with the pre-lift signature — env
// --- plus visible params, zero hidden tail — and their call tails stay
// --- byte-shaped. The programs are inlined (the CLI --dump-llvm
// --- scratch inputs live outside the repo under
// --- _snapshots/f7_s2b1_base/ll_baselines/programs/); the full
// --- byte-diff against the seal's baselines runs in the gate battery.

const ZERO_DRIFT_PROGRAMS: &[(&str, &str, &[&[&str]])] = &[
    (
        "f7_w1_lift_const",
        "\
local a = { {1}, {2} }
local f = function(t) t[0] = {7, 8} end
f(a)
print(a[0][0])
",
        &[&["ptr", "ptr"]],
    ),
    (
        "f7_w1_lift_dyn",
        "\
local a = { {1}, {2} }
local f = function(t, i) t[i] = {7} end
f(a, 1)
print(a[1][0])
",
        &[&["ptr", "ptr", "i64"]],
    ),
    (
        "f7_w1_lift_other_slot",
        "\
local a = { {1}, {2} }
local s = a[1]
local f = function(t) t[0] = {9} end
f(a)
print(s[0])
",
        &[&["ptr", "ptr"]],
    ),
    (
        "f7_w1_lift_single_site",
        "\
local a = { {1}, {2} }
local b = { {3}, {4} }
local f = function(t) t[0] = {9} end
f(a)
print(a[0][0])
",
        &[&["ptr", "ptr"]],
    ),
    (
        "f7_w1_lift_alias_args",
        "\
local a = { {1}, {2} }
local f = function(x, y) y[0] = {9} end
f(a, a)
print(a[0][0])
",
        &[&["ptr", "ptr", "ptr"]],
    ),
    (
        "f7_w1_lift_nested",
        "\
local a = { {1}, {2} }
local inner = function(q) q[0] = {9} end
local outer = function(p) inner(p) end
outer(a)
print(a[0][0])
",
        &[&["ptr", "ptr"], &["ptr", "ptr"]],
    ),
    (
        "f7_w1_lift_nested_other_slot",
        "\
local a = { {1}, {2} }
local s = a[1]
local inner = function(q) q[0] = {9} end
local outer = function(p) inner(p) end
outer(a)
print(s[0])
",
        &[&["ptr", "ptr"], &["ptr", "ptr"]],
    ),
    (
        "f7_w1_lift_nested_gated_other_slot",
        "\
local a = { {1}, {2} }
local s = a[1]
local inner = function(q) q[0] = {9} end
local outer = function(p) if p[1] ~= nil then inner(p) end end
outer(a)
print(s[0])
",
        &[&["ptr", "ptr"], &["ptr", "ptr"]],
    ),
    (
        "f7_w1_lift_divergent",
        "\
local a = { {1}, {2} }
local s = a[1]
local function stores(t) t[0] = {9} end
local function noop(t) local x = t[1] end
local c = true
local f
if c then f = stores else f = noop end
f(a)
print(s[0])
",
        &[&["ptr", "ptr"], &["ptr", "ptr"]],
    ),
];

#[test]
fn s2b1_zero_drift_ungated_signatures() {
    // (program, per-define param kind lists in definition order): the
    // env word is the first param (ptr), every visible param follows in
    // its own repr — a one-param table callee defines
    // `(ptr %vE, ptr %vP)`, the dyn pin's int second param defines
    // `(ptr %vE, ptr %vP, i64 %vI)`. Any hidden tail shifts these
    // lists.
    for (name, program, wants) in ZERO_DRIFT_PROGRAMS {
        let src = write_case(name, program);
        let out = Command::new(alm_bin())
            .arg("--dump-llvm")
            .arg("--compile=compiled")
            .arg(&src)
            .output()
            .expect("spawn alm");
        let ll = String::from_utf8_lossy(&out.stdout).into_owned();
        let defines: Vec<&str> = ll
            .lines()
            .filter(|l| l.starts_with("define internal ptr @alm_fn_"))
            .collect();
        assert_eq!(
            defines.len(),
            wants.len(),
            "{name}: the compiled fn count drifted"
        );
        for (d, want) in defines.iter().zip(wants.iter()) {
            let want_list: &[&str] = want;
            let params = d
                .split('(')
                .nth(1)
                .and_then(|rest| rest.split(')').next())
                .unwrap_or("");
            let entries: Vec<&str> = params.split(',').collect();
            assert_eq!(
                entries.len(),
                want_list.len(),
                "{name}: {d} — the define's arity is not env + visible \
                 (a hidden tail drifted in)"
            );
            for (e, kind) in entries.iter().zip(want_list.iter()) {
                let trimmed = e.trim();
                assert!(
                    trimmed.starts_with(*kind) && trimmed.contains("%v"),
                    "{name}: {d} — param repr drifted: wanted {kind} %vN, got {trimmed}"
                );
            }
        }
    }
}
