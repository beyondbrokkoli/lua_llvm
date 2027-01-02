//! Card 3c — the return-channel composition: the temp-ctor fiction-read
//! mint (`g({ b })` against `return t[0]`), the duplicate `by_site`
//! death reconciliation, the per-binding direct param-alias face
//! (`local u = t; return u`), and the RETURN-WRAP set (`return { t }` /
//! the housed-param park). Measured at `9eb911e` (every face below has
//! its exact pre-fix failure in the card's report); the compiled F7
//! walls keep their verbatim wording.
//!
//! Faces deliberately OUT of scope (banked to Card 3d): the multi-level
//! `RetReadFace` return (`return t[0][0]`, the P2 face — its auto rc 134
//! stays; only the compiled refusal is pinned here).

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/card3c_verify")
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

fn compile_check(name: &str, lane: &str, program: &str) -> Result<(), String> {
    let src = write_case(name, program);
    let out = Command::new(alm_bin())
        .arg(format!("--compile={lane}"))
        .arg(&src)
        .output()
        .expect("spawn alm");
    if out.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).into_owned())
    }
}

/// Both lanes compile, run, print exactly `want`, and leak nothing.
fn assert_clean_both_lanes(name: &str, program: &str, want: &str) {
    let run = build_and_run_auto(name, program).expect("the auto lane compiles");
    assert!(run.ok, "{name}/auto exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "{name}/auto LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want, "{name}/auto stdout drifted");
    let run = build_and_run_compiled(name, program).expect("the compiled lane compiles");
    assert!(run.ok, "{name}/compiled exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "{name}/compiled LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want, "{name}/compiled stdout drifted");
}

/// Auto-only: compiles, runs, prints exactly `want`, leaks nothing
/// (the compiled lane refuses — pinned separately).
fn assert_clean_auto(name: &str, program: &str, want: &str) {
    let run = build_and_run_auto(name, program).expect("the auto lane compiles");
    assert!(run.ok, "{name}/auto exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "{name}/auto LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want, "{name}/auto stdout drifted");
}

/// No-crash contract with the leak count pinned: the run must not UAF /
/// double-free, must print exactly `want`, and its stderr must name
/// exactly `n` leaked allocation(s) (the banked conservative leak).
fn assert_no_fatal_leaks(name: &str, program: &str, want: &str, n: usize) {
    let run = build_and_run_auto(name, program).expect("the auto lane compiles");
    assert!(run.ok, "{name}/auto exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("DOUBLE FREE") && !run.stderr.contains("released row"),
        "{name}/auto FATAL: {}",
        run.stderr
    );
    let needle = format!("alm leak error: {n} allocation(s) leaked at exit");
    assert!(
        run.stderr.contains(&needle),
        "{name}/auto leak count drifted — wanted {n}, got: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want, "{name}/auto stdout drifted");
}

fn assert_refuses(name: &str, lane: &str, program: &str, needle: &str) {
    let err = compile_check(name, lane, program).unwrap_err();
    assert!(
        err.contains(needle),
        "{name}/{lane}: the refusal does not name its wall.\n\
         -- wanted --\n{needle}\n-- got --\n{err}"
    );
}

const W_RET_PATHS: &str = "return paths disagree on row ownership";
const W_PARK_T: &str = "parks 't' into a record field";
const W_PARK_U: &str = "parks 'u' into a record field";
const W_REBIND_U: &str = "rebinds the borrowed alias 'u' on a conditional path";
const W_EXPANSION: &str = "'g' is not an expansion — a call through a value needs a closure";

// ---------------------------------------------------------------------
// Seam 1 — the temp-ctor fiction-read mint: `(D)` bound was rc 134
// (`load through a released row`) in BOTH lanes at 9eb911e; the mint
// grounds the result in the shell's rows, the planner spares them for
// the bound local, and both lanes run clean with zero leaks.
// ---------------------------------------------------------------------

const D_BOUND: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local b = {1}
  local r = g({ b })
  return r[0]
end
print(f())
";

#[test]
fn d_bound_runs_clean_both_lanes() {
    assert_clean_both_lanes("c3c_d_bound", D_BOUND, "1\n");
}

const D_DISCARDED: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local b = {1}
  g({ b })
  return 0
end
print(f())
";

#[test]
fn d_discarded_stays_clean_both_lanes() {
    assert_clean_both_lanes("c3c_d_discarded", D_DISCARDED, "0\n");
}

// the temp-ctor mint per loop iteration: the same shell fate fires per
// stmt node and every iteration reclaims its own shell (pre-fix this
// spelling was the rc 134 face per iteration — measured on the
// pre-fix snapshot binary; the loop-tying is what the mint's
// per-(expr, pos, key) ghost key exists for)
const D_LOOP: &str = "\
local f = function()
  local g = function(t) return t[0] end
  for i = 1, 3 do
    local r = g({ {1} })
    print(r[0])
  end
  return 0
end
f()
";

#[test]
fn d_loop_runs_clean_both_lanes() {
    assert_clean_both_lanes("c3c_d_loop", D_LOOP, "1\n1\n");
}

// the literal-only shell (DV1: `g({ {1} })`) — pre-fix rc 134 in BOTH
// lanes (no wall, the temp slipped past F7)
const DV1: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local r = g({ {1} })
  return r[0]
end
print(f())
";

#[test]
fn dv1_literal_shell_runs_clean_both_lanes() {
    assert_clean_both_lanes("c3c_dv1", DV1, "1\n");
}

// the deeper caller binding (DV4: b = {{1}}) — pre-fix rc 134 in BOTH
// lanes; the depth of b must not gate the wall (it does not: both
// lanes clean now)
const DV4: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local b = {{1}}
  local r = g({ b })
  return r[0][0]
end
print(f())
";

#[test]
fn dv4_deep_binding_runs_clean_both_lanes() {
    assert_clean_both_lanes("c3c_dv4", DV4, "1\n");
}

// the callee-side housed row read (P3: `local u = t[0]; return u`) —
// pre-fix rc 134 in BOTH lanes; the binding-level row-read face feeds
// the same mint
const P3: &str = "\
local f = function()
  local g = function(t) local u = t[0] return u end
  local b = {1}
  local r = g({ b })
  return r[0]
end
print(f())
";

#[test]
fn p3_housed_row_read_runs_clean_both_lanes() {
    assert_clean_both_lanes("c3c_p3", P3, "1\n");
}

// the scalar row (`g({1})` against `return t[0]`) — the mint's scalar
// guard joins only the result type: NO ghost, NO lineage, so the scalar
// `r` never enters keeps or exit frees (pre-fix and post-fix both
// clean — the guard keeps it that way)
const P1B: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local r = g({1})
  return r
end
print(f())
";

#[test]
fn p1b_scalar_shell_stays_clean_both_lanes() {
    assert_clean_both_lanes("c3c_p1b", P1B, "1\n");
}

// the bare-local arg (DV2) — the pinned G_RET_ROW_LET face; zero drift
const DV2: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local b = {{1}}
  local r = g(b)
  return r[0]
end
print(f())
";

#[test]
fn dv2_bare_local_arg_stays_clean_both_lanes() {
    assert_clean_both_lanes("c3c_dv2", DV2, "1\n");
}

// ---------------------------------------------------------------------
// Seam 2 — the duplicate-death reconciliation: DT3/DV3 (`return r` in
// auto) double-freed the shell at 9eb911e (rc 134 DOUBLE FREE — the
// stmt free and the derived by_site row both named the shell). The
// stmt lane wins; the escaped row's 1-alloc leak is the banked
// conservative residual. The compiled lane keeps its verbatim wall.
// ---------------------------------------------------------------------

const DT3: &str = "\
local f = function()
  local b = {1}
  local r = ({ b })[0]
  return r
end
print(f()[0])
";

#[test]
fn dt3_direct_return_no_double_free() {
    assert_no_fatal_leaks("c3c_dt3", DT3, "1\n", 1);
    assert_refuses("c3c_dt3_compiled", "compiled", DT3, W_RET_PATHS);
}

const DV3: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local b = {1}
  local r = g({ b })
  return r
end
print(f()[0])
";

#[test]
fn dv3_call_return_no_double_free() {
    assert_no_fatal_leaks("c3c_dv3", DV3, "1\n", 1);
    assert_refuses("c3c_dv3_compiled", "compiled", DV3, W_RET_PATHS);
}

// the return-position twins (PR1/PR2): their by_site rows are NOT
// duplicated by stmt_temp_frees, so the reconciliation leaves them
// untouched — the 1-alloc leak stays banked in auto, the compiled wall
// stays verbatim
const PR1: &str = "\
local f = function()
  local b = {1}
  return ({ b })[0]
end
print(f()[0])
";

const PR2: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local b = {1}
  return g({ b })
end
print(f()[0])
";

#[test]
fn pr1_pr2_return_position_untouched() {
    assert_no_fatal_leaks("c3c_pr1", PR1, "1\n", 1);
    assert_no_fatal_leaks("c3c_pr2", PR2, "1\n", 1);
    assert_refuses("c3c_pr1_compiled", "compiled", PR1, W_RET_PATHS);
    assert_refuses("c3c_pr2_compiled", "compiled", PR2, W_RET_PATHS);
}

// the expression-position index (PR4) — pre-fix a 2-alloc leak in BOTH
// lanes; post-fix clean in both (the ret-channel result now carries the
// shell's sites through the arg loop's captured sites)
const PR4: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local b = {1}
  return g({ b })[0]
end
print(f())
";

#[test]
fn pr4_expression_position_index_clean_both_lanes() {
    assert_clean_both_lanes("c3c_pr4", PR4, "1\n");
}

// the direct-index twins stay exactly as they were (DT1/DT2 — the
// keeps:r mechanism, untouched)
const DT1: &str = "\
local f = function()
  local b = {1}
  local r = ({ b })[0]
  return r[0]
end
print(f())
";

const DT2: &str = "\
local f = function()
  local r = ({ {1} })[0]
  return r[0]
end
print(f())
";

#[test]
fn dt1_dt2_direct_temp_index_unchanged() {
    assert_clean_both_lanes("c3c_dt1", DT1, "1\n");
    assert_clean_both_lanes("c3c_dt2", DT2, "1\n");
}

// the loop-body direct index (P4) — DT1's mechanism already 0-leak
// inside a loop; unchanged
const P4: &str = "\
local f = function()
  for i = 1, 3 do
    local b = {i}
    local r = ({ b })[0]
    local _ = r[0]
  end
  return 0
end
print(f())
";

#[test]
fn p4_loop_direct_index_stays_clean_both_lanes() {
    assert_clean_both_lanes("c3c_p4", P4, "0\n");
}

// ---------------------------------------------------------------------
// Seam 3 — the per-binding direct param-alias face: `E-ret-alias`
// (`local u = t; return u`) was the 2-alloc leak in both lanes at
// 9eb911e; the face grounds the ret-channel, the caller's temp dies,
// and all three spellings run clean with zero leaks in BOTH lanes.
// SP2 (`b = g(b)`, the self-rebind) was rc 134 in both lanes — the
// call_strict rebind gate now sees the ret-channel grounding and skips
// the stale free. CT2's unconditional overwrite retires the stale
// alias record (was a 2-alloc leak in both lanes); CT3's chain
// propagates the face (same).
// ---------------------------------------------------------------------

const ERA_BOUND: &str = "\
local f = function()
  local g = function(t) local u = t return u end
  local r = g({ {1} })
  return r[0][0]
end
print(f())
";

const ERA_DISCARDED: &str = "\
local f = function()
  local g = function(t) local u = t return u end
  g({ {1} })
  return 0
end
print(f())
";

const ERA_BARE: &str = "\
local f = function()
  local g = function(t) local u = t return u end
  local b = {{1}}
  local r = g(b)
  return r[0][0]
end
print(f())
";

#[test]
fn e_ret_alias_all_spellings_clean_both_lanes() {
    assert_clean_both_lanes("c3c_era_bound", ERA_BOUND, "1\n");
    assert_clean_both_lanes("c3c_era_discarded", ERA_DISCARDED, "0\n");
    assert_clean_both_lanes("c3c_era_bare", ERA_BARE, "1\n");
}

const SP2: &str = "\
local f = function()
  local g = function(t) local u = t return u end
  local b = {{1}}
  b = g(b)
  return b[0][0]
end
print(f())
";

#[test]
fn sp2_self_rebind_clean_both_lanes() {
    assert_clean_both_lanes("c3c_sp2", SP2, "1\n");
}

const SP1: &str = "\
local f = function()
  local g = function(t) local u = t u[0] = {2} return u end
  local r = g({ {1} })
  return r[0][0]
end
print(f())
";

#[test]
fn sp1_storing_alias_return_clean_both_lanes() {
    assert_clean_both_lanes("c3c_sp1", SP1, "2\n");
}

const CT2: &str = "\
local f = function()
  local g = function(t) local u = t u = {{2}} return u end
  local r = g({ {1} })
  return r[0][0]
end
print(f())
";

#[test]
fn ct2_overwritten_alias_clean_both_lanes() {
    assert_clean_both_lanes("c3c_ct2", CT2, "2\n");
}

const CT3: &str = "\
local f = function()
  local g = function(t) local u = t local v = u return v end
  local r = g({ {1} })
  return r[0][0]
end
print(f())
";

#[test]
fn ct3_chained_alias_clean_both_lanes() {
    assert_clean_both_lanes("c3c_ct3", CT3, "1\n");
}

// the conditional-branch twins (P5): the arm write clears the face, the
// parked `t` rides the RETURN-WRAP set, the auto lane keeps its
// banked/looped fates (taken arm: the 2-alloc banked leak; untaken:
// clean), and the compiled lane keeps its verbatim wall
const P5A: &str = "\
local f = function()
  local g = function(t, c) local u = t if c then u = {{2}} end return u end
  local r = g({ {1} }, true)
  return r[0][0]
end
print(f())
";

const P5B: &str = "\
local f = function()
  local g = function(t, c) local u = t if c then u = {{2}} end return u end
  local r = g({ {1} }, false)
  return r[0][0]
end
print(f())
";

#[test]
fn p5_conditional_alias_fates() {
    assert_no_fatal_leaks("c3c_p5a", P5A, "2\n", 2);
    assert_clean_auto("c3c_p5b", P5B, "1\n");
    assert_refuses("c3c_p5a_compiled", "compiled", P5A, W_REBIND_U);
    assert_refuses("c3c_p5b_compiled", "compiled", P5B, W_REBIND_U);
}

// (D2a) — already clean at 9eb911e; zero drift required
const D2A_BOUND: &str = "\
local f = function()
  local g = function(t) return t end
  local b = {1}
  local r = g({ b })
  return r[0][0]
end
print(f())
";

const D2A_DISCARDED: &str = "\
local f = function()
  local g = function(t) return t end
  local b = {1}
  g({ b })
  return 0
end
print(f())
";

#[test]
fn d2a_zero_drift_both_lanes() {
    assert_clean_both_lanes("c3c_d2a_bound", D2A_BOUND, "1\n");
    assert_clean_both_lanes("c3c_d2a_discarded", D2A_DISCARDED, "0\n");
}

// the non-escaping control (`g(t) return 1`) — untouched
const CONTROL: &str = "\
local f = function()
  local g = function(t) return 1 end
  local b = {1}
  local r = g({ b })
  return r
end
print(f())
";

#[test]
fn control_stays_clean_both_lanes() {
    assert_clean_both_lanes("c3c_control", CONTROL, "1\n");
}

// the scalar direct read (SC1) — the bare-local scalar mint face,
// unchanged
const SC1: &str = "\
local f = function()
  local g = function(t) return t[0] end
  local a = {1}
  local r = g(a)
  return r
end
print(f())
";

#[test]
fn sc1_scalar_bare_local_unchanged() {
    assert_clean_both_lanes("c3c_sc1", SC1, "1\n");
}

// ---------------------------------------------------------------------
// Seam 4 — the RETURN-WRAP set: `(D2b)` bound and W1 were rc 134 in
// auto at 9eb911e (the wrapper escapes while the shell dies); the wrap
// fate keeps the shell alive on bound/returned calls (the banked
// 2-alloc leak) and dies on discarded calls (0 leaks). The compiled
// walls keep their verbatim wording.
// ---------------------------------------------------------------------

const D2B_BOUND: &str = "\
local f = function()
  local g = function(t) return { t } end
  local b = {1}
  local r = g({ b })
  return r[0][0][0]
end
print(f())
";

#[test]
fn d2b_bound_no_uaf_banked_leak() {
    assert_no_fatal_leaks("c3c_d2b_bound", D2B_BOUND, "1\n", 2);
    assert_refuses("c3c_d2b_bound_compiled", "compiled", D2B_BOUND, W_PARK_T);
}

const D2B_DISCARDED: &str = "\
local f = function()
  local g = function(t) return { t } end
  local b = {1}
  g({ b })
  return 0
end
print(f())
";

#[test]
fn d2b_discarded_clean_auto_wall_compiled() {
    assert_clean_auto("c3c_d2b_discarded", D2B_DISCARDED, "0\n");
    assert_refuses(
        "c3c_d2b_discarded_compiled",
        "compiled",
        D2B_DISCARDED,
        W_PARK_T,
    );
}

// W1 (`local r = g({ b }); return r`) — pre-fix rc 134 in auto
const W1: &str = "\
local f = function()
  local g = function(t) return { t } end
  local b = {1}
  local r = g({ b })
  return r
end
print(f()[0][0][0])
";

#[test]
fn w1_wrapped_return_no_uaf() {
    assert_no_fatal_leaks("c3c_w1", W1, "1\n", 2);
    assert_refuses("c3c_w1_compiled", "compiled", W1, W_PARK_T);
}

// W2/W3/W4 — the direct-return and parked-wrapper spellings; the wrap
// fate keeps their auto behavior (the banked 2-alloc leak, no UAF) and
// the compiled walls verbatim
const W2: &str = "\
local f = function()
  local g = function(t) return { t } end
  local b = {1}
  return g({ b })
end
print(f()[0][0][0])
";

const W3: &str = "\
local f = function()
  local g = function(t) local u = { t } return u end
  local b = {1}
  local r = g({ b })
  return r
end
print(f()[0][0][0])
";

const W4: &str = "\
local f = function()
  local g = function(t) local u = { t } return u end
  local b = {1}
  return g({ b })
end
print(f()[0][0][0])
";

#[test]
fn w2_w3_w4_wrapped_fates_unchanged() {
    for (name, program, line) in [
        ("c3c_w2", W2, "6"),
        ("c3c_w3", W3, "7"),
        ("c3c_w4", W4, "6"),
    ] {
        assert_no_fatal_leaks(name, program, "1\n", 2);
        let err = compile_check(name, "compiled", program).unwrap_err();
        assert!(
            err.contains(W_PARK_T) && err.contains("cannot index ?"),
            "{name}/compiled wall drifted: {err}"
        );
        let _ = line;
    }
}

// E-ret-park — the parked wrapper (`local u = { t }; return u`): bound
// keeps the banked 2-alloc leak (no UAF), discarded reclaims the shell
// (0 leaks), bare stays clean; the compiled lane keeps its park wall
const ERP_BOUND: &str = "\
local f = function()
  local g = function(t) local u = { t } return u end
  local r = g({ {1} })
  return r[0][0][0]
end
print(f())
";

const ERP_DISCARDED: &str = "\
local f = function()
  local g = function(t) local u = { t } return u end
  g({ {1} })
  return 0
end
print(f())
";

const ERP_BARE: &str = "\
local f = function()
  local g = function(t) local u = { t } return u end
  local b = {{1}}
  local r = g(b)
  return r[0][0][0]
end
print(f())
";

#[test]
fn e_ret_park_fates() {
    assert_no_fatal_leaks("c3c_erp_bound", ERP_BOUND, "1\n", 2);
    assert_clean_auto("c3c_erp_discarded", ERP_DISCARDED, "0\n");
    assert_clean_auto("c3c_erp_bare", ERP_BARE, "1\n");
    assert_refuses("c3c_erp_bound_compiled", "compiled", ERP_BOUND, W_PARK_T);
    assert_refuses(
        "c3c_erp_discarded_compiled",
        "compiled",
        ERP_DISCARDED,
        W_PARK_T,
    );
    assert_refuses("c3c_erp_bare_compiled", "compiled", ERP_BARE, W_PARK_T);
}

// the nested forwarding wrapper (NF1/NF2): h forwards g's wrap — the
// bound form was rc 134 in auto at 9eb911e; the discarded form stays
// clean; both compiled refusals verbatim
const NF1: &str = "\
local f = function()
  local g = function(t) return { t } end
  local h = function(x) return g(x) end
  local b = {1}
  local r = h({ b })
  return r[0][0][0]
end
print(f())
";

const NF2: &str = "\
local f = function()
  local g = function(t) return { t } end
  local h = function(x) return g(x) end
  local b = {1}
  h({ b })
  return 0
end
print(f())
";

#[test]
fn nf_forwarding_wrapper_fates() {
    assert_no_fatal_leaks("c3c_nf1", NF1, "1\n", 2);
    assert_clean_auto("c3c_nf2", NF2, "0\n");
    assert_refuses("c3c_nf1_compiled", "compiled", NF1, W_EXPANSION);
    assert_refuses("c3c_nf2_compiled", "compiled", NF2, W_EXPANSION);
}

// NF3 — the upvalue-box inverse trap: both walls pre-date the card and
// stay verbatim (the discarded call never lowers, so the box-escape
// face is unreachable at 9eb911e)
const NF3: &str = "\
local f = function()
  local box = {{}}
  local g = function(t) box[0] = t return { t } end
  local b = {1}
  g({ b })
  return box[0][0][0]
end
print(f())
";

#[test]
fn nf3_upvalue_box_walls_unchanged() {
    assert_refuses("c3c_nf3_auto", "auto", NF3, "'t' may be moved here");
    assert_refuses(
        "c3c_nf3_compiled",
        "compiled",
        NF3,
        "moves 't' into a table slot",
    );
}

// the mixed-return faces (CT1a/b) — untouched: auto keeps its
// clean/banked fates, compiled keeps the return-paths wall
const CT1A: &str = "\
local f = function()
  local g = function(t, c) if c then return t else return {{1}} end end
  local r = g({ {1} }, true)
  return r[0][0]
end
print(f())
";

const CT1B: &str = "\
local f = function()
  local g = function(t, c) if c then return t else return {{1}} end end
  local r = g({ {1} }, false)
  return r[0][0]
end
print(f())
";

#[test]
fn ct1_mixed_return_fates_unchanged() {
    assert_clean_auto("c3c_ct1a", CT1A, "1\n");
    assert_no_fatal_leaks("c3c_ct1b", CT1B, "1\n", 2);
    assert_refuses("c3c_ct1a_compiled", "compiled", CT1A, W_RET_PATHS);
    assert_refuses("c3c_ct1b_compiled", "compiled", CT1B, W_RET_PATHS);
}

// the storing wrapper (CT4) — unchanged: auto keeps the banked leak,
// compiled keeps the park wall ('u')
const CT4: &str = "\
local f = function()
  local g = function(t) local u = t local w = { u } return w end
  local r = g({ {1} })
  return r[0][0][0]
end
print(f())
";

#[test]
fn ct4_storing_wrapper_fates_unchanged() {
    assert_no_fatal_leaks("c3c_ct4", CT4, "1\n", 2);
    assert_refuses("c3c_ct4_compiled", "compiled", CT4, W_PARK_U);
}

// the local-housing baseline (LH1/LH2) — untouched: auto keeps the
// 1-alloc baseline leak, compiled stays clean
const LH1: &str = "\
local f = function()
  local b = {1}
  local u = { b }
  local r = u[0]
  return r
end
print(f()[0])
";

const LH2: &str = "\
local f = function()
  local u = { {1} }
  local r = u[0]
  return r
end
print(f()[0])
";

#[test]
fn lh_baseline_unchanged() {
    assert_no_fatal_leaks("c3c_lh1", LH1, "1\n", 1);
    assert_no_fatal_leaks("c3c_lh2", LH2, "1\n", 1);
    let run = build_and_run_compiled("c3c_lh1_compiled", LH1).expect("compiles");
    assert!(run.ok && !run.stderr.contains("alm leak error"));
    assert_eq!(run.stdout, "1\n");
    let run = build_and_run_compiled("c3c_lh2_compiled", LH2).expect("compiles");
    assert!(run.ok && !run.stderr.contains("alm leak error"));
    assert_eq!(run.stdout, "1\n");
}

// P2 — the multi-level ret read. Card 3d grounded the multi-hop read and
// Card 3f carried the nested borrow across the call, so the auto lane runs
// this clean (the card3d/card3f files own the run assertions); this pin
// keeps the compile-time contract: auto compiles, compiled keeps its wall.
const P2: &str = "\
local f = function()
  local g = function(t) return t[0][0] end
  local b = {1}
  local r = g({ { b } })
  return r[0]
end
print(f())
";

#[test]
fn p2_multilevel_read_banked_to_3d_compiled_wall() {
    assert_refuses("c3c_p2_compiled", "compiled", P2, W_RET_PATHS);
    // auto must still COMPILE (the banked face is a runtime defect, not
    // a wall)
    compile_check("c3c_p2_auto", "auto", P2).expect("the auto lane still compiles");
}

// ---------------------------------------------------------------------
// the arm-scoped-mint hardening (review edge-check follow-up): a
// discarded call to a callee whose ret shape carries arm-scoped ctor
// sites must not plan caller-side dying temps for them — the inlined
// free would not be dominated (the backend aborts the module). P5's
// DISCARDED face was a Card 3c regression (ICE post-Seam-4 at first
// cut); CT1's DISCARDED face was a PRE-EXISTING 9eb911e ICE (measured
// identically on the pre-fix snapshot binary). Both now lower and run
// sound: the auto fates land on the banked leaks, the compiled walls
// stay verbatim.
// ---------------------------------------------------------------------

const P5D_TRUE: &str = "\
local f = function()
  local g = function(t, c) local u = t if c then u = {{2}} end return u end
  g({ {1} }, true)
  return 0
end
print(f())
";

const P5D_FALSE: &str = "\
local f = function()
  local g = function(t, c) local u = t if c then u = {{2}} end return u end
  g({ {1} }, false)
  return 0
end
print(f())
";

#[test]
fn p5_discarded_ice_regression_fixed() {
    assert_no_fatal_leaks("c3c_p5d_true", P5D_TRUE, "0\n", 4);
    assert_no_fatal_leaks("c3c_p5d_false", P5D_FALSE, "0\n", 2);
    assert_refuses("c3c_p5d_true_compiled", "compiled", P5D_TRUE, W_REBIND_U);
    assert_refuses("c3c_p5d_false_compiled", "compiled", P5D_FALSE, W_REBIND_U);
}

const CT1D_TRUE: &str = "\
local f = function()
  local g = function(t, c) if c then return t else return {{1}} end end
  g({ {1} }, true)
  return 0
end
print(f())
";

const CT1D_FALSE: &str = "\
local f = function()
  local g = function(t, c) if c then return t else return {{1}} end end
  g({ {1} }, false)
  return 0
end
print(f())
";

#[test]
fn ct1_discarded_pre_existing_ice_hardened() {
    assert_clean_auto("c3c_ct1d_true", CT1D_TRUE, "0\n");
    assert_no_fatal_leaks("c3c_ct1d_false", CT1D_FALSE, "0\n", 2);
    assert_refuses("c3c_ct1d_true_compiled", "compiled", CT1D_TRUE, W_RET_PATHS);
    assert_refuses(
        "c3c_ct1d_false_compiled",
        "compiled",
        CT1D_FALSE,
        W_RET_PATHS,
    );
}

// the out-of-order forwarding chain (wrapper declared BEFORE its
// wrappee) is unreachable at the language level — the callee name does
// not resolve as an expansion, both lanes refuse identically (measured;
// this closes the fixpoint-convergence question for fn_ret_wrap_params:
// the only reachable orderings record callee-before-caller within one
// pass)
const CHAIN2: &str = "\
local f = function()
  local h = function(x) return g(x) end
  local g = function(t) return { t } end
  local b = {1}
  h({ b })
  return 0
end
print(f())
";

#[test]
fn out_of_order_forwarding_chain_refuses_both_lanes() {
    assert_refuses("c3c_chain2_auto", "auto", CHAIN2, W_EXPANSION);
    assert_refuses("c3c_chain2_compiled", "compiled", CHAIN2, W_EXPANSION);
}
