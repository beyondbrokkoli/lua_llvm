//! Card 3g, Commit 1 — the chained re-housing wall: one row has exactly
//! one housing at every hop.
//!
//! The defect (measured at `f78d2d0`, both lanes): `local a = { {1} }` /
//! `local r = { a[0] }` / `local u = { r[0] }` re-houses a row that was
//! itself re-housed. `check_row_housing` enforced "one row has exactly
//! one housing" through `same_row`, which compares ghosts by their
//! BASES — hop 1's base is `a`, hop 2's base is `r`, disjoint — so the
//! second housing store passed, the run double-freed the shared row at
//! exit (rc 134), and the overwrite face (`r[0] = {9}`, then a read
//! through `u`) aborted with `load through a released row`. The lattice
//! already knew both ghosts share one birth site; the housing check now
//! also refuses when the stored ghost and a housed ghost carry the SAME
//! birth site (two missing birth sites never match), so a chained
//! re-house refuses at its earliest offending store in both lanes with
//! the standing one-housing wall. A SINGLE re-house (`r = { a[0] }`)
//! stays a supported feature and runs clean in both lanes (the controls
//! below pin it).
//!
//! Part 1 of the Card 3g pin file: this commit pins the chained-hop
//! refusals and the must-not-move controls. Commit 2 appends the
//! reassigned-root-global pins below.

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/card3g_verify")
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

/// Auto-only: compiles, runs, prints exactly `want`, leaks nothing
/// (the compiled lane's verdict is pinned separately).
fn assert_clean_auto(name: &str, program: &str, want: &str) {
    let run = build_and_run(name, &["--compile=auto"], program).expect("the auto lane compiles");
    assert!(run.ok, "{name}/auto exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "{name}/auto LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want, "{name}/auto stdout drifted");
}

/// The compiled-lane twin of `assert_clean_auto` (the f7_p0b
/// `build_and_run_compiled` precedent): compiles through
/// `--compile=compiled`, runs, prints exactly `want`, leaks nothing.
fn assert_clean_compiled(name: &str, program: &str, want: &str) {
    let run =
        build_and_run(name, &["--compile=compiled"], program).expect("the compiled lane compiles");
    assert!(run.ok, "{name}/compiled exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "{name}/compiled LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want, "{name}/compiled stdout drifted");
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

fn assert_refuses(name: &str, lane: &str, program: &str, needle: &str) {
    let err = compile_check(name, lane, program).unwrap_err();
    assert!(
        err.contains(needle),
        "{name}/{lane}: the refusal does not name its wall.\n\
         -- wanted --\n{needle}\n-- got --\n{err}"
    );
}

const W_ONE_HOUSING: &str =
    "the row read is already housed in another cell — one row has exactly one housing";
const W_UNPROVEN: &str = "a row read with a dynamic or unproven key cannot be stored";
const W_D5_CALL: &str = "a compiled call's possibly-detached returned row re-enters a container";

// ---------------------------------------------------------------------
// The headline defect: the second housing store re-houses a row that
// was itself re-housed. Both lanes must refuse at the earliest
// offending store — the chained hops share one birth site.
// ---------------------------------------------------------------------

const C3G_R2_READ: &str = "\
local a = { {1} }
local r = { a[0] }
local u = { r[0] }
print(u[0][0])
";

#[test]
fn c3g_two_hop_ctor_read_refused() {
    assert_refuses("c3g_r2_auto", "auto", C3G_R2_READ, W_ONE_HOUSING);
    assert_refuses("c3g_r2_compiled", "compiled", C3G_R2_READ, W_ONE_HOUSING);
}

const C3G_R3_READ: &str = "\
local a = { {1} }
local r = { a[0] }
local u = { r[0] }
local v = { u[0] }
print(v[0][0])
";

#[test]
fn c3g_three_hop_ctor_read_refused() {
    assert_refuses("c3g_r3_auto", "auto", C3G_R3_READ, W_ONE_HOUSING);
    assert_refuses("c3g_r3_compiled", "compiled", C3G_R3_READ, W_ONE_HOUSING);
}

const C3G_R2_FN_READ: &str = "\
local h = function()
  local a = { {1} }
  local r = { a[0] }
  local u = { r[0] }
  return u[0][0]
end
print(h())
";

#[test]
fn c3g_two_hop_in_fn_refused() {
    assert_refuses("c3g_r2fn_auto", "auto", C3G_R2_FN_READ, W_ONE_HOUSING);
    assert_refuses(
        "c3g_r2fn_compiled",
        "compiled",
        C3G_R2_FN_READ,
        W_ONE_HOUSING,
    );
}

// Card 3e's chained overwrite probe, verbatim: pre-fix the compiled
// binary aborted rc 134 (`load through a released row`) and the auto
// lane aborted the same way — both lanes now refuse at the chained
// housing store itself.
const C3G_C3E_OVERWRITE_CHAINED: &str = "\
local a = { {1} }
local r = { a[0] }
local u = { r[0] }
r[0] = {9}
return { u[0][0] }
";

#[test]
fn c3g_two_hop_overwrite_middle_refused() {
    assert_refuses(
        "c3g_ovw_auto",
        "auto",
        C3G_C3E_OVERWRITE_CHAINED,
        W_ONE_HOUSING,
    );
    assert_refuses(
        "c3g_ovw_compiled",
        "compiled",
        C3G_C3E_OVERWRITE_CHAINED,
        W_ONE_HOUSING,
    );
}

const SW_S1_INDEXASSIGN: &str = "\
local a = { {1} }
local r = { a[0] }
local u = { {0} }
u[0] = r[0]
print(u[0][0])
";

#[test]
fn c3g_two_hop_index_assign_refused() {
    assert_refuses("c3g_s1_auto", "auto", SW_S1_INDEXASSIGN, W_ONE_HOUSING);
    assert_refuses(
        "c3g_s1_compiled",
        "compiled",
        SW_S1_INDEXASSIGN,
        W_ONE_HOUSING,
    );
}

const SW_S1B_INDEXASSIGN_EMPTY: &str = "\
local a = { {1} }
local r = { a[0] }
local u = {}
u[0] = r[0]
print(u[0][0])
";

#[test]
fn c3g_two_hop_index_assign_empty_refused() {
    assert_refuses(
        "c3g_s1b_auto",
        "auto",
        SW_S1B_INDEXASSIGN_EMPTY,
        W_ONE_HOUSING,
    );
    assert_refuses(
        "c3g_s1b_compiled",
        "compiled",
        SW_S1B_INDEXASSIGN_EMPTY,
        W_ONE_HOUSING,
    );
}

const SW_S2_ALIAS: &str = "\
local a = { {1} }
local r = { a[0] }
local x = r[0]
local u = { x }
print(u[0][0])
";

#[test]
fn c3g_two_hop_alias_refused() {
    assert_refuses("c3g_s2_auto", "auto", SW_S2_ALIAS, W_ONE_HOUSING);
    assert_refuses("c3g_s2_compiled", "compiled", SW_S2_ALIAS, W_ONE_HOUSING);
}

// The guarded face: the compiled lane keeps its standing D5 call wall
// at the first container store (line 7 — the D5 pin predates this
// card); the auto lane, which has no D5 wall, now refuses at the
// SECOND container store (`dst2 = { dst1[0] }`) with the one-housing
// wall instead of double-freeing at exit.
const SW_S4_RETSPARE: &str = "\
local function f(c)
  local t = { {1} }
  local r = t[0]
  if c then t = nil end
  return r
end
local dst1 = { f(true) }
local dst2 = { dst1[0] }
print(dst2[0][0])
";

#[test]
fn c3g_two_hop_after_retspare_auto_refused_compiled_d5() {
    assert_refuses("c3g_s4_auto", "auto", SW_S4_RETSPARE, W_ONE_HOUSING);
    assert_refuses("c3g_s4_compiled", "compiled", SW_S4_RETSPARE, W_D5_CALL);
}

// ---------------------------------------------------------------------
// The controls: a SINGLE re-house is a supported feature and must stay
// clean in both lanes; the disjoint-slot, subrow and same-row-twice
// walls must not move.
// ---------------------------------------------------------------------

const C3G_R1_CONTROL: &str = "\
local a = { {1} }
local r = { a[0] }
print(r[0][0])
";

#[test]
fn c3g_one_hop_control_stays_clean() {
    assert_clean_auto("c3g_r1", C3G_R1_CONTROL, "1\n");
    assert_clean_compiled("c3g_r1_compiled", C3G_R1_CONTROL, "1\n");
}

const SW_S5_DISJOINT_CTRL: &str = "\
local a = { {1}, {2} }
local r = { a[0] }
local u = { a[1] }
print(r[0][0])
print(u[0][0])
";

#[test]
fn c3g_disjoint_slots_control_stays_clean() {
    assert_clean_auto("c3g_s5", SW_S5_DISJOINT_CTRL, "1\n2\n");
    assert_clean_compiled("c3g_s5_compiled", SW_S5_DISJOINT_CTRL, "1\n2\n");
}

const SW_S3_SUBROW: &str = "\
local a = { { {1} } }
local r = { a[0] }
local u = { r[0][0] }
print(u[0][0])
";

#[test]
fn c3g_subrow_wall_unmoved() {
    assert_refuses("c3g_s3_auto", "auto", SW_S3_SUBROW, W_UNPROVEN);
    assert_refuses("c3g_s3_compiled", "compiled", SW_S3_SUBROW, W_UNPROVEN);
}

const SW_S6_SAME_ROW_TWICE: &str = "\
local a = { {1} }
local r = { a[0] }
local u = { a[0] }
print(u[0][0])
";

#[test]
fn c3g_same_row_twice_wall_unmoved() {
    assert_refuses("c3g_s6_auto", "auto", SW_S6_SAME_ROW_TWICE, W_ONE_HOUSING);
    assert_refuses(
        "c3g_s6_compiled",
        "compiled",
        SW_S6_SAME_ROW_TWICE,
        W_ONE_HOUSING,
    );
}
