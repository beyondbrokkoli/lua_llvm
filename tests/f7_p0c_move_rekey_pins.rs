//! Card F7 P0c — the move-then-displace rekey gap in the
//! `FrameBorrowProbe`'s slot identities (reds first, measured at
//! `11562c4` before the fix).
//!
//! Root cause (Phase 0 recon): the probe plans displacement keeps by
//! querying the STORE's slot identity — the base's roots extended by
//! the store path. A store whose VALUE is a tracked housing (`a[0] =
//! b`, the move) or a ctor that parks one (`a[0] = { b }`, `local t =
//! { b }`) never consulted the value's borrowers: the housing moved,
//! its borrowers stayed keyed under the source root, and the next
//! displacing store through the destination planned keepless — the
//! runtime reclaimed the moved housing's subtree and the borrower's
//! later load hit the corpse: rc 134, `load through a released row —
//! its housing was already overwritten`. The inline lane never had the
//! hole: the ownership solve absorbs the moved allocs into the
//! destination slot's set (`own_solve.rs`), so its displacement sites
//! always see them.
//!
//! RED ledger at `11562c4` (compiled lane, before the fix):
//! * `p1_m8_verbatim` / `p3` / `p5` / `p7(true)` / `p8` / `p10` / `q1`
//!   / `q2` / `q3` / `q4` / `q5` / `q6` / `q8` / `q7` — rc 134 (the
//!   same fatal; the move face through every syntax: index move,
//!   ctor park, nested park, inline ctor slot, chained move, child
//!   displace, field park, wildcard key, SCC-marked body).
//! * `q7` / `q7b` — the default lane (`--compile=auto`) crashed too:
//!   SCC-marked bodies are probed in every mode (the lane-invariance
//!   law's compiled-body set is mark-derived, not flag-derived), so
//!   the fix covers the auto lane for free. NOT a separate finding.
//! * `p4` / `p11` / `q9` — already clean pre-fix (the controls).
//! * `p2` / `p6` / `p9` / `aux1` / `aux2` — refused pre-fix by the
//!   pre-existing lifetime layer ("may be moved here"), mode-
//!   independently; the fix must not disturb them.
//! * `q10_call_ctor_isolation` — rc 134 in BOTH lanes pre-fix and
//!   post-fix: a pre-existing call-inside-ctor housing face with no
//!   displacing store at all (the call-arg housing lifecycle), NOT
//!   the graft's surface and NOT pinned here — banked for its own
//!   card.
//!
//! Post-fix invariants pinned here:
//! * every crashing face runs clean, compiled and (where marked) auto;
//! * the keep rides `alm_tbl_set_row_keep` at the displacing store;
//! * the lifetime refusals hold verbatim (the graft's stale source
//!   identities are unreachable — any program that could exploit them
//!   is refused before it can lower);
//! * the phantom self-hit skip: a moved binding's own borrow of its
//!   pre-move slot rides no keep, so the q9 loop face stays clean (a
//!   naive graft would refuse it through the standing W7 wall);
//! * borrower-free moves mint nothing (the p11 canary).

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f7_p0c_move_rekey_pins")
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

/// the displacement-keep LLVM receipt: the grafted store rides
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

const LIFETIME_STORE: &str = "table reads and stores through a possibly-moved name";
const LIFETIME_READ: &str = "reads through a possibly-moved name";
const KEEP: &str = "alm_tbl_set_row_keep";

// --- the banked m8 face (HANDOFF_POST_F7P0B.md §4 finding 5) ---

#[test]
fn p0c_p1_m8_verbatim_runs() {
    let run = build_and_run_compiled(
        "p0c_p1_m8_verbatim",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1}, {2} }
  local r = b[1]
  a[0] = b
  a[0] = { {9} }
  return r[0]
end
print(f())
",
    )
    .expect("the m8 face compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_p3_displace_through_destination_runs() {
    let run = build_and_run_compiled(
        "p0c_p3_destination",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1} }
  local r = b[0]
  a[0] = b
  a[0] = { {9} }
  return r[0]
end
print(f())
",
    )
    .expect("the destination-displace face compiles");
    assert_clean(&run, "1\n");
}

#[test]
fn p0c_p3_displace_keep_receipt() {
    let ll = dump_llvm_compiled(
        "p0c_p3_keep_receipt",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1} }
  local r = b[0]
  a[0] = b
  a[0] = { {9} }
  return r[0]
end
print(f())
",
    );
    assert!(
        ll.contains(KEEP),
        "the displaced store must carry its keep (alm_tbl_set_row_keep)"
    );
}

#[test]
fn p0c_p5_ctor_park_move_runs() {
    let run = build_and_run_compiled(
        "p0c_p5_ctor_park",
        "\
local f = function()
  local b = { {1} }
  local r = b[0]
  local t = { b }
  t[0] = { {9} }
  return r[0]
end
print(f())
",
    )
    .expect("the ctor-park move face compiles");
    assert_clean(&run, "1\n");
}

#[test]
fn p0c_p7_cond_move_fork_runs() {
    let run = build_and_run_compiled(
        "p0c_p7_cond_fork",
        "\
local f = function(c)
  local a = { { {0} } }
  local b = { {1} }
  local r = b[0]
  if c then a[0] = b end
  a[0] = { {9} }
  return r[0]
end
print(f(true))
print(f(false))
",
    )
    .expect("the conditional move fork compiles");
    assert_clean(&run, "1\n1\n");
}

#[test]
fn p0c_p8_move_into_param_slot_runs() {
    let run = build_and_run_compiled(
        "p0c_p8_param_slot",
        "\
local f = function(src)
  local b = { {1} }
  local r = b[0]
  src[0] = b
  src[0] = { {9} }
  return r[0]
end
print(f({ { {0} } }))
",
    )
    .expect("the param-destination move face compiles");
    assert_clean(&run, "1\n");
}

#[test]
fn p0c_p10_rebind_source_after_move_runs() {
    let run = build_and_run_compiled(
        "p0c_p10_rebind_source",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1} }
  local r = b[0]
  a[0] = b
  b = nil
  a[0] = { {9} }
  return r[0]
end
print(f())
",
    )
    .expect("the source-rebind face compiles");
    assert_clean(&run, "1\n");
}

// --- the q battery (red-first at 11562c4) ---

#[test]
fn p0c_q1_child_displace_runs() {
    let run = build_and_run_compiled(
        "p0c_q1_child_displace",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1}, {2} }
  local r = b[1]
  a[0] = b
  a[0][1] = {9}
  return r[0]
end
print(f())
",
    )
    .expect("the child-displace face compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q2_ctor_park_field_runs() {
    let run = build_and_run_compiled(
        "p0c_q2_park_field",
        "\
local f = function()
  local b = { {1}, {2} }
  local r = b[1]
  local a = { x = b }
  a.x = { {9} }
  return r[0]
end
print(f())
",
    )
    .expect("the field park face compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q3_ctor_park_nested_runs() {
    let run = build_and_run_compiled(
        "p0c_q3_park_nested",
        "\
local f = function()
  local b = { {1}, {2} }
  local r = b[1]
  local a = { { b } }
  a[0] = { { {9} } }
  return r[0]
end
print(f())
",
    )
    .expect("the nested park face compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q4_inline_ctor_slot_runs() {
    let run = build_and_run_compiled(
        "p0c_q4_inline_ctor_slot",
        "\
local f = function()
  local a = { { { {0} } } }
  local b = { {1}, {2} }
  local r = b[1]
  a[0] = { b }
  a[0] = { { {9} } }
  return r[0]
end
print(f())
",
    )
    .expect("the inline ctor slot store compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q5_chained_move_runs() {
    let run = build_and_run_compiled(
        "p0c_q5_chained_move",
        "\
local f = function()
  local c = { { { {0} } } }
  local a = { { {0} } }
  local b = { {1}, {2} }
  local r = b[1]
  a[0] = b
  c[0] = a
  c[0] = { { {9} } }
  return r[0]
end
print(f())
",
    )
    .expect("the chained move face compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q6_post_move_child_borrow_runs() {
    let run = build_and_run_compiled(
        "p0c_q6_post_move_child_borrow",
        "\
local f = function()
  local a = { { { {0} } } }
  local b = { { {1} }, { {2} } }
  local s
  do
    local r = b[1]
    a[0] = b
    s = r[0]
  end
  a[0] = { { {9} } }
  return s[0]
end
print(f())
",
    )
    .expect("the post-move child borrow face compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q7_scc_compiled_runs() {
    let run = build_and_run_compiled(
        "p0c_q7_scc_compiled",
        "\
local function f(n)
  if n <= 0 then
    local a = { { {0} } }
    local b = { {1}, {2} }
    local r = b[1]
    a[0] = b
    a[0] = { {9} }
    return r[0]
  end
  return f(n - 1)
end
print(f(1))
",
    )
    .expect("the SCC-marked m8 face compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q7_scc_default_lane_runs() {
    let run = build_and_run_auto(
        "p0c_q7_scc_auto",
        "\
local function f(n)
  if n <= 0 then
    local a = { { {0} } }
    local b = { {1}, {2} }
    local r = b[1]
    a[0] = b
    a[0] = { {9} }
    return r[0]
  end
  return f(n - 1)
end
print(f(1))
",
    )
    .expect("the SCC-marked m8 face compiles for the default lane");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q8_wildcard_key_move_runs() {
    let run = build_and_run_compiled(
        "p0c_q8_wildcard_key",
        "\
local f = function()
  local a = { { {0} }, { {0} } }
  local b = { {1}, {2} }
  local r = b[1]
  local i = 0
  a[i] = b
  a[0] = { {9} }
  return r[0]
end
print(f())
",
    )
    .expect("the wildcard-key move face compiles");
    assert_clean(&run, "2\n");
}

// --- the controls (already clean pre-fix; must stay clean) ---

#[test]
fn p0c_p4_borrow_after_move_control_runs() {
    let run = build_and_run_compiled(
        "p0c_p4_control",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1} }
  a[0] = b
  local r = a[0][0]
  a[0] = { {9} }
  return r[0]
end
print(f())
",
    )
    .expect("the control face compiles");
    assert_clean(&run, "1\n");
}

#[test]
fn p0c_p11_no_borrower_canary_runs() {
    let run = build_and_run_compiled(
        "p0c_p11_no_borrower",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1}, {2} }
  a[0] = b
  a[0] = { {9} }
  return a[0][0][0]
end
print(f())
",
    )
    .expect("the no-borrower canary compiles");
    assert_clean(&run, "9\n");
}

#[test]
fn p0c_q9_moved_row_loop_compiled_runs() {
    let run = build_and_run_compiled(
        "p0c_q9_moved_row_loop",
        "\
local f = function()
  local g = { { {1} } }
  local a = { { {0} } }
  local row = g[0]
  a[0] = row
  local i = 0
  while i < 1 do
    a[0] = { {9} }
    i = i + 1
  end
  return a[0][0][0]
end
print(f())
",
    )
    .expect("the moved-row loop face compiles");
    assert_clean(&run, "9\n");
}

#[test]
fn p0c_q9_moved_row_loop_auto_runs() {
    let run = build_and_run_auto(
        "p0c_q9_moved_row_loop_auto",
        "\
local f = function()
  local g = { { {1} } }
  local a = { { {0} } }
  local row = g[0]
  a[0] = row
  local i = 0
  while i < 1 do
    a[0] = { {9} }
    i = i + 1
  end
  return a[0][0][0]
end
print(f())
",
    )
    .expect("the moved-row loop face compiles for the default lane");
    assert_clean(&run, "9\n");
}

// --- the lifetime layer holds verbatim (pre-existing, both lanes) ---

#[test]
fn p0c_p2_store_through_moved_name_refuses() {
    assert_refuses(
        "p0c_p2_store_moved",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1}, {2} }
  local r = b[0]
  a[0] = b
  b[0] = {7}
  return r[0]
end
print(f())
",
        LIFETIME_STORE,
    );
}

#[test]
fn p0c_p6_read_through_moved_name_refuses() {
    assert_refuses(
        "p0c_p6_read_moved",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1} }
  a[0] = b
  return b[0][0]
end
print(f())
",
        LIFETIME_STORE,
    );
}

#[test]
fn p0c_p9_double_move_refuses() {
    assert_refuses(
        "p0c_p9_double_move",
        "\
local f = function()
  local a = { { {0} }, { {0} } }
  local b = { {1} }
  local r = b[0]
  a[0] = b
  a[1] = b
  a[0] = { {9} }
  return r[0]
end
print(f())
",
        LIFETIME_READ,
    );
}

#[test]
fn p0c_aux1_move_borrowed_row_refuses() {
    assert_refuses(
        "p0c_aux1_move_borrowed_row",
        "\
local f = function()
  local a = { {0} }
  local b = { {1} }
  local r = b[0]
  a[0] = r
  a[0] = {9}
  return r[0]
end
print(f())
",
        LIFETIME_STORE,
    );
}

#[test]
fn p0c_aux2_move_via_alias_refuses() {
    assert_refuses(
        "p0c_aux2_move_via_alias",
        "\
local f = function()
  local a = { { {0} } }
  local b = { {1} }
  local c = b
  local r = b[0]
  a[0] = c
  a[0] = { {9} }
  return r[0]
end
print(f())
",
        LIFETIME_STORE,
    );
}

// --- the q11 shadow-park faces (the wip2 reorder's audit trail) ---
//
// Lua evaluates a binding's RHS before the binding enters scope, so
// the graft runs BEFORE the scope insert/update (wip2). The natural
// shadow-park reproducers are intercepted by mode-invariant laws
// BEFORE the probe can see them, so the reorder is semantics
// correctness, not a measured lift:
// * q11a — the same-scope shadow's self-referential RHS is refused by
//   the front end's scope law (both lanes);
// * q11b — the do-scoped shadow park compiled but crashed BOTH lanes
//   at runtime: the lowerer's move-poison replay ran AFTER the
//   declare loop, so the bare-name poison nulled the just-bound
//   shadow instead of the moved OUTER binding, and the store plus
//   the do-exit free rode a null register. Lifted by Card 3a with
//   two lines: the poison replay now runs before the declare loop
//   (impl_stmt.rs), and `binding_key` gained the DECL_PENDING skip
//   `resolve` already had (infer.rs), so the RHS read keys the
//   binding it shadows — the auto lane's own solve then tombstones
//   the moved source and plans the displace keeps (the compiled
//   lane's probe already planned the store keep). The no-shadow
//   twins (park + displace + do-exit through a fresh name) were
//   always clean, so the trigger was the shadowing itself.

#[test]
fn p0c_q11a_same_scope_shadow_park_scope_law() {
    assert_refuses(
        "p0c_q11a_scope_law",
        "\
local f = function()
  local b = { {1}, {2} }
  local r = b[1]
  local b = { b }
  b[0] = { {9} }
  return r[0]
end
print(f())
",
        "reference to undeclared variable 'b'",
    );
}

#[test]
fn p0c_q11b_do_shadow_park_lifted_compiled() {
    let run = build_and_run_compiled(
        "p0c_q11b_lifted_compiled",
        "\
local f = function()
  local b = { {1}, {2} }
  local r = b[1]
  do
    local b = { b }
    b[0] = { {9} }
  end
  return r[0]
end
print(f())
",
    )
    .expect("the lifted do-shadow park compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q11b_do_shadow_park_lifted_auto() {
    let run = build_and_run_auto(
        "p0c_q11b_lifted_auto",
        "\
local f = function()
  local b = { {1}, {2} }
  local r = b[1]
  do
    local b = { b }
    b[0] = { {9} }
  end
  return r[0]
end
print(f())
",
    )
    .expect("the lifted do-shadow park compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q11b_do_shadow_park_keep_receipt() {
    let ll = dump_llvm_compiled(
        "p0c_q11b_keep_receipt",
        "\
local f = function()
  local b = { {1}, {2} }
  local r = b[1]
  do
    local b = { b }
    b[0] = { {9} }
  end
  return r[0]
end
print(f())
",
    );
    assert!(
        ll.contains(KEEP),
        "the shadow-park displacement must carry its keep \
         (alm_tbl_set_row_keep)"
    );
}

// --- the q11b1 leak faces (the Card 3 recon's measured minimums) ---
//
// The do-exit free of the shadow-park wrapper was the moved outer
// subtree's ONLY death plan (the park transferred ownership), so the
// null register orphaned the whole function's allocation set. The
// minimal faces pin the lifted behavior at 0 leaks in both lanes:
// the park-only minimum, the multi-binding cross-park swap (both
// poisons must hit the OUTER bindings before the shadowing declares
// take effect), and the multi-binding swap with a surviving outer
// borrower across the displace store.

#[test]
fn p0c_q11b1_min_shadow_park_lifted_compiled() {
    let run = build_and_run_compiled(
        "p0c_q11b1_min_compiled",
        "\
local f = function()
  local b = { {1}, {2} }
  do
    local b = { b }
  end
  return 0
end
print(f())
",
    )
    .expect("the minimal shadow park compiles");
    assert_clean(&run, "0\n");
}

#[test]
fn p0c_q11b1_min_shadow_park_lifted_auto() {
    let run = build_and_run_auto(
        "p0c_q11b1_min_auto",
        "\
local f = function()
  local b = { {1}, {2} }
  do
    local b = { b }
  end
  return 0
end
print(f())
",
    )
    .expect("the minimal shadow park compiles");
    assert_clean(&run, "0\n");
}

#[test]
fn p0c_q11b1_multibind_swap_lifted_compiled() {
    let run = build_and_run_compiled(
        "p0c_q11b1_swap_compiled",
        "\
local f = function()
  local a = { {1} }
  local b = { {2} }
  do
    local a, b = { b }, { a }
  end
  return 0
end
print(f())
",
    )
    .expect("the multi-binding shadow swap compiles");
    assert_clean(&run, "0\n");
}

#[test]
fn p0c_q11b1_multibind_swap_lifted_auto() {
    let run = build_and_run_auto(
        "p0c_q11b1_swap_auto",
        "\
local f = function()
  local a = { {1} }
  local b = { {2} }
  do
    local a, b = { b }, { a }
  end
  return 0
end
print(f())
",
    )
    .expect("the multi-binding shadow swap compiles");
    assert_clean(&run, "0\n");
}

#[test]
fn p0c_q11b1_shadow_borrower_survives_compiled() {
    let run = build_and_run_compiled(
        "p0c_q11b1_borrower_compiled",
        "\
local f = function()
  local a = { {1}, {2} }
  local b = { {3} }
  local r = a[1]
  do
    local a, b = { b }, { a }
    a[0] = { {9} }
  end
  return r[0]
end
print(f())
",
    )
    .expect("the multi-binding swap with a surviving borrower compiles");
    assert_clean(&run, "2\n");
}

#[test]
fn p0c_q11b1_shadow_borrower_survives_auto() {
    let run = build_and_run_auto(
        "p0c_q11b1_borrower_auto",
        "\
local f = function()
  local a = { {1}, {2} }
  local b = { {3} }
  local r = a[1]
  do
    local a, b = { b }, { a }
    a[0] = { {9} }
  end
  return r[0]
end
print(f())
",
    )
    .expect("the multi-binding swap with a surviving borrower compiles");
    assert_clean(&run, "2\n");
}
