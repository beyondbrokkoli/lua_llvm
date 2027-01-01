//! Card F7 Stage 2b-2a — the return-channel lift (the ret summaries).
//!
//! What landed: `ret_origin.rs` (the per-fn return-origin summaries —
//! `FreshOwned` / `LocalHousingTransfer` / `ParamRowAttached` /
//! `ParamRowDisplaced`, joined to a fixpoint over forwarding/recursive
//! calls) plus the checker-side consumers: the D5 container guard's
//! origin records and copy-alias propagation (`track_frame_borrow`),
//! the divergent-dispatch target resolution (any `may_detach` target
//! detaches — the `join` fold's `Mixed` must never downgrade it), the
//! ctor-in-expression-position guard (`check_expr`'s `TableCtor` arm),
//! the plain-rebind gate fix (`visit_assignment` fires on container
//! positions only), the conditional join/overwrite `may_detach`
//! preservation, the `LocalDecl` excess-initializer walk, and the
//! assigned self-recursive `FnRef` pre-bind.
//!
//! The lift receipts (all measured on the `wip5` snapshot before this
//! suite was written; needles and stdout pinned verbatim from those
//! runs):
//! * the four W7 return-channel xfail faces lifted — the compiled
//!   lane now runs them sound with zero leaks (the xfail entries
//!   and the `w7_alias_return` law trigger retired in the same seal);
//! * the attached param-row double-free family (n3 / s9 / g_ret_row,
//!   the P0d red-ledger faces) runs sound in both lanes;
//! * the assigned self-recursive fn literal resolves its own name (the
//!   `FnRef` pre-bind), so the recursive call's returned row carries
//!   `ParamRowDisplaced` and both lanes run it cleanly;
//! * `dst[0] = h(true)` and its copy-alias twin refuse through the D5
//!   guard — the container re-insertion wall now covers the
//!   index-store and copy faces the binding-init walker never saw;
//! * the expression-position ctor argument (`sink({ swap(a) })`)
//!   refused ON the wip4 snapshot (accepted + leaked at runtime) and
//!   refuses here — the `check_expr` face closed a real hole.
//!
//! Banked faces, deliberately OUT of 2b-2a scope (their own cards):
//! * Probe A / Probe B (`local r = g(a); a[0] = {9}` and the
//!   return-through-outer twin) — the borrower-RootPath-through-call
//!   face for Stage 2b-2b;
//! * Probe C's auto lane (`dst[0] = h(true)` where `h` conditionally
//!   displaces a local housing): the auto lane marks no compiled call
//!   site, so the D5 guard is silent and the run double-frees (rc 134,
//!   measured identical on wip4) — the auto-lane D5 stale-bit item,
//!   banked; the compiled lane refuses (pinned below);
//! * `s1b` (alias-forwarded recursion, the 3-alloc caller-free drop)
//!   — pre-existing, banked with P0d;
//! * the latent 2-cycle `same_row` / `ghost_borrows_cell`
//!   unification exposure — unreachable today (every measured 2-cycle
//!   former refuses during the walk), banked.

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f7_s2b2a_ret_channel_pins")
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

/// The both-lanes sound pin: the program compiles, runs, prints exactly
/// `want`, and leaks nothing in `--compile=auto` AND
/// `--compile=compiled`.
fn assert_clean_both_lanes(name: &str, program: &str, want: &str) {
    let run = build_and_run_compiled(name, program)
        .unwrap_or_else(|err| panic!("{name}: the compiled lane must lift: {err}"));
    assert_clean(&run, want);
    let run = build_and_run_auto(&format!("{name}_auto"), program)
        .unwrap_or_else(|err| panic!("{name}: the default lane must stay clean: {err}"));
    assert_clean(&run, want);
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
        "the dump must compile clean post-lift: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

const KEEP: &str = "alm_tbl_set_row_keep";
/// the checker-side D5 face (`check_expr` ctor arm, `track_frame_borrow`
/// index/copy records): "… re-enters a container …"
const D5_CHECKER: &str = "re-enters a container";
/// the walker-side D5 face (the binding-init ctor guard in
/// `track_frame_borrow` / `visit_local_decl` / `visit_return`)
const D5_WALKER: &str = "re-inserts a possibly-detached returned row into a container";
const W7: &str = "while a local of this frame still borrows";
/// the W4 park wall (the walker-side face): a compiled fn parks a
/// caller-owned row into a record field / ctor slot
const W4_PARK: &str = "parks 'x' into a record field";
/// the divergent-dispatch return-path wall: the targets' summaries
/// disagree across the fresh/housing vs parameter boundary. Since
/// Patch 1 the same wording is the lowerer death contract's Mixed
/// summary refusal, so the grounding refusals below pin it too.
const DIVERGENT: &str = "return paths disagree on row ownership";

// --- the four W7 return-channel lifts (the retired xfail faces) ---

const F1_SWAP: &str = "\
local a = { {1} }
local f = function(t)
  local old = t[0]
  t[0] = {0, 7}
  return old
end
local r = f(a)
local z = {9}
print(r[0])
";

#[test]
fn w2b2a_f1_swap_idiom_lifts() {
    assert_clean_both_lanes("w2b2a_f1_swap_idiom", F1_SWAP, "1\n");
}

#[test]
fn w2b2a_f1_swap_idiom_keep_receipt() {
    // the keep receipt: the displaced row's death rides
    // `alm_tbl_set_row_keep` — the keep list spares the returned
    // borrower and the caller's receiving binding fires the single
    // free (the ret-summary rematch made the plan expressible)
    let ll = dump_llvm_compiled("w2b2a_f1_swap_idiom_ll", F1_SWAP);
    assert!(
        ll.contains(KEEP),
        "the f1 lift must lower with the keep receipt ({KEEP})"
    );
}

const W7_ALIAS_RETURN: &str = "\
local function mk() return { {1} } end
local m2 = mk
local function f(t)
  local r = t[0]
  t[0] = {9}
  local y = r
  return y
end
local a = { {1} }
local v = f(a)
print(v[0])
";

#[test]
fn w2b2a_w7_alias_return_lifts() {
    assert_clean_both_lanes("w2b2a_w7_alias_return", W7_ALIAS_RETURN, "1\n");
}

const PD_RETURN_REMAP: &str = "\
local function mk() return { {1} } end
local m2 = mk
local function h()
  local t = m2()
  local r = t[0]
  t[0] = {9}
  return r
end
local res = h()
print(res[0])
";

#[test]
fn w2b2a_pd_return_remap_lifts() {
    assert_clean_both_lanes("w2b2a_pd_return_remap", PD_RETURN_REMAP, "1\n");
}

const PD_COND_RETURN_REMAP: &str = "\
local function mk() return { {1} } end
local m2 = mk
local function h(c)
  local t = m2()
  local r = t[0]
  if c then
    t[0] = {9}
  end
  return r
end
print(h(true)[0])
print(h(false)[0])
";

#[test]
fn w2b2a_pd_cond_return_remap_lifts() {
    assert_clean_both_lanes("w2b2a_pd_cond_return_remap", PD_COND_RETURN_REMAP, "1\n1\n");
}

// --- the attached param-row double-free family (the P0d red-ledger
// faces: the return channel, not the store, owned these) ---

const N3: &str = "\
local function f(n, t)
  if n <= 0 then
    return t[1]
  end
  return f(n - 1, t)
end
local a = { {1}, {2} }
print(f(1, a)[0])
";

#[test]
fn w2b2a_n3_rec_no_store_ret_row_sound() {
    assert_clean_both_lanes("w2b2a_n3_rec_no_store_ret_row", N3, "2\n");
}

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
fn w2b2a_s9_rec_store_ret_row_sound() {
    assert_clean_both_lanes("w2b2a_s9_rec_store_ret_row", S9, "5\n");
}

const G_RET_ROW: &str = "\
local function g(t) return t[0] end
local a = { {1}, {2} }
print(g(a)[0])
";

#[test]
fn w2b2a_g_ret_row_expression_sound() {
    assert_clean_both_lanes("w2b2a_g_ret_row", G_RET_ROW, "1\n");
}

const G_RET_ROW_LET: &str = "\
local function g(t) return t[0] end
local a = { {1}, {2} }
local r = g(a)
print(r[0])
";

#[test]
fn w2b2a_g_ret_row_let_bound_sound() {
    assert_clean_both_lanes("w2b2a_g_ret_row_let", G_RET_ROW_LET, "1\n");
}

const STORE_BEFORE_READ: &str = "\
local function f(t)
  t[0] = {5}
  local r = t[0]
  return r
end
local a = { {1} }
print(f(a)[0])
";

#[test]
fn w2b2a_store_before_read_param_row_attached_sound() {
    // the store-BEFORE-read spelling classifies `ParamRowAttached`
    // (the slot's current occupant travels attached) — the sequence
    // numbers separate it from the swap idiom's `ParamRowDisplaced`
    assert_clean_both_lanes("w2b2a_store_before_read", STORE_BEFORE_READ, "5\n");
}

const REC_FNREF: &str = "\
local f
f = function(n, t)
  if n <= 0 then return t[0] end
  return f(n - 1, t)
end
print(f(1, { {1} })[0])
";

#[test]
fn w2b2a_assigned_self_recursive_fnref_sound() {
    // the assigned fn literal's name is PRE-BOUND before its body
    // classifies, so the self-call resolves and its returned row
    // carries ParamRowDisplaced — zero double-free in both lanes
    assert_clean_both_lanes("w2b2a_rec_fnref", REC_FNREF, "1\n");
}

// --- the swap edge cases ---

const SWAP: &str = "\
local function swap(t)
  local old = t[0]
  t[0] = {9}
  return old
end
";

#[test]
fn w2b2a_swap_statement_discard_sound() {
    // the displaced row is discarded with the call result — the
    // statement-position call still displaces (the store lowers) and
    // the discarded row frees exactly once
    let mut program = String::from(SWAP);
    program.push_str("local a = { {1} }\nswap(a)\nprint(a[0][0])\n");
    assert_clean_both_lanes("w2b2a_swap_discard", &program, "9\n");
}

const SWAP_REC: &str = "\
local function swap(n, t)
  if n <= 0 then
    local old = t[0]
    t[0] = {9}
    return old
  end
  local r = swap(n - 1, t)
  return r
end
";

#[test]
fn w2b2a_swap_recursive_let_bound_sound() {
    let mut program = String::from(SWAP_REC);
    program.push_str("local a = { {1} }\nlocal r = swap(1, a)\nprint(r[0])\n");
    assert_clean_both_lanes("w2b2a_swap_rec_let", &program, "1\n");
}

#[test]
fn w2b2a_swap_recursive_expression_sound() {
    let mut program = String::from(SWAP_REC);
    program.push_str("local a = { {1} }\nprint(swap(1, a)[0])\n");
    assert_clean_both_lanes("w2b2a_swap_rec_expr", &program, "1\n");
}

#[test]
fn w2b2a_swap_early_housing_death_sound() {
    // the housing is rebound AFTER the swap: the displaced row's death
    // transferred to the borrower at the swap, so the housing rebind
    // cannot kill the returned row
    let mut program = String::from(SWAP);
    program.push_str("local a = { {1} }\nlocal r = swap(a)\na = { {9} }\nprint(r[0])\n");
    assert_clean_both_lanes("w2b2a_swap_early_death", &program, "1\n");
}

#[test]
fn w2b2a_swap_in_loop_sound() {
    // the keep verdict is per-iteration: each swap displaces the slot
    // the PREVIOUS iteration's returned row no longer borrows
    let mut program = String::from(SWAP);
    program
        .push_str("local a = { {1} }\nfor i = 0, 2 do\n  local r = swap(a)\n  print(r[0])\nend\n");
    assert_clean_both_lanes("w2b2a_swap_loop", &program, "1\n9\n");
}

#[test]
fn w2b2a_swap_shadowed_result_sound() {
    // an inner shadow of the returned row must not disturb the outer
    // borrower's death transfer
    let mut program = String::from(SWAP);
    program.push_str("local a = { {1} }\nlocal r = swap(a)\ndo\n  local r = {5}\n  print(r[0])\nend\nprint(r[0])\n");
    assert_clean_both_lanes("w2b2a_swap_shadow", &program, "5\n1\n");
}

const W5_1_PLAIN_REBIND: &str = "\
local function mk() return { {1} } end
local m2 = mk
local function swap(t)
  local old = t[0]
  t[0] = {9}
  return old
end
local a = { {1} }
local function g(t)
  local x = {0}
  x = swap(t)
  return x
end
local r = g(a)
print(r[0])
";

#[test]
fn w2b2a_plain_rebind_in_compiled_body_sound() {
    // the W5-1 face: a PLAIN rebind of a detaching call result takes
    // ownership (the Class-4 contract) — the D5 container guard fires
    // on container positions only (this refused on wip4)
    assert_clean_both_lanes("w2b2a_plain_rebind", W5_1_PLAIN_REBIND, "1\n");
}

// --- the must-stay-clean controls (the over-refusal traps) ---

const PROBE_D: &str = "\
local function mkrow() return { {7} } end
local r = mkrow()
print(r[0][0])
";

#[test]
fn w2b2a_probe_d_fresh_row_binding_clean() {
    assert_clean_both_lanes("w2b2a_probe_d", PROBE_D, "7\n");
}

const PROBE_E: &str = "\
local function mkrow() return {9} end
local dst = { {1} }
dst[0] = mkrow()
print(dst[0][0])
";

#[test]
fn w2b2a_probe_e_fresh_row_store_clean() {
    assert_clean_both_lanes("w2b2a_probe_e", PROBE_E, "9\n");
}

// --- the must-refuse negatives (compiled lane) ---

const BUG1_DIVERGENT: &str = "\
local function mkA(t) return {9} end
local function gB(t) return t[0] end
local c = 1
local f
if c > 0 then f = mkA else f = gB end
local a = { {1} }
local r = f(a)
print(r[0])
";

#[test]
fn w2b2a_divergent_fresh_vs_param_refuses() {
    // the divergent dispatch's targets disagree on row ownership
    // (fresh/housing vs parameter) — the caller cannot share one
    // death contract across them
    assert_refuses("w2b2a_bug1_divergent", BUG1_DIVERGENT, DIVERGENT);
}

const MIXED_RET: &str = "\
local function f(t, c)
  if c then return {9} else return t[0] end
end
local a = { {1}, {2} }
print(f(a, true)[0])
print(f(a, false)[0])
";

#[test]
fn w2b2a_mixed_fresh_param_return_refuses() {
    // the fresh/param join lands Mixed — the lowerer's death contract
    // refuses the call site on the ownership wall. (Patch 1 hardening:
    // the previously pinned program passed an Integer `1` into the
    // Boolean `if c` — ill-typed — and its `cannot index ?` needle was
    // the standing TYPE wall masking this one. The `--compile=auto`
    // lane check-only passes; its -o build hits the PRE-EXISTING
    // inline death-replay dominance ICE — banked, not a Patch-1 item.)
    assert_refuses("w2b2a_mixed_ret", MIXED_RET, DIVERGENT);
}

const COND_PARAM_SWAP: &str = "\
local function f(t, c)
  local old = t[0]
  if c then t[0] = {9} end
  return old
end
local a = { {1} }
print(f(a, 1)[0])
";

#[test]
fn w2b2a_conditional_param_swap_refuses() {
    // the genuinely non-liftable returned-borrower shape: a param
    // row's CONDITIONAL displacement cannot express the arm-scoped
    // scope-exit ownership (the keep verdict is per-inline-instance).
    // The local-housing twin (pd_cond_return_remap) lifts.
    assert_refuses("w2b2a_cond_param_swap", COND_PARAM_SWAP, W7);
}

const BUG3_MIXED_REREAD: &str = "\
local function f(t, c)
  local r = t[0]
  t[0] = {9}
  if c then r = t[0] end
  return r
end
local a = { {1} }
print(f(a, 1)[0])
";

#[test]
fn w2b2a_mixed_reread_after_displacement_refuses() {
    // the re-read after the displacement joins a displaced row with
    // the fresh store — the frame-borrow wall holds
    assert_refuses("w2b2a_bug3_mixed_reread", BUG3_MIXED_REREAD, W7);
}

const BUG6_SHADOW_IN_H: &str = "\
local function mk() return { {1} } end
local m2 = mk
local function h(c)
  local t = m2()
  local r = t[0]
  if c then
    local r = {99}
    t[0] = {9}
  end
  return r
end
local a = { {1} }
print(h(1)[0])
";

#[test]
fn w2b2a_arm_scoped_shadow_in_local_housing_transfer_refuses() {
    // the arm-scoped shadow re-decl keeps the outer borrower's entry
    // alive across the store — the shadowed-borrower face of the wall
    assert_refuses("w2b2a_bug6_shadow_in_h", BUG6_SHADOW_IN_H, W7);
}

const BUGR6_NESTED_PARAM_ROW: &str = "\
local function f(t)
  local r = t[0]
  t[0] = { {9} }
  return r[0]
end
local a = { { {1} }, { {2} } }
print(f(a)[0])
";

#[test]
fn w2b2a_nested_param_sub_row_refuses() {
    // a row-ALIAS binding indexed again reads a NESTED sub-row of the
    // param's row — outside the top-slot death contract (conservative
    // Mixed), so the caller's read refuses on the ownership wall.
    // (Patch 1 hardening: the previously pinned program stored `{9}` —
    // an IntTable — into a TableTable slot — ill-typed — and its
    // `cannot index ?` needle was the type wall masking this one.)
    assert_refuses(
        "w2b2a_bugr6_nested_param_row",
        BUGR6_NESTED_PARAM_ROW,
        DIVERGENT,
    );
}

const D5_INDEX_STORE: &str = "\
local function mk() return { {1} } end
local m2 = mk
local function h(c)
  local t = m2()
  local r = t[0]
  if c then t[0] = {9} end
  return r
end
local dst = { {0} }
dst[0] = h(true)
print(dst[0][0])
";

#[test]
fn w2b2a_d5_index_store_refuses() {
    // the container re-insertion through an index store: h's returned
    // row may carry the detached bit and `dst[0] = …` re-houses it
    assert_refuses("w2b2a_d5_index_store", D5_INDEX_STORE, D5_CHECKER);
}

const D5_COPY_ALIAS: &str = "\
local function mk() return { {1} } end
local m2 = mk
local function h(c)
  local t = m2()
  local r = t[0]
  if c then t[0] = {9} end
  return r
end
local dst = { {0} }
local v = h(true)
dst[0] = v
print(dst[0][0])
";

#[test]
fn w2b2a_d5_copy_alias_store_refuses() {
    // the copy-alias face: the copy (`local v = h(true)`) inherits the
    // recorded origin at its own depth, so the store of the COPY is
    // guarded exactly like the original
    assert_refuses("w2b2a_d5_copy_alias", D5_COPY_ALIAS, D5_CHECKER);
}

const D5_NESTED_CTOR: &str = "\
local function swap(t)
  local old = t[0]
  t[0] = {9}
  return old
end
local function g(a)
  local v = swap(a)
  do
    local x = { { v } }
    print(x[0][0][0])
  end
end
local a = { {1} }
g(a)
";

#[test]
fn w2b2a_d5_nested_ctor_refuses() {
    // the nested ctor face: `{ { v } }` re-houses the row one level
    // deeper — the recursive helper catches it at the binding init
    assert_refuses("w2b2a_d5_nested_ctor", D5_NESTED_CTOR, D5_WALKER);
}

const D5_CTOR_ARG: &str = "\
local function swap(t)
  local old = t[0]
  t[0] = {9}
  return old
end
local function sink(x) return x[0][0] end
local function g(a)
  return sink({ swap(a) })
end
local a = { {1} }
print(g(a))
";

#[test]
fn w2b2a_d5_expression_position_ctor_arg_refuses() {
    // the expression-position face the binding-init walker never saw:
    // a ctor as a call ARGUMENT (`sink({ swap(a) })`) — the
    // `check_expr` TableCtor arm refuses it. This exact program was
    // ACCEPTED by wip4 and leaked 2 allocations at runtime.
    assert_refuses("w2b2a_d5_ctor_arg", D5_CTOR_ARG, D5_CHECKER);
}

// --- the Patch 1 hardening pins: the ret-summary grounding (a
// forwarded param-row summary must be grounded in the forwarder's OWN
// parameters) and the HousingVia contamination bit ---

const PROBE_B_DIRECT: &str = "\
local function g(t) return t[0] end
local function outer()
  local a = {{1},{2}}
  return g(a)
end
print(outer()[0])
";

#[test]
fn w2b2a_probe_b_housing_arg_forwarding_refuses() {
    // Probe B (the sealed rc-134 face): `Forwarding(g)` used to
    // forward g's ParamRowAttached onto a LOCAL housing argument — the
    // caller minted no ownership death and the row died with outer's
    // housing (measured at the seal: presence-test fatal, rc 134, both
    // lanes). The arg-param map grounds the summary: the local housing
    // never maps, the join lands Mixed, the death contract refuses.
    assert_refuses("w2b2a_probe_b_direct", PROBE_B_DIRECT, DIVERGENT);
}

const PROBE_B_LET: &str = "\
local function g(t) return t[0] end
local function outer()
  local a = {{1},{2}}
  local r = g(a)
  return r
end
print(outer()[0])
";

#[test]
fn w2b2a_probe_b_let_bound_forwarding_refuses() {
    // the let-bound twin (the sealed 1-allocation leak face, both
    // lanes): the call-result housing carries the SAME arg-param map,
    // so the identifier return refuses exactly like the direct one.
    assert_refuses("w2b2a_probe_b_let", PROBE_B_LET, DIVERGENT);
}

const PROBE_B_DISCARD: &str = "\
local function f(t, c)
  if c then return {9} else return t[0] end
end
local a = {{1},{2}}
f(a, true)
print(a[0][0])
";

#[test]
fn w2b2a_probe_b_discard_mixed_refuses() {
    // the statement-discard face: a Mixed-summary compiled call
    // refuses even when the result is discarded — the death contract
    // runs at the call site, not at the binding.
    assert_refuses("w2b2a_probe_b_discard", PROBE_B_DISCARD, DIVERGENT);
}

const MERGED_UNKNOWN_ARG: &str = "\
local function g(t) return t[0] end
local function outer(c)
  local a = {{1}}
  if c then a = {{2}} end
  return g(a)
end
print(outer(true)[0])
";

#[test]
fn w2b2a_merged_unknown_table_arg_refuses() {
    // the merged-branch face: the arm assignments disagree, the
    // binding poisons to Unknown, the arg-param map never maps it, and
    // the forwarded summary lands Mixed.
    assert_refuses("w2b2a_merged_unknown_arg", MERGED_UNKNOWN_ARG, DIVERGENT);
}

const DISPLACED_PARAM_ROW_ARG: &str = "\
local function g(t) return t end
local function outer(t)
  local r = t[0]
  t[0] = { {9} }
  return g(r)
end
local a = { { {1} } }
print(outer(a)[0][0])
";

#[test]
fn w2b2a_displaced_param_row_arg_refuses() {
    // the displaced-ParamRow face: `r` is a param-row ALIAS, never the
    // param table, so the arg-param map cannot map it. The displacement
    // wall (W7) fires first — r still borrows the row the store
    // displaces — and the ret-origin Mixed beneath it is masked.
    assert_refuses("w2b2a_displaced_row_arg", DISPLACED_PARAM_ROW_ARG, W7);
}

const ROW_ALIAS_ARG_NO_STORE: &str = "\
local function g(t) return t end
local function outer(t)
  local r = t[0]
  return g(r)
end
local a = { { {1} } }
print(outer(a)[0][0])
";

#[test]
fn w2b2a_row_alias_arg_refuses_on_ret_paths() {
    // the no-store spelling of the row-alias face: no displacement
    // wall fires, so the ret-origin Mixed (the unmapped ParamRow
    // argument) surfaces at the lowerer's death contract.
    assert_refuses("w2b2a_row_alias_arg", ROW_ALIAS_ARG_NO_STORE, DIVERGENT);
}

const HOUSING_VIA_PARAM_CONTENT: &str = "\
local function g(p)
  local out = { p[0] }
  return out
end
local function outer(a)
  local t = g(a)
  return t[0]
end
local a = { {1} }
print(outer(a)[0])
";

#[test]
fn w2b2a_housing_via_param_content_refuses() {
    // the HousingVia contamination face (the sealed DOUBLE-FREE face,
    // rc 134, compiled lane): g's returned housing parked a param row
    // into its slot and `return t[0]` extracted it — the old HousingVia
    // resolution vouched LocalHousingTransfer for a row that still
    // aliased the caller's argument slot, and the housing's own death
    // freed it a second time. The contamination bit (ctor-entry /
    // index-store param rows) downgrades the vouch to Mixed;
    // whole-housing flows keep their FreshOwned contract (measured
    // clean at the seal, unchanged).
    // Card 3e Family A preempts this face: the checker refuses the
    // row-typed param-read store (`{ p[0] }`) in BOTH lanes with the
    // borrow-store wall before the ret-summary verdict is reached.
    assert_refuses(
        "w2b2a_housing_via_param_content",
        HOUSING_VIA_PARAM_CONTENT,
        "a row read cannot be stored",
    );
}

const CHAINED_PARAM_FORWARDING: &str = "\
local function g(t) return t[0] end
local function mid(t) return g(t) end
local function outer(t) return mid(t) end
local a = { {1} }
local r = outer(a)
print(r[0])
";

#[test]
fn w2b2a_chained_param_forwarding_sound() {
    // the two-hop forwarding chain: every hop feeds the callee's param
    // table directly, so the grounding remaps hop by hop and the
    // ParamRowAttached summary survives to the root caller (the row is
    // the caller's own argument's slot content — no death is minted).
    // RESOLVED (Stage 2b-2b): the chartered `g` returning `t[0]` at the
    // chain's end — the walk panic the Patch-1 DEVIATION banked
    // (infer.rs:1475, index 2^63) is fixed by the ghost-safe ret-read
    // mint, and the own lane's inline forwarding remap carries the
    // slot-borrow summary hop by hop. The chartered spelling is the
    // pin now; the passthrough spelling lives in the W1 suite.
    assert_clean_both_lanes("w2b2a_chain_fwd", CHAINED_PARAM_FORWARDING, "1\n");
}

const SCALAR_ARG_COMPANION: &str = "\
local function g(t, c) return t[0] end
local function outer(t) return g(t, 7) end
local a = { {1} }
local r = outer(a)
print(r[0])
";

#[test]
fn w2b2a_scalar_arg_companion_sound() {
    // the scalar-arg companion: position 1's literal never maps (and
    // never needs to — the summary grounds only param 0), so the lift
    // survives with an unmapped position. RESOLVED (Stage 2b-2b): the
    // chartered `g` returning `t[0]` — the param-fed ret-read walk
    // panic (infer.rs:1475) the Patch-1 DEVIATION banked is fixed; the
    // chartered spelling proves the unmapped-position property.
    assert_clean_both_lanes("w2b2a_scalar_companion", SCALAR_ARG_COMPANION, "1\n");
}

const FRESH_CALLEE_LOCAL_ARG: &str = "\
local function fresh_of(t) return { {1} } end
local function outer()
  local a = {{1}}
  return fresh_of(a)
end
print(outer()[0][0])
";

#[test]
fn w2b2a_fresh_callee_local_housing_arg_sound() {
    // FreshOwned forwards are argument-independent: the fresh housing
    // references no caller slot, so the local-housing argument is
    // harmless and the caller's plain-free death stays correct.
    assert_clean_both_lanes("w2b2a_fresh_local_arg", FRESH_CALLEE_LOCAL_ARG, "1\n");
}

// --- the Patch 1 REVISION pins (the NO-GO hole fixes): the
// contamination WHITELIST (everything not provably clean parks
// param-derived rows), the nested-store peel, and the post-call
// displacement invalidation on let-bound forwarding ---

const HOLE1A_CALL_RESULT_PARKED: &str = "\
local function g(t)
  local x = t[0]
  return x
end
local function wrap(p)
  return { g(p) }
end
local function outer(a)
  local t = wrap(a)
  return t[0]
end
local a = { {1} }
print(outer(a)[0])
";

#[test]
fn w2b2a_hole1a_call_result_parked_refuses() {
    // the call-result face of the whitelist (measured at the Patch-1
    // review: rc 134 DOUBLE FREE): `g(p)` returns the caller's
    // argument slot's row as a call-result housing — the OLD blacklist
    // saw neither ParamRow nor a tainted housing and let `wrap` stay
    // clean, so HousingVia vouched LocalHousingTransfer for a row that
    // still aliased `a`'s slot. The whitelist treats EVERY call result
    // as contaminating (the callee's summary is the only place that
    // knows the row's identity).
    // Card 3e Family A preempts this face: `{ g(p) }` stores a
    // param-row-read call result — the borrow-store wall fires in BOTH
    // lanes before the ret-summary verdict is reached.
    assert_refuses(
        "w2b2a_hole1a_call_result_parked",
        HOLE1A_CALL_RESULT_PARKED,
        "a row read cannot be stored",
    );
}

const HOLE1B_MERGED_UNKNOWN_PARKED: &str = "\
local function wrap(p, c)
  local x
  if c then
    x = p[0]
  else
    x = {9}
  end
  return { x }
end
local function outer(a)
  local t = wrap(a, true)
  return t[0]
end
local a = { {1} }
print(outer(a)[0])
";

#[test]
fn w2b2a_hole1b_merged_unknown_parked_refuses() {
    // the merged-Unknown face: the branch assignments disagree, `x`
    // lands Unknown (scalar literals land Unknown too — the whitelist
    // must contaminate on Unknown), and `{ x }` parks a MAYBE-param row
    // into wrap's housing. The W4 park wall fires first here; the
    // contamination whitelist sits beneath it as the ret-origin layer.
    assert_refuses(
        "w2b2a_hole1b_merged_unknown_parked",
        HOLE1B_MERGED_UNKNOWN_PARKED,
        W4_PARK,
    );
}

const HOLE1C_NESTED_STORE_PARKED: &str = "\
local function wrap(p)
  local out = { { {1} } }
  out[0][0] = p[0]
  return out
end
local function outer(a)
  local t = wrap(a)
  local r = t[0]
  return r[0]
end
local a = { {1} }
print(outer(a)[0])
";

#[test]
fn w2b2a_hole1c_nested_store_parked_refuses() {
    // the nested-store face: `out[0][0] = p[0]` parks a param row into
    // a NESTED slot of out's housing — the peel walks the index chain
    // to the root identifier and taints out, so the later
    // `local r = t[0]; return r[0]` extraction (HousingVia) lands Mixed
    // instead of the unvouchable LocalHousingTransfer.
    // Card 3e Family A preempts this face: `out[0][0] = p[0]` stores a
    // param-row read — the borrow-store wall fires in BOTH lanes before
    // the ret-summary verdict is reached.
    assert_refuses(
        "w2b2a_hole1c_nested_store_parked",
        HOLE1C_NESTED_STORE_PARKED,
        "a row read cannot be stored",
    );
}

const HOLE2_LET_FWD_POST_DISPLACEMENT: &str = "\
local function g(t)
  local x = t[0]
  return x
end
local function outer(p)
  local r = g(p)
  p[0] = {9}
  return r
end
local a = { {1}, {2} }
print(outer(a)[0])
";

#[test]
fn w2b2a_hole2_let_fwd_post_displacement_refuses() {
    // the let-bound Forwarding + post-call displacement face (measured
    // at the Patch-1 review: rc 134 released-row fatal): the map
    // grounded g's row in outer's param 0, but `p[0] = {9}` displaced
    // that slot AFTER the call — the housing_maps entry now carries the
    // call's walk-seq, and a strictly-later store record erases the
    // mapped slot, so the ParamRow forward lands Mixed.
    // Stage 2b-2b: the refusal now fires EARLIER, at the exact offending
    // store — the FrameBorrowProbe records the verified param-row read's
    // borrower (`r` borrows p's slot 0 through the compiled callee's
    // summary), so `p[0] = {9}` hits a live RETURNED borrower and the W7
    // wall refuses the body before the return channel is ever reached.
    // The verdict is unchanged (a clean named refusal on both faces of
    // the summary), and the wall is strictly more precise: it names the
    // store, not the return. The ret-summary Mixed classification this
    // pin protected stays covered by hole1a (the whitelist face) and the
    // fresh-forward pin below.
    assert_refuses(
        "w2b2a_hole2_let_fwd_displacement",
        HOLE2_LET_FWD_POST_DISPLACEMENT,
        "while a local of this frame still borrows the row it held",
    );
}

const FRESH_FWD_POST_DISPLACEMENT: &str = "\
local function fresh_of(p)
  return { {1} }
end
local function outer(p)
  local r = fresh_of(p)
  p[0] = {9}
  return r
end
local a = { {1} }
print(outer(a)[0][0])
";

#[test]
fn w2b2a_fresh_fwd_post_displacement_sound() {
    // the no-regression twin: FreshOwned forwards carry NO param
    // grounding, so the post-call displacement invalidation must not
    // touch them — the fresh housing outlives the store and the
    // caller's plain-free death stays correct (both lanes).
    assert_clean_both_lanes(
        "w2b2a_fresh_fwd_displacement",
        FRESH_FWD_POST_DISPLACEMENT,
        "1\n",
    );
}
