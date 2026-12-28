//! Card F7 Stage 1 — the W1 static `FnSummary` pins (Pins-First).
//!
//! Every pin drives the real driver (`alm_bin`) in `--compile=compiled`
//! and pins the observable the narrowed W1 wall owns:
//!
//! * the LIFT class — a caller borrower backed by exactly one live
//!   unshadowed non-returned binding whose key the callee's OWN store
//!   displaces lifts through the hidden read-only tail (Stage 2a's
//!   no-borrower lifts, plus Stage 2b-1's caller-borrower lifts: the
//!   same-slot, same-arg-twice, two-sites and callee-alias shapes
//!   re-pinned here from their Stage 2a refusals);
//!   every lift compiles, runs, matches the default lane's output, and
//!   leaves the atexit leak oracle silent;
//! * the still-walled class — a non-identifier argument, a
//!   capture-channel argument, a dynamic-key wildcard, the nested
//!   passthrough with a hitting claim, the divergent join with a
//!   hitting claim — must refuse naming its wall (`"stores into its
//!   parameter"` stays in the message so the 7 remaining allowlist entries
//!   in `test.lua` stay valid);
//! * the nested / alias / gated / divergent pins prove the transitive
//!   `FnSummary` propagation: `inner`'s store through a parameter fed
//!   `outer`'s parameter must wall `outer`'s call site, and a
//!   `Ty::ClosureSet` dispatch must join its targets' fates.
//!
//! RED receipt (before the implementation): the lift pins fail because
//! the blanket wall refuses every stored-parameter argument, and the
//! nested-pass-through negatives fail because the pass-through
//! exemption + the empty direct-store summary left the cross-frame
//! displacement hole open (the compile succeeded; the run died on the
//! released row). Stage 2b-1's RED receipt: its four reproducers
//! (tests/f7_s2b1_lift_pins.rs) refused with the same wall before the
//! hidden-tail ABI landed.

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f7_w1_summary_pins")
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

// --- the lift class: no live borrower of any displaced key ---

#[test]
fn f7_w1_lift_no_borrower_constant_key() {
    let run = build_and_run_compiled(
        "f7_w1_lift_const",
        "\
local a = { {1}, {2} }
local f = function(t) t[0] = {7, 8} end
f(a)
print(a[0][0])
",
    )
    .expect("the no-borrower constant-key store lifts");
    assert_clean(&run, "7\n");
}

#[test]
fn f7_w1_lift_no_borrower_dynamic_key() {
    let run = build_and_run_compiled(
        "f7_w1_lift_dyn",
        "\
local a = { {1}, {2} }
local f = function(t, i) t[i] = {7} end
f(a, 1)
print(a[1][0])
",
    )
    .expect("the no-borrower dynamic-key store lifts");
    assert_clean(&run, "7\n");
}

#[test]
fn f7_w1_lift_other_slot_borrower() {
    // callee_swap_idiom_other_slot's shape: the borrower claims key 1,
    // the store displaces key 0 — the key-aware claim never fires.
    let run = build_and_run_compiled(
        "f7_w1_lift_other_slot",
        "\
local a = { {1}, {2} }
local s = a[1]
local f = function(t) t[0] = {9} end
f(a)
print(s[0])
",
    )
    .expect("the other-slot borrower lifts");
    assert_clean(&run, "2\n");
}

#[test]
fn f7_w1_lift_single_site_of_two_no_borrower() {
    // the two-site shape with the borrowing site removed: the
    // remaining site's claim is empty, so the lift holds.
    let run = build_and_run_compiled(
        "f7_w1_lift_single_site",
        "\
local a = { {1}, {2} }
local b = { {3}, {4} }
local f = function(t) t[0] = {9} end
f(a)
print(a[0][0])
",
    )
    .expect("the borrower-free site of the two-site pair lifts");
    assert_clean(&run, "9\n");
}

// --- the still-walled class: a live borrower claims a displaced key ---

#[test]
fn f7_w1_lift_same_slot_borrower_s2b1() {
    // Stage 2a pinned this shape as `f7_w1_walled_same_slot_borrower_refuses`;
    // Stage 2b-1 lifts it: the caller's single live borrower rides the
    // hidden read-only tail and the runtime's pointer identity spares
    // the displaced row. Measured before the lift: the W1 refusal.
    let run = build_and_run_compiled(
        "f7_w1_lift_same_slot",
        "\
local a = { {1}, {2} }
local r = a[0]
local f = function(t) t[0] = {9} end
f(a)
print(r[0])
",
    )
    .expect("the same-slot borrower lifts through the hidden tail");
    assert_clean(&run, "1\n");
}

#[test]
fn f7_w1_walled_dynamic_key_borrower_refuses() {
    // a dynamic displaced key overlaps every live borrower of the
    // argument (ghost_borrows_cell's None-key predicate).
    assert_refuses(
        "f7_w1_walled_dyn_key",
        "\
local a = { {1}, {2} }
local r = a[0]
local i = 1
local f = function(t, j) t[j] = {9} end
f(a, i)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_lift_same_arg_twice_s2b1() {
    // Stage 2a pinned this shape as `f7_w1_walled_same_arg_twice_refuses`;
    // Stage 2b-1 lifts it: the y-position store's claim is backed by the
    // single borrower, whose row pointer rides the hidden tail (the
    // x-position claim is empty and pads nothing). Measured before the
    // lift: the W1 refusal.
    let run = build_and_run_compiled(
        "f7_w1_lift_alias_args_borrower",
        "\
local a = { {1}, {2} }
local r = a[0]
local f = function(x, y) y[0] = {9} end
f(a, a)
print(r[0])
",
    )
    .expect("the same-arg-twice borrower lifts through the hidden tail");
    assert_clean(&run, "1\n");
}

#[test]
fn f7_w1_lift_same_arg_twice_no_borrower() {
    let run = build_and_run_compiled(
        "f7_w1_lift_alias_args",
        "\
local a = { {1}, {2} }
local f = function(x, y) y[0] = {9} end
f(a, a)
print(a[0][0])
",
    )
    .expect("the alias-argument pair with no borrower lifts");
    assert_clean(&run, "9\n");
}

#[test]
fn f7_w1_lift_two_sites_one_borrower_s2b1() {
    // Stage 2a pinned this shape as `f7_w1_walled_two_sites_one_borrower_refuses`;
    // Stage 2b-1 lifts it: the claim is per-site, so site 1 (f(a), no
    // borrower) pads its hidden tail with null while site 2 (f(b))
    // carries r's row pointer and spares the displaced row. Measured
    // before the lift: the W1 refusal at site 2.
    let run = build_and_run_compiled(
        "f7_w1_lift_two_sites",
        "\
local a = { {1}, {2} }
local b = { {3}, {4} }
local r = b[0]
local f = function(t) t[0] = {9} end
f(a)
f(b)
print(r[0])
",
    )
    .expect("the borrowing site of two lifts while the other pads null");
    assert_clean(&run, "3\n");
}

#[test]
fn f7_w1_lift_callee_alias_store_s2b1() {
    // Stage 2a pinned this shape as `f7_w1_walled_callee_alias_store_refuses`;
    // Stage 2b-1 lifts it: the alias-base store records under the
    // parameter's own fact (fn_key_stores via the param-ghost owner),
    // so the gated store is direct and the caller's borrower rides the
    // hidden tail. (A caller-side alias chain is a move in this dialect
    // — 'b = a' moving 'a' — so the caller-side alias face stays a
    // pre-existing lifetime wall.) Measured before the lift: the W1
    // refusal.
    let run = build_and_run_compiled(
        "f7_w1_lift_callee_alias",
        "\
local a = { {1} }
local r = a[0]
local f = function(t)
  local u = t
  u[0] = {0, 7}
end
f(a)
print(r[0])
",
    )
    .expect("the alias-base param store lifts through the hidden tail");
    assert_clean(&run, "1\n");
}

#[test]
fn f7_w1_walled_fiction_read_borrower_refuses() {
    // the borrower is a compiled call's fiction-read row (r = g(a)
    // where g returns t[0]) — the walk's ret-read ghost claims the
    // displaced key. Stage 2b-1 keeps this walled: the borrower is a
    // CALL-RESULT binding, and the return channel is 2b-2's
    // ret-summary work (the sealed 15-cluster split — fn_read_panic is
    // this same shape in the corpus). Measured during the 2b-1 work:
    // the lift WOULD run this shape clean, but the charter walls it.
    assert_refuses(
        "f7_w1_walled_fiction_read",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local r = g(a)
local f = function(t) t[0] = {9} end
f(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_non_identifier_arg_refuses() {
    // f(id(a)): a non-identifier, non-ctor argument's mint cannot be
    // claimed per-site — the narrowed wall keeps the conservative
    // refusal (param_displace / freed_header's id-arg family).
    assert_refuses(
        "f7_w1_walled_id_arg",
        "\
local a = { {1}, {2} }
local r = a[0]
local id = function(t) return t end
local f = function(t) t[0] = {9} end
f(id(a))
print(r[0])
",
        W1,
    );
}

// --- the transitive propagation: nested compiled callees ---

#[test]
fn f7_w1_walled_nested_passthrough_refuses() {
    // inner stores through q; outer passes its own p through. The
    // propagated fate must wall outer's call site — the borrower
    // lives in the root frame, invisible from outer's body.
    assert_refuses(
        "f7_w1_walled_nested",
        "\
local a = { {1}, {2} }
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
fn f7_w1_walled_nested_passthrough_alias_refuses() {
    // the alias variant: the pass-through rides u's alias of p, not
    // p's name.
    assert_refuses(
        "f7_w1_walled_nested_alias",
        "\
local a = { {1}, {2} }
local r = a[0]
local inner = function(q) q[0] = {9} end
local outer = function(p)
  local u = p
  inner(u)
end
outer(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_nested_passthrough_gated_refuses() {
    // the arm-gated variant: the propagated fate demotes to
    // may-displace, and a may-displace key claimed by a live borrower
    // still refuses (the skip spelling is not this program).
    assert_refuses(
        "f7_w1_walled_nested_gated",
        "\
local a = { {1}, {2} }
local r = a[0]
local inner = function(q) q[0] = {9} end
local outer = function(p) if p[1] ~= nil then inner(p) end end
outer(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_lift_nested_passthrough_no_borrower() {
    let run = build_and_run_compiled(
        "f7_w1_lift_nested",
        "\
local a = { {1}, {2} }
local inner = function(q) q[0] = {9} end
local outer = function(p) inner(p) end
outer(a)
print(a[0][0])
",
    )
    .expect("the borrower-free nested pass-through lifts");
    assert_clean(&run, "9\n");
}

#[test]
fn f7_w1_lift_nested_passthrough_other_slot() {
    // the other-slot borrower survives the nested displacement: the
    // propagated key is 0, the borrower claims key 1.
    let run = build_and_run_compiled(
        "f7_w1_lift_nested_other_slot",
        "\
local a = { {1}, {2} }
local s = a[1]
local inner = function(q) q[0] = {9} end
local outer = function(p) inner(p) end
outer(a)
print(s[0])
",
    )
    .expect("the nested other-slot borrower lifts");
    assert_clean(&run, "2\n");
}

#[test]
fn f7_w1_lift_nested_passthrough_gated_other_slot() {
    let run = build_and_run_compiled(
        "f7_w1_lift_nested_gated_other_slot",
        "\
local a = { {1}, {2} }
local s = a[1]
local inner = function(q) q[0] = {9} end
local outer = function(p) if p[1] ~= nil then inner(p) end end
outer(a)
print(s[0])
",
    )
    .expect("the gated nested other-slot borrower lifts");
    assert_clean(&run, "2\n");
}

// --- the capture channel and the divergent join ---

#[test]
fn f7_w1_walled_capture_passthrough_refuses() {
    // the argument rides the current compiled fn's env (a captured
    // outer parameter): its housing lives outside this frame, so the
    // callee's displacement crosses it — the wall keeps this face.
    assert_refuses(
        "f7_w1_walled_capture_passthrough",
        "\
local a = { {1}, {2} }
local r = a[0]
local inner = function(q) q[0] = {9} end
local outer = function(p)
  local g = function() inner(p) end
  g()
end
outer(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_divergent_join_borrower_refuses() {
    // one target of the ClosureSet stores position 0 — the joined
    // fate walls the dispatch when a borrower claims the key.
    assert_refuses(
        "f7_w1_walled_divergent",
        "\
local a = { {1}, {2} }
local r = a[0]
local function stores(t) t[0] = {9} end
local function noop(t) local x = t[1] end
local c = true
local f
if c then f = stores else f = noop end
f(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_lift_divergent_join_other_slot() {
    // the joined fate's displaced key is 0; the borrower claims key 1
    // — neither target's check overlaps, so the dispatch lifts.
    let run = build_and_run_compiled(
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
    )
    .expect("the divergent dispatch with an other-slot borrower lifts");
    assert_clean(&run, "2\n");
}

// --- Round 2: the four soundness-hole regression pins ---

#[test]
fn f7_w1_r2_arm_rebound_passthrough_refuses() {
    // The assignment to `u` happens INSIDE the arm: the root must
    // union into the outer binding (the arm may not run, and the call
    // after the `if` cannot know which arm ran), so the propagated
    // fate walls outer's call site. (The `local u = nil` spelling of
    // this shape is refused by the dialect's own nil laws — nil is a
    // release face, not a value — so the type-clean `local u = {}`
    // spelling carries the same hole: u's root set starts empty and
    // the arm's `u = p` must still reach the post-if call.)
    assert_refuses(
        "f7_w1_r2_arm_rebound",
        "\
local a = { {1}, {2} }
local r = a[0]
local inner = function(q) q[0] = {9} end
local outer = function(p, c)
  local u = {}
  if c then u = p end
  inner(u)
end
outer(a, true)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_r2_for_shadow_keeps_outer_passthrough() {
    // The loop body's `local u = 0` shadows the outer u inside its own
    // scope; the outer u's root (the parameter) must survive the loop
    // and still route the post-loop call's pass-through edge.
    assert_refuses(
        "f7_w1_r2_for_shadow",
        "\
local a = { {1}, {2} }
local r = a[0]
local inner = function(q) q[0] = {9} end
local outer = function(p)
  local u = p
  for i = 0, 1 do
    local u = 0
  end
  inner(u)
end
outer(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_r2_self_shadow_rhs_passthrough_refuses() {
    // `local p = inner_ret(p)`: the RHS reads the OUTER p (Lua's
    // evaluation order) — the pass-through edge must be recorded
    // against the pre-decl scopes, before the shadow kills the root.
    assert_refuses(
        "f7_w1_r2_self_shadow_rhs",
        "\
local a = { {1}, {2} }
local r = a[0]
local inner_ret = function(q)
  q[0] = {9}
  return 0
end
local outer = function(p)
  local p = inner_ret(p)
end
outer(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_r2_returned_fn_mono_call_refuses() {
    // A Ruling-3 capture-free returned fn bound to a local: the mono
    // call's callee has no walk-side fn home, so the per-callee claim
    // machinery cannot key the site — the site borrower census (now
    // shared with the mono wall) is the claim source.
    assert_refuses(
        "f7_w1_r2_returned_fn_mono",
        "\
local a = { {1}, {2} }
local r = a[0]
local function store0(t) t[0] = {9} end
local function make() return store0 end
local g = make()
g(a)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_r2_returned_fn_mono_call_other_slot_lifts() {
    // the census's claimed key is 1, the displaced key is 0 — the
    // shared check lifts, and the compiled dispatch runs clean.
    let run = build_and_run_compiled(
        "f7_w1_r2_returned_fn_mono_ok",
        "\
local a = { {1}, {2} }
local s = a[1]
local function store0(t) t[0] = {9} end
local function make() return store0 end
local g = make()
g(a)
print(s[0])
",
    )
    .expect("the returned-fn mono call with an other-slot borrower lifts");
    assert_clean(&run, "2\n");
}
