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

/// Build+run in `--compile=auto` — the sealed baseline lane. The
/// Stage 2b-2b sound-run pins run BOTH lanes (the compiled twin must
/// agree with the baseline it lifts into).
fn build_and_run_auto(name: &str, program: &str) -> Result<Run, String> {
    let src = write_case(name, program);
    let exe = scratch_dir().join(name);
    let _ = fs::remove_file(&exe);
    let out = Command::new(alm_bin())
        .arg("--compile=auto")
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

/// the Stage 2b-2b sound-run contract: BOTH lanes compile, run, print
/// the same stdout, and leave the atexit leak oracle silent.
fn assert_clean_both(name: &str, program: &str, want_stdout: &str) {
    let run =
        build_and_run_compiled(name, program).expect("the compiled lane accepts the lifted shape");
    assert_clean(&run, want_stdout);
    let run = build_and_run_auto(name, program).expect("the auto lane accepts the lifted shape");
    assert_clean(&run, want_stdout);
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
fn f7_w1_lift_fiction_read_borrower_s2b2b() {
    // the borrower is a compiled call's fiction-read row (r = g(a)
    // where g returns t[0]) — the walk's ret-read ghost claims the
    // displaced key. Stage 2b-2b lifts it: the borrower's origin is
    // `ParamRowAttached` (the ret-death contract mints no caller death,
    // so the keep's death is the row's only death). Measured before the
    // lift: the W1 refusal; measured at the seal: both lanes print 1
    // with zero leaks. (fn_read_panic is this same shape in the
    // corpus — its allowlist entry retired with the lift.)
    assert_clean_both(
        "f7_w1_lift_fiction_read",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local r = g(a)
local f = function(t) t[0] = {9} end
f(a)
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_id_arg_s2b2b() {
    // f(id(a)): the verified pure-passthrough chain answers through its
    // base's effective sites — the claim names r exactly as `f(a)`
    // does, and the hidden tail keeps the row. Measured before the
    // lift: the non-identifier-argument wall; measured at the seal:
    // both lanes print 1 with zero leaks. (f1_id_arg_repro is this
    // same shape in the corpus — its allowlist entry retired with the
    // lift.)
    assert_clean_both(
        "f7_w1_lift_id_arg",
        "\
local a = { {1}, {2} }
local r = a[0]
local id = function(t) return t end
local f = function(t) t[0] = {9} end
f(id(a))
print(r[0])
",
        "1\n",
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

// --- the Stage 2b-2b lift class: the ret-summary faces ---
//
// Every sound-run pin runs BOTH lanes (the compiled twin must agree
// with the sealed baseline it lifts into): same stdout, zero leaks.

#[test]
fn f7_w1_lift_probe_a_root_store_s2b2b() {
    // Probe A: the root store displaces the row a compiled call's
    // fiction-read result borrows — the own lane's compiled-callee
    // effect gives `r` the borrowed state, the store plans its keep,
    // and the row dies exactly once (detached) at `r`'s scope exit.
    assert_clean_both(
        "f7_w1_lift_probe_a",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local r = g(a)
a[0] = {9}
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_h4_let_bound_passthrough_s2b2b() {
    // h4: the let-bound passthrough (`local x = id(a); f(x)`) — x's
    // non-owning passthrough identities carry the base's effective
    // sites, the claim names r, and the hidden tail keeps the row.
    assert_clean_both(
        "f7_w1_lift_h4_let_id",
        "\
local a = { {1}, {2} }
local r = a[0]
local id = function(t) return t end
local f = function(t) t[0] = {0,7} end
local x = id(a)
f(x)
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_h6_read_via_passthrough_s2b2b() {
    // h6: the composed read-through-passthrough (`r = g(id(a))`) — the
    // fiction ghost grounds in the chain-resolved base and the own
    // lane's AliasOfParam∘BorrowOfParamSlot chain keeps the row.
    assert_clean_both(
        "f7_w1_lift_h6_read_via_id",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local id = function(t) return t end
local r = g(id(a))
a[0] = {9}
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_h7_shadow_s2b2b() {
    // h7: the borrower shadowed by an inner fresh binding — the keep is
    // keyed by the OUTER binding's (depth, generation), so the shadow
    // never blinds it.
    assert_clean_both(
        "f7_w1_lift_h7_shadow",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local r = g(a)
do
  local r = {5}
  a[0] = {9}
end
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_h8_reassign_s2b2b() {
    // h8: the borrower reassigned before the store — the old row has no
    // live borrower, the store frees it, and the print reads the new
    // row. A regression pin: sound before and after the lift.
    assert_clean_both(
        "f7_w1_lift_h8_reassign",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local r = g(a)
r = {5}
a[0] = {9}
print(r[0])
",
        "5\n",
    );
}

#[test]
fn f7_w1_lift_h9_loop_s2b2b() {
    // h9: the displacement inside a loop — the per-store-event keep
    // derivation is loop-safe on the baseline lane, and the compiled
    // lane inherits it through the same own facts. (Escalation check:
    // a silent keepless loop store would rc-134 — this pin holds the
    // line.)
    assert_clean_both(
        "f7_w1_lift_h9_loop",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
for i = 0, 1 do
  local r = g(a)
  a[0] = {9}
  print(r[0])
end
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_h3_nested_chain_s2b2b() {
    // h3: the nested passthrough chain (`f(id(id(a)))`) — the chain
    // resolver walks both hops to the base.
    assert_clean_both(
        "f7_w1_lift_h3_chain",
        "\
local a = { {1}, {2} }
local r = a[0]
local id = function(t) return t end
local f = function(t) t[0] = {0,7} end
f(id(id(a)))
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_p_fresh_w1_s2b2b() {
    // P-fresh-w1: the FreshOwned call-result argument lifts exactly as
    // before (the fail-closed guard exempts FreshOwned origins).
    assert_clean_both(
        "f7_w1_lift_p_fresh_w1",
        "\
local function make()
  return { {1} }
end
local function f(t)
  t[0] = {9}
end
local x = make()
local r = x[0]
f(x)
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_p_impure_g_root_store_s2b2b() {
    // P-impure-g (a): the indirect read-then-return spelling (`local x
    // = t[0]; return x`) — the walk's extended ret-read face records
    // the key, the own lane borrows the slot, the root store keeps.
    assert_clean_both(
        "f7_w1_lift_p_impure_g_a",
        "\
local a = { {1}, {2} }
local function g(t)
  local x = t[0]
  return x
end
local function f(t)
  t[0] = {9}
end
local r = g(a)
a[0] = {9}
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_p_impure_g_w1_face_s2b2b() {
    // P-impure-g (b): the same spelling through the W1 face (`f(a)`
    // after the read) — the fiction ghost names r, the hidden tail
    // keeps.
    assert_clean_both(
        "f7_w1_lift_p_impure_g_b",
        "\
local a = { {1}, {2} }
local function g(t)
  local x = t[0]
  return x
end
local function f(t)
  t[0] = {9}
end
local r = g(a)
f(a)
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_p_compiled_body_read_s2b2b() {
    // P-compiled-body (a): the displacement inside a compiled body —
    // the FrameBorrowProbe records the compiled callee's param-row read
    // as a borrower of the argument's slot, the store plans its W7
    // keep, and the row dies once at r's scope exit.
    assert_clean_both(
        "f7_w1_lift_p_compiled_body_a",
        "\
local a = { {1}, {2} }
local function g(t)
  return t[0]
end
local function outer(p)
  local r = g(p)
  p[0] = {9}
  print(r[0])
end
outer(a)
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_p_compiled_body_passthrough_s2b2b() {
    // P-compiled-body (b): the passthrough inside a compiled body —
    // the probe's Call arm shares the argument's identity (no move, no
    // graft), so the store through x hits r's borrow.
    assert_clean_both(
        "f7_w1_lift_p_compiled_body_b",
        "\
local a = { {1}, {2} }
local function id(t)
  return t
end
local function outer(p)
  local r = p[0]
  local x = id(p)
  x[0] = {9}
  print(r[0])
end
outer(a)
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_p_divergent_taken_s2b2b() {
    // P-divergent, dispatch taken: g = g2 always, so r holds a[1]'s
    // row; the a[0] displacement threatens nobody and prints 2.
    assert_clean_both(
        "f7_w1_lift_p_divergent_true",
        "\
local a = { {1}, {2} }
local g1 = function(t) return t[0] end
local g2 = function(t) return t[1] end
local g = g1
if true then g = g2 end
local r = g(a)
a[0] = {9}
print(r[0])
",
        "2\n",
    );
}

#[test]
fn f7_w1_lift_p_divergent_not_taken_s2b2b() {
    // P-divergent, dispatch not taken: g stays g1, r holds a[0]'s row,
    // and the divergent join's Dyn-lane effect keeps it through the
    // store. Measured at the seal: rc 134 on BOTH lanes before the
    // lift.
    assert_clean_both(
        "f7_w1_lift_p_divergent_false",
        "\
local a = { {1}, {2} }
local g1 = function(t) return t[0] end
local g2 = function(t) return t[1] end
local c = false
local g = g1
if c then g = g2 end
local r = g(a)
a[0] = {9}
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_root_store_via_id_s2b2b() {
    // the store THROUGH the let-bound passthrough at root (`x[0] =
    // {9}`) — x's passthrough identities make the store's borrower scan
    // see r.
    assert_clean_both(
        "f7_w1_lift_root_store_via_id",
        "\
local a = { {1}, {2} }
local r = a[0]
local function id(t) return t end
local x = id(a)
x[0] = {9}
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_chained_mid_root_store_s2b2b() {
    // the chained forwarding (`mid(t) -> g(t)`) — the param-cell ghost
    // feeds its real bases at the call site and the ret-read keys
    // propagate, so the root store keeps r. Measured at the seal: the
    // infer.rs:1475 walk panic on BOTH lanes.
    assert_clean_both(
        "f7_w1_lift_chained_mid_root_store",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local mid = function(t) return g(t) end
local r = mid(a)
a[0] = {9}
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_chained_mid_w1_face_s2b2b() {
    // the chained forwarding through the W1 face (`local r = mid(a);
    // f(a)`) — the propagated read keys mint the fiction ghost at the
    // mid(a) call and the hidden tail keeps.
    assert_clean_both(
        "f7_w1_lift_chained_mid_w1",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local mid = function(t) return g(t) end
local f = function(t) t[0] = {0,7} end
local r = mid(a)
f(a)
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_passthrough_block_exit_s2b2b() {
    // the passthrough local dying at an inner block exit frees NOTHING
    // (the identities are non-owning and invisible to the exit-free
    // planner) — the base stays live.
    assert_clean_both(
        "f7_w1_lift_passthrough_block_exit",
        "\
local a = { {1} }
local function id(t) return t end
do
  local x = id(a)
end
print(a[0][0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_block_exit_fiction_read_s2b2b() {
    // the block-scoped fn_read_panic face — the kept row's death fires
    // once at the block's scope exit.
    assert_clean_both(
        "f7_w1_lift_block_exit_fiction_read",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local f = function(t) t[0] = {0,7} end
do
  local r = g(a)
  f(a)
  print(r[0])
end
print(a[0][0])
",
        "1\n0\n",
    );
}

#[test]
fn f7_w1_lift_rebind_after_w1_face_s2b2b() {
    // the rebind after the W1 face — the kept row's death fires once at
    // the rebind (`emit_keep_death_on_rebind`), never twice.
    assert_clean_both(
        "f7_w1_lift_rebind_after",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local f = function(t) t[0] = {0,7} end
local r = g(a)
f(a)
r = {5}
print(r[0], a[0][0])
",
        "5\t0\n",
    );
}

#[test]
fn f7_w1_lift_cond_result_attached_s2b2b() {
    // the conditional call result, attached arm taken — r's origin is
    // ParamRowAttached and the lift proceeds.
    assert_clean_both(
        "f7_w1_lift_cond_result_attached",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local f = function(t) t[0] = {0,7} end
local r
if 0 < 1 then
  r = g(a)
else
  r = {9}
end
f(a)
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_lift_cond_result_fresh_arm_s2b2b() {
    // the conditional call result, fresh arm taken — the row r holds
    // is the fresh one; the displaced row has no live borrower and the
    // print reads the fresh row's slot.
    assert_clean_both(
        "f7_w1_lift_cond_result_fresh_arm",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local f = function(t) t[0] = {0,7} end
local r
if 0 > 1 then
  r = g(a)
else
  r = {9}
end
f(a)
print(r[0])
",
        "9\n",
    );
}

#[test]
fn f7_w1_lift_ffi_mixed_branch_taken_s2b2b() {
    // the mixed ffi/borrowed-row binding with the FFI branch TAKEN —
    // the fill loop runs on the ffi cell; the lifted kill(id(a)) keeps
    // nothing alive wrongly and the print reads the cell.
    let run = build_and_run_compiled(
        "f7_w1_lift_ffi_mixed_taken",
        "\
local ffi = require(\"ffi\")
ffi.cdef(\"int cell[4];\")
local a = { {1, 2, 3, 4} }
local r
if 1 > 0 then
  r = ffi.new(\"cell\")
else
  r = a[0]
end
local id = function(t) return t end
local kill = function(t) t[0] = {9} end
kill(id(a))
local i = 0
while i < 4 do
  r[(i)] = i
  i = i + 1
end
print(r[0])
",
    )
    .expect("the ffi-branch-taken mixed binding lifts");
    assert_clean(&run, "0\n");
}

// --- the Stage 2b-2b refusal class: fail-closed walls ---

#[test]
fn f7_w1_walled_row_arg_refuses() {
    // f(g(a)): a ROW-returning callee is not a passthrough — the
    // argument's row context cannot ground the claim, and the wall
    // keeps the conservative refusal.
    assert_refuses(
        "f7_w1_walled_row_arg",
        "\
local a = { { {1} } }
local r = a[0][0]
local function g(t) return t[0] end
local function f(t) t[0] = {9} end
f(g(a))
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_multi_param_pick_refuses() {
    // P-multi-id: the multi-param conditional passthrough — its result
    // may be either argument, so the claim cannot name one base. The
    // fail-closed guard refuses even though the claim maps are silent
    // (the pre-patch face stayed silent and lowered keepless — measured
    // rc 134 on BOTH lanes at the seal).
    assert_refuses(
        "f7_w1_walled_multi_param_pick",
        "\
local a = { {1}, {2} }
local b = { {3}, {4} }
local r = a[0]
local function pick(x, y, c)
  if c then return x else return y end
end
local function f(t)
  t[0] = {9}
end
local x = pick(a, b, true)
f(x)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_cond_id_refuses() {
    // the conditional id (`return t else return {9}`) — the fresh arm
    // makes the summary non-passthrough; the wall refuses.
    assert_refuses(
        "f7_w1_walled_cond_id",
        "\
local a = { {1} }
local r = a[0]
local function id(t, c) if c then return t else return {9} end end
local function f(t) t[0] = {0,7} end
f(id(a, true))
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_mutating_id_refuses() {
    // the mutating id (it stores through its param) — the predicate
    // rejects it and the wall refuses.
    assert_refuses(
        "f7_w1_walled_mutating_id",
        "\
local a = { {1} }
local r = a[0]
local function id(t)
  t[0] = {5}
  return t
end
local function f(t) t[0] = {0,7} end
f(id(a))
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_divergent_id_refuses() {
    // the divergent dispatch through an id name — the dispatch has no
    // single fn the summary could verify, so the chain fails and the
    // wall refuses.
    assert_refuses(
        "f7_w1_walled_divergent_id",
        "\
local a = { {1}, {2} }
local r = a[0]
local id1 = function(t) return t end
local id2 = function(t) return t end
local id = id1
if true then id = id2 end
local f = function(t) t[0] = {9} end
f(id(a))
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_compiled_body_id_arg_refuses() {
    // f(id(a)) inside a compiled body — the 2b-1 root-caller gate
    // stands: the widening never reaches a compiled caller.
    assert_refuses(
        "f7_w1_walled_compiled_body_id_arg",
        "\
local a = { {1}, {2} }
local r = a[0]
local id = function(t) return t end
local f = function(t) t[0] = {9} end
local body = function()
  f(id(a))
end
body()
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_compiled_body_let_passthrough_refuses() {
    // the let-bound passthrough argument inside a compiled body — same
    // root-caller gate.
    assert_refuses(
        "f7_w1_walled_compiled_body_let",
        "\
local a = { {1}, {2} }
local r = a[0]
local id = function(t) return t end
local f = function(t) t[0] = {9} end
local body = function()
  local x = id(a)
  f(x)
end
body()
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_swap_result_arg_refuses() {
    // the ParamRowDisplaced call-result argument (the swap idiom) — the
    // swap's own displacement wall refuses the shape before the W1
    // gate; either way the compiled lane never lowers it keepless.
    assert_refuses(
        "f7_w1_walled_swap_result_arg",
        "\
local a = { {1}, {2} }
local function swap(t)
  local tmp = t[0]
  t[0] = t[1]
  t[1] = tmp
  return tmp
end
local function f(t)
  t[0] = {0,7}
end
local s = swap(a)
f(a)
print(s[0], a[0][0])
",
        "a row read cannot be stored",
    );
}

#[test]
fn f7_w1_walled_mixed_origin_cond_refuses() {
    // the mixed-origin conditional call result (ParamRowAttached on one
    // arm, FreshOwned on the other) — the hardened conditional join
    // lands Mixed and the refined call-result gate refuses.
    assert_refuses(
        "f7_w1_walled_mixed_origin_cond",
        "\
local a = { {1}, {2} }
local g = function(t) return t[0] end
local function make()
  return { {5} }
end
local function f(t)
  t[0] = {0,7}
end
local r
if 0 < 1 then
  r = g(a)
else
  r = make()
end
f(a)
print(r[0])
",
        W1,
    );
}

// --- the Oversight round-2 fix pins (the 8-fix commit) ---

#[test]
fn f7_w1_walled_h2_pass_cond_refuses() {
    // H2: the passthrough identity must not survive a conditional arm
    // rebinding the name to a multi-param pick — the walk's
    // conservative arm-merge clear (fix 1d) plus the checker's
    // unconditional exemption retire (fix 1b) close the compiled lane
    // (measured at c9a64d0: rc 134 on BOTH lanes; the auto lane's
    // residual is the PRE-EXISTING multi-param-pick own-lane face —
    // the P-multi-id class, unchanged by this patch).
    assert_refuses(
        "f7_w1_walled_h2_pass_cond",
        "\
local function id(t)
  return t
end
local function pick(a, b, c)
  if c then
    return a
  else
    return b
  end
end
local function f(t)
  t[0] = {9}
end
local a = { {1} }
local b = { {2} }
local r = b[0]
local x = id(a)
if true then
  x = pick(a, b, false)
end
f(x)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_walled_h2_fresh_plus_pick_refuses() {
    // H2's FreshOwned variant: the conditional merge of a FreshOwned
    // bind and a multi-param pick must not ride make's exemption — the
    // hardened origin join lands Mixed and the fail-closed guard
    // refuses without the claim-maps conjunct (fix 1e).
    assert_refuses(
        "f7_w1_walled_h2_fresh_pick",
        "\
local function make()
  return { {5} }
end
local function pick(a, b, c)
  if c then
    return a
  else
    return b
  end
end
local function f(t)
  t[0] = {9}
end
local a = { {1}, {2} }
local b = { {3}, {4} }
local x = make()
if true then
  x = pick(a, b, false)
end
local r = x[0]
f(x)
print(r[0])
",
        W1,
    );
}

#[test]
fn f7_w1_lift_h1_row_over_param_ghost_s2b2b() {
    // H1: a row read THROUGH a forwarded param's fiction row — the
    // inductive peel (fix 2) types the second read as the row's
    // ELEMENT; the missing peel typed Tbl(Int) over a runtime Int and
    // the repr law ICEd the lowerer (measured at c9a64d0: the
    // bridges.rs:80 abort on BOTH lanes).
    assert_clean_both(
        "f7_w1_lift_h1_row_over_param",
        "\
local function g(t)
  return t[0]
end
local function f(t)
  local r = t[0]
  local x = r[0]
  print(x + 1)
  return g(t)
end
local a = { {1} }
print(f(a)[0])
",
        "2\n1\n",
    );
}

#[test]
fn f7_w1_lift_three_deep_row_read_s2b2b() {
    // the 3-deep row-read chain — the inductive peel holds at depth 3.
    assert_clean_both(
        "f7_w1_lift_three_deep_row_read",
        "\
local a = { { {1} } }
local r1 = a[0]
local r2 = r1[0]
print(r2[0] + 1)
",
        "2\n",
    );
}

#[test]
fn f7_w1_lift_h3_string_key_read_s2b2b() {
    // H3: the string-keyed read's own-lane borrow must hit the
    // ConstStr slot — the exact-lane emission (fix 3) replaces the
    // Dyn(Int) approximation that starved the keep (measured at
    // c9a64d0: compiled rc 134).
    assert_clean_both(
        "f7_w1_lift_h3_string_key",
        "\
local function g(t)
  return t[\"x\"]
end
local a = { x = {1}, y = {2} }
local r = g(a)
a[\"x\"] = {9}
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_field_read_preexisting_refuses() {
    // the FIELD spelling (`t.x`) — the compiled lane's ret-summary
    // Mixed refusal is PRE-EXISTING (the Patch-1 classify does not
    // recognize the field spelling; measured identical at c9a64d0) —
    // this pin locks the lawful refusal so the exact-lane work (fix 3)
    // cannot silently widen it into a keepless compile.
    let run = build_and_run_auto("f7_w1_field_read_auto", FIELD_READ_SPELLING)
        .expect("the auto lane accepts the field spelling");
    assert_clean(&run, "1\n");
    let err = compile_compiled("f7_w1_field_read_compiled", FIELD_READ_SPELLING).unwrap_err();
    assert!(
        err.contains("return paths disagree on row ownership"),
        "the field spelling's compiled refusal does not name its wall:\n{err}"
    );
}

const FIELD_READ_SPELLING: &str = "\
local function g(t)
  return t.x
end
local a = { x = {1}, y = {2} }
local r = g(a)
a.x = {9}
print(r[0])
";

#[test]
fn f7_w1_lift_h4c_shadow_clear_s2b2b() {
    // H4c: the inner-block shadow's ctor bind must never clobber the
    // OUTER binding's ret-read face — the faces ride the Binding (fix
    // 4), so the outer record survives and the compiled keep fires
    // (measured at c9a64d0: compiled rc 134).
    assert_clean_both(
        "f7_w1_lift_h4c_shadow_clear",
        "\
local function g(t)
  local x = t[0]
  do
    local x = {9}
  end
  return x
end
local a = { {1}, {2} }
local r = g(a)
a[0] = {8}
print(r[0])
",
        "1\n",
    );
}

#[test]
fn f7_w1_walled_bug7_partial_param_forward_refuses() {
    // Bug 7: a forwarding whose callee ret-reads BOTH params, with only
    // one argument grounding in the forwarder's own param — the
    // partial-param Decline (fix 7) stops the walk face, and the
    // Patch-1 grounding lands Mixed for the compiled call. The auto
    // lane accepts this shape but LEAKS 2 allocations at exit —
    // measured IDENTICAL at c9a64d0 (a pre-existing auto-lane leak,
    // outside this patch's charter) — so only the compiled refusal is
    // pinned.
    let err = compile_compiled("f7_w1_bug7_partial_compiled", BUG7_PARTIAL_FORWARD).unwrap_err();
    assert!(
        err.contains("return paths disagree on row ownership"),
        "the partial forward's compiled refusal does not name its wall:\n{err}"
    );
}

const BUG7_PARTIAL_FORWARD: &str = "\
local function g(x, y, c)
  if c then
    return x[0]
  else
    return y[0]
  end
end
local function f(p)
  return g(p, { {9} }, true)
end
local a = { {1}, {2} }
local r = f(a)
print(r[0])
";

#[test]
fn f7_w1_walled_bug8_impure_attached_refuses() {
    // Bug 8: the impure-mixed ret-read face (one arm reads a row, the
    // other returns the param table) — the type wall refuses BOTH
    // lanes (measured identical at c9a64d0); the fix-8 summary gate
    // keeps the walk's reads from summarizing across the mixed face.
    assert_refuses(
        "f7_w1_walled_bug8_impure_attached",
        "\
local a = { {1}, {2} }
local g = function(t, c)
  if c then
    return t[0]
  else
    return t
  end
end
local f = function(t) t[0] = {9} end
local r = g(a, true)
f(a)
print(r[0])
",
        "type conflict",
    );
}
