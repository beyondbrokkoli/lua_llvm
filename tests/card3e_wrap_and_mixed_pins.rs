//! Card 3e — the wrap faces, the live-local literal-key row-read
//! housing, and the mixed-return join.
//!
//! What landed:
//! * **Family A** (both lanes): a row-typed param read never enters a
//!   constructor or a cell — the checker tracks per-frame
//!   param-alias/param-row-read bindings and refuses with the
//!   borrow-store wall. A bare param alias (`return { t }`) and a
//!   scalar param read (`{ t[0] + 1 }`, the boundary `arg[0]` store)
//!   stay legal.
//! * **Family B** (both lanes): a live local's literal-key row read
//!   housed into a fresh ctor is sound — the return-edge free keeps
//!   the housed row's ghost (the boundary keep clear no longer wipes
//!   `Keep::Ghost`), and overwriting a donor slot whose row another
//!   housing still owns refuses at compile time ("already donated to
//!   another housing"). A disjoint-slot overwrite stays legal.
//! * **Family C** (both lanes): a mixed binding that outlives a
//!   `return` dies under its tag on the return edge
//!   (`arm_exit_edge_frees`), and a call-mediated mixed return in
//!   `auto` gets its per-return-edge join tag (`call_join_tags` +
//!   `call_tag_regs`) so the borrowed edge frees nothing and the fresh
//!   edge frees its row. The compiled lane keeps its exact
//!   `W_RET_PATHS` refusals (`ret_origin.rs` untouched).
//!
//! Banked residuals (pinned with their counts so they stay tracked):
//! * the fn-return-row temp leak (pre-existing on `c60c921` — a fn
//!   whose return hands a fresh row to its caller leaks 1 alloc; the
//!   in-fn pins below return scalars to stay clean),
//! * the param-donor variants (`f(a, c)` with `a` a param): the
//!   fiction mint grounds at the ROOT call by design (the F7
//!   forwarding re-grounding), so the in-fn mixed binding is
//!   untracked and leaks — pinned with the exact count,
//! * the discarded mixed call on the fresh edge leaks its row (the
//!   discard face's conservative leak).
//!
//! Audit polish (this pass): Family A's `ReturnCtx` flag ORs across the
//! body's returns — ANY read path marks the call, so mixed-return
//! callees refuse ctor/cell stores of their result on the auto lane
//! (the compiled lane keeps its standing `W_RET_PATHS` call wall)
//! while plain local bindings stay with `ArmSplit`; param
//! classification follows the SHADOWED binding and unions across
//! conditional branches; the donated-overwrite wall sees the depth-0
//! housing view inside nested blocks (the ghost-slot projection
//! hardening stays in `walk.rs`); the `kk == 0` row-links grounding
//! fallback stays REVERTED — the alias-ctor drive (`local a = { b }`)
//! now refuses with the ungrounded-birth wall in both lanes (pinned) —
//! and the fixpoint clears the per-pass call/mixed-join maps.
//!
//! Closed (Card 3g Commit 1 — was deferred, banked with Oversight's
//! ruling): chained re-housing (`local u = { r[0] }`). History, as
//! measured identical on the card3e base and this tree: the overwrite
//! face accepted where it should refuse, and the clean read face
//! compiled clean, printed 1, then DOUBLE FREEs at exit (rc 134) — the
//! second housing store now refuses in both lanes with the standing
//! one-housing wall (the chained hops share one birth site), pinned in
//! the card3g pin file (`tests/card3g_rehouse_and_reassigned_pins.rs`).

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/card3e_verify")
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

fn build_and_run_auto(name: &str, program: &str) -> Result<Run, String> {
    build_and_run(name, &["--compile=auto"], program)
}

fn build_and_run_compiled(name: &str, program: &str) -> Result<Run, String> {
    build_and_run(name, &["--compile=compiled"], program)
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

fn assert_clean(run: &Run, want: &str) {
    assert!(run.ok, "the exe exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want, "stdout drifted");
}

/// The both-lanes sound pin: compiles, runs, prints exactly `want`,
/// leaks nothing in `--compile=auto` AND `--compile=compiled`.
fn assert_clean_both_lanes(name: &str, program: &str, want: &str) {
    let run = build_and_run_compiled(name, program)
        .unwrap_or_else(|err| panic!("{name}: the compiled lane must lift: {err}"));
    assert_clean(&run, want);
    let run = build_and_run_auto(&format!("{name}_auto"), program)
        .unwrap_or_else(|err| panic!("{name}: the default lane must stay clean: {err}"));
    assert_clean(&run, want);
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

/// No-crash contract with the leak count pinned: no UAF / double-free,
/// exactly `want` on stdout, exactly `n` leaked allocation(s).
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
    assert!(
        !err.contains("panicked at") && !err.contains("stack overflow"),
        "{name}/{lane}: the refusal must be a clean named wall, not a \
         crash or an overflow:\n{err}"
    );
}

const W_RET_PATHS: &str = "return paths disagree on row ownership";
const W_ROW_STORE: &str = "a row read cannot be stored";
const W_DONATED: &str = "already donated to another housing";
const W_UNGROUNDED: &str = "birth site is not visible";
const W_COND_REBIND: &str = "rebinds the borrowed alias";

// ---------------------------------------------------------------------
// Family A — the row-typed param-read store wall (both lanes).
// ---------------------------------------------------------------------

const P1_WRAP: &str = "\
local function g(t) return { t[0] } end
local b = {1}
local r = g({ b })
return { r[0][0] }
";

const P1_WRAP_RET: &str = "\
local function g(t) return { t[0] } end
local b = { {1} }
local r = g(b)
return { r[0][0] }
";

const P1_WRAP_LOCAL: &str = "\
local function g(t)
    local x = t[0]
    return { x }
end
local b = {1}
local r = g({ b })
return { r[0][0] }
";

const IA_PARAM_LOCAL_TEMP: &str = "\
local function g(t)
    local x = t[0]
    local u = { {9} }
    u[0] = x
    return u
end
local b = {1}
local r = g({ b })
return { r[0][0] }
";

const P2_WRAP: &str = "\
local function g(t) return { t[0][0] } end
local b = {1}
local r = g({ { b } })
return { r[0][0] }
";

const IA_PARAM_TEMP: &str = "\
local function g(t)
    local u = { {9} }
    u[0] = t[0]
    return u
end
local b = {1}
local r = g({ b })
return { r[0][0] }
";

const IA_PARAM_BARE_OVERWRITE: &str = "\
local function g(t)
    local u = { {9} }
    u[0] = t[0]
    return u
end
local b = {1}
local a = { b }
local r = g(a)
a[0] = {2}
return { r[0][0] }
";

/// the bare-drive spelling of the wrap wall: `g(a)` drives the read
/// through a named local, and the donor slot is overwritten after the
/// call — the in-body ctor store still refuses first, in BOTH lanes.
const P1_WRAP_BARE_OVERWRITE: &str = "\
local function g(t) return { t[0] } end
local b = {1}
local a = { b }
local r = g(a)
a[0] = {9}
return { r[0][0] }
";

/// the mixed-return callee's result stored into a ctor — ANY read path
/// marks the call, so the store refuses on the auto lane; the compiled
/// lane keeps its standing mixed-call wall (the call itself refuses).
const MIXED_CALL_CTOR_WRAP: &str = "\
local function g(t, c) if c then return t[0] else return {9} end end
local b = {1}
local a = { {1} }
local r = { g(a, true) }
return { r[0][0] }
";

/// the mixed-return callee's result stored into a cell — the same split
/// fates as the ctor wrap.
const MIXED_CALL_IA_STORE: &str = "\
local function g(t, c) if c then return t[0] else return {9} end end
local b = {1}
local a = { {1} }
local u = { {9} }
u[0] = g(a, true)
return { u[0][0] }
";

/// the alias-drive spelling: the ret-read ghost grounds through the
/// alias-ctor arg's silent slot map, so the shape lane refuses with the
/// ungrounded-birth wall in BOTH lanes (measured; the `kk == 0`
/// row-links fallback stays reverted).
const MIXED_CALL_CTOR_WRAP_ALIAS: &str = "\
local function g(t, c) if c then return t[0] else return {9} end end
local b = {1}
local a = { b }
local r = { g(a, true) }
return { r[0][0] }
";

/// the branch-union face, isolated: `x` is read-typed in the then arm
/// and fresh in the else arm — the union keeps the read classification
/// alive across the else arm, so the in-fn wrap of `x` refuses on the
/// auto lane; the compiled lane's standing F7 wall fires at the branch
/// rebind first (pre-existing on the card3e base, measured).
const COND_LOCAL_PARAM_READ_WRAP: &str = "\
local function g(t, c)
    local x = {8}
    if c then x = t[0] else x = {9} end
    local w = { x }
    print(w[0][0])
end
local b = {1}
g({ b }, true)
print(0)
";

/// the shadowing control: the redeclared `t` is a fresh local — its read
/// is the live-local lit housing, not a param read. Clean, 0 leaks,
/// BOTH lanes.
const SHADOWED_PARAM_LOCAL_WRAP: &str = "\
local function f(t)
    local t = { {1} }
    local r = { t[0] }
    return r[0][0]
end
print(f({ {9} }))

";

/// the scalar control: a scalar param read stores fine (the wall is
/// table-gated), both lanes clean, zero leaks.
const P1_WRAP_SCALAR: &str = "\
local function g(t) return { t[0] } end
local r = g({ 1 })
print(r[0])

";

#[test]
fn family_a_row_param_read_stores_refuse_both_lanes() {
    for (name, program) in [
        ("c3e_p1_wrap", P1_WRAP),
        ("c3e_p1_wrap_ret", P1_WRAP_RET),
        ("c3e_p1_wrap_local", P1_WRAP_LOCAL),
        ("c3e_ia_param_local_temp", IA_PARAM_LOCAL_TEMP),
        ("c3e_p1_wrap_bare_overwrite", P1_WRAP_BARE_OVERWRITE),
        ("c3e_p2_wrap", P2_WRAP),
        ("c3e_ia_param_temp", IA_PARAM_TEMP),
        ("c3e_ia_param_bare_overwrite", IA_PARAM_BARE_OVERWRITE),
    ] {
        assert_refuses(name, "auto", program, W_ROW_STORE);
        assert_refuses(
            &format!("{name}_compiled"),
            "compiled",
            program,
            W_ROW_STORE,
        );
    }
}

#[test]
fn family_a_scalar_param_read_store_stays_clean() {
    assert_clean_both_lanes("c3e_p1_wrap_scalar", P1_WRAP_SCALAR, "1\n");
}

#[test]
fn family_a_shadowed_param_local_wrap_stays_clean() {
    assert_clean_both_lanes(
        "c3e_shadowed_param_local_wrap",
        SHADOWED_PARAM_LOCAL_WRAP,
        "1\n",
    );
}

#[test]
fn family_a_mixed_call_and_cond_branch_fates() {
    assert_refuses(
        "c3e_mixed_call_ctor_wrap",
        "auto",
        MIXED_CALL_CTOR_WRAP,
        W_ROW_STORE,
    );
    assert_refuses(
        "c3e_mixed_call_ctor_wrap_compiled",
        "compiled",
        MIXED_CALL_CTOR_WRAP,
        W_RET_PATHS,
    );
    assert_refuses(
        "c3e_mixed_call_ia_store",
        "auto",
        MIXED_CALL_IA_STORE,
        W_ROW_STORE,
    );
    assert_refuses(
        "c3e_mixed_call_ia_store_compiled",
        "compiled",
        MIXED_CALL_IA_STORE,
        W_RET_PATHS,
    );
    assert_refuses(
        "c3e_mixed_call_ctor_wrap_alias",
        "auto",
        MIXED_CALL_CTOR_WRAP_ALIAS,
        W_UNGROUNDED,
    );
    assert_refuses(
        "c3e_mixed_call_ctor_wrap_alias_compiled",
        "compiled",
        MIXED_CALL_CTOR_WRAP_ALIAS,
        W_UNGROUNDED,
    );
    assert_refuses(
        "c3e_cond_local_param_read_wrap",
        "auto",
        COND_LOCAL_PARAM_READ_WRAP,
        W_ROW_STORE,
    );
    assert_refuses(
        "c3e_cond_local_param_read_wrap_compiled",
        "compiled",
        COND_LOCAL_PARAM_READ_WRAP,
        W_COND_REBIND,
    );
}

// ---------------------------------------------------------------------
// Family B — the live-local literal-key housing (both lanes).
// ---------------------------------------------------------------------

const W1_LOCAL_LIT: &str = "\
local a = { {1} }
local r = { a[0] }
print(r[0][0])

";

const W1_LOCAL_LIT_FN: &str = "\
local function f()
    local a = { {1} }
    local r = { a[0] }
    return r[0][0]
end
print(f())

";

const IA_LOCAL_LIT: &str = "\
local a = { {1} }
local u = { {9} }
u[0] = a[0]
print(u[0][0])

";

const IA_LOCAL_LIT_FN: &str = "\
local function f()
    local a = { {1} }
    local u = { {9} }
    u[0] = a[0]
    return u[0][0]
end
print(f())

";

/// the disjoint control: the overwrite hits a slot the housing never
/// touched — legal and clean.
const W1_DISJOINT: &str = "\
local a = { {1}, {2} }
local r = { a[0] }
a[1] = {9}
print(r[0][0])

";

const W1_OVERWRITE: &str = "\
local a = { {1} }
local r = { a[0] }
a[0] = {9}
return { r[0][0] }
";

const IA_OVERWRITE: &str = "\
local a = { {1} }
local u = { {9} }
u[0] = a[0]
a[0] = {9}
return { u[0][0] }
";

/// the nested-scope face: the overwrite hides inside a `do` block — the
/// depth-0 housing view still sees the donor's housed row.
const W1_OVERWRITE_NESTED: &str = "\
local a = { {1} }
local r = { a[0] }
do a[0] = {9} end
return { r[0][0] }
";

#[test]
fn family_b_local_lit_housing_clean_both_lanes() {
    assert_clean_both_lanes("c3e_w1_local_lit", W1_LOCAL_LIT, "1\n");
    assert_clean_both_lanes("c3e_w1_local_lit_fn", W1_LOCAL_LIT_FN, "1\n");
    assert_clean_both_lanes("c3e_ia_local_lit", IA_LOCAL_LIT, "1\n");
    assert_clean_both_lanes("c3e_ia_local_lit_fn", IA_LOCAL_LIT_FN, "1\n");
}

#[test]
fn family_b_disjoint_overwrite_stays_clean() {
    assert_clean_both_lanes("c3e_w1_disjoint", W1_DISJOINT, "1\n");
}

#[test]
fn family_b_donated_overwrite_refuses_both_lanes() {
    assert_refuses("c3e_w1_overwrite", "auto", W1_OVERWRITE, W_DONATED);
    assert_refuses(
        "c3e_w1_overwrite_compiled",
        "compiled",
        W1_OVERWRITE,
        W_DONATED,
    );
    assert_refuses("c3e_ia_overwrite", "auto", IA_OVERWRITE, W_DONATED);
    assert_refuses(
        "c3e_ia_overwrite_compiled",
        "compiled",
        IA_OVERWRITE,
        W_DONATED,
    );
}

#[test]
fn family_b_donated_overwrite_nested_refuses_both_lanes() {
    assert_refuses(
        "c3e_w1_overwrite_nested",
        "auto",
        W1_OVERWRITE_NESTED,
        W_DONATED,
    );
    assert_refuses(
        "c3e_w1_overwrite_nested_compiled",
        "compiled",
        W1_OVERWRITE_NESTED,
        W_DONATED,
    );
}

// ---------------------------------------------------------------------
// Family C — the mixed-return join.
// ---------------------------------------------------------------------

const M1_DIRECT_BARE_TRUE: &str = "\
local b = {1}
local a = { b }
local r
if true then r = a[0] else r = {9} end
print(r[0])

";

const M1_DIRECT_BARE_FALSE: &str = "\
local b = {1}
local a = { b }
local r
if false then r = a[0] else r = {9} end
print(r[0])

";

const M1_DIRECT_COND: &str = "\
local function f(c)
    local b = {1}
    local a = { b }
    local r
    if c then r = a[0] else r = {9} end
    return r[0]
end
print(f(true))
print(f(false))

";

const M1_DIRECT_TEMP_COND: &str = "\
local function f(c)
    local b = {1}
    local r
    if c then r = ({ b })[0] else r = {9} end
    return r[0]
end
print(f(true))
print(f(false))

";

const M1_BARE_TRUE: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local b = {1}
local a = { b }
local r = g(a, true)
print(r[0])

";

const M1_BARE_FALSE: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local b = {1}
local a = { b }
local r = g(a, false)
print(r[0])

";

const M1_BARE_COND: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local function f(c)
    local b = {1}
    local a = { b }
    local r = g(a, c)
    return r[0]
end
print(f(true))
print(f(false))

";

/// the param-donor drive: `a` rides in as `f`'s parameter. The fiction
/// mint grounds at the ROOT call by design (the F7 forwarding
/// re-grounding), so the in-fn mixed binding stays untracked and the
/// drive double-frees — PRE-EXISTING on `c60c921` (verified identical
/// on the base binary), pinned here so Card 3e tracks it. The compiled
/// lane keeps its standing wall.
const M1_BARE_COND_PARAM: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local function f(a, c)
    local r = g(a, c)
    return r[0]
end
print(f({ {1} }, true))
print(f({ {1} }, false))

";

const M1_TEMP_TRUE: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local b = {1}
local r = g({ b }, true)
print(r[0])

";

const M1_TEMP_FALSE: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local b = {1}
local r = g({ b }, false)
print(r[0])

";

/// M2-temp — the indirect-read spelling: the callee parks the read in
/// a local before the join.
const M2_TEMP_TRUE: &str = "\
local function g(t, c)
    local u = t[0]
    if c then return u else return {9} end
end
local b = {1}
local r = g({ b }, true)
print(r[0])

";

const M2_TEMP_FALSE: &str = "\
local function g(t, c)
    local u = t[0]
    if c then return u else return {9} end
end
local b = {1}
local r = g({ b }, false)
print(r[0])

";

const M1_TEMP_DISCARD_TRUE: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local b = {1}
g({ b }, true)
print(0)

";

/// the discarded fresh edge leaks its row (the conservative discard
/// leak) — pinned with the exact count.
const M1_TEMP_DISCARD_FALSE: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local b = {1}
g({ b }, false)
print(0)

";

/// the 2-hop spelling: the return read peels TWO levels off the param —
/// the caller's fiction mint grounds through the edge substitution, not
/// the (reverted) in-callee slot-0 fallback.
const M2_2HOP_TEMP_TRUE: &str = "\
local function g(t, c)
    if c then return t[0][0] else return {9} end
end
local b = {1}
local r = g({ { b } }, true)
print(r[0])

";

const M2_2HOP_TEMP_FALSE: &str = "\
local function g(t, c)
    if c then return t[0][0] else return {9} end
end
local b = {1}
local r = g({ { b } }, false)
print(r[0])

";

const M2_2HOP_BARE_TRUE: &str = "\
local function g(t, c)
    if c then return t[0][0] else return {9} end
end
local b = {1}
local a = { { b } }
local r = g(a, true)
print(r[0])

";

const M2_2HOP_BARE_FALSE: &str = "\
local function g(t, c)
    if c then return t[0][0] else return {9} end
end
local b = {1}
local a = { { b } }
local r = g(a, false)
print(r[0])

";

/// the nil-rebind face: the mixed binding is released, not read — clean
/// auto in both arms, the compiled lane keeps its standing wall.
const M1_BARE_REBIND_NIL_TRUE: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local b = {1}
local a = { b }
local r = g(a, true)
r = nil
print(0)

";

const M1_BARE_REBIND_NIL_FALSE: &str = "\
local function g(t, c)
    if c then return t[0] else return {9} end
end
local b = {1}
local a = { b }
local r = g(a, false)
r = nil
print(0)

";

#[test]
fn family_c_direct_mixed_bindings_clean_both_lanes() {
    assert_clean_both_lanes("c3e_m1_direct_bare_true", M1_DIRECT_BARE_TRUE, "1\n");
    assert_clean_both_lanes("c3e_m1_direct_bare_false", M1_DIRECT_BARE_FALSE, "9\n");
    assert_clean_both_lanes("c3e_m1_direct_cond", M1_DIRECT_COND, "1\n9\n");
    assert_clean_both_lanes("c3e_m1_direct_temp_cond", M1_DIRECT_TEMP_COND, "1\n9\n");
}

#[test]
fn family_c_call_mixed_returns_clean_auto_walled_compiled() {
    assert_clean_auto("c3e_m1_bare_true", M1_BARE_TRUE, "1\n");
    assert_clean_auto("c3e_m1_bare_false", M1_BARE_FALSE, "9\n");
    assert_clean_auto("c3e_m1_bare_cond", M1_BARE_COND, "1\n9\n");
    assert_clean_auto("c3e_m1_temp_true", M1_TEMP_TRUE, "1\n");
    assert_clean_auto("c3e_m1_temp_false", M1_TEMP_FALSE, "9\n");
    assert_clean_auto("c3e_m2_temp_true", M2_TEMP_TRUE, "1\n");
    assert_clean_auto("c3e_m2_temp_false", M2_TEMP_FALSE, "9\n");
    for (name, program) in [
        ("c3e_m1_bare_true_compiled", M1_BARE_TRUE),
        ("c3e_m1_bare_false_compiled", M1_BARE_FALSE),
        ("c3e_m1_bare_cond_compiled", M1_BARE_COND),
        ("c3e_m1_temp_true_compiled", M1_TEMP_TRUE),
        ("c3e_m1_temp_false_compiled", M1_TEMP_FALSE),
        ("c3e_m2_temp_true_compiled", M2_TEMP_TRUE),
        ("c3e_m2_temp_false_compiled", M2_TEMP_FALSE),
    ] {
        assert_refuses(name, "compiled", program, W_RET_PATHS);
    }
}

/// The auto lane's pre-existing fatal: the exe BUILDS, prints its
/// prefix, and dies with the pinned crash (the SWAP1 convention).
fn assert_auto_fatal(name: &str, program: &str, want_prefix: &str, needle: &str) {
    let run = build_and_run_auto(name, program).expect("the auto lane compiles");
    assert_eq!(run.stdout, want_prefix, "{name}/auto stdout drifted");
    assert!(
        !run.ok,
        "{name}/auto was expected to crash but exited 0: {}",
        run.stderr
    );
    assert!(
        run.stderr.contains(needle),
        "{name}/auto did not name its crash:\n{}",
        run.stderr
    );
}

#[test]
fn family_c_param_donor_drive_banked_preexisting_fatal_compiled_wall() {
    assert_auto_fatal(
        "c3e_m1_bare_cond_param",
        M1_BARE_COND_PARAM,
        "1\n",
        "DOUBLE FREE",
    );
    assert_refuses(
        "c3e_m1_bare_cond_param_compiled",
        "compiled",
        M1_BARE_COND_PARAM,
        W_RET_PATHS,
    );
}

#[test]
fn family_c_temp_discard_fates() {
    assert_clean_auto("c3e_m1_temp_discard_true", M1_TEMP_DISCARD_TRUE, "0\n");
    assert_no_fatal_leaks("c3e_m1_temp_discard_false", M1_TEMP_DISCARD_FALSE, "0\n", 1);
    assert_refuses(
        "c3e_m1_temp_discard_true_compiled",
        "compiled",
        M1_TEMP_DISCARD_TRUE,
        W_RET_PATHS,
    );
    assert_refuses(
        "c3e_m1_temp_discard_false_compiled",
        "compiled",
        M1_TEMP_DISCARD_FALSE,
        W_RET_PATHS,
    );
}

#[test]
fn family_c_two_hop_and_nil_rebind_faces() {
    assert_clean_auto("c3e_m2_2hop_temp_true", M2_2HOP_TEMP_TRUE, "1\n");
    assert_clean_auto("c3e_m2_2hop_temp_false", M2_2HOP_TEMP_FALSE, "9\n");
    assert_clean_auto("c3e_m2_2hop_bare_true", M2_2HOP_BARE_TRUE, "1\n");
    assert_clean_auto("c3e_m2_2hop_bare_false", M2_2HOP_BARE_FALSE, "9\n");
    for (name, program) in [
        ("c3e_m2_2hop_temp_true_compiled", M2_2HOP_TEMP_TRUE),
        ("c3e_m2_2hop_temp_false_compiled", M2_2HOP_TEMP_FALSE),
        ("c3e_m2_2hop_bare_true_compiled", M2_2HOP_BARE_TRUE),
        ("c3e_m2_2hop_bare_false_compiled", M2_2HOP_BARE_FALSE),
    ] {
        assert_refuses(name, "compiled", program, W_RET_PATHS);
    }
    assert_clean_auto(
        "c3e_m1_bare_rebind_nil_true",
        M1_BARE_REBIND_NIL_TRUE,
        "0\n",
    );
    assert_clean_auto(
        "c3e_m1_bare_rebind_nil_false",
        M1_BARE_REBIND_NIL_FALSE,
        "0\n",
    );
    assert_refuses(
        "c3e_m1_bare_rebind_nil_true_compiled",
        "compiled",
        M1_BARE_REBIND_NIL_TRUE,
        W_RET_PATHS,
    );
    assert_refuses(
        "c3e_m1_bare_rebind_nil_false_compiled",
        "compiled",
        M1_BARE_REBIND_NIL_FALSE,
        W_RET_PATHS,
    );
}
