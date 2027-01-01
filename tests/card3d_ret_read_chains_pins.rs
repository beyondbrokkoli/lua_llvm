//! Card 3d — multi-hop param-row return reads (`RetReadPath`).
//!
//! The ret-read face generalizes from the 1-hop
//! `Expr::Index { obj: Identifier(param) }` classification to full
//! `Vec<RetReadKey>` paths resolved through the unified
//! `resolve_param_path` walker: direct chains (`return t[0][0]`),
//! alias chains (`local x = t; return x[0][0]`), housed-local chains
//! (`local u = t[0]; return u[0]`), field/string spellings, dynamic
//! keys, and forwarding chains (`h(t[0])`, `h(t)[0]`, 2-level
//! forwards) all ground the fiction ghost chain that spares the
//! caller's dying temp row. The swap-idiom store gate still declines
//! (a param the fn stores into never grounds a read), and the
//! belt-and-suspenders `ret_param_reads` guard keeps the compiled
//! lane's `SlotLane` contracts 1-hop only.
//!
//! Deliberately OUT of scope (banked to Card 3e, pinned here only as
//! observed residuals): the return-wrap faces (`P1-wrap`/`P2-wrap`),
//! the mixed-return-path poison (`P1-mixed-impure`), the escaping-row
//! 1-alloc leak (`P2-ret`/`PR3-ret` — pinned with the leak count so it
//! is tracked), the g-before-h walk-order limitation (a forward-declared
//! callee is invisible to every fixpoint pass because the walk scopes
//! reset per pass), and the `P2-bare-overwrite` displacement face (the
//! own lane's `BorrowSource` vocabulary is 1-level, so a call-result
//! binding cannot carry the nested borrow the store's displace-keeps
//! need).
//!
//! Every clean pin checks exit code, stdout, and the zero-leak stderr
//! contract in BOTH lanes unless the compiled wall refuses by design
//! (`ret_origin` is untouched in this card: the multi-level direct
//! chains keep their verbatim `W_RET_PATHS` refusal there).

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/card3d_verify")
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

/// The banked residual pin: the auto lane compiles but the run dies on
/// the exact runtime fatal (a Card 3e face — pinned so the residual
/// cannot move silently).
fn assert_auto_fatal(name: &str, program: &str, needle: &str) {
    let run = build_and_run_auto(name, program).expect("the auto lane compiles");
    assert!(
        !run.ok,
        "{name}/auto was expected to fatal at runtime but exited clean: stdout={:?} stderr={:?}",
        run.stdout, run.stderr
    );
    assert!(
        run.stderr.contains(needle),
        "{name}/auto: the fatal does not name its face.\n\
         -- wanted --\n{needle}\n-- got --\n{}",
        run.stderr
    );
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
const W_EXPANSION_H: &str = "'h' is not an expansion — a call through a value needs a closure";
const W_MOVED_ALIAS: &str = "may be moved here";
const W_TYPE_CONFLICT: &str = "type conflict";
const FATAL_RELEASED: &str = "alm fatal: load through a released row";
const FATAL_PRESENCE: &str = "alm fatal: presence test on a released row";

// ---------------------------------------------------------------------
// P2 core — the multi-level temp-ctor fiction face (`return t[0][0]`).
// Pre-fix the auto lane died at rc 134 (`load through a released row`,
// rc 134); the chained ghost mint grounds the caller's dying temp free
// with the borrower keep and the row travels out cleanly. The compiled
// lane keeps its verbatim wall (ret_origin is untouched in this card).
// ---------------------------------------------------------------------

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
fn p2_canonical_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_p2", P2, "1\n");
    assert_refuses("c3d_p2_compiled", "compiled", P2, W_RET_PATHS);
}

const P2_DISCARDED: &str = "\
local f = function()
  local g = function(t) return t[0][0] end
  local b = {1}
  g({ { b } })
  return 0
end
print(f())
";

#[test]
fn p2_discarded_stays_clean() {
    assert_clean_auto("c3d_p2_discarded", P2_DISCARDED, "0\n");
    assert_refuses(
        "c3d_p2_discarded_compiled",
        "compiled",
        P2_DISCARDED,
        W_RET_PATHS,
    );
}

const P2_LITERAL: &str = "\
local f = function()
  local g = function(t) return t[0][0] end
  g({ { {1} } })
  return 0
end
print(f())
";

#[test]
fn p2_literal_stays_clean() {
    assert_clean_auto("c3d_p2_literal", P2_LITERAL, "0\n");
    assert_refuses(
        "c3d_p2_literal_compiled",
        "compiled",
        P2_LITERAL,
        W_RET_PATHS,
    );
}

const P2_BARE_LOCAL: &str = "\
local f = function()
  local g = function(t) return t[0][0] end
  local b = {1}
  local a = { { b } }
  g(a)
  return 0
end
print(f())
";

#[test]
fn p2_bare_local_stays_clean() {
    assert_clean_auto("c3d_p2_bare_local", P2_BARE_LOCAL, "0\n");
    assert_refuses(
        "c3d_p2_bare_local_compiled",
        "compiled",
        P2_BARE_LOCAL,
        W_RET_PATHS,
    );
}

// the scalar control: the peeled 2-hop type is `Int`, so the scalar
// gate joins `fiction_ty` only (no ghost, no keep) — clean in BOTH
// lanes exactly as before the card.
const P2_SCALAR: &str = "\
local f = function()
  local g = function(t) return t[0][0] end
  local r = g({ {1} })
  return r
end
print(f())
";

#[test]
fn p2_scalar_clean_both_lanes() {
    assert_clean_both_lanes("c3d_p2_scalar", P2_SCALAR, "1\n");
}

// ---------------------------------------------------------------------
// Local & alias chains — the housed-local and param-alias spellings
// ground the full path through the binding faces.
// ---------------------------------------------------------------------

const P2_LOCAL_BOUND: &str = "\
local f = function()
  local g = function(t)
    local u = t[0]
    return u[0]
  end
  local b = {1}
  local r = g({ { b } })
  return r[0]
end
print(f())
";

#[test]
fn p2_local_bound_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_p2_local_bound", P2_LOCAL_BOUND, "1\n");
    assert_refuses(
        "c3d_p2_local_bound_compiled",
        "compiled",
        P2_LOCAL_BOUND,
        W_RET_PATHS,
    );
}

const P2_LOCAL_BARE: &str = "\
local f = function()
  local g = function(t)
    local u = t[0]
    return u[0]
  end
  local b = {1}
  local a = { { b } }
  local r = g(a)
  return r[0]
end
print(f())
";

#[test]
fn p2_local_bare_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_p2_local_bare", P2_LOCAL_BARE, "1\n");
    assert_refuses(
        "c3d_p2_local_bare_compiled",
        "compiled",
        P2_LOCAL_BARE,
        W_RET_PATHS,
    );
}

const P2_3LVL: &str = "\
local f = function()
  local g = function(t) return t[0][0][0] end
  local b = {1}
  local r = g({ { { b } } })
  return r[0]
end
print(f())
";

#[test]
fn p2_3lvl_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_p2_3lvl", P2_3LVL, "1\n");
    assert_refuses("c3d_p2_3lvl_compiled", "compiled", P2_3LVL, W_RET_PATHS);
}

const P2_ALIAS: &str = "\
local f = function()
  local g = function(t)
    local x = t
    return x[0][0]
  end
  local b = {1}
  local r = g({ { b } })
  return r[0]
end
print(f())
";

#[test]
fn p2_alias_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_p2_alias", P2_ALIAS, "1\n");
    assert_refuses("c3d_p2_alias_compiled", "compiled", P2_ALIAS, W_RET_PATHS);
}

// the Card 3d headline for the compiled lane: `local x = t; return
// x[0]` is a 1-hop path through the alias — ret_origin already
// classified it `ParamRowAttached` (the wall passed) but the walk
// recorded no read face, so the compiled caller freed the caller's
// temp unconditionally and died at rc 134. The 1-hop path now grounds
// `fn_ret_read_keys` -> `BorrowOfParamSlot` and BOTH lanes run clean.
const P1_ALIAS_IDX: &str = "\
local f = function()
  local g = function(t)
    local x = t
    return x[0]
  end
  local b = {1}
  local r = g({ b })
  return r[0]
end
print(f())
";

#[test]
fn p1_alias_idx_clean_both_lanes() {
    assert_clean_both_lanes("c3d_p1_alias_idx", P1_ALIAS_IDX, "1\n");
}

// the rebind clears the alias face: `return x[0]` after `x = { {9} }`
// grounds nothing (the fresh housing escapes on its own) — clean in
// both lanes, and the compiled lane's LocalHousingTransfer contract
// carries it.
const P1_ALIAS_REASSIGN: &str = "\
local f = function()
  local g = function(t)
    local x = t
    x = { { 9 } }
    return x[0]
  end
  local b = {1}
  local r = g({ b })
  return r[0]
end
print(f())
";

#[test]
fn p1_alias_reassign_clean_both_lanes() {
    assert_clean_both_lanes("c3d_p1_alias_reassign", P1_ALIAS_REASSIGN, "9\n");
}

// swap-idiom exclusion 1: `u` reads the slot the fn then OVERWRITES —
// the store gate declines the face (grounding it would mint a keep for
// a row the callee's own store chain kills before the return). The
// compiled lane refuses on its standing wall; the auto lane's
// displacement fatal is the pre-card displacement-machinery behavior
// (banked: the callee-side store's displace keeps are own-lane
// vocabulary, out of this card's 3 seams).
const SWAP1: &str = "\
local f = function()
  local g = function(t)
    local u = t[0]
    t[0] = { { 9 } }
    return u[0]
  end
  local b = {1}
  local r = g({ { b } })
  return r[0]
end
print(f())
";

#[test]
fn swap1_store_gate_excluded() {
    assert_auto_fatal("c3d_swap1_auto", SWAP1, FATAL_RELEASED);
    assert_refuses("c3d_swap1_compiled", "compiled", SWAP1, W_RET_PATHS);
}

// swap-idiom exclusion 2: storing THROUGH the aliased param hits the
// standing possibly-moved law in both lanes (untouched by this card).
const SWAP2: &str = "\
local f = function()
  local g = function(t)
    local x = t
    t[0] = { 9 }
    return x[0]
  end
  local b = {1}
  local r = g({ { b } })
  return r[0]
end
print(f())
";

#[test]
fn swap2_alias_store_refused_both_lanes() {
    assert_refuses("c3d_swap2_auto", "auto", SWAP2, W_MOVED_ALIAS);
    assert_refuses("c3d_swap2_compiled", "compiled", SWAP2, W_MOVED_ALIAS);
}

// swap-idiom exclusion 3 (the spec's literal spelling): the store's
// value arity conflicts with the aliased cell's row type — the type
// wall refuses in both lanes.
const SWAP3: &str = "\
local f = function()
  local g = function(t)
    local x = t
    x[0] = { 9 }
    return x[0]
  end
  local b = {1}
  local a = { { b } }
  local r = g(a)
  return r[0]
end
print(f())
";

#[test]
fn swap3_type_arity_refused_both_lanes() {
    assert_refuses("c3d_swap3_auto", "auto", SWAP3, W_TYPE_CONFLICT);
    assert_refuses("c3d_swap3_compiled", "compiled", SWAP3, W_TYPE_CONFLICT);
}

// swap3's type-corrected positive control: the store displaces the
// cell's old row and the re-read returns the new one through the named
// housing — clean in BOTH lanes.
const SWAP3_OK: &str = "\
local f = function()
  local g = function(t)
    local x = t
    x[0] = { { 9 } }
    return x[0]
  end
  local b = {1}
  local a = { { b } }
  local r = g(a)
  return r[0][0]
end
print(f())
";

#[test]
fn swap3_type_corrected_clean_both_lanes() {
    assert_clean_both_lanes("c3d_swap3_ok", SWAP3_OK, "9\n");
}

// ---------------------------------------------------------------------
// Key kinds — Int, dynamic, dot-field, and string-literal hops all
// ride the path vocabulary.
// ---------------------------------------------------------------------

const P2_DYN: &str = "\
local f = function()
  local g = function(t, i)
    return t[i][i]
  end
  local b = {1}
  local r = g({ { b } }, 0)
  return r[0]
end
print(f())
";

#[test]
fn p2_dyn_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_p2_dyn", P2_DYN, "1\n");
    assert_refuses("c3d_p2_dyn_compiled", "compiled", P2_DYN, W_RET_PATHS);
}

const P1_SKEY: &str = "\
local f = function()
  local g = function(t)
    return t.a
  end
  local b = {1}
  local r = g({ a = b })
  return r[0]
end
print(f())
";

#[test]
fn p1_skey_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_p1_skey", P1_SKEY, "1\n");
    assert_refuses("c3d_p1_skey_compiled", "compiled", P1_SKEY, W_RET_PATHS);
}

const P2_SKEY: &str = "\
local f = function()
  local g = function(t)
    return t.a.b
  end
  local b = {1}
  local r = g({ a = { b = b } })
  return r[0]
end
print(f())
";

#[test]
fn p2_skey_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_p2_skey", P2_SKEY, "1\n");
    assert_refuses("c3d_p2_skey_compiled", "compiled", P2_SKEY, W_RET_PATHS);
}

const P1_STR_IDX: &str = "\
local f = function()
  local g = function(t)
    return t[\"a\"]
  end
  local b = {1}
  local r = g({ a = b })
  return r[0]
end
print(f())
";

#[test]
fn p1_str_idx_clean_both_lanes() {
    assert_clean_both_lanes("c3d_p1_str_idx", P1_STR_IDX, "1\n");
}

// ---------------------------------------------------------------------
// Forwarding chains — the callee's full paths concatenate onto the
// grounded argument's prefix (`h(t[0])` grounds `t[0][0]`).
// ---------------------------------------------------------------------

const CHAIN_ARG_NESTED: &str = "\
local f = function()
  local h = function(u)
    return u[0]
  end
  local g = function(t)
    return h(t[0])
  end
  local b = {1}
  local r = g({ { b } })
  return r[0]
end
print(f())
";

#[test]
fn chain_arg_nested_auto_clean_expansion_wall() {
    assert_clean_auto("c3d_chain_arg_nested", CHAIN_ARG_NESTED, "1\n");
    assert_refuses(
        "c3d_chain_arg_nested_compiled",
        "compiled",
        CHAIN_ARG_NESTED,
        W_EXPANSION_H,
    );
}

const CHAIN_RES_NESTED: &str = "\
local f = function()
  local h = function(u)
    return u[0]
  end
  local g = function(t)
    return h(t)[0]
  end
  local b = {1}
  local r = g({ { b } })
  return r[0]
end
print(f())
";

#[test]
fn chain_res_nested_auto_clean_expansion_wall() {
    assert_clean_auto("c3d_chain_res_nested", CHAIN_RES_NESTED, "1\n");
    assert_refuses(
        "c3d_chain_res_nested_compiled",
        "compiled",
        CHAIN_RES_NESTED,
        W_EXPANSION_H,
    );
}

// the 2-level forward: h itself grounds a 2-hop path and g forwards it
// through the bare param — three chained ghosts at the root call.
const FWD2_NESTED: &str = "\
local f = function()
  local h = function(u)
    return u[0][0]
  end
  local g = function(t)
    return h(t)
  end
  local b = {1}
  local r = g({ { b } })
  return r[0]
end
print(f())
";

#[test]
fn fwd2_nested_auto_clean_expansion_wall() {
    assert_clean_auto("c3d_fwd2_nested", FWD2_NESTED, "1\n");
    assert_refuses(
        "c3d_fwd2_nested_compiled",
        "compiled",
        FWD2_NESTED,
        W_EXPANSION_H,
    );
}

const CHAIN_ARG_TOP: &str = "\
function h(u)
  return u[0]
end
function g(t)
  return h(t[0])
end
local b = {1}
local r = g({ { b } })
print(r[0])
";

#[test]
fn chain_arg_top_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_chain_arg_top", CHAIN_ARG_TOP, "1\n");
    assert_refuses(
        "c3d_chain_arg_top_compiled",
        "compiled",
        CHAIN_ARG_TOP,
        W_RET_PATHS,
    );
}

const CHAIN_RES_TOP: &str = "\
function h(u)
  return u[0]
end
function g(t)
  return h(t)[0]
end
local b = {1}
local r = g({ { b } })
print(r[0])
";

#[test]
fn chain_res_top_auto_clean_compiled_wall() {
    assert_clean_auto("c3d_chain_res_top", CHAIN_RES_TOP, "1\n");
    assert_refuses(
        "c3d_chain_res_top_compiled",
        "compiled",
        CHAIN_RES_TOP,
        W_RET_PATHS,
    );
}

// the g-before-h order (the audit-restored Decline face): a
// forward-declared callee is unresolvable in EVERY fixpoint pass — the
// walk scopes reset per pass (mod.rs) — so `resolve_fn` declines and
// the sticky impure mark keeps the fn's reads unpublished (the safe
// direction the Card 3d audit restored). The retry can never observe
// h's binding; the fix is a fn-name hoisting pre-pass, banked to
// Card 3e. Pinned here as the observed residual.
const CHAIN_ARG_GFIRST: &str = "\
function g(t)
  return h(t[0])
end
function h(u)
  return u[0]
end
local b = {1}
local r = g({ { b } })
print(r[0])
";

#[test]
fn chain_arg_gfirst_banked_residual() {
    assert_auto_fatal("c3d_chain_arg_gfirst", CHAIN_ARG_GFIRST, FATAL_PRESENCE);
    assert_refuses(
        "c3d_chain_arg_gfirst_compiled",
        "compiled",
        CHAIN_ARG_GFIRST,
        W_RET_PATHS,
    );
}

const CHAIN_RES_GFIRST: &str = "\
function g(t)
  return h(t)[0]
end
function h(u)
  return u[0]
end
local b = {1}
local r = g({ { b } })
print(r[0])
";

#[test]
fn chain_res_gfirst_banked_residual() {
    assert_auto_fatal("c3d_chain_res_gfirst", CHAIN_RES_GFIRST, FATAL_PRESENCE);
    assert_refuses(
        "c3d_chain_res_gfirst_compiled",
        "compiled",
        CHAIN_RES_GFIRST,
        W_RET_PATHS,
    );
}

// ---------------------------------------------------------------------
// The audit's unresolvable-callee pin: a mixed return whose second arm
// calls a callee that never resolves (a closure param — `cb(t)`) must
// keep the impure mark (`resolve_fn` declines, no Defer suppression),
// so no pure borrow summary can publish through the unresolvable arm.
// The observable contract: the bare-local driver runs clean in the
// auto lane (the housing survives; nothing to keep), and the compiled
// lane refuses on its standing mixed-origin wall.
// ---------------------------------------------------------------------

const MIXED_UNRESOLVED_CB: &str = "\
local f = function()
  local g = function(t, cb, c)
    if c then
      return t[0]
    else
      return cb(t)
    end
  end
  local k = function(u)
    return u[0]
  end
  local b = {1}
  local a = { b }
  local r = g(a, k, true)
  return r[0]
end
print(f())
";

#[test]
fn mixed_unresolved_cb_impure_mark_kept() {
    assert_clean_auto("c3d_mixed_unresolved_cb", MIXED_UNRESOLVED_CB, "1\n");
    assert_refuses(
        "c3d_mixed_unresolved_cb_compiled",
        "compiled",
        MIXED_UNRESOLVED_CB,
        W_RET_PATHS,
    );
}

// ---------------------------------------------------------------------
// Overwrite / displacement — the caller stores into the housing AFTER
// the call bound the chained row out of it.
// ---------------------------------------------------------------------

// BANKED to Card 3e: the auto lane still dies. `r`'s borrow of `a`'s
// slot chain lives in the shape-side ghost/lineage facts, but the
// store's displace-keeps are own-lane machinery and the own lane's
// `BorrowSource` vocabulary is 1-level — the call instance summarizes
// `ret unknown`, `r` stays `maybe-moved`, and the displaced row dies.
// (The direct-chain spelling of the same face is the clean
// `pr3_overwrite` pin from the recon; the own lane expresses that one.)
// The compiled lane keeps its verbatim wall.
const P2_BARE_OVERWRITE: &str = "\
local f = function()
  local g = function(t) return t[0][0] end
  local b = {1}
  local a = { { b } }
  local r = g(a)
  a[0] = { { 2 } }
  return r[0]
end
print(f())
";

#[test]
fn p2_bare_overwrite_banked_residual() {
    assert_auto_fatal("c3d_p2_bare_overwrite", P2_BARE_OVERWRITE, FATAL_RELEASED);
    assert_refuses(
        "c3d_p2_bare_overwrite_compiled",
        "compiled",
        P2_BARE_OVERWRITE,
        W_RET_PATHS,
    );
}

// the disjoint control: the overwrite hits a slot `r`'s chain never
// touched — the housing survives to the exit edge and the read is
// clean in the auto lane.
const P2_BARE_OVERWRITE_DISJOINT: &str = "\
local f = function()
  local g = function(t) return t[0][0] end
  local b = {1}
  local c = {2}
  local a = { { b }, { c } }
  local r = g(a)
  a[1] = { { 2 } }
  return r[0]
end
print(f())
";

#[test]
fn p2_bare_overwrite_disjoint_auto_clean_compiled_wall() {
    assert_clean_auto(
        "c3d_p2_bare_overwrite_disjoint",
        P2_BARE_OVERWRITE_DISJOINT,
        "1\n",
    );
    assert_refuses(
        "c3d_p2_bare_overwrite_disjoint_compiled",
        "compiled",
        P2_BARE_OVERWRITE_DISJOINT,
        W_RET_PATHS,
    );
}

// ---------------------------------------------------------------------
// Escape check — the chained row escapes via `return r`. The auto lane
// no longer fatals (the card's headline) and prints `1`, but the
// escaping row rides the banked 1-alloc exit leak (the SAME leak the
// direct-chain `PR3-ret` spelling has had since Card 3c — pinned here
// with its exact count so Card 3e tracks it). The compiled lane
// refuses on its standing wall at the outer read site.
// ---------------------------------------------------------------------

const P2_RET: &str = "\
local f = function()
  local g = function(t) return t[0][0] end
  local b = {1}
  local r = g({ { b } })
  return r
end
print(f()[0])
";

#[test]
fn p2_ret_auto_no_fatal_banked_leak_compiled_wall() {
    assert_no_fatal_leaks("c3d_p2_ret", P2_RET, "1\n", 1);
    assert_refuses("c3d_p2_ret_compiled", "compiled", P2_RET, W_RET_PATHS);
}

const PR3_RET: &str = "\
local f = function()
  local b = {1}
  local r = ({ { b } })[0][0]
  return r
end
print(f()[0])
";

#[test]
fn pr3_ret_banked_leak_documented() {
    assert_no_fatal_leaks("c3d_pr3_ret", PR3_RET, "1\n", 1);
    assert_refuses("c3d_pr3_ret_compiled", "compiled", PR3_RET, W_RET_PATHS);
}
