//! Card F6b Stage 2a — the fat-closure dispatch pins (pins-first).
//!
//! Every pin drives the real driver (`alm_bin`) in `--compile=compiled`
//! and pins the observable the differential lane graded: a clean
//! compile + run with exact stdout and the atexit leak oracle silent,
//! or a clean compile-time refusal naming its wall.
//!
//! Clusters:
//! * W6 lift (positives) — divergent closure joins dispatch through
//!   the `{fn_ptr, env_ptr}` fat value: capture-free (null env word),
//!   null-vs-live env phi, divergent capture layouts, the while
//!   loop-carrier join, the overwritten-closure leak face, and the
//!   divergent choice exercised on both branches.
//! * W6 negatives — the multi-target signature law and the positional
//!   W1 union refuse cleanly.
//! * The walls that STAY — W10 computed cells and the W13 module
//!   boundary keep their refusals under the new type.

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f6b_fat_closure_pins")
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
    let err = compile_compiled(name, program).expect_err("the shape must refuse at compile time");
    assert!(
        err.contains(needle),
        "wrong refusal (wanted {needle:?}):\n{err}"
    );
}

// ------------------------------------------------------------------
// W6 lift — the divergent dispatch positives
// ------------------------------------------------------------------

/// Pin 1: two capture-free targets joined by an if/else — the fat
/// value's env word is null on both arms; the dispatch selects the
/// runtime target. `c` is true, so `f1` answers.
#[test]
fn f6b_w6_divergent_capture_free() {
    let run = build_and_run_compiled(
        "f6b_w6_capture_free",
        "\
local function f1(x) return x + 1 end
local function f2(x) return x * 2 end
local c = true
local f
if c then f = f1 else f = f2 end
print(f(5))
",
    )
    .expect("a divergent capture-free dispatch compiles");
    assert_clean(&run, "6\n");
}

/// Pin 2: the null-env vs live-env phi — one arm's target is
/// capture-free (null env word), the other captures `y` (a live env
/// word). Both branches run in one program.
#[test]
fn f6b_w6_phi_null_vs_live() {
    let run = build_and_run_compiled(
        "f6b_w6_phi_null_live",
        "\
local y = 10
local function fcf(x) return x + 1 end
local function fcap(x) return y end
local c = true
local f
if c then f = fcf else f = fcap end
print(f(5))
local g
if c then g = fcap else g = fcf end
print(g(5))
",
    )
    .expect("the null-env vs live-env phi dispatch compiles");
    assert_clean(&run, "6\n10\n");
}

/// Pin 3: divergent capture layouts — one target captures `a`, the
/// other `b` and `a`; both are dispatched (one per join) and every
/// env box drains exactly once.
#[test]
fn f6b_w6_divergent_two_captures() {
    let run = build_and_run_compiled(
        "f6b_w6_two_captures",
        "\
local a = 3
local b = 4
local function one() return a end
local function two() return b + a end
local c = true
local f
if c then f = one else f = two end
print(f())
c = false
local g
if c then g = one else g = two end
print(g())
",
    )
    .expect("divergent capture layouts dispatch");
    assert_clean(&run, "3\n7\n");
}

/// Pin 4: the while loop-carrier join — `f` is overwritten inside the
/// loop body, so the carrier phi joins the pre-header fat value with
/// the body's; the dispatch after the loop selects the survivor.
#[test]
fn f6b_w6_while_rebind_closure() {
    let run = build_and_run_compiled(
        "f6b_w6_while_rebind",
        "\
local function f1(x) return x + 1 end
local function f2(x) return x * 2 end
local f = f1
local n = 0
while n < 2 do
  n = n + 1
  f = f2
end
print(f(5))
",
    )
    .expect("the while-carried closure rebind dispatches");
    assert_clean(&run, "10\n");
}

/// Pin 5: the overwritten capturing closure local with an early
/// return — the displaced env reclaims on the overwriting path and
/// every surviving env drains exactly once (leak == 0).
#[test]
fn f6b_w6_early_return_overwritten_closure() {
    let run = build_and_run_compiled(
        "f6b_w6_early_return_overwrite",
        "\
local s = { n = 1 }
local inc = function()
  s.n = s.n + 1
  return s.n
end
local f = inc
f()
if s.n > 0 then
  f = function() return s.n end
  print(s.n)
  do return end
end
f()
print(s.n)
",
    )
    .expect("the overwritten closure local compiles");
    assert_clean(&run, "2\n");
}

/// Pin 6: the divergent choice — the SimA/SimB shape recast so the
/// choice rides root-level if/else joins (Ruling 3 stays ON in Stage
/// 2a: a compiled fn still cannot RETURN a closure), with both
/// targets dispatched and leak == 0.
#[test]
fn f6b_w6_divergent_return_choice() {
    let run = build_and_run_compiled(
        "f6b_w6_divergent_choice",
        "\
local function sim_a(x) return x + 1 end
local function sim_b(x) return x * 2 end
local c = true
local f
if c then f = sim_a else f = sim_b end
print(f(5))
if c then f = sim_b else f = sim_a end
print(f(5))
",
    )
    .expect("the divergent choice dispatches both targets");
    assert_clean(&run, "6\n10\n");
}

// ------------------------------------------------------------------
// W6 negatives — the multi-target laws refuse cleanly
// ------------------------------------------------------------------

/// Pin 7: divergent targets with mismatched return types refuse —
/// the uniform indirect dispatch binds ONE `<ret>`, and Integer vs
/// Boolean cannot meet.
#[test]
fn f6b_w6_divergent_sig_mismatch_refused() {
    assert_refuses(
        "f6b_w6_sig_mismatch",
        "\
local function ri(x) return x end
local function rb(x) return x > 0 end
local c = true
local f
if c then f = ri else f = rb end
print(f(5))
",
        "type conflict",
    );
}

/// Pin 8: the POSITIONAL W1 union — two targets whose stored
/// parameters carry different names at the same position: `stores_p`
/// stores its `p` (position 0), `stores_q` stores its `q` (also
/// position 0 — the names are swapped between the signatures). The
/// non-fresh table at position 0 refuses, and the companion positive
/// proves the POSITIONAL attribution: a non-fresh table at position 1
/// (stored by NEITHER target) compiles and runs clean — a name-keyed
/// union across targets would refuse it.
#[test]
fn f6b_w6_positional_w1_param_store_refused() {
    assert_refuses(
        "f6b_w6_positional_w1",
        "\
local a = { {1} }
local r = a[0]
local function stores_p(p, q) p[0] = {0, 7} end
local function stores_q(q, p) q[0] = {0, 7} end
local f = stores_p
local c = true
if c then f = stores_q end
f(a, {1})
print(r[0])
",
        "stores into its parameter",
    );
    let run = build_and_run_compiled(
        "f6b_w6_positional_w1_ok",
        "\
local a = { {1} }
local r = a[0]
local function stores_p(p, q) p[0] = {0, 7} end
local function stores_q(q, p) q[0] = {0, 7} end
local f = stores_p
local c = true
if c then f = stores_q end
f({{1}}, a)
print(r[0])
",
    )
    .expect("the unstored position takes the non-fresh table");
    assert_clean(&run, "1\n");
}

// ------------------------------------------------------------------
// The walls that STAY in Stage 2a
// ------------------------------------------------------------------

/// Pin 9: W10 holds — a closure value still enters only a record's
/// literal fields; computed cells carry scalars and tables.
#[test]
fn f6b_w10_computed_cell_stays_refused() {
    assert_refuses(
        "f6b_w10_computed_cell",
        "\
local t = { 0, 0 }
local f = function() return 1 end
t[0] = f
",
        "computed cells carry scalars and tables",
    );
}

/// Pin 10: W13 holds — a closure cannot cross the module boundary.
#[test]
fn f6b_w13_boundary_closure_stays_refused() {
    assert_refuses(
        "f6b_w13_boundary",
        "\
local f = function() return 1 end
local pkt = { cb = f }
return pkt
",
        "boundary",
    );
}

/// Pin 11: the LIVE-branch fn-literal rebind over an fn-home flow —
/// the join dispatches through the fat value (the witness spells the
/// pre-branch fn word), so the taken arm's fn answers (2) while the
/// sealed dead-arm semantics stay exact (the `fn_lexical_*` pins'
/// `1`s ride the same dispatch selecting the untaken arm's fn).
#[test]
fn f6b_w6_live_branch_rebind() {
    let run = build_and_run_compiled(
        "f6b_w6_live_branch_rebind",
        "\
local f = function() return 1 end
local c = true
if c then f = function() return 2 end end
print(f())
",
    )
    .expect("the live-branch fn-literal rebind dispatches");
    assert_clean(&run, "2\n");
}

/// Pin 12: the ELSE-only rebind with an EMPTY then arm — the join's
/// `home_old` witness must apply symmetrically to whichever arm's ty
/// is non-closure (here the then arm), so `if c then else f = fn2 end`
/// joins cleanly and the dispatch picks the runtime target. `c` is
/// false, so the else arm's fn2 answers; the `c = true` twin keeps
/// fn1. Both leak == 0.
#[test]
fn f6b_w6_else_only_rebind() {
    let run = build_and_run_compiled(
        "f6b_w6_else_only_rebind",
        "\
local f = function() return 1 end
local c = false
if c then else f = function() return 2 end end
print(f())
",
    )
    .expect("the else-only fn-literal rebind dispatches");
    assert_clean(&run, "2\n");
    let run = build_and_run_compiled(
        "f6b_w6_else_only_rebind_true",
        "\
local f = function() return 1 end
local c = true
if c then else f = function() return 2 end end
print(f())
",
    )
    .expect("the else-only rebind keeps fn1 on the taken then arm");
    assert_clean(&run, "1\n");
}

/// Pin 13: the CAPTURING fn-home on the untaken edge — the
/// pre-construct fn-home captures `x`, so its env face is non-empty;
/// the untaken edge (and the while pre-header) must mint the home's
/// env, not ride a null env word into the join's phi. The untaken
/// program answers 42 through the captured box and drains cleanly;
/// the taken twin answers 2; the while twin joins the same way.
#[test]
fn f6b_w6_capturing_fn_home_untaken_branch() {
    let run = build_and_run_compiled(
        "f6b_w6_capturing_fn_home",
        "\
local x = 42
local f = function() return x end
local c = false
if c then f = function() return 2 end end
print(f())
",
    )
    .expect("the capturing fn-home joins on the untaken edge");
    assert_clean(&run, "42\n");
    let run = build_and_run_compiled(
        "f6b_w6_capturing_fn_home_taken",
        "\
local x = 42
local f = function() return x end
local c = true
if c then f = function() return 2 end end
print(f())
",
    )
    .expect("the taken edge still rebinds to the literal");
    assert_clean(&run, "2\n");
    let run = build_and_run_compiled(
        "f6b_w6_capturing_fn_home_while",
        "\
local x = 42
local f = function() return x end
local run = false
while run do f = function() return 2 end end
print(f())
",
    )
    .expect("the while pre-header joins the capturing fn-home");
    assert_clean(&run, "42\n");
}

/// Pin 14: the shadowed fn-home isolation — an inner `local f` (its
/// own fn home, its own divergent rebind) must not bleed into the
/// outer `f`'s `original_homes`/`divergent_flow_tys` entries, and the
/// outer fn home survives the inner block unchanged. The inner join
/// answers 20; the outer fn home answers 1 after the block.
#[test]
fn f6b_w6_shadowed_fn_home_isolation() {
    let run = build_and_run_compiled(
        "f6b_w6_shadowed_fn_home",
        "\
local f = function() return 1 end
do
  local f = function() return 10 end
  local c = true
  if c then f = function() return 20 end end
  print(f())
end
print(f())
",
    )
    .expect("the shadowed fn home stays isolated from the outer one");
    assert_clean(&run, "20\n1\n");
}

// ------------------------------------------------------------------
// Card F6b Stage 2b — the Ruling 4 / Ruling 3 lifts (pins-first)
// ------------------------------------------------------------------

/// Pin 15 (R4 positive): a compiled fn creates and calls an inner
/// CAPTURE-FREE closure — once directly, once through a divergent
/// if/else fat join whose other arm is a second inner literal. Both
/// calls dispatch through the inner bodies and leak == 0.
#[test]
fn f6b_r4_inner_capture_free_in_compiled_fn() {
    let run = build_and_run_compiled(
        "f6b_r4_inner_capture_free",
        "\
local function outer(n)
  local g = function(x) return x + 1 end
  local h
  if n > 0 then h = g else h = function(x) return x * 2 end end
  return h(n)
end
print(outer(5))
print(outer(-3))
",
    )
    .expect("inner capture-free closures compile and dispatch");
    assert_clean(&run, "6\n-6\n");
}

/// Pin 16 (R4 positive): a compiled fn creates and calls an inner
/// closure CAPTURING a local table and a local scalar (the factory
/// shape), and the cap_do_shadow shape — a factory parameter captured
/// while the caller's do block shadows the name — answers through
/// the caller's own row untouched. The creation-site env mint drains
/// exactly once (leak == 0).
#[test]
fn f6b_r4_inner_capturing_in_compiled_fn() {
    let run = build_and_run_compiled(
        "f6b_r4_inner_capturing",
        "\
local function factory()
  local t = {10}
  local scalar = 7
  local g = function() return t[0] + scalar end
  print(g())
end
factory()
",
    )
    .expect("the capturing inner closure compiles and answers");
    assert_clean(&run, "17\n");
    let run = build_and_run_compiled(
        "f6b_r4_inner_capturing_shadow",
        "\
local function factory(p)
  local g = function() return p[0] end
  print(g())
end
do
  local p = {999}
  factory({10})
  print(p[0])
end
",
    )
    .expect("the shadowed capture resolves by binding identity");
    assert_clean(&run, "10\n999\n");
}

/// Pin 17 (R4 positive): the cap_do_nested shape — the inner closure
/// created inside a NESTED do block of the compiled fn — plus a true
/// two-level closure nesting whose inner level captures the outer
/// level's own scalar. Both answer through their creation frames and
/// leak == 0.
#[test]
fn f6b_r4_nested_inner_closure_in_compiled_fn() {
    let run = build_and_run_compiled(
        "f6b_r4_nested_do",
        "\
local function factory(p)
  do
    local g = function() return p[0] end
    print(g())
  end
end
do
  factory({10})
end
print(\"done\")
",
    )
    .expect("the do-nested inner closure compiles and answers");
    assert_clean(&run, "10\ndone\n");
    let run = build_and_run_compiled(
        "f6b_r4_nested_two_level",
        "\
local function factory(p)
  local g = function()
    local q = p[0]
    local h = function() return q + 1 end
    return h()
  end
  print(g())
end
factory({10})
",
    )
    .expect("the two-level nested inner closure compiles and answers");
    assert_clean(&run, "11\n");
}

/// Pin 18 (R3 positive): a compiled fn returns a CAPTURE-FREE
/// closure — mono (`mk` returns the root fn home `f`) and divergent
/// (`Choose` returns one of its closure parameters through an
/// if/else, joining the {SimA, SimB} set). The single ptr return
/// carries the fn word; the caller pairs it with a null env. Both
/// branches dispatch (6, 10) and leak == 0.
#[test]
fn f6b_r3_compiled_returns_capture_free_closure() {
    let run = build_and_run_compiled(
        "f6b_r3_mono_return",
        "\
local f = function() return 1 end
local function mk()
  return f
end
local g = mk()
print(g())
",
    )
    .expect("the mono capture-free closure return compiles");
    assert_clean(&run, "1\n");
    let run = build_and_run_compiled(
        "f6b_r3_divergent_return",
        "\
local function SimA(x) return x + 1 end
local function SimB(x) return x * 2 end
local function Choose(c, a, b)
  if c then
    return a
  else
    return b
  end
end
local h1 = Choose(true, SimA, SimB)
local h2 = Choose(false, SimA, SimB)
print(h1(5))
print(h2(5))
",
    )
    .expect("the divergent capture-free closure return compiles");
    assert_clean(&run, "6\n10\n");
}

/// Pin 19 (R3 negative — the F7 boundary): a compiled fn returning a
/// closure that CAPTURES a frame local stays refused with the Ruling
/// 3 wording — the callee's env housing cannot cross the frame.
#[test]
fn f6b_r3_compiled_returns_capturing_closure_stays_refused() {
    assert_refuses(
        "f6b_r3_capturing_return",
        "\
local function mk()
  local x = 42
  local g = function() return x end
  return g
end
local g = mk()
print(g())
",
        "returns a closure",
    );
}

/// Pin 20 (R4 negative — the walls that STAY): inner closures inside
/// compiled fns still hit R6 (a same-frame borrow of a row, a nested
/// closure returning it — the W7 keep lift exposed the env-borrowed
/// return wall beneath) and G' (a binding captured by two or more
/// compiled fns — here two inner closures of one compiled fn). Both
/// refuse with their own wall wordings.
#[test]
fn f6b_r4_inner_closure_r6_and_gprime_stay_refused() {
    assert_refuses(
        "f6b_r4_inner_w7",
        "\
local function outer(t)
  local b = t[0]
  local g = function() return b end
  t[0] = {9}
  print(g()[0])
end
outer({{1}})
",
        "is an env-borrowed table",
    );
    assert_refuses(
        "f6b_r4_inner_gprime",
        "\
local function outer()
  local x = {1}
  local g1 = function() return x[0] end
  local g2 = function() return x[0] + 1 end
  return g1() + g2()
end
print(outer())
",
        "shared by 2 compiled fns",
    );
}

/// Pin 21 (the R3 fn-word ABI's soundness): a `Choose` result (the
/// capture-free {SimA, SimB} set) joined in an if/else with a
/// CAPTURING closure. The joined env word must be NULL on the
/// Choose-derived edge — a fn word riding the env phi would be
/// `alm_tbl_free`d by the join's env drain (the capturing arm's env
/// folds onto the merge phi) and fatal on the taken branch. Both
/// branches answer through their own fns, leak == 0, no fatal.
#[test]
fn f6b_r3_returned_closure_joined_with_capturing_no_ub() {
    let run = build_and_run_compiled(
        "f6b_r3_join_choose_branch",
        "\
local y = 42
local function SimA(x) return x + 1 end
local function SimB(x) return x * 2 end
local function Choose(c, a, b)
  if c then return a else return b end
end
local f_cap = function(_x) return y end
local c = true
local h
if c then h = Choose(true, SimA, SimB) else h = f_cap end
print(h(5))
",
    )
    .expect("the R3 set joins with a capturing closure without UB");
    assert_clean(&run, "6\n");
    let run = build_and_run_compiled(
        "f6b_r3_join_capturing_branch",
        "\
local y = 42
local function SimA(x) return x + 1 end
local function SimB(x) return x * 2 end
local function Choose(c, a, b)
  if c then return a else return b end
end
local f_cap = function(_x) return y end
local c = false
local h
if c then h = Choose(true, SimA, SimB) else h = f_cap end
print(h(5))
",
    )
    .expect("the capturing arm answers through its own env");
    assert_clean(&run, "42\n");
}

/// Pin 22 (the R3 arg ABI hardening): a `ClosureSet` containing a
/// CAPTURING closure passed as an argument to a compiled fn refuses
/// cleanly at compile time — the same F7 diagnostic as a mono
/// capturing closure argument. (The set forms at a root-level
/// value-flow join, which no compiled return guard sees; the arg
/// wall is the only thing standing between the capturing target and
/// a null env word inside the callee's frame.)
#[test]
fn f6b_r3_capturing_closure_set_arg_refused() {
    assert_refuses(
        "f6b_r3_capturing_set_arg",
        "\
local y = 42
local function SimA(x) return x + 1 end
local f_cap = function(_x) return y end
local c = true
local h
if c then h = SimA else h = f_cap end
local function Drive(f, n) return f(n) end
print(Drive(h, 5))
",
        "closure argument captures state",
    );
}
