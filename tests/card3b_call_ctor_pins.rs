//! Card 3b — the call-arg table-ctor lifecycle (`q10` / `q10d`) and
//! its two in-scope siblings, pinned on both lanes.
//!
//! Root cause (Recon #1–#5, measured at `515fece`): the walk layer
//! recorded the ctor-entry move only for `Stmt::LocalDecl`,
//! `Stmt::Assignment`, and `Stmt::IndexAssign` — never for
//! `Stmt::Expr` (`g({ b })`), `Stmt::Return` (`return { b }`), or
//! ctor entries riding inside call arguments
//! (`collect_entry_moves` never descended into `Expr::Call`). The
//! teardown plan therefore freed the `0x80` call-arg shell (whose
//! deep free reclaims the parked local) *and* still freed the local
//! at the function's exit — rc 134 `DOUBLE FREE` in BOTH lanes; the
//! return-position twin hit `load through a released row` the same
//! way; and the silent dedup in `collect_entry_moves` (recon #3)
//! left duplicate ctor moves (`{ b, b }`, `g({ b, b })`,
//! `g({ b }, { b })`) compiling in the compiled lane straight into a
//! double free.
//!
//! The fix (four pieces, one source of truth in the walk layer — the
//! own-solve only sees expanded instances, so the compiled lane has
//! no own-layer wall for this family):
//! 1. `collect_entry_moves` descends into call arguments and the
//!    plain wrappers, refuses duplicate moves with the standing
//!    one-receiving-binding law, and attributes each moved name to
//!    its innermost enclosing call (`call_arg_move_poisons`).
//! 2. `Stmt::Expr` / `Stmt::Print` / `Stmt::Return` wire the same
//!    collect → poison → move_poisons path the LocalDecl face
//!    already had.
//! 3. The lowerer nulls the moved locals right after a call's
//!    arguments are lowered and before the (inlined) callee body
//!    runs — the pre-call seam that keeps the (H1b) displacement
//!    keep from sparing a pointer whose exit free was just
//!    suppressed.
//! 4. `Fate::Escapes` now reads the NARROWED `fn_temp_escape_params`
//!    (genuine ownership transfer / escape: index-store into a
//!    container, outer assignment, return through an aliasing
//!    local) instead of the broad `fn_moved_params` — which stays
//!    100% intact for the boundary pins and the F7 walls. This kills
//!    the `q10d` leaks (`g(t) local u = { t }` / `local u = t` never
//!    freed the caller's temp arg) without touching the escaping
//!    faces (`carrier[1] = x`, `u[0] = t`, `return u`).
//!
//! Out of scope (banked as Card 3c): the return-channel composition
//! (`g(t) return t[0]` / `return t` / `return { t }` on `g({ b })`),
//! and the def-time `flags 0x00` freeze on param-sourced ctor
//! entries (the `E-ret-park` / `E-ret-alias` faces below still leak
//! their two allocations exactly as before — no UAF, no double
//! free; the pins assert the no-crash contract, not the leak).

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/card3b_verify")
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

/// Check-only compile in the given lane: Ok(()) or the refusal stderr.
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

fn assert_clean(run: &Run, want_stdout: &str) {
    assert!(run.ok, "the exe exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want_stdout, "stdout drifted");
}

/// No-crash contract: the run must not UAF / double-free (the exit is
/// clean or carries only the pre-existing, banked leak).
fn assert_no_fatal(run: &Run, want_stdout: &str) {
    assert!(run.ok, "the exe exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("DOUBLE FREE") && !run.stderr.contains("released row"),
        "FATAL: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want_stdout, "stdout drifted");
}

fn assert_refuses(name: &str, program: &str, needle: &str) {
    for lane in ["auto", "compiled"] {
        let err = compile_check(name, lane, program).unwrap_err();
        assert!(
            err.contains(needle),
            "{name}/{lane}: the refusal does not name its wall.\n\
             -- wanted --\n{needle}\n-- got --\n{err}"
        );
    }
}

// ---------------------------------------------------------------------
// q10 — the call-arg ctor double-free (was rc 134 in BOTH lanes)
// ---------------------------------------------------------------------

const Q10: &str = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  g({ b })
  return 0
end
print(f())
";

#[test]
fn q10_call_arg_ctor_runs_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("q10_auto", Q10).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10_compiled", Q10).expect("compiles"),
        "0\n",
    );
}

const Q10_LET_BOUND: &str = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  local x = g({ b })
  return x
end
print(f())
";

#[test]
fn q10_let_bound_call_arg_ctor_runs_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("q10_let_auto", Q10_LET_BOUND).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10_let_compiled", Q10_LET_BOUND).expect("compiles"),
        "0\n",
    );
}

// a second ctor entry / second arg receiving the same table is the
// one-receiving-binding law — the compiled lane used to double-free
const Q10_DUP_ARG: &str = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  g({ b, b })
  return 0
end
print(f())
";

#[test]
fn q10_duplicate_ctor_arg_refuses_both_lanes() {
    assert_refuses(
        "q10_dup_arg",
        Q10_DUP_ARG,
        "'b' is moved more than once — one table value has exactly one receiving binding",
    );
}

const Q10_DUP_TWO_ARGS: &str = "\
local f = function()
  local g = function(t, s) return 0 end
  local b = { {1} }
  g({ b }, { b })
  return 0
end
print(f())
";

#[test]
fn q10_duplicate_two_arg_ctor_refuses_both_lanes() {
    assert_refuses(
        "q10_dup_two_args",
        Q10_DUP_TWO_ARGS,
        "'b' is moved more than once — one table value has exactly one receiving binding",
    );
}

const DUP_LOCAL: &str = "\
local f = function()
  local b = { {1} }
  local u = { b, b }
  return 0
end
print(f())
";

#[test]
fn duplicate_local_ctor_entries_refuse_both_lanes() {
    assert_refuses(
        "q10_dup_local",
        DUP_LOCAL,
        "'b' is moved more than once — one table value has exactly one receiving binding",
    );
}

// a read of the moved local after the call refuses at compile time in
// BOTH lanes (the walk poison is the dual-lane authority)
const Q10_READ_AFTER: &str = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  g({ b })
  return b[0][0]
end
print(f())
";

#[test]
fn q10_read_after_call_arg_refuses_both_lanes() {
    assert_refuses("q10_read_after", Q10_READ_AFTER, "'b' may be moved here");
}

// ---------------------------------------------------------------------
// the nested / conditional faces
// ---------------------------------------------------------------------

const Q10_NESTED: &str = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  g({ { b } })
  return 0
end
print(f())
";

#[test]
fn q10_nested_ctor_arg_runs_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("q10_nested_auto", Q10_NESTED).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10_nested_compiled", Q10_NESTED).expect("compiles"),
        "0\n",
    );
}

const Q10_COND_TAKEN: &str = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  if true then g({ b }) end
  return 0
end
print(f())
";

const Q10_COND_DEAD: &str = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  if false then g({ b }) end
  return 0
end
print(f())
";

const Q10_COND_RUNTIME: &str = "\
local f = function()
  local h = function(c)
    local g = function(t) return 0 end
    local b = { {1} }
    if c then g({ b }) end
    return 0
  end
  return h(true) + h(false)
end
print(f())
";

#[test]
fn q10_conditional_call_args_run_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("q10_cond_true_auto", Q10_COND_TAKEN).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10_cond_true_compiled", Q10_COND_TAKEN).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_auto("q10_cond_dead_auto", Q10_COND_DEAD).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10_cond_dead_compiled", Q10_COND_DEAD).expect("compiles"),
        "0\n",
    );
    // the runtime branch joins null (taken) with b (not taken): the
    // exit free no-ops on the taken path and frees on the dead path
    assert_clean(
        &build_and_run_auto("q10_cond_rt_auto", Q10_COND_RUNTIME).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10_cond_rt_compiled", Q10_COND_RUNTIME).expect("compiles"),
        "0\n",
    );
}

// ---------------------------------------------------------------------
// Sibling 1 — `return { b }` (was `load through a released row`)
// ---------------------------------------------------------------------

const RET_CTOR: &str = "\
local f = function()
  local b = { {1} }
  return { b }
end
print(f()[0][0][0])
";

#[test]
fn return_ctor_runs_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("s1_ret_ctor_auto", RET_CTOR).expect("compiles"),
        "1\n",
    );
    assert_clean(
        &build_and_run_compiled("s1_ret_ctor_compiled", RET_CTOR).expect("compiles"),
        "1\n",
    );
}

// ---------------------------------------------------------------------
// q10d — the narrowed Escapes fate (was 1-2 allocs leaked in auto)
// ---------------------------------------------------------------------

const Q10D_PARK: &str = "\
local f = function()
  local g = function(t) local u = { t } return 0 end
  local b = { {1} }
  g({ b })
  return 0
end
print(f())
";

#[test]
fn q10d_local_park_runs_clean_auto_and_keeps_park_wall_compiled() {
    assert_clean(
        &build_and_run_auto("q10d_auto", Q10D_PARK).expect("compiles"),
        "0\n",
    );
    let err = compile_check("q10d_compiled", "compiled", Q10D_PARK).unwrap_err();
    assert!(
        err.contains("parks 't' into a record field"),
        "the compiled park wall must stay intact: {err}"
    );
}

const Q10D_LITERAL_ARG: &str = "\
local f = function()
  local g = function(t) local u = { t } return 0 end
  g({ {1} })
  return 0
end
print(f())
";

#[test]
fn q10d_literal_arg_runs_clean_auto_and_keeps_park_wall_compiled() {
    assert_clean(
        &build_and_run_auto("q10d_lit_auto", Q10D_LITERAL_ARG).expect("compiles"),
        "0\n",
    );
    let err = compile_check("q10d_lit_compiled", "compiled", Q10D_LITERAL_ARG).unwrap_err();
    assert!(
        err.contains("parks 't' into a record field"),
        "the compiled park wall must stay intact: {err}"
    );
}

// the bare-alias park never owned the arg: the leaking TEMP-ARG forms
// (`g({ {1} })`, `g({ b })`) are clean in BOTH lanes now (were 2 and 1
// allocs leaked); the bare-local form never made a temp shell
const Q10D_ALIAS_TEMP_LIT: &str = "\
local f = function()
  local g = function(t) local u = t return 0 end
  g({ {1} })
  return 0
end
print(f())
";

const Q10D_ALIAS_TEMP_LOCAL: &str = "\
local f = function()
  local g = function(t) local u = t return 0 end
  local b = { {1} }
  g({ b })
  return 0
end
print(f())
";

const Q10D_ALIAS_BARE: &str = "\
local f = function()
  local g = function(t) local u = t return 0 end
  local b = { {1} }
  g(b)
  return 0
end
print(f())
";

#[test]
fn q10d_bare_alias_runs_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("q10d_alias_lit_auto", Q10D_ALIAS_TEMP_LIT).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10d_alias_lit_compiled", Q10D_ALIAS_TEMP_LIT).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_auto("q10d_alias_local_auto", Q10D_ALIAS_TEMP_LOCAL).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10d_alias_local_compiled", Q10D_ALIAS_TEMP_LOCAL)
            .expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_auto("q10d_alias_bare_auto", Q10D_ALIAS_BARE).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10d_alias_bare_compiled", Q10D_ALIAS_BARE).expect("compiles"),
        "0\n",
    );
}

// the local stays non-owning (flags 0x00): the bare-local arg face
// keeps reading b after the call in auto
const Q10D_BARE_LOCAL_READ: &str = "\
local f = function()
  local g = function(t) local u = { t } return 0 end
  local b = { {1} }
  g(b)
  return b[0][0]
end
print(f())
";

#[test]
fn q10d_bare_local_read_after_runs_clean_auto_keeps_wall_compiled() {
    assert_clean(
        &build_and_run_auto("q10d_bare_read_auto", Q10D_BARE_LOCAL_READ).expect("compiles"),
        "1\n",
    );
    let err =
        compile_check("q10d_bare_read_compiled", "compiled", Q10D_BARE_LOCAL_READ).unwrap_err();
    assert!(
        err.contains("parks 't' into a record field"),
        "the compiled park wall must stay intact: {err}"
    );
}

// the owning-container faces KEEP their escape: the local 0x80
// index-store reclaims the arg (auto), the compiled lane keeps its
// slot-move wall
const Q10D_IDX_MATCH: &str = "\
local f = function()
  local g = function(t) local u = { {1} } u[0] = t return 0 end
  g({2})
  return 0
end
print(f())
";

#[test]
fn q10d_index_store_keeps_escape_auto_and_wall_compiled() {
    assert_clean(
        &build_and_run_auto("q10d_idx_auto", Q10D_IDX_MATCH).expect("compiles"),
        "0\n",
    );
    let err = compile_check("q10d_idx_compiled", "compiled", Q10D_IDX_MATCH).unwrap_err();
    assert!(
        err.contains("moves 't' into a table slot"),
        "the compiled slot-move wall must stay intact: {err}"
    );
}

// the return-escape faces: no UAF / no double-free in auto (the
// caller's temp arg survives; the 2-alloc leak is the banked
// def-time 0x00 freeze, unchanged by this card)
const Q10D_RET_PARK: &str = "\
local f = function()
  local g = function(t) local u = { t } return u end
  local r = g({ {1} })
  return r[0][0][0]
end
print(f())
";

const Q10D_RET_ALIAS: &str = "\
local f = function()
  local g = function(t) local u = t return u end
  local r = g({ {1} })
  return r[0][0]
end
print(f())
";

#[test]
fn q10d_return_escapes_keep_no_uaf() {
    let run = build_and_run_auto("q10d_ret_park_auto", Q10D_RET_PARK).expect("compiles");
    assert_no_fatal(&run, "1\n");
    let run = build_and_run_auto("q10d_ret_alias_auto", Q10D_RET_ALIAS).expect("compiles");
    assert_no_fatal(&run, "1\n");
    let run = build_and_run_compiled("q10d_ret_alias_compiled", Q10D_RET_ALIAS).expect("compiles");
    assert_no_fatal(&run, "1\n");
}

// ---------------------------------------------------------------------
// (H1b) — the callee mutation face and the pre-call nulling seam
// ---------------------------------------------------------------------

const H1B_MUTATION: &str = "\
local f = function()
  local g = function(t) t[0] = { {2} } return 0 end
  local b = { {1} }
  g({ b })
  return 0
end
print(f())
";

#[test]
fn h1b_callee_mutation_runs_clean_both_lanes() {
    // auto: the pre-call null makes the displacement keep pass NULL,
    // so the store frees the displaced row directly; compiled: the
    // walk poison suppresses the caller's second free
    assert_clean(
        &build_and_run_auto("h1b_auto", H1B_MUTATION).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("h1b_compiled", H1B_MUTATION).expect("compiles"),
        "0\n",
    );
}

const H1B_LOCAL: &str = "\
local f = function()
  local b = { {1} }
  local u = { b }
  u[0] = { {2} }
  return 0
end
print(f())
";

#[test]
fn h1b_local_keep_detach_stays_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("h1b_local_auto", H1B_LOCAL).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("h1b_local_compiled", H1B_LOCAL).expect("compiles"),
        "0\n",
    );
}

// ---------------------------------------------------------------------
// the borrower face: the keep machinery spares the borrowed row
// across the shell's teardown (was rc 134 DOUBLE FREE in both lanes)
// ---------------------------------------------------------------------

const BORROW_KEEP: &str = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  local r = b[0]
  g({ b })
  return r[0]
end
print(f())
";

#[test]
fn borrower_across_call_arg_ctor_runs_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("borrow_keep_auto", BORROW_KEEP).expect("compiles"),
        "1\n",
    );
    assert_clean(
        &build_and_run_compiled("borrow_keep_compiled", BORROW_KEEP).expect("compiles"),
        "1\n",
    );
}

// ---------------------------------------------------------------------
// print(g({ b })) — the same seam through the print statement
// (was rc 134 DOUBLE FREE in both lanes)
// ---------------------------------------------------------------------

const PRINT_CALL_ARG: &str = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  print(g({ b }))
  return 0
end
print(f())
";

#[test]
fn print_call_arg_ctor_runs_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("print_call_auto", PRINT_CALL_ARG).expect("compiles"),
        "0\n0\n",
    );
    assert_clean(
        &build_and_run_compiled("print_call_compiled", PRINT_CALL_ARG).expect("compiles"),
        "0\n0\n",
    );
}

// ---------------------------------------------------------------------
// the standing walls hold verbatim (B's compiled row-ownership wall,
// and the pre-existing scope law on the self-shadowing decl)
// ---------------------------------------------------------------------

#[test]
fn compiled_row_ownership_wall_holds() {
    let err = compile_check(
        "b_wall",
        "compiled",
        "\
local f = function()
  local g = function(t) return t[0][0] end
  local b = { {1} }
  g({ b })
  return 0
end
print(f())
",
    )
    .unwrap_err();
    assert!(
        err.contains("return paths disagree on row ownership"),
        "the standing wall must hold verbatim: {err}"
    );
}

#[test]
fn self_shadowing_decl_stays_scope_refused() {
    // `local b = g({ b })` reads the name being declared in the same
    // statement — alm's pre-existing scope law refuses the spelling;
    // the poison/null path cannot clobber the fresh binding because
    // the program never lowers (documented, not a Card 3b wall)
    for lane in ["auto", "compiled"] {
        let err = compile_check(
            "a_shadow",
            lane,
            "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  local b = g({ b })
  return b
end
print(f())
",
        )
        .unwrap_err();
        assert!(
            err.contains("reference to undeclared variable 'b'"),
            "the scope law must hold: {err}"
        );
    }
}

// ---------------------------------------------------------------------
// same-name-local isolation: g's own `b` and f's `b` are distinct
// bindings — the pre-call null inside g must not touch f's local, and
// the statement-end replay must not re-null (the call_arg_nulled
// save/restore around the inlined body)
// ---------------------------------------------------------------------

const NAMED_LOCAL_ISOLATION: &str = "\
local h = function(x) return 0 end
local f = function()
  local g = function(t)
    local b = { {2} }
    h({ b })
    return 0
  end
  local b = { {1} }
  g({ b })
  return 0
end
print(f())
";

#[test]
fn same_name_local_isolation_runs_clean_both_lanes() {
    assert_clean(
        &build_and_run_auto("q10_isolation_auto", NAMED_LOCAL_ISOLATION).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10_isolation_compiled", NAMED_LOCAL_ISOLATION).expect("compiles"),
        "0\n",
    );
}

// `return g({ b })` — the shell's temp fate rides the return-path
// planning (plan_return_exits → collect_temp_sites), the poison
// suppresses b's exit free, and the shell's teardown owns b's death
#[test]
fn return_call_arg_ctor_runs_clean_both_lanes() {
    let program = "\
local f = function()
  local g = function(t) return 0 end
  local b = { {1} }
  return g({ b })
end
print(f())
";
    assert_clean(
        &build_and_run_auto("q10_ret_call_auto", program).expect("compiles"),
        "0\n",
    );
    assert_clean(
        &build_and_run_compiled("q10_ret_call_compiled", program).expect("compiles"),
        "0\n",
    );
}
