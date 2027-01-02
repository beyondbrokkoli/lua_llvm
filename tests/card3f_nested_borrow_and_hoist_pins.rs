//! Card 3f — nested call-result borrows (`SlotPath` ret effects) and the
//! g-before-h fn hoist.
//!
//! Track A (this commit): a callee returning a nested row (`t[0][0]`,
//! `t.a.b`, `t[i][0]`, or a forwarded `h(t[0])`) summarizes as a
//! param-relative *path*, so the caller's `local r = g(a)` is a real
//! borrower and a later overwrite of `a` keeps the row `r` points at.
//! Mismatched return paths still join to `Unknown` (the pre-card floor).
//! The compiled lane's walls do not move: every multi-hop read keeps its
//! verbatim refusal there (`ret_origin` is untouched).

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/card3f_verify")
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
/// (the compiled lane refuses — pinned separately).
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

/// The own-lane plan as `alm --dump-own` prints it (the compile must
/// succeed in the auto lane).
fn dump_own(name: &str, program: &str) -> String {
    let src = write_case(name, program);
    let out = Command::new(alm_bin())
        .args(["--compile=auto", "--dump-own"])
        .arg(&src)
        .output()
        .expect("spawn alm");
    assert!(
        out.status.success(),
        "{name}: --dump-own failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

const W_RET_PATHS: &str = "return paths disagree on row ownership";
const W_EXPANSION_H: &str = "'h' is not an expansion — a call through a value needs a closure";

// ---------------------------------------------------------------------
// The headline: the callee returns a 2-hop row and the caller overwrites
// the housing slot afterwards. `r` is a real borrower (its path is
// `t/0/0`), so the store's displace-keeps name it.
// ---------------------------------------------------------------------

const P2_OVERWRITE: &str = "\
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
fn c3f_p2_overwrite_plan_names_the_borrower() {
    let dump = dump_own("c3f_p2_overwrite_dump", P2_OVERWRITE);
    assert!(
        dump.contains("ret borrow-of-param 0 lanes [int 0, int 0]"),
        "the callee's ret effect is not the 2-hop path:\n{dump}"
    );
    assert!(
        dump.contains("@line 6 keep bind(r, 1, 0) name"),
        "the overwrite's displace-keeps do not name `r`:\n{dump}"
    );
}

// ---------------------------------------------------------------------
// The call-side composition: inside `g` the result of `h(t[0])` keeps
// the root `t` with the path [0, 0], so `g` itself summarizes as a path.
// ---------------------------------------------------------------------

const FWD2_OVERWRITE: &str = "\
local f = function()
  local h = function(u)
    return u[0]
  end
  local g = function(t)
    return h(t[0])
  end
  local b = {1}
  local a = { { b } }
  local r = g(a)
  a[0] = { { 2 } }
  return r[0]
end
print(f())
";

#[test]
fn c3f_fwd2_arg_nested_overwrite_auto_clean() {
    assert_clean_auto("c3f_fwd2_overwrite", FWD2_OVERWRITE, "1\n");
    assert_refuses(
        "c3f_fwd2_overwrite_compiled",
        "compiled",
        FWD2_OVERWRITE,
        W_EXPANSION_H,
    );
}

// ---------------------------------------------------------------------
// Key kinds ride the path vocabulary: dot-field hops and a dynamic key.
// ---------------------------------------------------------------------

const FIELD_OVERWRITE: &str = "\
local f = function()
  local g = function(t) return t.a.b end
  local b = {1}
  local a = { a = { b = b } }
  local r = g(a)
  a.a = { b = { 2 } }
  return r[0]
end
print(f())
";

#[test]
fn c3f_field_path_overwrite_auto_clean() {
    assert_clean_auto("c3f_field_overwrite", FIELD_OVERWRITE, "1\n");
    assert_refuses(
        "c3f_field_overwrite_compiled",
        "compiled",
        FIELD_OVERWRITE,
        W_RET_PATHS,
    );
}

const DYN_OVERWRITE: &str = "\
local f = function()
  local g = function(t, i) return t[i][0] end
  local b = {1}
  local a = { { b } }
  local r = g(a, 0)
  a[0] = { { 2 } }
  return r[0]
end
print(f())
";

#[test]
fn c3f_dyn_key_path_overwrite_auto_clean() {
    assert_clean_auto("c3f_dyn_overwrite", DYN_OVERWRITE, "1\n");
    assert_refuses(
        "c3f_dyn_overwrite_compiled",
        "compiled",
        DYN_OVERWRITE,
        W_RET_PATHS,
    );
}

// ---------------------------------------------------------------------
// The floor is unchanged: two return arms with different paths join to
// `Unknown` exactly as before (no path is invented).
// ---------------------------------------------------------------------

const MISMATCHED_PATHS: &str = "\
local g = function(t, c)
  if c then
    return t[0][0]
  else
    return t[1][0]
  end
end
local b = {1}
local d = {2}
local a = { { b }, { d } }
print(g(a, true)[0])
print(g(a, false)[0])
";

#[test]
fn c3f_mismatched_paths_stay_unknown() {
    assert_clean_auto("c3f_mismatched_paths", MISMATCHED_PATHS, "1\n2\n");
    let dump = dump_own("c3f_mismatched_paths_dump", MISMATCHED_PATHS);
    assert!(
        dump.contains("ret unknown"),
        "mismatched paths must join to Unknown:\n{dump}"
    );
    assert!(
        !dump.contains("ret borrow-of-param"),
        "no path may be invented across disagreeing arms:\n{dump}"
    );
}

// ---------------------------------------------------------------------
// A root-level 2-hop borrower keeps its housing: the additive path source
// must satisfy the RootExit suppression hop by hop (a per-hop `Slot` that
// is live is not vetoed by the path it roots). Pre-fix the path source hit
// the match's catch-all and the row was freed under its housing (rc 134).
// ---------------------------------------------------------------------

const ROOT_TWO_HOP: &str = "\
local a = { { {1} } }
local s = a[0][0]
print(s[0])
";

#[test]
fn c3f_root_two_hop_borrower_stays_housed() {
    assert_clean_auto("c3f_root_two_hop", ROOT_TWO_HOP, "1\n");
    let dump = dump_own("c3f_root_two_hop_dump", ROOT_TWO_HOP);
    assert!(
        dump.contains(
            "bind(s, 0, 0) borrowed [slot ctor@line 1 lane int 0, \
             slot-path ctor@line 1 lanes [int 0, int 0]]"
        ),
        "the root borrower's state must list both the hop and the path:\n{dump}"
    );
}
