//! Card P2d's pins (Arc 2 — the final corpus `exe: leak` `1 → 0`): a
//! closure-ESCAPED borrower's kept row had no death left anywhere — the
//! env-mounted view's death is suppressed at registration
//! (`env_origin`) and dropped again at a Closure-typed return (the
//! closure-escape guard), the borrower box's `contains_tables = 0`
//! skips the env teardown's lane walk, and the row leaks exactly once
//! at exit (the catalogued `pd_slot_box_escape` residual). The fix
//! defers the borrower box's content row to a `detached_cell_frees`
//! set and emits `alm_tbl_free_detached` over it (descending RegId —
//! an inner housed row no-ops while its detached housing is still
//! alive) just BEFORE the housings and envs free at the program's
//! exit: the runtime's detached contract frees a detached row exactly
//! once and silently skips a still-housed one.

mod common;

/// Card P2d's runtime witness: builds the source standalone and runs
/// the exe. Every pin asserts the build succeeded, rc 0, exact stdout,
/// the leak census at an EXACT count (0 for all eight — the whole
/// point of the card), and no fatal.
fn p2d_run(name: &str, source: &str) -> (bool, String, i32, String, String, u32) {
    let dir = std::env::temp_dir().join(format!("alm_p2d_{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("{name}.lua"));
    std::fs::write(&src, source).unwrap();
    let built = std::process::Command::new(common::alm_bin_beside_tests())
        .arg("--exe")
        .arg("-o")
        .arg(dir.join("pin.bin"))
        .arg(&src)
        .output()
        .expect("the alm binary runs");
    let build_ok = built.status.success();
    let build_stderr = String::from_utf8_lossy(&built.stderr).to_string();
    if !build_ok {
        return (false, build_stderr, -1, String::new(), String::new(), 0);
    }
    let run = std::process::Command::new(dir.join("pin.bin"))
        .output()
        .expect("the exe runs");
    let stderr = String::from_utf8_lossy(&run.stderr).to_string();
    (
        true,
        build_stderr,
        run.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&run.stdout).to_string(),
        stderr.clone(),
        leak_of(&stderr),
    )
}

/// The green-path assertion: the build succeeds, the run is rc 0, the
/// stdout is exact, the leak census is EXACTLY `want_leak` (0 on every
/// Card P2d pin — the residual must be gone, not shrunk), and no
/// fatal fired.
fn p2d_assert_green(name: &str, source: &str, want_stdout: &str, want_leak: u32) {
    let (build_ok, build_err, code, stdout, stderr, leak) = p2d_run(name, source);
    assert!(
        build_ok,
        "{name}: the build must succeed (no solver ICE): {build_err}"
    );
    assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
    assert_eq!(stdout, want_stdout, "{name}: stdout {stdout:?}");
    assert_eq!(leak, want_leak, "{name}: leak {leak}: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{name}: fatal: {stderr}");
}

/// The exit census's leak count (the `alm leak error: N allocation(s)`
/// line the atexit hook prints; 0 when the line is absent).
fn leak_of(stderr: &str) -> u32 {
    stderr
        .lines()
        .find_map(|l| {
            let rest = l.strip_prefix("alm leak error: ")?;
            rest.split_whitespace().next()?.parse().ok()
        })
        .unwrap_or(0)
}

/// The pins 1-4 and 7 shared prefix: `mk` returns `{ {1} }`, `m2`
/// aliases it, and `h` owns `t = m2()`, borrows `r = t[0]`, and
/// returns the escaped `g` — the exact `pd_slot_box_escape` family
/// shape whose kept row dies with the borrower box's teardown.
const P2D_H: &str = "local function mk() return { {1} } end\nlocal m2 = mk\nlocal function h()\n  local t = m2()\n  local r = t[0]\n";

/// Card P2d pin 1 (the corpus case verbatim): the store sits in h's
/// body, the escaped `g` only READS. Pre-fix the detached-kept {1}
/// row's death is dropped twice (env-mounted registration + the
/// Closure-return escape guard) and the row leaks at exit (leak 1 —
/// the catalogued residual). Post-fix the deferred detached free
/// reclaims it exactly once: stdout "1\n1\n", leak ZERO.
#[test]
fn p2d_slot_box_escape_zero_leak() {
    p2d_assert_green(
        "p2d_slot_box_escape_zero_leak",
        &format!(
            "{P2D_H}  local g = function() print(r[0]) end\n  t[0] = {{9}}\n  return g\nend\nlocal g = h()\ng()\ng()\n"
        ),
        "1\n1\n",
        0,
    );
}

/// Card P2d pin 2 (the P3c pin-1 shape): the store sits INSIDE the
/// escaped g's body, executed per call. Same residual — the kept rows
/// (one per store) die with no death left. Post-fix the deferred
/// detached free reclaims the box's current occupant exactly once:
/// stdout "1\n1\n", leak ZERO.
#[test]
fn p2d_p3c_escape_mutate_twice_zero_leak() {
    p2d_assert_green(
        "p2d_p3c_escape_mutate_twice_zero_leak",
        &format!(
            "{P2D_H}  local g = function()\n    t[0] = {{9}}\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ng()\ng()\n"
        ),
        "1\n1\n",
        0,
    );
}

/// Card P2d pin 3 (the control): the cond store NEVER executes, so
/// the row stays HOUSED in t's slot — the deferred detached free must
/// NO-OP on the still-housed row (the runtime's detached==0 skip) and
/// the housing chain (box_t → t → row) reclaims it at the env
/// teardown. Green at baseline already; the pin guards the deferred
/// emission against turning the control into a double free.
#[test]
fn p2d_escape_cond_false_only_zero_leak() {
    p2d_assert_green(
        "p2d_escape_cond_false_only_zero_leak",
        &format!(
            "{P2D_H}  local g = function(c)\n    if c then\n      t[0] = {{9}}\n    end\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ng(false)\ng(false)\n"
        ),
        "1\n1\n",
        0,
    );
}

/// Card P2d pin 4: the cond store taken between clean reads —
/// g(false), then g(true) twice. The first taken store detaches the
/// {1} row under the escaped borrower (leak 1 pre-fix); the second
/// taken store displaces the {9} row with the keep riding r's box
/// content (still the {1} row), so the {9} row frees outright and the
/// {1} row remains the escaped residual. Post-fix the deferred
/// detached free reclaims it: stdout "1\n1\n1\n", leak ZERO.
#[test]
fn p2d_escape_cond_false_then_true_twice_zero_leak() {
    p2d_assert_green(
        "p2d_escape_cond_false_then_true_twice_zero_leak",
        &format!(
            "{P2D_H}  local g = function(c)\n    if c then\n      t[0] = {{9}}\n    end\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ng(false)\ng(true)\ng(true)\n"
        ),
        "1\n1\n1\n",
        0,
    );
}

/// Card P2d pin 5 (the root-housing control): `t` lives at ROOT and
/// the escaped g captures both it and r; the cond store never
/// executes. The row stays housed in root's t — the root-housing
/// chain frees it after the env teardown, and the deferred detached
/// free must NO-OP on the still-housed row (never a poison crash, no
/// double free). Green at baseline already.
#[test]
fn p2d_outer_root_t_cond_false_no_poison_crash() {
    p2d_assert_green(
        "p2d_outer_root_t_cond_false_no_poison_crash",
        "local t = { {1} }\nlocal function h()\n  local r = t[0]\n  local g = function(c)\n    if c then\n      t[0] = {9}\n    end\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ng(false)\ng(false)\n",
        "1\n1\n",
        0,
    );
}

/// Card P2d pin 6 (the nested-housing order test): `t = { { {1} } }`,
/// `r1 = t[0]` (the middle table), `r2 = r1[0]` (the inner row), the
/// store `t[0] = { {9} }` detaches r1's middle table while r2's inner
/// row stays HOUSED inside it. The deferred frees must run in
/// DESCENDING RegId order — r2's box first (its inner row is
/// still-housed inside the alive middle: the detached free no-ops),
/// then r1's box (the detached middle frees, its sweep takes the
/// inner row down with it) — the reverse order would free the middle
/// first and drive r2's emission into the freed inner row's
/// FREE_POISON_ESIZE header (rc 134). Post-fix: stdout "1\n1\n1\n1\n",
/// leak ZERO (pre-fix both the middle and the inner row leak).
#[test]
fn p2d_nested_escaped_borrowers_reverse_order() {
    p2d_assert_green(
        "p2d_nested_escaped_borrowers_reverse_order",
        "local function h()\n  local t = { { {1} } }\n  local r1 = t[0]\n  local r2 = r1[0]\n  local g = function()\n    print(r1[0][0])\n    print(r2[0])\n  end\n  t[0] = { {9} }\n  return g\nend\nlocal g = h()\ng()\ng()\n",
        "1\n1\n1\n1\n",
        0,
    );
}

/// Card P2d pin 7 (independent escapes per call): two SEPARATE h()
/// calls mint two independent t/r/g families — two escaped envs, two
/// borrower boxes, two kept rows. Each box's deferred detached free
/// must fire exactly once (per-box, not per-name): stdout "1\n1\n1\n",
/// leak ZERO (pre-fix leak 2 — one residual row per call).
#[test]
fn p2d_two_escaped_closures_from_two_calls_zero_leak() {
    p2d_assert_green(
        "p2d_two_escaped_closures_from_two_calls_zero_leak",
        &format!(
            "{P2D_H}  local g = function() print(r[0]) end\n  t[0] = {{9}}\n  return g\nend\nlocal g1 = h()\nlocal g2 = h()\ng1()\ng2()\ng1()\n"
        ),
        "1\n1\n1\n",
        0,
    );
}

/// Card P2d pin 8 (the end-to-end composition): the exact Card P3d
/// pin-1 face (`ROOT -> other -> g -> inner` with the captured
/// borrower `r` and other's sibling `t = { {77} }`). Card P3c's
/// env-provenance views, Card P3d's direct-parent ancestor climb, and
/// Card P2d's deferred detached free must compose: the store's keep
/// derives through the climb, the reads are exact, and the escaped
/// row's death finally fires — stdout "1\n9\n77\n", leak ZERO
/// (pre-fix leak 1 — the same residual one frame deeper).
#[test]
fn p2d_p3d_chain_other_g_inner_zero_leak() {
    p2d_assert_green(
        "p2d_p3d_chain_other_g_inner_zero_leak",
        "local function make()\n  local t = { {1} }\n  local r = t[0]\n  local g = function()\n    local function inner()\n      t[0] = {9}\n    end\n    inner()\n    print(r[0])\n    print(t[0][0])\n  end\n  return g\nend\nlocal function other(cb)\n  local t = { {77} }\n  cb()\n  print(t[0][0])\nend\nlocal g = make()\nother(g)\n",
        "1\n9\n77\n",
        0,
    );
}
