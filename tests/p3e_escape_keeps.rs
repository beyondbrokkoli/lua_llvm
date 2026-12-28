//! Card P3e's pins (escape-direction displace keeps + the ptr-deduped
//! scoped teardown): the `p2d_3` live UAF class — a root (or outer)
//! store displaces a row an ESCAPED closure's env face still borrows,
//! and the pre-P3e derivation plans no keep because the borrower is
//! not in the storing frame's scope. The row was reclaimed outright at
//! the store and the escaped `g` presence-tested a released row
//! (`alm fatal: presence test on a released row`, rc 134).
//!
//! The fix derives an `KeepShape::EnvFace` keep at the STORING frame's
//! store from the closure value's propagated capture faces (the mirror
//! image of Card P3d's ancestor climb), lowers it through the env's
//! str-key face read, and drains the deferred borrower-box deaths with
//! a runtime pointer-dedup cascade — two expansions' boxes over ONE row
//! free it exactly once (`FREE_POISON_ESIZE` never fires), while two
//! DISTINCT rows each free. Every pin asserts rc 0, the exact stdout,
//! no fatal, and leak 0.

/// Card P3e's runtime witness: builds the source standalone and runs
/// the exe. Scratch lives only in the workspace's `.alm_fast/tmp`
/// (the disk law) and is removed before the helper returns.
fn p3e_run(name: &str, source: &str) -> (bool, String, i32, String, String) {
    let dir =
        std::path::Path::new("/home/halim/workspace/.alm_fast/tmp").join(format!("p3e_{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("{name}.lua"));
    std::fs::write(&src, source).unwrap();
    let built = std::process::Command::new(alm_bin_beside_tests())
        .arg("--exe")
        .arg("-o")
        .arg(dir.join("pin.bin"))
        .arg(&src)
        .output()
        .expect("the alm binary runs");
    let build_ok = built.status.success();
    let build_stderr = String::from_utf8_lossy(&built.stderr).to_string();
    let verdict = if build_ok {
        let run = std::process::Command::new(dir.join("pin.bin"))
            .output()
            .expect("the exe runs");
        (
            true,
            build_stderr,
            run.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&run.stdout).to_string(),
            String::from_utf8_lossy(&run.stderr).to_string(),
        )
    } else {
        (false, build_stderr, -1, String::new(), String::new())
    };
    let _ = std::fs::remove_dir_all(&dir);
    verdict
}

/// Whatever cargo built beside the test executable (the standalone
/// twin of `common::alm_bin_beside_tests` — this file carries its own
/// helper by design).
fn alm_bin_beside_tests() -> std::path::PathBuf {
    std::env::current_exe()
        .unwrap()
        .parent()
        .and_then(|p| p.parent())
        .map(|p| p.join("alm"))
        .expect("no alm binary in the test executable's profile dir")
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

/// The green-path assertion: the build succeeds, the run is rc 0, the
/// stdout is exact, the exit census is leak 0, and no fatal fired.
fn p3e_assert_green(name: &str, source: &str, want_stdout: &str) {
    let (build_ok, build_err, code, stdout, stderr) = p3e_run(name, source);
    assert!(
        build_ok,
        "{name}: the build must succeed (no solver ICE): {build_err}"
    );
    assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
    assert_eq!(stdout, want_stdout, "{name}: stdout {stdout:?}");
    assert_eq!(
        leak_of(&stderr),
        0,
        "{name}: the escape-face teardown leaks nothing: {stderr}"
    );
    assert!(!stderr.contains("alm fatal:"), "{name}: fatal: {stderr}");
}

/// The pack's `p2d_3` face verbatim: the root store displaces the row
/// the escaped `g`'s env face borrows; both `g()` calls must read the
/// kept row and the root exit must reclaim it exactly once.
const P3E_ROOT: &str = "local t = { {1} }\n\
local function h()\n\
  local r = t[0]\n\
  local g = function() print(r[0]) end\n\
  return g\n\
end\n\
local g = h()\n\
t[0] = {9}\n\
g()\n\
g()\n";

/// Pin 2's shared prefix: TWO root-level `h()` expansions — the
/// one-row-one-owner law does not fire across separate expansions, so
/// two independent borrower boxes alias the SAME `{1}` row.
const P3E_H: &str = "local t = { {1} }\n\
local function h()\n\
  local r = t[0]\n\
  local g = function() print(r[0]) end\n\
  return g\n\
end\n";

/// Pin 1: the pack's exact `p2d_3` spelling (the root overwrite of an
/// escaped borrower's row).
#[test]
fn p3e_root_overwrite_escaped_borrower() {
    p3e_assert_green("p3e_root_overwrite_escaped_borrower", P3E_ROOT, "1\n1\n");
}

/// Pin 2: two `h()` expansions mint two borrower boxes over the SAME
/// `{1}` row; the root store keeps it through BOTH env-face keeps and
/// the exit drain's pointer-dedup cascade frees it exactly once (a
/// plain pair of detached frees would drive the second emission into
/// the freed row's `FREE_POISON_ESIZE` header, rc 134).
#[test]
fn p3e_variant_a_two_h_calls_same_row_ptr_dedup() {
    let src = format!("{P3E_H}local g1 = h()\nlocal g2 = h()\nt[0] = {{9}}\ng1()\ng2()\n");
    p3e_assert_green(
        "p3e_variant_a_two_h_calls_same_row_ptr_dedup",
        &src,
        "1\n1\n",
    );
}

/// Pin 3: the two expansions capture DISTINCT rows (`{1}` then `{2}`);
/// the pointer-dedup must skip only TRUE aliases — both detached rows
/// free exactly once at the exit and both reads print their own row.
#[test]
fn p3e_variant_a_two_h_calls_distinct_rows() {
    let src =
        format!("{P3E_H}local g1 = h()\nt[0] = {{2}}\nlocal g2 = h()\nt[0] = {{9}}\ng1()\ng2()\n");
    p3e_assert_green("p3e_variant_a_two_h_calls_distinct_rows", &src, "1\n2\n");
}

/// Pin 4 (Variant B): the store lives in a NON-ROOT outer housing —
/// `outer()` owns `t`, its store displaces the escaped borrower's row,
/// and the env-face keep derives at OUTER's store (the ancestor climb
/// alone cannot see downstream borrowers). The scoped drain reclaims
/// the row at outer's return; nothing leaks past `outer()`.
#[test]
fn p3e_variant_b_nonroot_outer_housing() {
    let src = "local function outer()\n\
  local t = { {1} }\n\
  local function h()\n\
    local r = t[0]\n\
    local g = function() print(r[0]) end\n\
    return g\n\
  end\n\
  local g = h()\n\
  t[0] = {9}\n\
  g()\n\
  g()\n\
end\n\
outer()\n";
    p3e_assert_green("p3e_variant_b_nonroot_outer_housing", src, "1\n1\n");
}

/// Pin 5 (Variant B, the guarded arm): `outer(false)` never stores —
/// the row stays housed and dies with `t`'s housing at the return; the
/// scoped drain must find NOTHING to free there (no deferred entry
/// exists) and must never fire a detached free over a row the housing
/// already reclaimed (`FREE_POISON_ESIZE`). `outer(true)` stores, the
/// keep spares the row, and the scoped drain reclaims it.
#[test]
fn p3e_variant_b_cond_false_no_poison_crash() {
    let src = "local function outer(c)\n\
  local t = { {1} }\n\
  local function h()\n\
    local r = t[0]\n\
    local g = function() print(r[0]) end\n\
    return g\n\
  end\n\
  local g = h()\n\
  if c then t[0] = {9} end\n\
  g()\n\
end\n\
outer(false)\n\
outer(true)\n";
    p3e_assert_green("p3e_variant_b_cond_false_no_poison_crash", src, "1\n1\n");
}

/// Pin 6 (Variant C): the two-level escape — `wrap()` returns `h()`,
/// so the closure value rides TWO summaries back to root (`return h()`
/// joins `h`'s ret faces into `wrap`'s). The root store derives the
/// env-face keep through the propagated faces and both `g()` calls
/// read the kept row.
#[test]
fn p3e_variant_c_two_level_escape_wrap() {
    let src = "local t = { {1} }\n\
local function h()\n\
  local r = t[0]\n\
  local g = function() print(r[0]) end\n\
  return g\n\
end\n\
local function wrap()\n\
  return h()\n\
end\n\
local g = wrap()\n\
t[0] = {9}\n\
g()\n\
g()\n";
    p3e_assert_green("p3e_variant_c_two_level_escape_wrap", src, "1\n1\n");
}

/// Pin 7: ONE closure capturing TWO borrowed rows (`r1 = t[0]`, the
/// middle table, and `r2 = r1[0]`, the inner row) — the store
/// displaces the whole subtree and the `(closure_key, Some(face_key))`
/// multi-face keying derives TWO env-face keeps for the SAME closure
/// binding. The descending-RegId teardown frees the inner row first
/// and the displaced housing after; both reads print through the kept
/// rows across both `g()` calls.
#[test]
fn p3e_multi_face_single_closure_nested_rows() {
    let src = "local t = { { {1} } }\n\
local function h()\n\
  local r1 = t[0]\n\
  local r2 = r1[0]\n\
  local g = function()\n\
    print(r1[0][0])\n\
    print(r2[0])\n\
  end\n\
  return g\n\
end\n\
local g = h()\n\
t[0] = { {9} }\n\
g()\n\
g()\n";
    p3e_assert_green(
        "p3e_multi_face_single_closure_nested_rows",
        src,
        "1\n1\n1\n1\n",
    );
}

/// Pin 8: the CROSS-FRAME shared row — root's `g0` and `outer()`'s
/// `g1` both borrow `{1}`; OUTER's store must keep the row through
/// BOTH faces (the in-instance scan for `g1`, the ancestor climb for
/// `g0`), and the `min_scope` lift (root's `g0` outlives `outer`)
/// must hold both deferred deaths to the program exit — outer's
/// return frees neither, `g0()` still reads, and the exit drain's
/// pointer dedup frees the row exactly once.
#[test]
fn p3e_cross_frame_g0_root_and_outer_g1_shared_row() {
    let src = "local t = { {1} }\n\
local function h()\n\
  local r = t[0]\n\
  local g = function() print(r[0]) end\n\
  return g\n\
end\n\
local g0 = h()\n\
local function outer()\n\
  local g1 = h()\n\
  t[0] = {9}\n\
  g1()\n\
end\n\
outer()\n\
g0()\n";
    p3e_assert_green(
        "p3e_cross_frame_g0_root_and_outer_g1_shared_row",
        src,
        "1\n1\n",
    );
}

/// Pin 9 (the control): the borrower is a ROOT-scope binding in scope
/// at the store — Card P2d's already-green direct-keep face. The
/// escape-face route must not disturb it (the face scan skips every
/// borrower the in-scope keep already covers): rc 0, exact stdout,
/// leak 0, byte-identical semantics.
#[test]
fn p3e_control_root_literal_unchanged() {
    let src = "local t = { {1} }\n\
local r = t[0]\n\
local g = function() print(r[0]) end\n\
t[0] = {9}\n\
g()\n\
g()\n";
    p3e_assert_green("p3e_control_root_literal_unchanged", src, "1\n1\n");
}

/// Pin 10 (oversight Bug 1 — the unboxed housing, param-routed): the
/// row's housing `t` is OUTER's plain local (no env box) and `h`
/// borrows the row through its PARAMETER. With `c == false` no store
/// runs — the row must die with `t`'s housing at outer's normal exit
/// exactly once; with `c == true` the escape-face keep spares it and
/// the scoped drain reclaims it. Either arm must never fire a detached
/// free over a row the housing already reclaimed.
#[test]
fn p3e_unboxed_housing_param_h_cond_false() {
    let src = "local function h(tbl)\n\
  local r = tbl[0]\n\
  local g = function() print(r[0]) end\n\
  return g\n\
end\n\
local function outer(c)\n\
  local t = { {1} }\n\
  local g = h(t)\n\
  if c then t[0] = {9} end\n\
  g()\n\
end\n\
outer(false)\n\
outer(true)\n";
    p3e_assert_green("p3e_unboxed_housing_param_h_cond_false", src, "1\n1\n");
}

/// Pin 11 (oversight Bug 3 — the early conditional return): the store
/// runs on BOTH arms, but `outer(true)` leaves through the arm's
/// early `return` while `outer(false)` leaves through the body's
/// FALL-THROUGH — the normal-exit path's housing/env frees must not
/// strand the deferred box's row (the env teardown frees the box; a
/// row whose only free rode the dead box's entry would leak past the
/// fall-through). Both exits must reclaim the row exactly once. (The
/// early return carries `0`: the dialect's R15 gate refuses the bare
/// internal form — only the host boundary may return bare/nil.)
#[test]
fn p3e_early_cond_return_no_fallthrough_leak() {
    let src = "local function outer(c)\n\
  local t = { {1} }\n\
  local function h()\n\
    local r = t[0]\n\
    local g = function() print(r[0]) end\n\
    return g\n\
  end\n\
  local g = h()\n\
  t[0] = {9}\n\
  if c then g() return 0 end\n\
  g()\n\
end\n\
outer(false)\n\
outer(true)\n";
    p3e_assert_green("p3e_early_cond_return_no_fallthrough_leak", src, "1\n1\n");
}

/// Pin 12 (oversight Bug 1 — the `do`-block housing): the same
/// unboxed-housing shape as pin 10 with the whole body inside a `do`
/// block — the block's `do_exit_frees` housing frees run before the
/// scope's cell frees, and the deferred-box drain must ride AHEAD of
/// them on the taken arm and find nothing on the untaken arm.
#[test]
fn p3e_do_block_unboxed_housing_cond_false() {
    let src = "local function h(tbl)\n\
  local r = tbl[0]\n\
  local g = function() print(r[0]) end\n\
  return g\n\
end\n\
local function outer(c)\n\
  do\n\
    local t = { {1} }\n\
    local g = h(t)\n\
    if c then t[0] = {9} end\n\
    g()\n\
  end\n\
end\n\
outer(false)\n\
outer(true)\n";
    p3e_assert_green("p3e_do_block_unboxed_housing_cond_false", src, "1\n1\n");
}
