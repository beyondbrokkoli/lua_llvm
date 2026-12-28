//! Card P3c's pins (`declare_cell_view` ICE + escaped-borrower
//! per-call UAF guard): a store inside an ESCAPED closure's body —
//! the body's captured borrowers ride env-mounted cell views — must
//! compile (the view's declaring key matches the walk's BindingKey:
//! `decl_depth = cap_depth`, `binding_gen = cap_gen`, never the
//! expansion's `cur_walk_depth()` / a hardcoded 0) and must not free
//! a row a later call still reads (an env-mounted view's box lives in
//! the closure's env and outlives every individual call expansion, so
//! its keep-death defers to the env teardown, never to the expansion's
//! pop). The control pin (`p3c_escape_local_borrower_still_frees`)
//! holds the body-local lane: a NON-view borrower's death still fires
//! per call and frees its row exactly once (zero leak).

mod common;

/// Card P3c's runtime witness: builds the source standalone and runs
/// the exe WITHOUT asserting the build first — the pre-fix failure IS
/// the `declare_cell_view` key-desync ICE (the `read_var_key` /
/// `read_var_at` panic renders on the build's stderr), so the build's
/// own verdict is data. Returns (build_ok, build_stderr, rc, stdout,
/// stderr); rc/stdout/stderr are empty when the build failed.
fn p3c_run(name: &str, source: &str) -> (bool, String, i32, String, String) {
    let dir = std::env::temp_dir().join(format!("alm_p3c_{name}"));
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
        return (false, build_stderr, -1, String::new(), String::new());
    }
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
}

/// The green-path assertion: the build succeeds (zero key-desync
/// ICEs), the run is rc 0, the stdout is exact, and no fatal fired.
/// The leak census is NOT pinned here — the escaped-borrower faces'
/// residuals are Card P2d's scope (the pins that DO pin the leak are
/// the never-displaced and the body-local ones, which must sit at 0).
fn p3c_assert_run(name: &str, source: &str, want_stdout: &str) {
    let (build_ok, build_err, code, stdout, stderr) = p3c_run(name, source);
    assert!(
        build_ok,
        "{name}: the build must succeed (no key-desync ICE): {build_err}"
    );
    assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
    assert_eq!(stdout, want_stdout, "{name}: stdout {stdout:?}");
    assert!(!stderr.contains("alm fatal:"), "{name}: fatal: {stderr}");
}

/// The green-path assertion with the leak census pinned at an exact
/// count (the faces whose rows every free lane owns outright).
fn p3c_assert_green(name: &str, source: &str, want_stdout: &str, want_leak: u32) {
    let (build_ok, build_err, code, stdout, stderr) = p3c_run(name, source);
    assert!(
        build_ok,
        "{name}: the build must succeed (no key-desync ICE): {build_err}"
    );
    assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
    assert_eq!(stdout, want_stdout, "{name}: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), want_leak, "{name}: leak: {stderr}");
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

const P3C_MK: &str = "local function mk() return { {1} } end\nlocal m2 = mk\n";

/// Card P3c pin 1: the escaped borrower's displace-and-read face runs
/// to completion across TWO calls of the escaped closure. Pre-fix the
/// expansion of `g()` dies at the `declare_cell_view` key desync (the
/// env-mounted view is stamped `decl_depth = cur_walk_depth()` = the
/// expansion's body depth 2, the keep's BindingKey says the captured
/// binding's walk depth 1 — `read_var_key` panics); post-fix the keep
/// resolves through the view, its death is NOT registered (the view's
/// box lives in the env the escaped closure owns), and both calls
/// read the kept row clean: no ICE, no UAF, no double-free rc 134.
#[test]
fn p3c_escape_mutate_and_read_twice() {
    p3c_assert_run(
        "p3c_escape_mutate_and_read_twice",
        &format!(
            "{P3C_MK}local function h()\n  local t = m2()\n  local r = t[0]\n  local g = function()\n    t[0] = {{9}}\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ng()\ng()\n"
        ),
        "1\n1\n",
    );
}

/// Card P3c pin 2: the same face called from a `do` block first and
/// from the root second — the expansion's scope stack sits one deeper
/// inside the `do`, so a stamp keyed to the expansion's CURRENT
/// nesting can never match; the fix keys the view at the CAPTURED
/// binding's walk depth and both calls run clean.
#[test]
fn p3c_escape_mutate_in_do_then_outside() {
    p3c_assert_run(
        "p3c_escape_mutate_in_do_then_outside",
        &format!(
            "{P3C_MK}local function h()\n  local t = m2()\n  local r = t[0]\n  local g = function()\n    t[0] = {{9}}\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ndo g() end\ng()\n"
        ),
        "1\n1\n",
    );
}

/// Card P3c pin 3: the conditional displace store's FALSE face only —
/// the store never executes, so nothing is ever displaced and the
/// whole tree frees cleanly at the env teardown: rc 0, both reads
/// print 1, and the leak census is ZERO (the {1} row is still housed
/// in t's slot; the env's sweep frees it exactly once).
#[test]
fn p3c_escape_cond_mutate_false_only() {
    p3c_assert_green(
        "p3c_escape_cond_mutate_false_only",
        &format!(
            "{P3C_MK}local function h()\n  local t = m2()\n  local r = t[0]\n  local g = function(c)\n    if c then\n      t[0] = {{9}}\n    end\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ng(false)\ng(false)\n"
        ),
        "1\n1\n",
        0,
    );
}

/// Card P3c pin 4: the conditional store taken between clean reads —
/// g(false), then g(true) twice. Every read prints 1 (r's row is the
/// kept one, never freed under a live reader), the displaced rows
/// reclaim at their own stores, and no per-call death fires: no UAF,
/// no double-free across the three calls.
#[test]
fn p3c_escape_cond_mutate_false_then_true_twice() {
    p3c_assert_run(
        "p3c_escape_cond_mutate_false_then_true_twice",
        &format!(
            "{P3C_MK}local function h()\n  local t = m2()\n  local r = t[0]\n  local g = function(c)\n    if c then\n      t[0] = {{9}}\n    end\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ng(false)\ng(true)\ng(true)\n"
        ),
        "1\n1\n1\n",
    );
}

/// Card P3c pin 5: the captured borrower is a SECOND-GENERATION
/// shadow (`local r = {0}` then `local r = t[0]` — cap_gen == 1). The
/// view must stamp `binding_gen = cap_gen` (never the hardcoded 0) or
/// the keep's key (1, "r", 1) resolves to nothing and the expansion
/// ICEs; post-fix both calls read the kept row clean.
#[test]
fn p3c_escape_shadowed_cap_gen() {
    p3c_assert_run(
        "p3c_escape_shadowed_cap_gen",
        "local function make()\n  local t = { {1} }\n  local r = {0}\n  local r = t[0]\n  local g = function()\n    t[0] = {9}\n    print(r[0])\n  end\n  return g\nend\nlocal g = make()\ng()\ng()\n",
        "1\n1\n",
    );
}

/// Card P3c pin 6: the body SHADOWS the captured borrower mid-body —
/// the env view `r` (decl_depth 1) and the body local `r` (decl_depth
/// 2) share one lowerer scope, so the body local's generation must
/// stay the walk's generation 0 (the view is not a same-depth
/// predecessor to bump off) and the view must stay reachable through
/// `shadowed` for the pre-shadow keyed reads. Both calls print the
/// captured row then the shadow: "1\n42\n" twice.
#[test]
fn p3c_escape_body_shadows_captured_borrower() {
    p3c_assert_run(
        "p3c_escape_body_shadows_captured_borrower",
        &format!(
            "{P3C_MK}local function h()\n  local t = m2()\n  local r = t[0]\n  local g = function()\n    t[0] = {{9}}\n    print(r[0])\n    local r = {{42}}\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ng()\ng()\n"
        ),
        "1\n42\n1\n42\n",
    );
}

/// Card P3c pin 7: a NON-ESCAPED inner closure inside the escaped one
/// does the store. The inner literal's env mint (and its expansion's
/// env-mounted view) must resolve the captured box through the outer
/// expansion's correctly-stamped view — the transitive env_view
/// propagation keeps the inner store's keep-death off the per-call
/// lane too. Both calls of g read the kept row clean.
#[test]
fn p3c_escape_nested_nonescape_inner_closure() {
    p3c_assert_run(
        "p3c_escape_nested_nonescape_inner_closure",
        &format!(
            "{P3C_MK}local function h()\n  local t = m2()\n  local r = t[0]\n  local g = function()\n    local function inner()\n      t[0] = {{9}}\n    end\n    inner()\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ng()\ng()\n"
        ),
        "1\n1\n",
    );
}

/// Card P3c pin 8 (the control): the escaped closure captures ONLY t;
/// its borrower `b` is a plain body local declared per call, so its
/// keep-death still registers and still fires at the expansion's pop
/// — the displaced row dies exactly once per call (the {1} row at
/// call 1, the first {9} row at call 2) and the env's box sweep owns
/// the final occupant: rc 0, stdout "1\n9\n", ZERO leak. This pin
/// guards the env_view skip against regressing into a blanket
/// keep-death amnesia.
#[test]
fn p3c_escape_local_borrower_still_frees() {
    p3c_assert_green(
        "p3c_escape_local_borrower_still_frees",
        &format!(
            "{P3C_MK}local function h()\n  local t = m2()\n  local g = function()\n    local b = t[0]\n    t[0] = {{9}}\n    print(b[0])\n  end\n  return g\nend\nlocal g = h()\ng()\ng()\n"
        ),
        "1\n9\n",
        0,
    );
}

/// Card P3c pin 9 (Bug A): the escaped g's NON-ESCAPED inner closure
/// does the store while g's expansion runs INSIDE another call frame
/// (`other(g)`); `other` declares its own same-key `t`. Exact Lua
/// parity: inner's store must ride g's env-mounted t view (never
/// other's same-key t — the provenance-verified stand-in check), so
/// g's read prints 9 and other's t stays 77, with ZERO leak (the
/// displaced {1} row has no surviving borrower). Pre-fix
/// (`capture_owner_real_first`) the mint hijacked other's box and the
/// program printed 1 1. The r-BEARING variant of this face (the
/// escaped borrower whose keep needs the solver's intermediate-frame
/// ancestor climb — `ROOT -> other -> g -> inner` with `r`) is
/// tracked in Card P3d.
#[test]
fn p3c_escape_no_sibling_frame_hijack() {
    p3c_assert_green(
        "p3c_escape_no_sibling_frame_hijack",
        "local function make()\n  local t = { {1} }\n  local g = function()\n    local function inner()\n      t[0] = {9}\n    end\n    inner()\n    print(t[0][0])\n  end\n  return g\nend\nlocal function other(cb)\n  local t = { {77} }\n  cb()\n  print(t[0][0])\nend\nlocal g = make()\nother(g)\n",
        "9\n77\n",
        0,
    );
}

/// Card P3c pin 10 (Bug B): the body SHADOWS the captured borrower
/// BEFORE the displace store, and the calls run under a `do` block —
/// the shadowed view must resolve through its own scope's
/// `scope_shadowed` map keyed at the VIEW's walk depth (never the
/// parking scope's absolute index, which only coincides in
/// root-rooted expansions — the measured `do g() end` ICE), and the
/// map must pop cleanly between the two calls. Both calls print the
/// captured row then the shadow: "1\n42\n" twice.
#[test]
fn p3c_escape_shadow_before_store_in_do() {
    p3c_assert_run(
        "p3c_escape_shadow_before_store_in_do",
        &format!(
            "{P3C_MK}local function h()\n  local t = m2()\n  local r = t[0]\n  local g = function()\n    print(r[0])\n    local r = {{42}}\n    t[0] = {{9}}\n    print(r[0])\n  end\n  return g\nend\nlocal g = h()\ndo g() end\ng()\n"
        ),
        "1\n42\n1\n42\n",
    );
}

/// Card P3c pin 11 (Bug A + B combined): the shadow-before-store g
/// runs inside `other`, whose frame declares SAME-KEY `r` and `t`
/// siblings. g's shadowed captured r must resolve inside g's OWN
/// scope's `scope_shadowed` before the scan ever reaches other's
/// frame (the innermost-first interleaved scan stops at the first
/// scope with a hit), and the store's keep must ride the view (never
/// other's same-key r). Exact Lua parity across both calls:
/// "1\n42\n99\n77\n" then "1\n42\n".
#[test]
fn p3c_escape_shadow_before_store_in_sibling_frame() {
    p3c_assert_run(
        "p3c_escape_shadow_before_store_in_sibling_frame",
        "local function make()\n  local t = { {1} }\n  local r = t[0]\n  local g = function()\n    print(r[0])\n    local r = {42}\n    t[0] = {9}\n    print(r[0])\n  end\n  return g\nend\nlocal function other(cb)\n  local r = {99}\n  local t = { {77} }\n  cb()\n  print(r[0])\n  print(t[0][0])\nend\nlocal g = make()\nother(g)\ng()\n",
        "1\n42\n99\n77\n1\n42\n",
    );
}
