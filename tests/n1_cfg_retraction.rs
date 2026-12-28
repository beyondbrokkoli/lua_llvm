//! Card N1's pins (the all-paths CFG barrier check replaces the
//! Step-4 retraction's source-line comparison): the `rc 134`
//! double-free class where the old `line(store) < line(re-read)`
//! predicate retracts a Step-4 deferral the control flow never
//! earned — a conditional or call-ordered store the re-read does not
//! follow, so two owning bindings alias ONE row and the teardown
//! frees it twice (`alm fatal: release of an already released row`).
//!
//! The new predicate is dominance-to-a-barrier, never reachability
//! alone: every path from the re-read's instance entry to the re-read
//! (or, climbing the direct parent chain, to the call site that
//! reached it) must cross a recorded displacement of the owner's row
//! — the instance's own store events, or a call site whose EVERY
//! expansion displaces before its exit. An unguarded loop backedge
//! (iteration 0 bypasses the store) still refuses; a pre-loop store
//! (dominating the loop header) retracts.
//!
//! Every pin builds the source standalone and runs the exe. Scratch
//! lives only in the workspace's `.alm_fast/tmp` (the disk law) and
//! is removed before the helper returns.

/// Card N1's runtime witness: builds the source standalone and runs
/// the exe. A refused build returns `(false, build_stderr, -1, "",
/// "")` — the refusal renders on build stderr as
/// `line N: Lifetime Error: <text>`.
fn n1_run(name: &str, source: &str) -> (bool, String, i32, String, String) {
    let dir =
        std::path::Path::new("/home/halim/workspace/.alm_fast/tmp").join(format!("n1_{name}"));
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
fn n1_assert_green(name: &str, source: &str, want_stdout: &str) {
    let (build_ok, build_err, code, stdout, stderr) = n1_run(name, source);
    assert!(
        build_ok,
        "{name}: the build must succeed (no solver ICE): {build_err}"
    );
    assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
    assert_eq!(stdout, want_stdout, "{name}: stdout {stdout:?}");
    assert_eq!(leak_of(&stderr), 0, "{name}: leak 0: {stderr}");
    assert!(!stderr.contains("alm fatal:"), "{name}: fatal: {stderr}");
}

/// The refusal assertion: the build is REFUSED and the Step-4
/// single-owner wording renders on the build stderr (the predicate
/// upheld the walk's deferral).
fn n1_assert_refused(name: &str, source: &str) {
    let (build_ok, build_err, _, _, _) = n1_run(name, source);
    assert!(
        !build_ok,
        "{name}: the build must refuse the single-owner violation"
    );
    assert!(
        build_err.contains("the row read into 's' is already owned by 'r'"),
        "{name}: the Step-4 refusal must render byte-identically: {build_err}"
    );
}

/// Probe N1-A — the live `rc 134` double-free. `swap` is defined
/// ABOVE the reads but CALLED after them: the store's source line
/// precedes `s`'s line, so the old line compare falsely retracted the
/// deferral, the build accepted, and the teardown released `s`'s row
/// twice (stdout `1\n1` then `alm fatal`, rc 134). The all-paths
/// check climbs to ROOT, sees no displacement on any path to the
/// re-read, and keeps the refusal.
#[test]
fn n1_fn_defined_above_called_after_must_refuse() {
    n1_assert_refused(
        "n1_fn_defined_above_called_after_must_refuse",
        "local a = { {1} }\n\
         local function swap() a[0] = {9} end\n\
         local r = a[0]\n\
         local s = a[0]\n\
         swap()\n\
         print(r[0])\n\
         print(s[0])\n",
    );
}

/// Probe N1-B — soundness across a conditional arm. `test`'s store
/// rides ONE arm only, and a LATER overwrite follows the re-read:
/// `test(false)` never displaces, so `r` and `s` alias the row and
/// the trailing store double-frees it (rc 134). The arm's store line
/// precedes `s`'s line, so the old compare falsely retracted; the
/// all-paths check sees the bypass path and keeps the refusal.
#[test]
fn n1_cond_one_arm_displace_with_later_overwrite_must_refuse() {
    n1_assert_refused(
        "n1_cond_one_arm_displace_with_later_overwrite_must_refuse",
        "local function test(c)\n\
         local a = { {1} }\n\
         local r = a[0]\n\
         if c then a[0] = {9} end\n\
         local s = a[0]\n\
         a[0] = {5}\n\
         print(r[0])\n\
         print(s[0])\n\
         end\n\
         test(false)\n\
         test(true)\n",
    );
}

/// The pure-proof face of probe N1-B: when BOTH arms displace, every
/// path to the re-read crosses a store barrier — the retraction
/// holds, the build accepts, and the run is leak 0 (each reader
/// frees its own row).
#[test]
fn n1_cond_both_arms_displace_accepts_zero_leak() {
    n1_assert_green(
        "n1_cond_both_arms_displace_accepts_zero_leak",
        "local function test(c)\n\
         local a = { {1} }\n\
         local r = a[0]\n\
         if c then a[0] = {9} else a[0] = {8} end\n\
         local s = a[0]\n\
         print(r[0])\n\
         print(s[0])\n\
         end\n\
         test(false)\n\
         test(true)\n",
        "1\n8\n1\n9\n",
    );
}

/// The store dominates the re-read (the call sits between them): the
/// all-paths check retracts and the accepted program runs leak 0.
#[test]
fn n1_fn_defined_above_called_before_accepts_zero_leak() {
    n1_assert_green(
        "n1_fn_defined_above_called_before_accepts_zero_leak",
        "local a = { {1} }\n\
         local function swap() a[0] = {9} end\n\
         local r = a[0]\n\
         swap()\n\
         local s = a[0]\n\
         print(r[0])\n\
         print(s[0])\n",
        "1\n9\n",
    );
}

/// The conditional callee store: `maybe_swap`'s arm store does NOT
/// dominate `maybe_swap`'s exit, so the call site is no barrier and
/// the caller's re-read stays uncovered — the refusal stands even
/// though the store's line precedes `s`'s line (the old compare
/// falsely retracted here too).
#[test]
fn n1_fn_cond_displace_called_before_must_refuse() {
    n1_assert_refused(
        "n1_fn_cond_displace_called_before_must_refuse",
        "local a = { {1} }\n\
         local function maybe_swap(c) if c then a[0] = {9} end end\n\
         local r = a[0]\n\
         maybe_swap(false)\n\
         local s = a[0]\n\
         a[0] = {5}\n\
         print(r[0])\n\
         print(s[0])\n",
    );
}

/// Probe N1-C — the unguarded loop backedge. Iteration 0 reaches the
/// re-read WITHOUT crossing the in-loop store, so a mere
/// reachability check would heal (and double-free); dominance-to-
/// the-barrier keeps the refusal.
#[test]
fn n1_unguarded_loop_backedge_must_refuse() {
    n1_assert_refused(
        "n1_unguarded_loop_backedge_must_refuse",
        "local a = { {1} }\n\
         local r = a[0]\n\
         local i = 0\n\
         while i < 2 do local s = a[0] print(s[0]) a[0] = {9} i = i + 1 end\n\
         print(r[0])\n",
    );
}

/// The pre-loop store dominates the loop header: every path to the
/// in-loop re-read crosses it, the retraction holds, and the run is
/// leak 0.
#[test]
fn n1_loop_with_pre_loop_displace_accepts_zero_leak() {
    n1_assert_green(
        "n1_loop_with_pre_loop_displace_accepts_zero_leak",
        "local a = { {1} }\n\
         local r = a[0]\n\
         a[0] = {2}\n\
         local i = 0\n\
         while i < 2 do local s = a[0] print(s[0]) a[0] = {9} i = i + 1 end\n\
         print(r[0])\n",
        "2\n9\n1\n",
    );
}

/// The inverse line-compare lie: the caller's store is written BELOW
/// the one-line callee but EXECUTES before the call — legal Lua the
/// old compare REFUSED (`line(store) < line(s)` is false because the
/// callee's line anchors `s`'s diagnostic). The climb from `d_inst`
/// to the caller's call site crosses the store barrier on every
/// path, so the retraction holds and the program accepts.
#[test]
fn n1_caller_displace_before_callee_reread_accepts_zero_leak() {
    n1_assert_green(
        "n1_caller_displace_before_callee_reread_accepts_zero_leak",
        "local a = { {1} }\n\
         local r = a[0]\n\
         local function read_s() local s = a[0] print(s[0]) end\n\
         a[0] = {9}\n\
         read_s()\n\
         print(r[0])\n",
        "9\n1\n",
    );
}

/// The universal face: TWO expansions of `read_s`, and only the
/// SECOND call sits after the caller's store. Expansion #1's path to
/// its re-read climbs to ROOT and finds no barrier before the first
/// call site, so `all(d_instances)` fails and the refusal stands —
/// a per-`any` predicate would wrongly retract (and double-free).
#[test]
fn n1_caller_displace_only_before_second_call_must_refuse() {
    n1_assert_refused(
        "n1_caller_displace_only_before_second_call_must_refuse",
        "local a = { {1} }\n\
         local r = a[0]\n\
         local function read_s() local s = a[0] print(s[0]) end\n\
         read_s()\n\
         a[0] = {9}\n\
         read_s()\n\
         print(r[0])\n",
    );
}
