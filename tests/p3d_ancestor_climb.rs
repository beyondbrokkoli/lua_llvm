//! Card P3d's pins (the solver's direct-parent ancestor climb): the
//! own-derivation's ancestor climbs walked the OUTERMOST expansion
//! anchor (`parent_of`, the P2e `children` filing), so a nested
//! callee's displace store under a 3+-deep call chain (`ROOT -> other
//! -> g -> inner`) never saw the intermediate frames' pre-call states
//! — the point lookup missed every intermediate arena and the climb
//! fell through to ROOT, whose states name no borrower. The escaped
//! borrower's keep went underived and the displaced row was reclaimed
//! under its live reader (`alm fatal: presence test on a released
//! row`, rc 134). The fix stamps a DIRECT parent edge on every
//! instance (`InstanceInfo.direct_parent` = the caller frame on the
//! expansion stack at the minting call site), builds a parallel
//! `direct_parent_of` map in the solve, and switches the ancestor
//! climbs to it — the P2e pair (`effects_for` + the lowerer kid
//! lookup) and `--dump-shape` stay byte-identical on the outermost
//! anchor, and the `solve_now` dirty edge re-solves intermediate
//! frames when a nested callee's summary grows.

mod common;

/// Card P3d's runtime witness: builds the source standalone and runs
/// the exe WITHOUT asserting the build first — the pre-fix failure IS
/// the run's rc 134 (`alm fatal: presence test on a released row`),
/// so the run's verdict is data. Returns (build_ok, build_stderr, rc,
/// stdout, stderr); rc/stdout/stderr are empty when the build failed.
fn p3d_run(name: &str, source: &str) -> (bool, String, i32, String, String) {
    let dir = std::env::temp_dir().join(format!("alm_p3d_{name}"));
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

/// The green-path assertion: the build succeeds, the run is rc 0, the
/// stdout is exact, and no fatal fired.
fn p3d_assert_run(name: &str, source: &str, want_stdout: &str) {
    let (build_ok, build_err, code, stdout, stderr) = p3d_run(name, source);
    assert!(
        build_ok,
        "{name}: the build must succeed (no solver ICE): {build_err}"
    );
    assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
    assert_eq!(stdout, want_stdout, "{name}: stdout {stdout:?}");
    assert!(!stderr.contains("alm fatal:"), "{name}: fatal: {stderr}");
}

/// The green-path assertion with the leak census pinned at an exact
/// count (the faces whose kept rows the borrowers' own frames free
/// exactly once — the multi-hop climb must not only KEEP the row but
/// hand its death to the borrower's teardown, never leak it).
fn p3d_assert_green(name: &str, source: &str, want_stdout: &str, want_leak: u32) {
    let (build_ok, build_err, code, stdout, stderr) = p3d_run(name, source);
    assert!(
        build_ok,
        "{name}: the build must succeed (no solver ICE): {build_err}"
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

/// The pins 1-3 shared prefix: `make()` owns `t = { {1} }`, borrows
/// `r = t[0]`, and returns the escaped `g` whose NON-ESCAPED `inner`
/// does the store `t[0] = {9}` before `g` reads `r[0]` and
/// `t[0][0]`. The chain of interest is `ROOT -> <caller of g> -> g ->
/// inner`: inner's doomed {1} row is borrowed by `r` in g's frame —
/// the keep must climb DIRECTLY into g's pre-call states.
const P3D_MAKE_G: &str = "local function make()\n  local t = { {1} }\n  local r = t[0]\n  local g = function()\n    local function inner()\n      t[0] = {9}\n    end\n    inner()\n    print(r[0])\n    print(t[0][0])\n  end\n  return g\nend\n";

/// Card P3d pin 1 (the pack's exact missing RED): g runs INSIDE
/// `other(g)`, which declares its own same-name `t = { {77} }` — the
/// extra call frame makes the minting stack 3 deep
/// (`ROOT -> other -> g -> inner`), so the outermost-anchored climb
/// files inner under `other` and reads other's arena for g's own
/// statement (absent point) before falling through to ROOT, whose
/// pre-call states name no borrower of the {1} row. Pre-fix the keep
/// is underived, the store reclaims the row, and `print(r[0])`
/// presence-tests a released row: rc 134. Post-fix the climb's FIRST
/// hop reads g's populated pre-call states (`r` borrowed, in scope at
/// the call) and the keep spares the row: stdout "1\n9\n77\n" (g's
/// reads, then other's untouched t).
#[test]
fn p3d_other_g_inner_escaped_borrower_sibling_t() {
    p3d_assert_run(
        "p3d_other_g_inner_escaped_borrower_sibling_t",
        &format!(
            "{P3D_MAKE_G}local function other(cb)\n  local t = {{ {{77}} }}\n  cb()\n  print(t[0][0])\nend\nlocal g = make()\nother(g)\n"
        ),
        "1\n9\n77\n",
    );
}

/// Card P3d pin 2: the same face called TWICE (`other(g)` twice,
/// other's local renamed `z` so no same-name shadow muddies the
/// lane). Each call must re-derive the keep through the direct climb
/// (g's pre-call states re-read per expansion) AND ride Card P3c's
/// `env_origin` multi-call soundness (the env-mounted views survive
/// the second call). Both calls print "1\n9\n77\n" — rc 0 both, no
/// fatal, no double free.
#[test]
fn p3d_other_g_inner_escaped_borrower_called_twice() {
    p3d_assert_run(
        "p3d_other_g_inner_escaped_borrower_called_twice",
        &format!(
            "{P3D_MAKE_G}local function other(cb)\n  local z = {{ {{77}} }}\n  cb()\n  print(z[0][0])\nend\nlocal g = make()\nother(g)\nother(g)\n"
        ),
        "1\n9\n77\n1\n9\n77\n",
    );
}

/// Card P3d pin 3: the FOUR-frame chain `ROOT -> outer(cb) ->
/// middle(cb) -> g() -> inner()` — the minting stack is 4 deep, so
/// the outermost anchor files inner under `outer` (two frames past
/// its true caller g) and the direct climb must hop inner -> g ->
/// middle -> outer -> ROOT. The keep derives at the FIRST hop (g's
/// pre-call states hold `r`); the middle hops contribute the
/// displaced-row closures and the tail still lands on ROOT's states
/// at the top call — the same tail evidence the old climb read, so
/// nothing previously derived is lost. Both calls print "1\n9\n".
#[test]
fn p3d_four_frame_chain_outer_middle_g_inner() {
    p3d_assert_run(
        "p3d_four_frame_chain_outer_middle_g_inner",
        &format!(
            "{P3D_MAKE_G}local function middle(cb)\n  cb()\nend\nlocal function outer(cb)\n  middle(cb)\nend\nlocal g = make()\nouter(g)\nouter(g)\n"
        ),
        "1\n9\n1\n9\n",
    );
}

/// Card P3d pin 4: the borrower sits TWO hops up the direct chain
/// (`ROOT -> other -> mid -> inner`): `other` owns `t = { {1} }`,
/// borrows `r = t[0]`, and passes the table to `mid(tbl)`; mid's
/// NON-ESCAPED `inner` does the store `tbl[0] = {9}` (the param
/// housing other's table). The climb's first hop (mid's pre-call
/// states) names only `tbl` — the table's owner, no row-1 borrower —
/// so the keep derives only when the SECOND hop reaches other's
/// pre-call states where `r` borrows the doomed row: the multi-hop
/// direct climb. Post-fix rc 0, stdout "1\n9\n", and the leak census
/// is ZERO (the kept {1} row dies exactly once at r's borrower
/// teardown in other's frame, the {9} row at t's slot, the table at
/// its owner).
#[test]
fn p3d_three_frame_param_housing_outer_borrower() {
    p3d_assert_green(
        "p3d_three_frame_param_housing_outer_borrower",
        "local function mid(tbl)\n  local function inner()\n    tbl[0] = {9}\n  end\n  inner()\nend\nlocal function other()\n  local t = { {1} }\n  local r = t[0]\n  mid(t)\n  print(r[0])\n  print(t[0][0])\nend\nother()\n",
        "1\n9\n",
        0,
    );
}

/// Card P3d pin 5: the NON-ESCAPED intermediate-frame borrower under
/// an outer frame (`ROOT -> outer -> mid -> inner`): mid owns `t`,
/// borrows `r`, and its inner does the store. This is the 3-frame
/// twin of the sealed depth-1 keep face (`ROOT -> g -> inner`, the
/// baseline-green pin whose keep derives at the single hop) — only
/// the extra `outer` frame between ROOT and mid breaks the
/// outermost-anchored climb (inner filed under `outer`, mid's arena
/// never consulted). Post-fix the keep derives at the direct first
/// hop and the whole tree frees cleanly: rc 0, stdout "1\n9\n", leak
/// ZERO.
#[test]
fn p3d_nonescape_middle_frame_borrower_zero_leak() {
    p3d_assert_green(
        "p3d_nonescape_middle_frame_borrower_zero_leak",
        "local function mid()\n  local t = { {1} }\n  local r = t[0]\n  local function inner()\n    t[0] = {9}\n  end\n  inner()\n  print(r[0])\n  print(t[0][0])\nend\nlocal function outer()\n  mid()\nend\nouter()\n",
        "1\n9\n",
        0,
    );
}
