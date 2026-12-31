//! Card P3f's pins (`keep_deaths` SSA dominance + pre-housing teardown
//! order + nested-borrower ordering): the Gemini Helium `break.lua`
//! reproducer's clang exit 70 (`Instruction does not dominate all
//! uses!` on the arm-local `table-free-detached` row loads), the
//! unboxed twin's rc 134 (`a borrower's death reached a row its
//! housing freed first` — housings freed BEFORE the detached death),
//! the cross-function `self.captured` boxing contamination, the
//! `owning_exit == false` removal-before-fallthrough leak, the boxed
//! `return b` rematch miss (fresh `box[0]` load ≠ the store-time
//! register), and the alphabetical same-scope nested-borrower teardown
//! (the outer row's housing freed before the inner row inside it).
//!
//! The fix resolves each death's register AT THE EXIT (the live
//! binding's box reload or its dominating declaration/phi register),
//! fires without removal on diverting edges, sorts the deaths by
//! descending `(scope_idx, reg_id)`, and runs the death emission ahead
//! of the housing and cell frees at every exit site. Every pin asserts
//! rc 0, the exact stdout, no fatal, and leak 0.

/// Card P3f's runtime witness: builds the source standalone with
/// `--compat=lua5.4` and runs the exe. Scratch lives only in the
/// workspace's `.alm_fast/tmp` (the disk law) and is removed before
/// the helper returns.
fn p3f_run(name: &str, source: &str) -> (bool, String, i32, String, String) {
    let dir =
        std::path::Path::new("/home/halim/workspace/.alm_fast/tmp").join(format!("p3f_{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("{name}.lua"));
    std::fs::write(&src, source).unwrap();
    let built = std::process::Command::new(alm_bin_beside_tests())
        .arg("--compat=lua5.4")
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
fn p3f_assert_green(name: &str, source: &str, want_stdout: &str) {
    let (build_ok, build_err, code, stdout, stderr) = p3f_run(name, source);
    assert!(
        build_ok,
        "{name}: the build must succeed (no backend ICE): {build_err}"
    );
    assert_eq!(code, 0, "{name}: rc {code}: {stderr}");
    assert_eq!(stdout, want_stdout, "{name}: stdout {stdout:?}");
    assert_eq!(
        leak_of(&stderr),
        0,
        "{name}: the death teardown leaks nothing: {stderr}"
    );
    assert!(!stderr.contains("alm fatal:"), "{name}: fatal: {stderr}");
}

/// Pin 1: the EXACT Gemini Helium `break.lua` reproducer — the escaped
/// closure EnvFace keep (`make_reader`), the partial callee barrier
/// (`maybe_overwrite` / `test_partial_barrier`), and the multi-frame
/// housing climb (`clobber_mid` / `test_deep_climb`). Pre-fix this
/// aborts in the LLVM backend (clang exit 70, `Instruction does not
/// dominate all uses!` on `%v69` / `%v102`).
const P3F_BREAK: &str = "\
local function make_reader()
    local t = { a = { v = 42 } }
    local b = t.a
    local fn = function()
        return b.v
    end
    t.a = { v = 999 }
    return fn
end

local function maybe_overwrite(t, flag)
    if flag then
        t.a = { v = 999 }
    end
end

local function test_partial_barrier(flag)
    local t = { a = { v = 1 } }
    local b = t.a
    maybe_overwrite(t, flag)
    return b.v
end

local function clobber_mid(r)
    r.mid = { leaf = { x = 999 } }
end

local function test_deep_climb()
    local root = { mid = { leaf = { x = 7 } } }
    local deep = root.mid.leaf
    clobber_mid(root)
    return deep.x
end

local reader = make_reader()
print(\"1 env_face:\", reader())
print(\"2 partial(false):\", test_partial_barrier(false))
print(\"3 partial(true):\", test_partial_barrier(true))
print(\"4 deep_climb:\", test_deep_climb())
";

/// Pin 2: the unboxed twin — `test_partial_barrier` standalone (the
/// borrower named `b2`, NO `make_reader`, so nothing is cross-function
/// boxed). Pre-fix `false` runs `table-free %t` before
/// `table-free-detached %b2` and aborts rc 134 (`a borrower's death
/// reached a row its housing freed first`).
const P3F_UNBOXED: &str = "\
local function maybe_overwrite(t, flag)
    if flag then
        t.a = { v = 999 }
    end
end

local function test_partial_barrier(flag)
    local t = { a = { v = 1 } }
    local b2 = t.a
    maybe_overwrite(t, flag)
    return b2.v
end

print(\"false:\", test_partial_barrier(false))
print(\"true:\", test_partial_barrier(true))
";

/// Pin 3: Probe B — `b2` genuinely captured by a NON-escaping closure
/// inside `test_partial_barrier` (no cross-function name collision).
/// Pre-fix: the clang exit 70 dominance abort, standalone.
const P3F_CAPTURED: &str = "\
local function maybe_overwrite(t, flag)
    if flag then
        t.a = { v = 999 }
    end
end

local function test_partial_barrier(flag)
    local t = { a = { v = 1 } }
    local b2 = t.a
    local fn = function()
        return b2.v
    end
    maybe_overwrite(t, flag)
    return fn()
end

print(\"false:\", test_partial_barrier(false))
print(\"true:\", test_partial_barrier(true))
";

/// Pin 4: Case B — the unboxed borrower REBOUND inside the conditional
/// arm before the displace (`b = other.a` then `other.a = {99}`). The
/// death's saved register is the arm-local `other.a` load; pre-fix the
/// exit's detached free references it from the join (dominance abort),
/// post-fix the death resolves onto the live binding's join phi.
const P3F_ARM_REBIND: &str = "\
local function test_arm_rebind(flag)
    local t = { a = { v = 1 } }
    local other = { a = { v = 2 } }
    local b = t.a
    if flag then
        b = other.a
        other.a = { v = 99 }
    end
    return b.v
end

print(test_arm_rebind(false))
print(test_arm_rebind(true))
";

/// Pin 5: the `owning_exit == false` removal-before-fallthrough leak —
/// the early `return b.v` edge consumes and removes the pending death,
/// so the fall-through `return b.v` edge must still reclaim the
/// displaced row on every `(flag, early)` combination (pre-fix the
/// `(true, false)` path's displaced row leaks past the exit census).
const P3F_EARLY_RETURN: &str = "\
local function test_early(flag, early)
    local t = { a = { v = 1 } }
    local b = t.a
    if flag then
        t.a = { v = 999 }
    end
    if early then
        return b.v
    end
    return b.v
end

print(test_early(false, false))
print(test_early(true, false))
print(test_early(false, true))
print(test_early(true, true))
";

/// Pin 6: the boxed `return b` rematch miss — `b` is boxed (captured
/// by the non-escaping `f`), so the Return's `escape` is a FRESH
/// `box_b[0]` load while `death.reg` was the store-time `box_b[0]`
/// load (different RegIds — the RegId rematch never fires). Post-fix
/// the identity rematch (`escape_key`) carries the row to the caller,
/// and both callers read their own row before it frees.
const P3F_BOXED_RETURN: &str = "\
local function make_b(flag)
    local t = { a = { v = 1 } }
    local b = t.a
    local f = function()
        return b.v
    end
    if flag then
        t.a = { v = 999 }
    end
    f()
    return b
end

print(make_b(false).v)
print(make_b(true).v)
";

/// Pin 7: nested same-scope borrowers whose names sort in the DANGEROUS
/// alphabetical order (`a_outer` < `z_inner` — the outer row's housing
/// is freed before the inner row living inside it). Both a function
/// body and a `do` block; the descending `(scope_idx, reg_id)` order
/// frees the inner row first. Pre-fix: rc 134 / leak at the exits.
const P3F_NESTED: &str = "\
local function nested_fn()
    local t = { a = { b = { v = 7 } } }
    local a_outer = t.a
    local z_inner = a_outer.b
    t.a = { b = { v = 99 } }
    print(a_outer.b.v)
    print(z_inner.v)
end

nested_fn()

do
    local t = { a = { b = { v = 7 } } }
    local a_outer = t.a
    local z_inner = a_outer.b
    t.a = { b = { v = 99 } }
    print(a_outer.b.v)
    print(z_inner.v)
end
";

/// Pin 8: the void-function exit (no `return` — the FnExit close owns
/// the deaths) and the `do`-block close, unboxed AND genuinely-captured
/// boxed, each with the conditional displace on both flag faces.
const P3F_VOID_AND_DO: &str = "\
local function outer(flag)
    local t = { a = { v = 1 } }
    local b = t.a
    if flag then
        t.a = { v = 999 }
    end
    print(b.v)
end

outer(false)
outer(true)

do
    local flag = false
    local t = { a = { v = 1 } }
    local b = t.a
    if flag then
        t.a = { v = 999 }
    end
    print(b.v)
end

do
    local flag = true
    local t = { a = { v = 1 } }
    local b = t.a
    local keep = function()
        return b.v
    end
    if flag then
        t.a = { v = 999 }
    end
    print(keep())
end
";

/// Pin 9: the loop-break edge — the displace happens inside the loop
/// body and `break` exits mid-iteration, so the break edge, the loop
/// fall-through close, and the function exit each carry their own
/// death copies across `(flag, stop)` combinations.
const P3F_LOOP_BREAK: &str = "\
local function loopit(flag, stop)
    local i = 0
    while i < 2 do
        local t = { a = { v = 1 } }
        local b = t.a
        if flag then
            t.a = { v = 999 }
        end
        print(b.v)
        if stop then
            break
        end
        i = i + 1
    end
end

loopit(false, false)
loopit(true, false)
loopit(false, true)
loopit(true, true)
";

/// Pin 1: the Helium reproducer verbatim, `--compat=lua5.4 --exe`.
#[test]
fn p3f_helium_break_repro_compat_lua54() {
    p3f_assert_green(
        "p3f_helium_break_repro_compat_lua54",
        P3F_BREAK,
        "1 env_face:\t42\n2 partial(false):\t1\n3 partial(true):\t1\n4 deep_climb:\t7\n",
    );
}

/// Pin 2: the unboxed twin, both flag faces.
#[test]
fn p3f_unboxed_partial_barrier_false_and_true() {
    p3f_assert_green(
        "p3f_unboxed_partial_barrier_false_and_true",
        P3F_UNBOXED,
        "false:\t1\ntrue:\t1\n",
    );
}

/// Pin 3: the captured non-escaping variant, both flag faces.
#[test]
fn p3f_captured_nonescape_partial_barrier_dominance() {
    p3f_assert_green(
        "p3f_captured_nonescape_partial_barrier_dominance",
        P3F_CAPTURED,
        "false:\t1\ntrue:\t1\n",
    );
}

/// Pin 4: the arm rebind then displace, both flag faces.
#[test]
fn p3f_unboxed_arm_rebind_then_displace_dominance() {
    p3f_assert_green(
        "p3f_unboxed_arm_rebind_then_displace_dominance",
        P3F_ARM_REBIND,
        "1\n2\n",
    );
}

/// Pin 5: the early-return removal leak, all four combinations.
#[test]
fn p3f_early_cond_return_no_fallthrough_leak() {
    p3f_assert_green(
        "p3f_early_cond_return_no_fallthrough_leak",
        P3F_EARLY_RETURN,
        "1\n1\n1\n1\n",
    );
}

/// Pin 6: the boxed `return b` identity rematch, both flag faces (the
/// displaced-row borrower reads `1` through the returned OLD row on
/// both paths — the store replaced `t.a`, never `b`).
#[test]
fn p3f_boxed_return_borrower_rematch() {
    p3f_assert_green(
        "p3f_boxed_return_borrower_rematch",
        P3F_BOXED_RETURN,
        "1\n1\n",
    );
}

/// Pin 7: the nested same-scope borrowers, function body and `do`
/// block, dangerous-alphabetical names.
#[test]
fn p3f_nested_same_scope_borrowers_reverse_order() {
    p3f_assert_green(
        "p3f_nested_same_scope_borrowers_reverse_order",
        P3F_NESTED,
        "7\n7\n7\n7\n",
    );
}

/// Pin 8: the void-function FnExit and the `do`-block close, unboxed
/// and captured boxed.
#[test]
fn p3f_void_fn_and_do_block_partial_displace() {
    p3f_assert_green(
        "p3f_void_fn_and_do_block_partial_displace",
        P3F_VOID_AND_DO,
        "1\n1\n1\n1\n",
    );
}

/// Pin 9: the loop-break edge, all four combinations (two iterations
/// on the non-stop paths, one on the stop paths).
#[test]
fn p3f_loop_break_partial_displace() {
    p3f_assert_green(
        "p3f_loop_break_partial_displace",
        P3F_LOOP_BREAK,
        "1\n1\n1\n1\n1\n1\n",
    );
}

/// Pin 10's source (the boxed twin of P2c's `c6` mixed-housing face,
/// soundness arms): `outer` owns the returned row on the no-pick arm,
/// the pick+displace arm's row detaches at the store (the solve marks
/// displaced keeps), and the non-escaping `f` boxes `b` so the
/// escape_key rematch and the NAME-based co-housing scan are the
/// arbiters. The surviving `outer` housing's row must never free.
const P3F_BOXED_C6: &str = "\
local function make_b(outer, pick_local, flag)
    local t = { a = { v = 1 } }
    local b = outer.a
    local f = function()
        return b.v
    end
    if pick_local then
        b = t.a
    end
    if flag then
        t.a = { v = 999 }
    end
    f()
    return b
end

local outer = { a = { v = 10 } }
print(make_b(outer, false, false).v)
print(outer.a.v)
print(make_b(outer, true, true).v)
print(outer.a.v)
";

/// Pin 12's source: the `(pick_local=true, flag=false)` arm — the
/// flow-joined borrower returns `t`'s UNDISPLACED row while `t` dies:
/// the dying housing's load-bearing keep spares the row WITHOUT the
/// detach mark (only the store's displaced-keeps lane marks), so the
/// caller's conditional `table-free-detached` no-ops and the row rides
/// the catalogued detached residual (`alm leak error: 1`) — the exact
/// residual the P2c four-arms faces catalogue. Soundness still holds:
/// exact stdout, no fatal, `outer` untouched. When a future card gives
/// `free_except` kept rows the detach mark, flip this to `leak == 0`.
const P3F_BOXED_PICK_RESIDUAL: &str = "\
local function make_b(outer, pick_local, flag)
    local t = { a = { v = 1 } }
    local b = outer.a
    local f = function()
        return b.v
    end
    if pick_local then
        b = t.a
    end
    if flag then
        t.a = { v = 999 }
    end
    f()
    return b
end

local outer = { a = { v = 10 } }
print(make_b(outer, true, false).v)
print(outer.a.v)
";

/// Pin 11's source (the Fix 3 dominance check): a boxed borrower's
/// pending death rides a conditional-arm store, and the REBIND (`b =
/// other.a`) fires it from the JOIN — the store-site register cannot
/// dominate there, so the death must resolve through the live
/// binding's box reload (which still holds the OLD row at the rebind,
/// `emit_keep_death_on_rebind` preceding `update_var`).
const P3F_REBIND_DOMINANCE: &str = "\
local function rebind_after(flag)
    local t = { a = { v = 1 } }
    local other = { a = { v = 2 } }
    local b = t.a
    local f = function()
        return b.v
    end
    if flag then
        t.a = { v = 999 }
    end
    print(f())
    b = other.a
    print(f())
end

rebind_after(false)
rebind_after(true)
";

/// Pin 10: the boxed `c6` counterfactual (soundness arms) — the
/// no-pick arm returns `outer`'s own row and the pick+displace arm's
/// detached row frees through the carried death; the surviving
/// `outer` housing's row reads `10` after every call, exit census at
/// leak 0. (Fix 1's orphan passthrough upgrades ONLY the truly
/// displaced carry — the flow-joined borrower still holds the
/// undisplaced outer row, so the P2c downgrade keeps those faces on
/// the conditional detached free.)
#[test]
fn p3f_boxed_return_co_housed_counterfactual() {
    p3f_assert_green(
        "p3f_boxed_return_co_housed_counterfactual",
        P3F_BOXED_C6,
        "10\n10\n1\n10\n",
    );
}

/// Pin 12: the `(true, false)` arm's catalogued detached residual —
/// exact stdout, no fatal, `outer` untouched, and ZERO leaked
/// allocations. This pin was the tripwire for the free_except marking
/// primitive: it asserted exactly ONE leaked allocation while
/// `free_except` spared kept rows silently, with the comment
/// instructing the flip to 0 when the marking primitive lands. Card 2
/// is that card (`reclaim_lane` marks the spared row detached, the
/// death free fires, and `clear_detached_on_house` keeps a re-housed
/// row's flag honest) — the residual is gone, the flip is asserted.
#[test]
fn p3f_boxed_pick_local_detached_residual() {
    let (build_ok, build_err, code, stdout, stderr) = p3f_run(
        "p3f_boxed_pick_local_detached_residual",
        P3F_BOXED_PICK_RESIDUAL,
    );
    assert!(
        build_ok,
        "p3f_boxed_pick_local_detached_residual: the build must succeed: {build_err}"
    );
    assert_eq!(code, 0, "rc {code}: {stderr}");
    assert_eq!(stdout, "1\n10\n");
    assert!(
        !stderr.contains("alm fatal:"),
        "p3f_boxed_pick_local_detached_residual: fatal: {stderr}"
    );
    assert_eq!(
        leak_of(&stderr),
        0,
        "p3f_boxed_pick_local_detached_residual: the detached residual \
         is 0 now that free_except marks kept rows (Card 2): {stderr}"
    );
}

/// Pin 11: the boxed rebind after a conditional displace — both flag
/// faces must read their own rows across the rebind (the death fires
/// exactly once at the rebind without an SSA dominance abort).
#[test]
fn p3f_boxed_rebind_after_cond_displace() {
    p3f_assert_green(
        "p3f_boxed_rebind_after_cond_displace",
        P3F_REBIND_DOMINANCE,
        "1\n2\n1\n2\n",
    );
}
