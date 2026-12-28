//! Card F4's pins (null-phi env teardown & loop-rebind reclaim): a
//! closure minted inside a conditional arm or loop body may now
//! ESCAPE — returned from the arm, assigned to an outer local, mounted
//! into a record literal — because the lowerer phi-joins the
//! conditionally minted env with NULL at the merge/latch (the joined
//! register dominates its teardown; `alm_tbl_free(NULL)` and the whole
//! load chain are verified runtime no-ops), folds multi-mint and
//! multi-edge joins into one representative, reclaims the displaced
//! env before a loop/branch rebind overwrites its carrier, and mounts
//! W4's do-local capture through the escaped closure's env. Every
//! positive pin asserts rc 0, the exact stdout, no fatal, leak 0;
//! every negative pin asserts a clean refusal (no ICE). The factories
//! use the accepted named-local spelling (`local f = function() ...
//! end; return f` — the inline `return function() ... end` literal is
//! W9's, the ctor-inline literal W8's, both T1.5 territory outside
//! F4's scope). The `fn_lexical_*` silent drop STAYS (the oversight
//! ruling: divergent fn joins wait for F5/F6), and the retained walls
//! (W6/W10/W11/W13/W18) keep their verbatim refusals.

/// The build+run witness: compiles with the default dialect
/// (0-indexed lanes), runs the exe. Scratch lives only in
/// `.alm_fast/tmp` and is removed on return.
struct F4Run {
    build_ok: bool,
    build_err: String,
    code: i32,
    stdout: String,
    stderr: String,
}

fn f4_run(name: &str, source: &str) -> F4Run {
    let dir =
        std::path::Path::new("/home/halim/workspace/.alm_fast/tmp").join(format!("f4_{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("{name}.lua"));
    std::fs::write(&src, source).unwrap();
    let bin = alm_bin_beside_tests();
    let built = std::process::Command::new(&bin)
        .arg("--exe")
        .arg("-o")
        .arg(dir.join("pin.bin"))
        .arg(&src)
        .output()
        .expect("the alm binary runs");
    let build_ok = built.status.success();
    let build_err = String::from_utf8_lossy(&built.stderr).to_string();
    let (code, stdout, stderr) = if build_ok {
        let run = std::process::Command::new(dir.join("pin.bin"))
            .output()
            .expect("the exe runs");
        (
            run.status.code().unwrap_or(-1),
            String::from_utf8_lossy(&run.stdout).to_string(),
            String::from_utf8_lossy(&run.stderr).to_string(),
        )
    } else {
        (-1, String::new(), String::new())
    };
    let _ = std::fs::remove_dir_all(&dir);
    F4Run {
        build_ok,
        build_err,
        code,
        stdout,
        stderr,
    }
}

fn alm_bin_beside_tests() -> std::path::PathBuf {
    std::env::current_exe()
        .unwrap()
        .parent()
        .and_then(|p| p.parent())
        .map(|p| p.join("alm"))
        .expect("no alm binary in the test executable's profile dir")
}

fn leak_of(stderr: &str) -> u32 {
    stderr
        .lines()
        .find_map(|l| {
            let rest = l.strip_prefix("alm leak error: ")?;
            rest.split_whitespace().next()?.parse().ok()
        })
        .unwrap_or(0)
}

/// The green-path core: build rc 0, run rc 0, exact stdout, no fatal,
/// leak 0.
fn f4_assert_run(name: &str, source: &str, want_stdout: &str) -> F4Run {
    let r = f4_run(name, source);
    assert!(
        r.build_ok,
        "{name}: the build must succeed (no backend ICE): {}",
        r.build_err
    );
    assert_eq!(r.code, 0, "{name}: rc {}: {}", r.code, r.stderr);
    assert_eq!(r.stdout, want_stdout, "{name}: stdout {:?}", r.stdout);
    assert!(
        !r.stderr.contains("alm fatal:"),
        "{name}: fatal: {}",
        r.stderr
    );
    assert_eq!(
        leak_of(&r.stderr),
        0,
        "{name}: leak {}: {}",
        leak_of(&r.stderr),
        r.stderr
    );
    r
}

/// The negative-path core: the build must REFUSE with the exact law
/// and no ICE (no Rust panic, no backend crash).
fn f4_assert_refuse(name: &str, source: &str, want_msg: &str) {
    let r = f4_run(name, source);
    assert!(
        !r.build_ok,
        "{name}: the build must refuse, but it compiled and ran {:?}",
        r.stdout
    );
    assert!(
        r.build_err.contains(want_msg),
        "{name}: the refusal must name the law: {}",
        r.build_err
    );
    assert!(
        !r.build_err.contains("panicked at"),
        "{name}: a refusal must never ICE: {}",
        r.build_err
    );
}

/// The template compositor — the shared factory block glued ahead of
/// a pin's tail, with the truth-value placeholder substituted.
fn compose(flag: &str, parts: &[&str]) -> String {
    parts.concat().replace("FLAG", flag)
}

const TIER2_RETURN: &str =
    "cannot return a closure from inside a conditional arm or loop body (Tier 2 / F4)";
const TIER2_ASSIGN: &str = "cannot assign a closure to outer local 'g' from inside a conditional arm or loop body (Tier 2 / F4)";
const TIER2_MOUNT: &str =
    "cannot store a closure in a table literal inside a conditional arm or loop body (Tier 2 / F4)";
const W10_COMPUTED: &str = "a closure value enters only a record's literal fields — computed cells carry scalars and tables";
const W11_EXTRACTION: &str =
    "the face rides the field — a closure field cannot be extracted into a name";
const W13_BOUNDARY: &str = "got Closure";
const W18_PRINT: &str = "cannot print a closure — call it, alias it, or store it in a record field";

/// The shared factories: a closure over its own boxed seed — `g()`
/// reads (or bumps) and returns `seed.n`, so each pin's stdout names
/// exactly which env survived the joins and reclaims. The named-local
/// spelling keeps W9/W8 (T1.5's inline-literal walls) out of F4's
/// face.
const MAKE_READ: &str = "\
local function make(v)
    local seed = { n = v }
    local f = function()
        return seed.n
    end
    return f
end
";

const MAKE_BUMP: &str = "\
local function make(v)
    local seed = { n = v }
    local f = function()
        seed.n = seed.n + 1
        return seed.n
    end
    return f
end
";

// ------------------------------------------------------------------
// Group A — arm-minted escapes (taken AND untaken arms)
// ------------------------------------------------------------------

/// Pin A1 (negative, the oversight's mandated shape): the early
/// `return f` inside the arm PLUS the straight-line fallthrough
/// `return h` — two DIFFERENT fn bodies meet at one call site. Card
/// F6b Stage 2a: the join dispatches (see Pin A1's note) — the J4
/// dominance face these edges exercise rides the return-fold fat
/// mint. The J4 face is covered mono-body by Pin A2.
const A1_TAIL: &str = "\
local function pick(flag)
    if flag then
        local f = function()
            return 1
        end
        return f
    end
    local h = function()
        return 2
    end
    return h
end
local g = pick(FLAG)
print(g())
";

/// Pin A1 (negative→positive): the early-return AND fallthrough
/// divergent join — two DIFFERENT fn bodies meet at one call site.
/// Card F6b Stage 2a (the W6 lift): the divergent-expansions law is
/// gone — the {f, h} join merges into the fat-closure set and the
/// post-return call dispatches through the fat value (the J4
/// dominance face these edges exercise rides the return-fold fat
/// mint). Both truth values run clean; the taken arm's fn answers.
#[test]
fn a1_early_return_and_fallthrough_divergent_call_dispatches() {
    f4_assert_run("a1_divergent_true", &compose("true", &[A1_TAIL]), "1\n");
    f4_assert_run("a1_divergent_false", &compose("false", &[A1_TAIL]), "2\n");
}

/// Pin A2: the call-result return from an arm (`return make(10)`) with
/// the straight-line twin after — the multi-mint multi-edge join
/// collapses onto one phi; the taken and untaken envs each answer.
const A2_TAIL: &str = "\
local function pick(flag)
    if flag then
        return make(10)
    end
    return make(20)
end
local g = pick(FLAG)
print(g())
print(g())
";

#[test]
fn a2_call_result_return_from_arm_both_truths() {
    f4_assert_run(
        "a2_call_true",
        &compose("true", &[MAKE_BUMP, A2_TAIL]),
        "11\n12\n",
    );
    f4_assert_run(
        "a2_call_false",
        &compose("false", &[MAKE_BUMP, A2_TAIL]),
        "21\n22\n",
    );
}

/// Pin A3: the arm-local ALIAS return — `f = make(7)` then
/// `alias = f` then `return alias` — the alias carries the arm-minted
/// env out on one edge with the straight-line twin after it (one
/// `fn_node`: no divergence; the J4 fold covers both edges).
const A3_TAIL: &str = "\
local function pick(flag)
    if flag then
        local f = make(7)
        local alias = f
        return alias
    end
    return make(9)
end
local g = pick(FLAG)
print(g())
";

#[test]
fn a3_alias_return_from_arm_both_truths() {
    f4_assert_run(
        "a3_alias_true",
        &compose("true", &[MAKE_BUMP, A3_TAIL]),
        "8\n",
    );
    f4_assert_run(
        "a3_alias_false",
        &compose("false", &[MAKE_BUMP, A3_TAIL]),
        "10\n",
    );
}

/// Pin A4a: the bare-decl join, teardown-only on the untaken path —
/// the merge phi feeds NULL on `flag == false`, the root drain's
/// `alm_tbl_free(NULL)` no-ops, and the guarded call never
/// dereferences. The taken twin: the phi carries the minted env and
/// the guarded call reads it.
const A4A_TAIL: &str = "\
local g
local flag = FLAG
if flag then
    g = make(5)
end
if flag then
    print(g())
else
    print(\"none\")
end
";

#[test]
fn a4a_bare_decl_join_teardown_only_and_taken() {
    f4_assert_run(
        "a4a_bare_untaken",
        &compose("false", &[MAKE_READ, A4A_TAIL]),
        "none\n",
    );
    f4_assert_run(
        "a4a_bare_taken",
        &compose("true", &[MAKE_READ, A4A_TAIL]),
        "5\n",
    );
}

/// Pin A4b: the pre-arm env + the arm overwrite — `make(0)` is
/// RECLAIMED on the true path (the pre-overwrite reclaim) and
/// SURVIVES on the false path; the merge phi carries whichever env
/// the join left.
const A4B_TAIL: &str = "\
local g = make(0)
local flag = FLAG
if flag then
    g = make(1)
end
print(g())
";

#[test]
fn a4b_pre_arm_env_with_arm_overwrite_both_truths() {
    f4_assert_run(
        "a4b_overwrite_true",
        &compose("true", &[MAKE_BUMP, A4B_TAIL]),
        "2\n",
    );
    f4_assert_run(
        "a4b_overwrite_false",
        &compose("false", &[MAKE_BUMP, A4B_TAIL]),
        "1\n",
    );
}

/// Pin A5: the outer assign inside a WHILE body — each trip reclaims
/// the previous env and folds the new mint into the loop carrier; the
/// zero-iteration twin leaves the pre-arm env untouched.
const A5_TAIL: &str = "\
local g = make(0)
local i = 0
while i < TRIPS do
    g = make((i + 1) * 10)
    i = i + 1
end
print(g())
";

#[test]
fn a5_loop_rebind_zero_one_and_five_iter() {
    f4_assert_run(
        "a5_rebind_0iter",
        &compose("", &[MAKE_BUMP, A5_TAIL]).replace("TRIPS", "0"),
        "1\n",
    );
    f4_assert_run(
        "a5_rebind_1iter",
        &compose("", &[MAKE_BUMP, A5_TAIL]).replace("TRIPS", "1"),
        "11\n",
    );
    f4_assert_run(
        "a5_rebind_5iter",
        &compose("", &[MAKE_BUMP, A5_TAIL]).replace("TRIPS", "5"),
        "51\n",
    );
}

/// Pin A5b: the bare-decl loop carrier — the header phi feeds NULL
/// before the first trip; the post-loop drain frees the last trip's
/// env once and no-ops the never-minted zero-trip path (leak 0
/// without any call).
const A5B_TAIL: &str = "\
local g
local i = 0
while i < 2 do
    g = make(i)
    i = i + 1
end
print(g())
";

#[test]
fn a5b_bare_decl_loop_carrier() {
    f4_assert_run("a5b_bare_loop", &compose("", &[MAKE_READ, A5B_TAIL]), "1\n");
}

/// Pin A6: the record-literal mount inside an arm — the env rides no
/// name, so the merge carries it out on a null-armed mount phi; the
/// field call reads it after the join on the taken path only.
const A6_TAIL: &str = "\
local rec
local flag = FLAG
if flag then
    local f = function()
        return 9
    end
    rec = { get = f }
end
if flag then
    print(rec.get())
else
    print(\"no\")
end
";

#[test]
fn a6_record_mount_in_arm_both_truths() {
    f4_assert_run("a6_mount_true", &compose("true", &[A6_TAIL]), "9\n");
    f4_assert_run("a6_mount_false", &compose("false", &[A6_TAIL]), "no\n");
}

/// Pin A7a: the two-arm SAME-factory join — `make(1)` / `make(2)` are
/// one `fn_node`; the merge collapses both mints onto one phi and
/// exactly one env exists per run.
const A7A_TAIL: &str = "\
local g
local flag = FLAG
if flag then
    g = make(1)
else
    g = make(2)
end
print(g())
";

#[test]
fn a7a_two_arm_same_factory_join_both_truths() {
    f4_assert_run(
        "a7a_join_true",
        &compose("true", &[MAKE_READ, A7A_TAIL]),
        "1\n",
    );
    f4_assert_run(
        "a7a_join_false",
        &compose("false", &[MAKE_READ, A7A_TAIL]),
        "2\n",
    );
}

/// Pin A7b (was negative): the two-arm DIFFERENT-factory join — the
/// assignment itself now compiles (the env machinery carries both
/// mints), and Card F6b Stage 2a's W6 lift dispatches the post-join
/// CALL through the fat value (the taken arm's env is the one that
/// survives; the sibling's reclaim is path-local). The run is clean;
/// `g()` discards its result, so stdout is empty.
const A7B_TAIL: &str = "\
local function makeA()
    local s = { n = 1 }
    local f = function()
        return s.n
    end
    return f
end
local function makeB()
    local s = { n = 2 }
    local f = function()
        return s.n
    end
    return f
end
local g
local flag = true
if flag then
    g = makeA()
else
    g = makeB()
end
print(g())
";

/// Pin A7b (was negative): the two-arm DIFFERENT-factory join — the
/// assignment itself now compiles (the env machinery carries both
/// mints), and Card F6b Stage 2a's W6 lift dispatches the post-join
/// CALL through the fat value (the taken arm's env is the one that
/// survives; the sibling's reclaim is path-local). The run is clean;
/// the taken arm answers `s.n` = 1.
#[test]
fn a7b_two_arm_divergent_factory_call_dispatches() {
    f4_assert_run("a7b_divergent_call", A7B_TAIL, "1\n");
}

// ------------------------------------------------------------------
// Group B — loop-rebind reclaim (outer-cell sparing, diverting edges)
// ------------------------------------------------------------------

/// Pin B1: the rebind loop over an env that ALSO captures an outer
/// boxed cell — every displaced env's own trip box dies with its
/// reclaim while the outer box is spared (the outer-cell sparing
/// invariant across rebinds), and the final call answers from the
/// surviving env.
const B1_TAIL: &str = "\
local base = { n = 100 }
local function make(v)
    local trip = { k = v }
    local f = function()
        base.n = base.n + 1
        return base.n + trip.k
    end
    return f
end
local g = make(0)
local i = 0
while i < 3 do
    g = make(i)
    i = i + 1
end
print(g())
print(base.n)
";

#[test]
fn b1_loop_rebind_outer_boxed_cell_sparing() {
    f4_assert_run("b1_outer_sparing", B1_TAIL, "103\n101\n");
}

/// Pin B2: the trip-1 `break` mid-rebind-loop — the exit phi carries
/// the current env out; the displaced ones already drained at their
/// reclaims.
const B2_TAIL: &str = "\
local g = make(0)
local i = 0
while i < 10 do
    g = make(i)
    if i == 1 then
        break
    end
    i = i + 1
end
print(g())
";

#[test]
fn b2_break_mid_rebind_loop() {
    f4_assert_run(
        "b2_break_rebind",
        &compose("", &[MAKE_READ, B2_TAIL]),
        "1\n",
    );
}

/// Pin B3: the early return mid-rebind-loop inside a function — the
/// return edge carries the current env's ANSWER while the frame's
/// envs drain on the edge.
const B3_TAIL: &str = "\
local function work()
    local g = make(0)
    local i = 0
    while i < 10 do
        g = make(i)
        if i == 2 then
            return g()
        end
        i = i + 1
    end
    return g()
end
print(work())
";

#[test]
fn b3_early_return_mid_rebind_loop() {
    f4_assert_run(
        "b3_early_return",
        &compose("", &[MAKE_READ, B3_TAIL]),
        "2\n",
    );
}

// ------------------------------------------------------------------
// Group C — W4 / p2d_6: the do-local capture escaping its block
// ------------------------------------------------------------------

/// Pin C1: the do-local captured by a fn literal assigned to an outer
/// name, called AFTER the block — the env-route rebind mounts the
/// box view through the env.
#[test]
fn c1_do_local_capture_escape() {
    f4_assert_run(
        "c1_do_local_escape",
        "\
local g
do
    local r = { v = 42 }
    g = function()
        return r.v
    end
end
print(g())
",
        "42\n",
    );
}

/// Pin C2: the same escape with MUTATION through the captured box.
#[test]
fn c2_do_local_capture_mutation() {
    f4_assert_run(
        "c2_do_local_mutation",
        "\
local g
do
    local r = { v = 1 }
    g = function()
        r.v = r.v + 10
        return r.v
    end
end
print(g())
print(g())
",
        "11\n21\n",
    );
}

/// Pin C3 (the oversight's overwrite face): the eager-mint rebind
/// cleanly RECLAIMS the prior env — `make(0)`'s seed dies at the
/// rebind, the do-local fn answers after the block.
#[test]
fn c3_do_local_capture_overwrite_reclaims_prior_env() {
    f4_assert_run(
        "c3_overwrite_reclaim",
        &compose(
            "",
            &[
                MAKE_READ,
                "\
local g = make(0)
do
    local x = 1
    g = function()
        return x
    end
end
print(g())
",
            ],
        ),
        "1\n",
    );
}

// ------------------------------------------------------------------
// Group D — diverting edges with conditionally escaping envs
// ------------------------------------------------------------------

/// Pin D1: the break edge out of a body that outer-assigns an env —
/// the lifted env skips the edge drains and rides the exit phi out.
const D1_TAIL: &str = "\
local g
local i = 0
while i < 10 do
    g = make(i)
    if i == 2 then
        break
    end
    i = i + 1
end
print(g())
";

#[test]
fn d1_break_with_conditionally_escaping_env() {
    f4_assert_run(
        "d1_break_escape",
        &compose("", &[MAKE_READ, D1_TAIL]),
        "2\n",
    );
}

/// Pin D2: the early boundary return of an arm-local closure — the
/// multi-edge return carries whichever arm answered.
const D2_TAIL: &str = "\
local function work(flag)
    if flag then
        local g = make(5)
        return g
    end
    return make(7)
end
local h = work(FLAG)
print(h())
";

#[test]
fn d2_early_boundary_return_of_arm_local_closure_both_truths() {
    f4_assert_run(
        "d2_boundary_true",
        &compose("true", &[MAKE_BUMP, D2_TAIL]),
        "6\n",
    );
    f4_assert_run(
        "d2_boundary_false",
        &compose("false", &[MAKE_BUMP, D2_TAIL]),
        "8\n",
    );
}

// ------------------------------------------------------------------
// The adopted ruling — the fn_lexical silent drop STAYS
// ------------------------------------------------------------------

/// Pin R1 (ruling): the fn-literal rebind of an outer fn name inside
/// a dead arm keeps the pre-F1 silent drop — the old fn answers, the
/// dead-branch closure never materializes. Card F6b Stage 2a: the W6
/// lift arms the VALUE flow (a name already holding a closure value
/// joins into the divergent set and dispatches); the fn-home flow
/// (the literal's own Unknown value node, this shape) keeps the
/// silent drop — the home's last-writer collapse would mislabel the
/// join, and the burial is what keeps the sealed semantics honest.
#[test]
fn ruling_fn_lexical_dead_branch_silent_drop_stays() {
    f4_assert_run(
        "ruling_lexical_dead",
        "\
local f = function() return 1 end
local x = 0
if 1 < 0 then
    f = function() return 2 end
    x = 5
end
print(f())
print(x)
",
        "1\n0\n",
    );
}

/// Pin R2 (ruling): the while-false twin — the loop never runs, the
/// old fn answers. Card F6b Stage 2a: the fn-home flow's silent drop
/// stays (see Pin R1); the W6 lift arms the VALUE flow only.
#[test]
fn ruling_fn_lexical_while_false_silent_drop_stays() {
    f4_assert_run(
        "ruling_lexical_while",
        "\
local f = function() return 1 end
local n = 0
while n > 0 do
    n = n - 1
    f = function() return 2 end
end
print(f())
",
        "1\n",
    );
}

// ------------------------------------------------------------------
// Retained walls — verbatim refusals, no ICE
// ------------------------------------------------------------------

/// W6: the multi-target call through a divergent fn join DISPATCHES
/// under the Card F6b Stage 2a lift — the {makeA-f, makeB-f} set
/// merges into the fat-closure type, the call emits the indirect
/// dispatch, and the taken arm's env is the one that survives (the
/// sibling's reclaim is path-local). The run must be clean (rc 0,
/// leak 0); `g()` discards its result, so stdout is empty.
#[test]
fn w6_divergent_multi_target_call_dispatches() {
    f4_assert_run(
        "w6_dispatch",
        "\
local function makeA()
    local s = { n = 1 }
    local f = function()
        return s.n
    end
    return f
end
local function makeB()
    local s = { n = 2 }
    local f = function()
        return s.n
    end
    return f
end
local g
if true then
    g = makeA()
else
    g = makeB()
end
g()
",
        "",
    );
}

/// W10: a closure into a computed cell keeps its refusal — F4 lifts
/// only the record-literal mount.
#[test]
fn retained_w10_computed_cell_closure_refused() {
    f4_assert_refuse(
        "retained_w10",
        "\
local t = { 0, 0 }
local f = function() return 1 end
t[0] = f
",
        W10_COMPUTED,
    );
}

/// W11: the closure face extraction keeps its refusal.
#[test]
fn retained_w11_face_extraction_refused() {
    f4_assert_refuse(
        "retained_w11",
        "\
local f = function() return 1 end
local rec = { get = f }
local h = rec.get
print(h())
",
        W11_EXTRACTION,
    );
}

/// W13: the boundary closure return keeps its refusal.
#[test]
fn retained_w13_boundary_closure_return_refused() {
    f4_assert_refuse(
        "retained_w13",
        &compose("", &[MAKE_READ, "return make(1)\n"]),
        W13_BOUNDARY,
    );
}

/// W18: printing a closure keeps its refusal.
#[test]
fn retained_w18_print_closure_refused() {
    f4_assert_refuse(
        "retained_w18",
        &compose("", &[MAKE_READ, "print(make(1))\n"]),
        W18_PRINT,
    );
}

// ------------------------------------------------------------------
// The lifted guards — their old refusals must NEVER fire again
// ------------------------------------------------------------------

/// A regression tripwire pinning the lift itself: the three Tier-2
/// messages must not appear on any F4-legal compile.
#[test]
fn lifted_guard_messages_gone() {
    for (name, source) in [
        ("tripwire_return", compose("true", &[A3_TAIL])),
        ("tripwire_assign", compose("true", &[MAKE_BUMP, A4B_TAIL])),
        ("tripwire_mount", compose("true", &[A6_TAIL])),
    ] {
        let r = f4_run(name, &source);
        assert!(
            !r.build_err.contains(TIER2_RETURN),
            "{name}: the Tier-2 return guard must stay lifted: {}",
            r.build_err
        );
        assert!(
            !r.build_err.contains(TIER2_ASSIGN),
            "{name}: the Tier-2 assign guard must stay lifted: {}",
            r.build_err
        );
        assert!(
            !r.build_err.contains(TIER2_MOUNT),
            "{name}: the Tier-2 mount guard must stay lifted: {}",
            r.build_err
        );
    }
}

// ------------------------------------------------------------------
// Oversight audit round 2 — the lowerer soundness pins
// (path-divergent reclaims, returned carriers, boxed rows)
// ------------------------------------------------------------------

const MAKE_BUMP_NAMED: &str = "\
local function make(v)
    local seed = { n = v }
    local f = function()
        seed.n = seed.n + 1
        return seed.n
    end
    return f
end
";

/// Pin E1 (Bug 1): the BOTH-arm rebind — each arm's reclaim must be
/// PATH-LOCAL (take == false): the then arm's reclaim may not retire
/// the pre-arm env's entry out from under the else arm, or the
/// c == false run leaks the make(10) env.
const E1_TAIL: &str = "\
local g = make(10)
local flag = FLAG
if flag then
    g = make(20)
else
    g = make(30)
end
print(g())
";

#[test]
fn e1_both_arm_rebind_both_truths() {
    f4_assert_run(
        "e1_both_true",
        &compose("true", &[MAKE_BUMP_NAMED, E1_TAIL]),
        "21\n",
    );
    f4_assert_run(
        "e1_both_false",
        &compose("false", &[MAKE_BUMP_NAMED, E1_TAIL]),
        "31\n",
    );
}

/// Pin E2 (Bug 1, boxed face): the single-arm rebind over a factory
/// whose table is captured by TWO closures (the shared-box borrower
/// face with the deferred detached plan) — the then arm's reclaim
/// must not consume the plan out from under the c == false run.
const E2_TAIL: &str = "\
local function make_boxed(v)
    local box = { n = v }
    local get = function()
        return box.n
    end
    local bump = function()
        box.n = box.n + 1
        return box.n
    end
    return bump
end
local g = make_boxed(10)
local flag = FLAG
if flag then
    g = make_boxed(20)
end
print(g())
";

#[test]
fn e2_single_arm_boxed_rebind_both_truths() {
    f4_assert_run("e2_boxed_true", &compose("true", &[E2_TAIL]), "21\n");
    f4_assert_run("e2_boxed_false", &compose("false", &[E2_TAIL]), "11\n");
}

/// Pin E3 (Bug 2.1): returning the loop carrier itself — the return
/// edge must NOT free the env it hands to the caller; the result phi
/// (and the caller's drain) owns it. Zero trips answer with the
/// pre-loop env, three trips with the last mint.
const E3_TAIL: &str = "\
local function make(v)
    local seed = { n = v }
    local f = function()
        return seed.n
    end
    return f
end
local function build(n)
    local g = make(0)
    local i = 0
    while i < n do
        g = make(i + 1)
        i = i + 1
    end
    return g
end
local h = build(TRIPS)
print(h())
";

#[test]
fn e3_returned_loop_carrier_zero_and_three_trips() {
    f4_assert_run(
        "e3_return_0trips",
        &compose("", &[MAKE_READ, E3_TAIL]).replace("TRIPS", "0"),
        "0\n",
    );
    f4_assert_run(
        "e3_return_3trips",
        &compose("", &[MAKE_READ, E3_TAIL]).replace("TRIPS", "3"),
        "3\n",
    );
}

/// Pin E4 (Bug 2.2): the early return of a loop-rebound closure whose
/// factory also captures an OUTER-boxed local — the return edge's
/// teardown must spare the outer box (the classified path free, not a
/// raw table_free) and leak nothing.
const E4_TAIL: &str = "\
local base = { n = 100 }
local function make(v)
    local trip = { k = v }
    local f = function()
        base.n = base.n + 1
        return base.n + trip.k
    end
    return f
end
local function work(limit)
    local g = make(0)
    local i = 0
    while i < limit do
        g = make(i)
        if i == 1 then
            return g()
        end
        i = i + 1
    end
    return g()
end
print(work(5))
print(base.n)
";

#[test]
fn e4_early_return_outer_boxed_sparing() {
    f4_assert_run("e4_outer_sparing", E4_TAIL, "102\n101\n");
}

/// Pin E5a (Bug 3, regression frame): the ZERO-trip bare-decl
/// teardown-only variant — the carrier stays NULL, the sweep's
/// carrier-loads read as verified no-ops, nothing leaks.
#[test]
fn e5a_bare_decl_zero_trip_teardown_only() {
    f4_assert_run(
        "e5a_bare_0trip",
        &compose(
            "",
            &[
                MAKE_READ,
                "\
local g
local i = 0
while i < 0 do
    g = make(i)
    i = i + 1
end
print(\"none\")
",
            ],
        ),
        "none\n",
    );
}

/// Pin E5b (Bug 3): the THREE-trip bare-decl carrier over a factory
/// whose captured table rides an env-face box (contains_tables ==
/// false) — the sweep must free each displaced trip's ROW through the
/// carrier (the runtime-displaced env's box), or N-1 rows leak.
const E5B_TAIL: &str = "\
local function make_boxed(v)
    local box = { n = v }
    local f = function()
        return box.n
    end
    return f
end
local g
local i = 0
while i < 3 do
    g = make_boxed(i)
    i = i + 1
end
print(g())
";

#[test]
fn e5b_bare_decl_boxed_rows_three_trips() {
    f4_assert_run("e5b_bare_boxed", E5B_TAIL, "2\n");
}
