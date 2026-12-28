//! Card F1's pins (V1 gate open: branch & loop scoped closures,
//! W1+W2): closures minted inside conditional arms and loop bodies are
//! legal while they stay scope-bound — called inside their arm/loop —
//! with the F2+F3 scoped drains freeing each mint at the arm close,
//! per loop iteration, and on every diverting edge (break, early
//! return). The three Tier-1 escape faces (returning a closure from an
//! arm, assigning one to an outer local, mounting one in a record
//! literal) refuse crisply at compile time (Tier 2 / F4). Every
//! positive pin asserts rc 0, the exact stdout, no fatal, leak 0;
//! every negative pin asserts a clean refusal (no ICE).

/// The build+run witness: compiles with the default dialect
/// (0-indexed lanes), runs the exe. Scratch lives only in
/// `.alm_fast/tmp` and is removed on return.
struct F1Run {
    build_ok: bool,
    build_err: String,
    code: i32,
    stdout: String,
    stderr: String,
}

fn f1_run(name: &str, source: &str) -> F1Run {
    let dir =
        std::path::Path::new("/home/halim/workspace/.alm_fast/tmp").join(format!("f1_{name}"));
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
    F1Run {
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
fn f1_assert_run(name: &str, source: &str, want_stdout: &str) -> F1Run {
    let r = f1_run(name, source);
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

/// The negative-path core: the build must REFUSE with the exact
/// Tier-2 message and no ICE (no Rust panic, no backend crash).
fn f1_assert_refuse(name: &str, source: &str, want_msg: &str) {
    let r = f1_run(name, source);
    assert!(
        !r.build_ok,
        "{name}: the build must refuse, but it compiled and ran {:?}",
        r.stdout
    );
    assert!(
        r.build_err.contains(want_msg),
        "{name}: the refusal must name the Tier-2 law: {}",
        r.build_err
    );
    assert!(
        !r.build_err.contains("panicked at"),
        "{name}: a refusal must never ICE: {}",
        r.build_err
    );
}

// The three Tier-2 refusal messages are GONE at Card F4 — the F4
// pins (f4_null_phi_reclaim.rs) own the escape matrix; the flipped
// pins below pin the lift's positive behavior.

/// Pin 1's source (the true variant): the arm mints, calls, and
/// mutates through the closure; the outer box stays live after.
const F1_IF_BODY: &str = "\
local t = { v = 3 }
if COND then
    local f = function()
        return t.v
    end
    print(\"arm:\", f())
    t.v = t.v + 1
end
print(\"after:\", t.v)
";

/// Pin 1: the same scoped-closure arm under both truth values — the
/// taken arm mints and drains its env; the untaken path touches
/// nothing.
#[test]
fn if_true_and_if_false_scoped_closure() {
    f1_assert_run(
        "f1_if_true",
        &F1_IF_BODY.replace("COND", "true"),
        "arm:\t3\nafter:\t4\n",
    );
    f1_assert_run(
        "f1_if_false",
        &F1_IF_BODY.replace("COND", "false"),
        "after:\t3\n",
    );
}

/// Pin 2's source: two sequential ifs each mint a DISTINCT closure
/// over the same outer boxed `t`; `t` is mutated and read after both.
const F1_IF_ELSE_BOX: &str = "\
local t = { v = 1 }
if t.v == 1 then
    local f = function()
        return t.v
    end
    print(\"a:\", f())
    t.v = 2
end
if t.v == 2 then
    local g = function()
        t.v = t.v + 10
        return t.v
    end
    print(\"b:\", g())
end
t.v = t.v + 100
print(\"end:\", t.v)
";

/// Pin 2: distinct arm-minted closures sharing one outer box — the
/// first arm's mint drains at its close, the second's at its own, and
/// the box survives both (outer-cell sparing) — 0 leaks, no UAF.
#[test]
fn if_else_distinct_closures_same_outer_box() {
    f1_assert_run(
        "f1_if_else_box",
        F1_IF_ELSE_BOX,
        "a:\t1\nb:\t12\nend:\t112\n",
    );
}

/// Pin 3's source: a 0-iteration loop (no mint, no drain, nothing
/// leaks) followed by a 5-iteration loop minting TWO closures per
/// trip — one over the outer boxed `base`, one over the loop-local
/// `trip` table — summing both calls per trip.
const F1_WHILE_TRIPS: &str = "\
local sum = 0
local base = { n = 0 }
local i = 0
while i < 0 do
    local f = function()
        base.n = base.n + 1
        return base.n
    end
    local trip = { k = i }
    local g = function()
        return trip.k
    end
    sum = sum + f() + g()
    i = i + 1
end
print(\"zero:\", sum)
i = 0
while i < 5 do
    local f = function()
        base.n = base.n + 1
        return base.n
    end
    local trip = { k = i }
    local g = function()
        return trip.k
    end
    sum = sum + f() + g()
    i = i + 1
end
print(\"five:\", sum)
";

/// Pin 3: zero-iter and multi-iter loops — the per-trip mints drain at
/// the body close each iteration (mint-and-drain per trip, no
/// cross-trip stranding) — 0 leaks, exact sum.
#[test]
fn while_zero_iter_and_multi_iter_closure() {
    f1_assert_run("f1_while_trips", F1_WHILE_TRIPS, "zero:\t0\nfive:\t25\n");
}

/// Pin 4's source: a numeric `for` (the While desugar) minting and
/// calling a closure per trip, with the trip-4 `break` firing the
/// diverting-edge drain mid-loop.
const F1_FOR_BREAK: &str = "\
local sum = 0
for i = 0, 10 do
    local f = function()
        return i * 2
    end
    sum = sum + f()
    if i == 3 then
        break
    end
end
print(sum)
";

/// Pin 4: the for-loop closure mint drains on the break edge exactly
/// like the fall-through (take == false preview + close retire) —
/// 0 leaks, exact partial sum.
#[test]
fn for_loop_closure_with_mid_loop_break() {
    f1_assert_run("f1_for_break", F1_FOR_BREAK, "12\n");
}

/// Pin 5's source: a function whose `if` arm calls its closure and
/// takes an EARLY non-boundary `return` — the return edge and the arm
/// close each drain their own path's copy.
const F1_ARM_EARLY_RETURN: &str = "\
local function work(flag)
    if flag then
        local f = function()
            return 7
        end
        local r = f()
        return r
    end
    return 0
end
print(work(true))
print(work(false))
";

/// Pin 5: the early return crosses the arm with the env draining on
/// the edge (take == false) and at the close on the other path —
/// 0 leaks, both truth values exact.
#[test]
fn fn_with_if_arm_early_return_and_closure() {
    f1_assert_run("f1_arm_early_return", F1_ARM_EARLY_RETURN, "7\n0\n");
}

/// Pin 6's source (W2): `make()` — called from an `if` arm AND from a
/// 3-iteration `while` body — creates and returns a closure from its
/// own LINEAR body; the callee's return lift parks the env at the
/// caller's arm/loop scope.
const F1_W2_CALLEE: &str = "\
local function make()
    local seed = { v = 40 }
    local f = function()
        seed.v = seed.v + 2
        return seed.v
    end
    return f
end
local sum = 0
if true then
    local m = make()
    sum = sum + m()
end
local i = 0
while i < 3 do
    local m = make()
    sum = sum + m()
    i = i + 1
end
print(sum)
";

/// Pin 6: W2 — a callee expanded from inside an arm/loop legitimately
/// returns its own body-minted closure (the cond_floors entry below
/// the expansion base is the caller's, not the callee's) — 0 leaks,
/// no SSA dominance error.
#[test]
fn w2_callee_returning_closure_called_from_if_and_while() {
    f1_assert_run("f1_w2_callee", F1_W2_CALLEE, "168\n");
}

/// Pin 7's source: an `if` inside a `while` whose closure captures a
/// read-only outer scalar (the on-the-fly box face) AND a mutable
/// outer table (the boxed-cell face) — trips 0 and 2 mint, trip 1
/// skips.
const F1_NESTED_CAPTURES: &str = "\
local base = { n = 0 }
local scale = 4
local i = 0
local total = 0
while i < 3 do
    if i ~= 1 then
        local f = function()
            return scale * 10 + base.n
        end
        total = total + f()
    end
    base.n = base.n + 1
    i = i + 1
end
print(total)
";

/// Pin 7: nested if-in-while over both capture flavors — the skipped
/// trip mints nothing, the taken trips drain at the arm closes —
/// 0 leaks, no UAF, exact total.
#[test]
fn nested_if_in_while_unboxed_and_boxed_captures() {
    f1_assert_run("f1_nested_captures", F1_NESTED_CAPTURES, "82\n");
}

/// Pin 8 (FLIPPED at Card F4): returning the arm's closure is legal —
/// the null-phi join carries the arm-minted env out on the return
/// edge and the run answers exactly (the old Tier-2 refusal is gone;
/// the F4 pins in f4_null_phi_reclaim.rs own the escape matrix).
#[test]
fn flipped_f4_closure_return_from_if_arm() {
    f1_assert_run(
        "f1_flipped_return",
        "\
local function make()
    local seed = { v = 1 }
    local f = function()
        return seed.v
    end
    return f
end
local function pick(flag)
    if flag then
        local f = make()
        return f
    end
    return make()
end
local g = pick(true)
print(g())
",
        "1\n",
    );
}

/// Pin 9 (FLIPPED at Card F4): assigning a callee-returned closure to
/// an outer local from inside an arm is legal — the merge phi joins
/// the arm's env with the bare-decl NULL and the root drain frees
/// exactly once (the bare decl replaces the old `local g = 0`: a
/// closure cannot unify into an Int home).
#[test]
fn flipped_f4_closure_outer_assign_from_if_arm() {
    f1_assert_run(
        "f1_flipped_outer_assign",
        "\
local function make()
    local seed = { v = 1 }
    local f = function()
        return seed.v
    end
    return f
end
local g
if true then
    g = make()
end
print(g())
",
        "1\n",
    );
}

/// Pin 10 (FLIPPED at Card F4): mounting the arm's closure into a
/// record literal is legal — the mount rides a null-armed phi at the
/// merge and the record's field call reads it after the join.
#[test]
fn flipped_f4_closure_record_mount_in_if_arm() {
    f1_assert_run(
        "f1_flipped_mount",
        "\
local rec
local flag = true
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
",
        "9\n",
    );
}

/// Pin 11's source: the ALIAS return hole — `alias` is not an
/// fn-name binding (`resolves_to_fn` false), but it is declared
/// INSIDE the arm and carries the arm-minted env out on the return.
const F1_REFUSE_ALIAS_RETURN: &str = "\
local function make()
    local seed = { v = 1 }
    local f = function()
        return seed.v
    end
    return f
end
local function pick(flag)
    if flag then
        local f = make()
        local alias = f
        return alias
    end
    return make()
end
local g = pick(true)
print(g())
";

/// Pin 12's source: the CALL return hole — `return make()` mints the
/// arm-scoped env through a call, not an identifier use.
const F1_REFUSE_CALL_RETURN: &str = "\
local function make()
    local seed = { v = 1 }
    local f = function()
        return seed.v
    end
    return f
end
local function pick(flag)
    if flag then
        return make()
    end
    local h = make()
    return h
end
print(pick(true))
";

/// Pin 11 (FLIPPED at Card F4): the alias return of an arm-minted
/// closure is legal — the alias's register rides the return edge and
/// the fold names the result phi.
#[test]
fn flipped_f4_closure_alias_return_from_if_arm() {
    f1_assert_run(
        "f1_flipped_alias_return",
        &F1_REFUSE_ALIAS_RETURN.replace("print(pick(true))", "local g = pick(true)\nprint(g())"),
        "1\n",
    );
}

/// Pin 12 (FLIPPED at Card F4): the call-result return of an
/// arm-minted closure is legal — the use-site mint rides the return
/// edge and the caller calls through the folded result phi (the
/// direct `print(pick(true))` spelling stays refused: printing a
/// closure is W18's, untouched).
#[test]
fn flipped_f4_closure_call_return_from_if_arm() {
    f1_assert_run(
        "f1_flipped_call_return",
        &F1_REFUSE_CALL_RETURN.replace("print(pick(true))", "local g = pick(true)\nprint(g())"),
        "1\n",
    );
}
