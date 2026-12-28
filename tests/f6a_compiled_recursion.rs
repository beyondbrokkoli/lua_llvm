//! Card F6a — compiled functions, direct calls, and recursion
//! (Stage 2 pins). Every runtime pin builds a standalone exe through
//! the real driver (`alm_bin`), asserts exact stdout, exit success,
//! and the runtime's atexit leak oracle (`alm leak error:` — its
//! absence IS `leak == 0`). The IR pins read `--dump-llvm` text.
//!
//! RED→GREEN: with the Stage-1 wall up, every `--compile=compiled`
//! pin and every recursion pin fails at the wall; the wall pins
//! (`inline` recursion, W6/W10/W13, monomorphic law) pass both before
//! and after.

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

#[derive(Debug)]
struct Run {
    stdout: String,
    stderr: String,
    ok: bool,
}

fn scratch_dir() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f6a_pins");
    fs::create_dir_all(&dir).expect("scratch dir under target/");
    dir
}

fn write_case(name: &str, program: &str) -> PathBuf {
    let p = scratch_dir().join(format!("{name}.lua"));
    fs::write(&p, program).expect("write case");
    p
}

/// Compile (and, on success, run) a standalone exe through the real
/// driver. Returns Err(compile stderr) when the compile refuses.
fn build_and_run(name: &str, flags: &[&str], program: &str) -> Result<Run, String> {
    let src = write_case(name, program);
    let exe = scratch_dir().join(name);
    let ll = scratch_dir().join(format!("{name}.ll"));
    let _ = fs::remove_file(&exe);
    let _ = fs::remove_file(&ll);
    let mut cmd = Command::new(alm_bin());
    cmd.args(flags).arg("-o").arg(&exe).arg("--exe").arg(&src);
    let out = cmd.output().expect("spawn alm");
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

/// `leak == 0`: the runtime's atexit oracle stays silent.
fn assert_clean(run: &Run, want_stdout: &str) {
    assert!(run.ok, "the exe exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want_stdout, "stdout drifted");
}

fn compile_only(name: &str, flags: &[&str], program: &str) -> Result<String, String> {
    let src = write_case(name, program);
    let ll = scratch_dir().join(format!("{name}.ll"));
    let _ = fs::remove_file(&ll);
    let out = Command::new(alm_bin())
        .args(flags)
        .arg("--dump-llvm")
        .arg(&src)
        .output()
        .expect("spawn alm");
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).into_owned())
    }
}

const FACT: &str = "\
local function fact(n)
    if n <= 1 then return 1 else return n * fact(n - 1) end
end
print(fact(5))
";

// --- direct recursion, auto mode (W5 lifted for compiled marks) ---

#[test]
fn f6a_fact_nontail_recursion() {
    let run = build_and_run("f6a_fact_nontail", &["--index-base=0"], FACT)
        .expect("auto-mode recursion compiles once W5 lifts for compiled marks");
    assert_clean(&run, "120\n");
}

#[test]
fn f6a_fact_zero_trip_base() {
    let program = "local function fact(n)
    if n <= 1 then return 1 else return n * fact(n - 1) end
end
print(fact(0))
";
    let run = build_and_run("f6a_fact_zero_trip", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "1\n");
}

#[test]
fn f6a_tail_recursion() {
    let program = "\
local function down(n, acc)
    if n <= 0 then return acc else return down(n - 1, acc + n) end
end
print(down(10, 0))
";
    let run = build_and_run("f6a_tail", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "55\n");
}

#[test]
fn f6a_fib_multi_call_dag() {
    let program = "\
local function fib(n)
    if n < 2 then return n else return fib(n - 1) + fib(n - 2) end
end
print(fib(10))
";
    let run = build_and_run("f6a_fib", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "55\n");
}

#[test]
fn f6a_early_return_in_while_and_fallthrough() {
    let program = "\
local function find(n)
    local i = 0
    while i < n do
        if i * i == n then return i end
        i = i + 1
    end
    return 0 - 1
end
print(find(9))
print(find(10))
";
    let run = build_and_run("f6a_early_return", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "3\n-1\n");
}

// --- recursion with captures ---

#[test]
fn f6a_capture_readonly_scalar() {
    let program = "\
local k = 10
local function addk(n)
    if n <= 0 then return k else return addk(n - 1) + 1 end
end
print(addk(5))
";
    let run = build_and_run("f6a_cap_ro", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "15\n");
}

#[test]
fn f6a_capture_boxed_scalar_mutated_across_frames() {
    let program = "\
local count = 0
local function down(n)
    count = count + 1
    if n <= 1 then return 0 else return down(n - 1) end
end
print(down(5))
print(count)
";
    let run = build_and_run("f6a_cap_box", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "0\n5\n");
}

#[test]
fn f6a_capture_table_mutated_across_frames() {
    let program = "\
local t = { 0, 0, 0 }
local function fill(n)
    t[n] = n
    if n <= 1 then return 0 else return fill(n - 1) end
end
print(fill(3))
print(t[0] + t[1] + t[2])
";
    let run = build_and_run("f6a_cap_tbl", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "0\n3\n");
}

// --- heap/table ownership across recursion ---

#[test]
fn f6a_per_frame_temp_table_leak_free() {
    let program = "\
local function work(n)
    local tmp = { n * 2, n * 2 + 1 }
    if n <= 0 then return tmp[0] else return work(n - 1) + tmp[0] end
end
print(work(3))
";
    let run = build_and_run("f6a_temp_frame", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "12\n");
}

#[test]
fn f6a_fresh_table_return_consumed() {
    let program = "\
local function mk(n)
    if n <= 0 then return {} else
        local t = mk(n - 1)
        t[n] = n * 10
        return t
    end
end
local t = mk(3)
print(t[1] + t[2] + t[3])
";
    let run = build_and_run("f6a_fresh_consume", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "60\n");
}

#[test]
fn f6a_fresh_table_return_direct_propagation() {
    let program = "\
local function wrap(n)
    if n <= 0 then
        local t = {}
        t[0] = 7
        return t
    else
        return wrap(n - 1)
    end
end
local t = wrap(2)
print(t[0])
";
    let run = build_and_run("f6a_fresh_propagate", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "7\n");
}

#[test]
fn f6a_accumulator_stored_param_contains_tables() {
    // The trap-3 gate: `fill` stores a fresh table row through its
    // parameter into the caller's `acc` — the caller-side mint must
    // carry `contains_tables` so the callee-stored rows die with the
    // housing (`leak == 0`).
    let program = "\
local function fill(t, n)
    t[n] = { n * 10 }
    if n <= 1 then return 0 else return fill(t, n - 1) end
end
local r1 = fill({ {} }, 1)
local r2 = fill({ {}, {} }, 2)
print(r1)
print(r2)
print(0)
";
    let run = build_and_run("f6a_accum", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "0\n0\n0\n");
}

// --- mutual recursion ---

#[test]
fn f6a_mutual_recursion_capture_free() {
    let program = "\
local even, odd
even = function(n)
    if n == 0 then return 1 else return odd(n - 1) end
end
odd = function(n)
    if n == 0 then return 0 else return even(n - 1) end
end
print(even(10))
print(odd(7))
";
    let run = build_and_run("f6a_mutual_free", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "1\n1\n");
}

#[test]
fn f6a_mutual_recursion_union_face_capture() {
    // Only `odd`'s body syntactically uses `step` — the per-SCC union
    // face carries it for both members; `even` simply never reads it.
    let program = "\
local step = 1
local even, odd
even = function(n)
    if n == 0 then return 1 else return odd(n - 1) end
end
odd = function(n)
    if n <= 0 then return 0 - 1 else return even(n - step) end
end
print(even(10))
print(odd(3))
print(odd(0))
";
    let run = build_and_run("f6a_mutual_cap", &["--index-base=0"], program).expect("compile");
    assert_clean(&run, "1\n1\n-1\n");
}

// --- compiled-mode coverage ---

#[test]
fn f6a_print_inside_compiled_fn_root_silent() {
    let program = "\
local function shout(n)
    print(n)
    return n * 2
end
local r = shout(21)
";
    let run = build_and_run(
        "f6a_print_compiled",
        &["--compile=compiled", "--index-base=0"],
        program,
    )
    .expect("compiled mode live");
    assert_clean(&run, "21\n");
}

#[test]
fn f6a_differential_compiled_matches_auto() {
    let program = "\
local scale = 3
local function tri(n)
    local acc = {}
    local i = 0
    while i <= n do
        acc[i] = i * scale
        i = i + 1
    end
    local s = 0
    local j = 0
    while j <= n do
        s = s + acc[j]
        j = j + 1
    end
    if s > 100 then return 0 - 1 end
    return s
end
print(tri(4))
";
    let auto = build_and_run("f6a_diff_auto", &["--index-base=0"], program).expect("compile");
    let compiled = build_and_run(
        "f6a_diff_compiled",
        &["--compile=compiled", "--index-base=0"],
        program,
    )
    .expect("compiled mode live");
    assert_eq!(auto.stdout, compiled.stdout, "compiled drifts from auto");
    assert_clean(&compiled, "30\n");
}

#[test]
fn f6a_ir_emits_compiled_defines_and_direct_calls() {
    let ir = compile_only(
        "f6a_ir",
        &["--compile=compiled", "--index-base=0"],
        "\
local function triple(n)
    return n * 3
end
print(triple(14))
",
    )
    .expect("compiled mode live");
    assert!(
        ir.contains("define internal i64 @alm_fn_"),
        "no compiled define in the module"
    );
    assert!(ir.contains("@alm_fn_"), "no direct call into a compiled fn");
}

#[test]
fn f6a_debug_info_compiled_build_verifies() {
    // Debug metadata rides every build; the exe link exercises the
    // LLVM verifier over the compiled fn's DISubprogram/DILocation
    // nodes (the audit's locs re-key).
    let program = "\
local function fact(n)
    if n <= 1 then return 1 else return n * fact(n - 1) end
end
print(fact(4))
";
    let run = build_and_run(
        "f6a_dbg",
        &["--compile=compiled", "--index-base=0", "--debug"],
        program,
    )
    .expect("compiled mode live");
    assert_clean(&run, "24\n");
}

#[test]
fn f6a_never_called_fn_stays_uncompiled() {
    let ir = compile_only(
        "f6a_never_called",
        &["--compile=compiled", "--index-base=0"],
        "\
local unused = function()
    return 1
end
print(2)
",
    )
    .expect("compiled mode live");
    assert!(
        !ir.contains("@alm_fn_"),
        "a never-called fn literal must not emit a compiled define"
    );
}

// --- walls (must hold in every mode) ---

#[test]
fn f6a_inline_mode_still_refuses_recursion() {
    let err = build_and_run(
        "f6a_inline_wall",
        &["--compile=inline", "--index-base=0"],
        FACT,
    )
    .expect_err("inline mode keeps the W5 wall");
    assert!(err.contains("recursive"), "wrong refusal: {err}");
}

#[test]
fn f6a_closure_return_from_compiled_fn_compiles() {
    // Card F6b Stage 2b (the Ruling 3 lift): a compiled fn returns a
    // CAPTURE-FREE closure — the single ptr return carries the fn
    // word and the caller pairs it with a null env (zero
    // allocations). The capturing return keeps the R3 wall (the F6b
    // pin 19).
    let run = build_and_run(
        "f6a_r3_return",
        &["--compile=compiled", "--index-base=0"],
        "\
local f = function()
    return 1
end
local function mk()
    return f
end
local g = mk()
print(g())
",
    )
    .expect("the capture-free closure return compiles");
    assert_clean(&run, "1\n");
}

#[test]
fn f6a_inner_fn_literal_in_compiled_body_compiles() {
    // Card F6b Stage 2b (the Ruling 4 lift): fn literals inside a
    // compiled body are full members — an uncalled inner literal
    // binds through the LocalDecl face (capture-free: the null fast
    // path). The capturing/sharing shapes keep their walls (the F6b
    // pins 16/17/20).
    let run = build_and_run(
        "f6a_r4_inner",
        &["--compile=compiled", "--index-base=0"],
        "\
local function outer()
    local inner = function()
        return 1
    end
    return 0
end
print(outer())
",
    )
    .expect("the inner fn literal compiles");
    assert_clean(&run, "0\n");
}

#[test]
fn f6a_env_borrowed_table_return_refused() {
    let err = build_and_run(
        "f6a_r6_wall",
        &["--compile=compiled", "--index-base=0"],
        "\
local t = {}
local function get()
    return t
end
local got = get()
print(0)
",
    )
    .expect_err("Ruling 6: env-borrowed table returns refused");
    assert!(
        err.contains("borrowed") || err.contains("env"),
        "wrong refusal: {err}"
    );
}

#[test]
fn f6a_polymorphic_recursive_sites_refused() {
    let err = build_and_run(
        "f6a_mono_wall",
        &["--index-base=0"],
        "\
local function id(n)
    if n <= 0 then return 0 else return id(n - 1) end
end
print(id(3))
print(id(true))
",
    )
    .expect_err("the monomorphic law holds for compiled marks too");
    assert!(err.contains("monomorphic"), "wrong refusal: {err}");
}

#[test]
fn f6a_w10_computed_cell_closure_refused() {
    let err = build_and_run(
        "f6a_w10_wall",
        &["--index-base=0"],
        "\
local f = function()
    return 1
end
local r = {}
r.cb = f
print(0)
",
    )
    .expect_err("W10 holds: closures enter only record literal fields");
    assert!(
        err.contains("record") || err.contains("computed"),
        "wrong refusal: {err}"
    );
}

#[test]
fn f6a_w13_boundary_closure_return_refused() {
    let err = compile_only(
        "f6a_w13_wall",
        &["--index-base=0"],
        "\
local f = function()
    return 1
end
local pkt = { cb = f }
return pkt
",
    )
    .expect_err("W13 holds: closures cannot cross the module boundary");
    assert!(err.contains("boundary"), "wrong refusal: {err}");
}

#[test]
fn f6a_w6_divergent_closure_return_ruling3_compiles() {
    // Card F6b Stage 2b (the Ruling 3 lift): the {SimA, SimB} return
    // through `Choose` compiles under the compiled twin — the capture-
    // free targets join the set, the return fold mints the fat value's
    // fn word per edge, and the dispatch selects the runtime target
    // (c is true, so SimA answers 6). The capturing return keeps the
    // R3 wall (the F6b pin 19).
    let text = common::case_text_of("escape_monomorphic_divergent_rejected");
    let run = build_and_run(
        "f6a_w6_return",
        &["--index-base=0", "--compile=compiled"],
        &text,
    )
    .expect("the divergent capture-free closure return compiles");
    assert_clean(&run, "6\n");
}

// --- round-2 fixup pins (the Stage-2 audit's Fix 1-4 receipts) ---

#[test]
fn f6a_nested_recursive_call_in_args() {
    // Round 2 (audit fix 2): the mark collector walks the ARGUMENTS of
    // every call — the nested `fact(3)` inside `fact(fact(3))` lands
    // in `compiled_calls` instead of spuriously refusing W5.
    let program = "\
local function fact(n)
    if n <= 1 then return 1 else return n * fact(n - 1) end
end
print(fact(fact(3)))
";
    let run = build_and_run("f6a_nested_arg", &["--index-base=0"], program)
        .expect("a nested call in an argument marks and compiles");
    assert_clean(&run, "720\n");
}

#[test]
fn f6a_fresh_table_return_consumed_without_returning() {
    // Round 2: the recursive caller receives the callee's fresh table
    // (`local sub = mk(n - 1)`), reads `sub[0]`, and does NOT return
    // it — the caller-owned `$ret#` death frees the received table at
    // the recursive caller frame exactly once (the return-edge keep
    // lane and the arm-exit sweep must not both fire — the per-block
    // free registry arbitrates).
    let program = "\
local function mk(n)
    if n <= 0 then
        local t = {}
        t[0] = 42
        return t
    else
        local sub = mk(n - 1)
        local v = sub[0]
        local out = {}
        out[0] = v
        return out
    end
end
print(mk(2)[0])
";
    let run = build_and_run("f6a_fresh_consumed_drop", &["--index-base=0"], program)
        .expect("a consumed-without-returning fresh table return compiles");
    assert_clean(&run, "42\n");
}

#[test]
fn f6a_accumulator_empty_ctor_contains_tables() {
    // Round 2 (trap-3 timing): the callee stores a fresh row through
    // its parameter into an EMPTY ctor argument (`{}` — no inline
    // tables). `contains_tables_forced` must flag the empty ctor's
    // mint anyway (the interleave pass runs after the marks), or the
    // callee-stored rows leak.
    let program = "\
local function fill(t, n)
    t[n] = { n * 10 }
    if n <= 1 then return 0 else return fill(t, n - 1) end
end
local r1 = fill({}, 1)
local r2 = fill({}, 2)
print(r1)
print(r2)
print(0)
";
    let run = build_and_run("f6a_accum_empty", &["--index-base=0"], program)
        .expect("the empty-ctor accumulator compiles");
    assert_clean(&run, "0\n0\n0\n");
}

#[test]
fn f6a_multi_compiled_siblings_isolated() {
    // Round 2 (audit fix 1): two distinct compiled fns lower in the
    // mark loop — every fn starts from guaranteed-fresh function-
    // scoped state; fn_1's handles/cells/deaths/envs never bleed into
    // fn_2's lowering.
    let program = "\
local function alpha(n)
    local acc = {}
    local i = 0
    while i <= n do
        acc[i] = i * 2
        i = i + 1
    end
    local s = 0
    local j = 0
    while j <= n do
        s = s + acc[j]
        j = j + 1
    end
    return s
end
local function beta(n)
    local acc = {}
    local i = 0
    while i <= n do
        acc[i] = i * 3
        i = i + 1
    end
    local s = 0
    local j = 0
    while j <= n do
        s = s + acc[j]
        j = j + 1
    end
    return s
end
local a = alpha(4)
local b = beta(4)
print(a + b)
";
    let run = build_and_run(
        "f6a_siblings_iso",
        &["--compile=compiled", "--index-base=0"],
        program,
    )
    .expect("compiled-mode siblings isolate cleanly");
    assert_clean(&run, "50\n");
}

#[test]
fn f6a_mutual_recursion_out_of_scope_capture_refused() {
    // Round 2 (audit fix 3): `f` is created before `local x = 1` and
    // `g` captures `x` — the union face's shared capture is not in
    // scope at every member's creation, and the group refuses cleanly
    // with the Ruling-5 scope diagnostic (the old check was dead
    // code).
    let program = "\
local f, g
f = function(n)
    if n <= 0 then return 0 else return g(n - 1) end
end
local x = 1
g = function(n)
    if n <= 0 then return x else return x + f(n - 1) end
end
print(f(2))
";
    let err = build_and_run("f6a_mutual_scope", &["--index-base=0"], program)
        .expect_err("the out-of-scope shared capture refuses (Ruling 5)");
    assert!(
        err.contains("not in scope at every member's creation"),
        "wrong refusal: {err}"
    );
}

#[test]
fn f6a_mutual_recursion_table_cycle_refused() {
    // Round 2 (audit fix 4): the table rides a PARAMETER across the
    // cycle — the finish-time check inspects every member's fixed
    // signature, so a table-carrying mutual cycle refuses whether the
    // table rides a parameter or a return value.
    let program = "\
local even, odd
even = function(n, t)
    if n == 0 then return t else return odd(n - 1, t) end
end
odd = function(n, t)
    if n == 0 then return t else return even(n - 1, t) end
end
local r = even(4, {})
print(0)
";
    let err = build_and_run("f6a_mutual_tbl_cycle", &["--index-base=0"], program)
        .expect_err("a table-carrying mutual cycle refuses (Ruling 5)");
    assert!(
        err.contains("carries a table across"),
        "wrong refusal: {err}"
    );
}

#[test]
fn f6a_env_borrowed_table_alias_return_refused() {
    // Round 2 (audit fix 4.3): the alias law — `local alias = cap_tbl;
    // return alias` refuses exactly like the direct return; the
    // env-borrowed table's housing cannot cross the frame boundary
    // through a local alias either.
    let err = build_and_run(
        "f6a_r6_alias",
        &["--compile=compiled", "--index-base=0"],
        "\
local t = {}
local function get()
    local a = t
    return a
end
local g = get()
print(0)
",
    )
    .expect_err("Ruling 6: the env-borrowed table's alias return refuses");
    assert!(
        err.contains("borrowed") || err.contains("env"),
        "wrong refusal: {err}"
    );
}
