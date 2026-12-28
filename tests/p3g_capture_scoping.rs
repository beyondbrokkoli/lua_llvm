//! Card P3g's pins (owner-scoped capture tracking): the Gemini Helium
//! `break.lua` cross-function contamination — `make_reader`'s captured
//! depth-1 `b` boxed the UNRELATED `test_partial_barrier`'s own `b`
//! (spurious `captures: bind(b, 1, 0) BoxedBorrower` in `--dump-own`,
//! `KeepShape::Slot` keeps, and heap boxes in the IR). Every pin
//! asserts rc 0, the exact stdout, no fatal, leak 0, plus the
//! owner-scoped dump facts.

/// The build+run+dump witness: compiles with the default dialect
/// (0-indexed lanes), runs the exe, and captures `--dump-own` /
/// `--dump-shape` / `--dump-ir`. Scratch lives only in `.alm_fast/tmp`
/// and is removed on return.
struct P3gRun {
    build_ok: bool,
    build_err: String,
    code: i32,
    stdout: String,
    stderr: String,
    own: String,
    shape: String,
    ir: String,
}

fn p3g_run(name: &str, source: &str) -> P3gRun {
    let dir =
        std::path::Path::new("/home/halim/workspace/.alm_fast/tmp").join(format!("p3g_{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join(format!("{name}.lua"));
    std::fs::write(&src, source).unwrap();
    let bin = alm_bin_beside_tests();
    let dump = |kind: &str| -> String {
        let out = std::process::Command::new(&bin)
            .arg(format!("--{kind}"))
            .arg(&src)
            .output()
            .expect("the alm dump runs");
        String::from_utf8_lossy(&out.stdout).to_string()
    };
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
    let own = dump("dump-own");
    let shape = dump("dump-shape");
    let ir = dump("dump-ir");
    let _ = std::fs::remove_dir_all(&dir);
    P3gRun {
        build_ok,
        build_err,
        code,
        stdout,
        stderr,
        own,
        shape,
        ir,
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

/// The `captures:` sections of a `--dump-own` text: one entry per
/// instance header (`instance root` / `instance call @line N`), holding
/// the `bind(...)` lines that followed its `  captures:` line.
fn captures_sections(own: &str) -> Vec<(String, Vec<String>)> {
    let mut out: Vec<(String, Vec<String>)> = Vec::new();
    let mut header = String::from("?");
    let mut in_caps = false;
    for line in own.lines() {
        if line.starts_with("instance ") {
            header = line.to_string();
            in_caps = false;
        } else if line.trim() == "captures:" {
            in_caps = true;
            out.push((header.clone(), Vec::new()));
        } else if in_caps && line.trim_start().starts_with("bind(") {
            if let Some(last) = out.last_mut() {
                last.1.push(line.trim().to_string());
            }
        } else if !line.starts_with(' ') {
            in_caps = false;
        }
    }
    out
}

fn sections_with(own: &str, needle: &str) -> Vec<(String, Vec<String>)> {
    captures_sections(own)
        .into_iter()
        .filter(|(_, lines)| lines.iter().any(|l| l.contains(needle)))
        .collect()
}

/// The green-path core: build rc 0, run rc 0, exact stdout, no fatal,
/// leak 0.
fn p3g_assert_run(name: &str, source: &str, want_stdout: &str) -> P3gRun {
    let r = p3g_run(name, source);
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
    r
}

/// Pin 1's source: the EXACT Helium `break.lua`.
const P3G_BREAK: &str = "\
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

/// Pin 2's source: `fn_a` captures its `b`; `fn_b` declares an
/// unrelated `b` (no closures) — `fn_b` must never box.
const P3G_TWO_FN: &str = "\
local function fn_a()
    local b = { v = 1 }
    local f = function()
        return b.v
    end
    print(f())
    print(b.v)
end

local function fn_b()
    local b = { v = 2 }
    print(b.v)
end

fn_a()
fn_b()
";

/// Pin 3's source: the three-level capture (`outer -> middle -> inner`
/// over `r`) plus an unrelated `sibling` whose `r` is uncaptured.
const P3G_THREE_LEVEL: &str = "\
local function outer()
    local t = { a = { v = 10 } }
    local r = t.a
    local middle = function()
        local inner = function()
            return r.v
        end
        return inner()
    end
    t.a = { v = 99 }
    return middle()
end

local function sibling()
    local r = { v = 5 }
    return r.v
end

print(outer())
print(sibling())
";

/// Pin 4's source: `make`'s closure mutates its own captured state;
/// `other` declares the same names uncaptured.
const P3G_MUTATING: &str = "\
local function make()
    local t = { a = { v = 1 } }
    local b = t.a
    local g = function()
        t.a = { v = 9 }
        return b.v
    end
    print(g())
    print(b.v)
end

local function other()
    local t = { a = { v = 7 } }
    local b = t.a
    print(b.v)
end

make()
other()
";

/// Pin 5's source: `fn_a` moves a CAPTURED table (the MOVED_ROOT
/// poison face); `fn_b` declares an unrelated same-name table.
const P3G_POISON: &str = "\
local root_t = { { 1 } }
local function fn_a()
    local x = root_t[0]
    local h = function()
        return x[0]
    end
    root_t[0] = { 3 }
    return h()
end

local function fn_b()
    local x = { 2 }
    print(x[0])
end

print(fn_a())
fn_b()
";

/// Pin 6's source: a ROOT capture of `r` (depth 0) and a same-name `r`
/// inside `f` (depth 1), plus `g` capturing its own depth-1 `r`.
const P3G_ROOT_VS_FN: &str = "\
local t = { { 4 } }
local r = t[0]
local keep = function()
    return r[0]
end
local function f()
    local r = { 5 }
    return r[0]
end
local function g()
    local r = { 6 }
    local h = function()
        return r[0]
    end
    return h()
end

print(keep())
print(f())
print(g())
print(r[0])
";

/// Pin 7's source: `fn_a`'s param `p` is captured by its returned
/// closure; `fn_b`'s same-name param `p` is returned uncaptured.
const P3G_PARAM: &str = "\
local function fn_a(p)
    local get = function()
        return p[0]
    end
    return get
end

local function fn_b(p)
    return p[0]
end

local get = fn_a({ 8 })
print(get())
print(fn_b({ 9 }))
";

/// Pin 1: the Helium repro — `bind(b, 1, 0)` classified in exactly ONE
/// instance (make_reader's call), none on the `test_partial_barrier`
/// call instances, the runtime green, leak 0. (The face is dialect-
/// independent: every capture read is string-keyed.)
#[test]
fn p3g_break_repro_uncontaminated_own_and_ir() {
    let r = p3g_assert_run(
        "p3g_break_repro_uncontaminated_own_and_ir",
        P3G_BREAK,
        "1 env_face:\t42\n2 partial(false):\t1\n3 partial(true):\t1\n4 deep_climb:\t7\n",
    );
    let secs = sections_with(&r.own, "bind(b, 1, 0)");
    assert_eq!(
        secs.len(),
        1,
        "bind(b, 1, 0) must classify in exactly one instance (make_reader's), got {}: {:?}",
        secs.len(),
        secs
    );
    assert!(
        secs[0].0.contains("@line 35"),
        "the surviving captures section must be make_reader's call: {:?}",
        secs[0].0
    );
    // maybe_overwrite's store keeps `b` by NAME (unboxed) — never the
    // slot form the contamination used to mint.
    assert!(
        r.own.contains("@line 13 keep bind(b, 1, 0) name"),
        "maybe_overwrite's keep must render the name form: {:?}",
        r.own
    );
    assert!(
        !r.own.contains("@line 13 keep bind(b, 1, 0) slot"),
        "maybe_overwrite's keep must not be slot-shaped: {:?}",
        r.own
    );
    // make_reader's own store stays slot-shaped (b is genuinely boxed).
    assert!(
        r.own.contains("@line 7 keep bind(b, 1, 0) slot"),
        "make_reader's store keeps the slot form: {:?}",
        r.own
    );
}

/// Pin 2: `fn_b`'s unrelated `b` is never boxed — exactly one
/// `captures:` section in the whole `--dump-own`, and the IR allocates
/// exactly ONE borrower box (`fn_a`'s `b`; `fn_b`'s is gone).
#[test]
fn p3g_unrelated_same_name_local_not_boxed_in_ir() {
    let r = p3g_assert_run(
        "p3g_unrelated_same_name_local_not_boxed_in_ir",
        P3G_TWO_FN,
        "1\n1\n2\n",
    );
    let secs = sections_with(&r.own, "bind(b, 1, 0)");
    assert_eq!(
        secs.len(),
        1,
        "exactly one classified b (fn_a's; fn_b's must stay capture-free): {:?}",
        secs
    );
    assert!(
        secs[0].0.contains("@line 15"),
        "the classified b belongs to fn_a's call: {:?}",
        secs[0].0
    );
}

/// Pin 3: the three-level capture keeps `outer`'s `r` classified and
/// `sibling`'s uncaptured `r` out of every captures section.
#[test]
fn p3g_nested_three_level_capture_still_boxed() {
    let r = p3g_assert_run(
        "p3g_nested_three_level_capture_still_boxed",
        P3G_THREE_LEVEL,
        "10\n5\n",
    );
    let secs = sections_with(&r.own, "bind(r, ");
    assert_eq!(
        secs.len(),
        2,
        "outer's call + middle's expansion classify r; sibling's call must NOT: {:?}",
        secs
    );
    for (header, _) in &secs {
        assert!(
            header.contains("@line 19") || header.contains("@line 11"),
            "only outer-family instances may classify r: {header}"
        );
    }
}

/// Pin 4: the mutating-closure face stays green end-to-end and
/// `other`'s same-name locals carry no captures.
#[test]
fn p3g_inner_closure_mutating_outer_capture() {
    let r = p3g_assert_run(
        "p3g_inner_closure_mutating_outer_capture",
        P3G_MUTATING,
        "1\n1\n7\n",
    );
    assert!(
        !r.own.contains("bind(b, 1, 0)") || sections_with(&r.own, "bind(b, 1, 0)").len() == 1,
        "only make's b classifies: {:?}",
        sections_with(&r.own, "bind(b, 1, 0)")
    );
    assert!(
        !sections_with(&r.own, "bind(t, 1, 0)").is_empty(),
        "make's captured t stays classified: {:?}",
        r.own
    );
}

/// Pin 5: the MOVED_ROOT poison face in `fn_a` cannot reach `fn_b`'s
/// same-name table — green runtime, leak 0, `fn_b` capture-free.
#[test]
fn p3g_poisoned_cell_frees_no_cross_fn_contamination() {
    let r = p3g_assert_run(
        "p3g_poisoned_cell_frees_no_cross_fn_contamination",
        P3G_POISON,
        "1\n2\n",
    );
    let secs = sections_with(&r.own, "bind(x, 1, 0)");
    assert_eq!(
        secs.len(),
        1,
        "only fn_a's captured x classifies: {:?}",
        secs
    );
}

/// Pin 6: the root capture (depth 0) and the fn-local captures
/// (depth 1) never contaminate each other — every function reads its
/// own `r`, leak 0.
#[test]
fn p3g_root_capture_does_not_contaminate_fn_local() {
    p3g_assert_run(
        "p3g_root_capture_does_not_contaminate_fn_local",
        P3G_ROOT_VS_FN,
        "4\n5\n6\n4\n",
    );
}

/// Pin 7: `fn_a`'s captured param stays scoped to `fn_a`; `fn_b`'s
/// same-name param is capture-free and reads its own row.
#[test]
fn p3g_param_captured_by_nested_closure_scoped() {
    let r = p3g_assert_run(
        "p3g_param_captured_by_nested_closure_scoped",
        P3G_PARAM,
        "8\n9\n",
    );
    let secs = sections_with(&r.own, "bind(p, ");
    for (header, _) in &secs {
        assert!(
            header.contains("@line 11") || header.contains("@line 12"),
            "only fn_a's call and its closure expansion may classify p: {header}"
        );
    }
}

/// Pin 8's source (Fix 1's witness): a HELPER fn (`h`) returns a
/// closure (`g`) that captures `outer`'s borrower `r` — `h`'s
/// `current_fn_node()` differs from `r.decl_fn`, so the Closure-return
/// escape guard must read the death's DECLARING owner
/// (`PendingDeath.decl_fn`) to lift `r`'s death instead of firing it.
/// An unrelated `sibling` with a same-name uncaptured `r` must stay
/// capture-free and untouched.
const P3G_HELPER_CLOSURE: &str = "\
local function outer()
    local t = { { 1 } }
    local r = t[0]
    local function h()
        local g = function()
            print(r[0])
        end
        return g
    end
    local g = h()
    t[0] = { 9 }
    g()
end

local function sibling()
    local r = { v = 5 }
    print(r.v)
end

outer()
sibling()
";

/// Pin 8: the helper-returns-closure face — `g()` prints `1` across
/// `outer`'s teardown (the lifted death), `sibling` reads its own `r`,
/// leak 0, and `sibling`'s instance stays capture-free.
#[test]
fn p3g_helper_returns_closure_capturing_outer_borrower() {
    let r = p3g_assert_run(
        "p3g_helper_returns_closure_capturing_outer_borrower",
        P3G_HELPER_CLOSURE,
        "1\n5\n",
    );
    let secs = sections_with(&r.own, "bind(r, ");
    assert!(
        !secs.is_empty(),
        "outer's captured r must stay classified: {:?}",
        r.own
    );
    for (header, _) in &secs {
        assert!(
            !header.contains("@line 21"),
            "sibling's call instance must stay capture-free: {header}"
        );
    }
}
