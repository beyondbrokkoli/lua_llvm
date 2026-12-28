//! Card F2+F3's pins (scoped env drains, outer-cell sparing, escape
//! lifting): a minted env drains at its declaring scope's close (a
//! `do` block, a fn body's FnExit) instead of only at the root exit,
//! the outer scope's boxed bindings the dying env still mounts are
//! SPARED onto the env's free until their own scope retires them, and
//! an escaped env (returned closure, outer-assigned one) has its
//! drain stamp lifted past the closing scope. Every pin is legal
//! under V1 — straight-line `do` blocks and functions, zero
//! semicolons, explicit return values — and asserts rc 0, the exact
//! stdout, no fatal, leak 0 (the pinned green-path core).

/// The build+run witness: compiles with the default dialect
/// (0-indexed lanes), runs the exe. Scratch lives only in
/// `.alm_fast/tmp` and is removed on return.
struct F2F3Run {
    build_ok: bool,
    build_err: String,
    code: i32,
    stdout: String,
    stderr: String,
}

fn f2f3_run(name: &str, source: &str) -> F2F3Run {
    let dir =
        std::path::Path::new("/home/halim/workspace/.alm_fast/tmp").join(format!("f2f3_{name}"));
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
    F2F3Run {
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
fn f2f3_assert_run(name: &str, source: &str, want_stdout: &str) -> F2F3Run {
    let r = f2f3_run(name, source);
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

/// Pin 1's source: the env mints INSIDE the `do` block (the `f()` use
/// site), mounts the root-declared boxed `t`, is called and `t` is
/// mutated inside the block, and `t` stays read- and writable after
/// the close — the env drains at the do close with `t`'s box SPARED
/// (the outer-cell keep) until the root exit.
const F2F3_DO_LOCAL: &str = "\
local t = { v = 1 }
do
    local f = function()
        return t.v
    end
    print(\"in:\", f())
    t.v = 2
end
print(\"out:\", t.v)
t.v = t.v + 1
print(\"end:\", t.v)
";

/// Pin 2's source: the p1b face — `g` is declared OUTSIDE, the
/// closure assignment rides the update path INSIDE the `do`, and
/// `g()` is called only after the close — `g`'s closure value must
/// survive the do close and drain cleanly at the root exit.
const F2F3_DO_OUTER_ASSIGNED: &str = "\
local g = function() return 1 end
do
    g = function() return 2 end
end
print(g())
";

/// Pin 3's source: the closure inside the `do` captures a READ-ONLY
/// unboxed outer scalar — the on-the-fly box `store_env_cells` mints
/// for the face belongs to NO scope's registry and must die with the
/// env at the do close (0 leaks), while the scalar itself outlives
/// the block.
const F2F3_DO_UNBOXED_CAPTURE: &str = "\
local n = 7
do
    local f = function()
        return n * 6
    end
    print(f())
end
print(n)
";

/// Pin 4's source: `make` mints its closure (named-local form — the
/// return-position function is a parser wall) and RETURNS it; the
/// caller invokes it after `make` returned — the env's drain lifts
/// past the FnExit body close (the callee keeps nothing), and the
/// captured box rides the env to the caller's scope drain.
const F2F3_RETURNED_CLOSURE: &str = "\
local function make()
    local secret = { v = 77 }
    local f = function()
        return secret.v
    end
    return f
end
local m = make()
print(m())
";

/// Pin 5's source: the env mints INSIDE a `do` block nested in a
/// function frame, captures the function-local boxed `t`, is called
/// inside the block, and never escapes — with the escape lifts now
/// precise, the frame-local env drains at the do close while `t`
/// itself stays live: `work()` mutates and returns the table's value
/// after the close — 0 leaks, no UAF.
const F2F3_FN_LOCAL_DO: &str = "\
local function work()
    local t = { v = 5 }
    do
        local f = function()
            return t.v
        end
        print(\"in:\", f())
        t.v = 6
    end
    t.v = t.v + 1
    return t.v
end
print(work())
";

/// Pin 6's source: the table-mounted escape face — `make_api` mints
/// its closure inside a `do` block and mounts it into the returned
/// record's literal field (`rec = { get = f }` — the dialect's own
/// law: closures enter only record literal fields, never computed
/// cells, so the post-hoc `rec.get = f` spelling is a checker
/// refusal); the caller invokes `api.get()` after `make_api`
/// returned — the mounted env's drain lifts past the FnExit body
/// close and the do close alike — 0 leaks, no UAF.
const F2F3_TABLE_MOUNTED_RETURN: &str = "\
local function make_api()
    local rec
    do
        local f = function()
            return 77
        end
        rec = { get = f }
    end
    return rec
end
local api = make_api()
print(api.get())
";

/// Pin 1: the do-local env drains at the close, the outer box is
/// spared until the root exit, `t` stays live across the close —
/// 0 leaks, no UAF.
#[test]
fn do_block_local_closure_drains_at_do_close() {
    f2f3_assert_run(
        "do_block_local_closure_drains_at_do_close",
        F2F3_DO_LOCAL,
        "in:\t1\nout:\t2\nend:\t3\n",
    );
}

/// Pin 2: the p1b face — the outer-assigned closure's value survives
/// the do close and drains cleanly at the root exit — 0 leaks, no
/// UAF.
#[test]
fn do_block_outer_assigned_closure_lifts_drain() {
    f2f3_assert_run(
        "do_block_outer_assigned_closure_lifts_drain",
        F2F3_DO_OUTER_ASSIGNED,
        "2\n",
    );
}

/// Pin 3: the on-the-fly box over the unboxed read-only capture dies
/// with its env at the do close — 0 leaks, the scalar outlives the
/// block.
#[test]
fn do_block_unboxed_outer_capture_on_the_fly_box_drains() {
    f2f3_assert_run(
        "do_block_unboxed_outer_capture_on_the_fly_box_drains",
        F2F3_DO_UNBOXED_CAPTURE,
        "42\n7\n",
    );
}

/// Pin 4: the returned closure's env survives the callee's FnExit and
/// drains at the caller's scope — 0 leaks, no UAF.
#[test]
fn returned_closure_lifts_past_callee_exit() {
    f2f3_assert_run(
        "returned_closure_lifts_past_callee_exit",
        F2F3_RETURNED_CLOSURE,
        "77\n",
    );
}

/// Pin 5: the frame-local do-block env drains at the do close (the
/// precise lifts leave it stamped at the block), the function-local
/// boxed table outlives the block — 0 leaks, no UAF.
#[test]
fn fn_local_do_closure_drains_inside_fn() {
    f2f3_assert_run(
        "fn_local_do_closure_drains_inside_fn",
        F2F3_FN_LOCAL_DO,
        "in:\t5\n7\n",
    );
}

/// Pin 6: the table-mounted closure's env survives the FnExit body
/// close (the `rec.get = f` store lift) and drains at the caller's
/// scope — 0 leaks, no UAF.
#[test]
fn table_mounted_closure_return_survives_fn_exit() {
    f2f3_assert_run(
        "table_mounted_closure_return_survives_fn_exit",
        F2F3_TABLE_MOUNTED_RETURN,
        "77\n",
    );
}
