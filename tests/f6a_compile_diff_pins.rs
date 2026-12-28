//! Card F6a hardening — the `--compile-diff` regression pins (Step 1,
//! Batches 1–2). Every pin drives the real driver (`alm_bin`) in
//! `--compile=compiled` and pins the observable the differential lane
//! graded: a clean compile + run with exact stdout and the atexit leak
//! oracle silent, or a clean compile-time refusal naming its wall.
//!
//! Clusters (Step-1 triage):
//! * RC-1 — the compiled env face types its captures at their
//!   CREATION site (`capture_tys` first), never the call-site
//!   lattice a shadow or a rebind taints.
//! * RC-1b — a first-dispatch compiled call's result type is the
//!   body check's own verdict (the fn_defs.ret write-back), never
//!   the fresh Unknown seed.
//! * RC-2 — a keep whose borrower lives in the caller's scopes
//!   refuses by name (the cross-frame keep the isolated compiled
//!   body cannot resolve).
//! * S3 — the compiled-frame ownership walls (W1–W7, W6', G'):
//!   cross-frame displacement, release, park, mixed-exit, severed /
//!   call-initialized / shared captures, and the per-inline-instance
//!   keep verdicts the compiled dispatch cannot mint. Every wall
//!   cites F7's interprocedural ownership summaries.

mod common;

use common::alm_bin;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn scratch_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/f6a_compile_diff_pins")
}

fn write_case(name: &str, program: &str) -> PathBuf {
    let dir = scratch_dir();
    fs::create_dir_all(&dir).expect("scratch dir under target/");
    let p = dir.join(format!("{name}.lua"));
    fs::write(&p, program).expect("write case");
    p
}

struct Run {
    stdout: String,
    stderr: String,
    ok: bool,
}

/// Compile (and, on success, run) a standalone exe through the real
/// driver in `--compile=compiled`. Err(compile stderr) on refusal.
fn build_and_run_compiled(name: &str, program: &str) -> Result<Run, String> {
    let src = write_case(name, program);
    let exe = scratch_dir().join(name);
    let _ = fs::remove_file(&exe);
    let out = Command::new(alm_bin())
        .arg("--compile=compiled")
        .arg("-o")
        .arg(&exe)
        .arg("--exe")
        .arg(&src)
        .output()
        .expect("spawn alm");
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

/// Check-only compile in `--compile=compiled`: Ok(()) or the refusal
/// stderr.
fn compile_compiled(name: &str, program: &str) -> Result<(), String> {
    let src = write_case(name, program);
    let out = Command::new(alm_bin())
        .arg("--compile=compiled")
        .arg(&src)
        .output()
        .expect("spawn alm");
    if out.status.success() {
        Ok(())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).into_owned())
    }
}

fn assert_clean(run: &Run, want_stdout: &str) {
    assert!(run.ok, "the exe exited non-zero: {}", run.stderr);
    assert!(
        !run.stderr.contains("alm leak error"),
        "LEAKED: {}",
        run.stderr
    );
    assert_eq!(run.stdout, want_stdout, "stdout drifted");
}

fn assert_refuses(name: &str, program: &str, needle: &str) {
    let err = compile_compiled(name, program).unwrap_err();
    assert!(
        err.contains(needle),
        "{name}: the refusal does not name its wall.\n-- wanted --\n{needle}\n-- got --\n{err}"
    );
    assert!(
        !err.contains("panicked at") && !err.contains("Undeclared variable"),
        "{name}: the refusal must be a clean named wall, not a crash \
         or a bare resolver error:\n{err}"
    );
}

// --- RC-1: the face types its captures at their creation site ---

#[test]
fn rc1_shadowed_capture_reads_the_creation_site_table() {
    // shadow_scalar_capture's shape: the capture's creation-site type
    // (the table) must survive the root's later shadow (`local a = 7`)
    // — the face resolves through capture_tys, never the call-site
    // lattice the shadow tainted.
    let run = build_and_run_compiled(
        "rc1_shadow_capture",
        "\
local a = { 10, 20 }
local g = function() return a[0] end
local a = 7
print(g())
",
    )
    .expect("the shadowed capture compiles at its creation-site type");
    assert_clean(&run, "10\n");
}

#[test]
fn rc1_rebound_capture_keeps_the_creation_site_type() {
    // alias_base_upval_borrower_cell's shape: a row-read capture whose
    // face went Pending under the call-site resolution compiles and
    // stores scalars through the borrowed row (scalar stores displace
    // nothing).
    let run = build_and_run_compiled(
        "rc1_borrower_cell",
        "\
local a = { {1} }
local t = a[0]
local f = function()
    local u = t
    u[1] = 7
end
f()
print(a[0][0])
",
    )
    .expect("the row-read capture compiles");
    assert_clean(&run, "1\n");
}

// --- RC-1 negative: the type law holds across the compiled body ---

#[test]
fn rc1_type_conflict_refuses_like_auto() {
    // cap_kind_change's shape: the compiled body's assignment unifies
    // against the face's declared type — the conflict fires exactly
    // like the inline path (the twin's old face went stale and died
    // of a runtime slot-type confusion instead).
    assert_refuses(
        "rc1_kind_conflict",
        "\
local n = 1
local g = function() n = true end
g()
print(n)
",
        "type conflict — Integer vs Boolean",
    );
}

// --- RC-1b: the first dispatch's result type is the body's verdict ---

#[test]
fn rc1b_first_dispatch_result_types_honestly() {
    // A compiled call's fresh table bound to a local, then indexed —
    // the local's type is the body check's OWN return type (the
    // fn_defs.ret write-back). The stale Unknown seed refused the
    // index with 'cannot index ?'.
    let run = build_and_run_compiled(
        "rc1b_result_types",
        "\
local function mk() return { 3, 5 } end
local v = mk()
print(v[0] + v[1])
",
    )
    .expect("the first dispatch's result type resolves");
    assert_clean(&run, "8\n");
}

// --- RC-2: the cross-frame keep refuses by name ---

#[test]
fn rc2_cross_frame_refusal_names_the_frame() {
    // alias_base_upval_two_call's shape: the compiled body's store
    // into a caller-owned capture displaces a row the caller's frame
    // owns — refused at the check stage by the S3 capture wall (the
    // lowerer's keep guard stays as the backstop for shapes the
    // probe cannot see).
    assert_refuses(
        "rc2_two_call",
        "\
local t = { {1} }
local r = t[0]
local f = function()
    local u = t
    u[0] = {0, 7}
end
f()
f()
print(r[0])
",
        "F7",
    );
}

// --- S3 W1: the call-site param-store wall ---

#[test]
fn s3_w1_param_store_of_housed_record_lifts_s2b1() {
    // Stage 2a pinned the param_displace_panic shape here as
    // `s3_w1_param_store_of_housed_record_refuses`; Stage 2b-1 lifts
    // it: the caller's single live borrower rides the hidden read-only
    // tail, the runtime's pointer identity spares the displaced row,
    // and the borrower's binding-keyed death frees it through the
    // detached lane. Measured before the lift: the W1 refusal.
    let run = build_and_run_compiled(
        "s3_w1_param_displace_lifted",
        "\
local a = { {1}, {2} }
local r = a[0]
local f = function(t) t[0] = {0, 7} end
f(a)
print(r[0])
",
    )
    .expect("the housed-record param store lifts through the hidden tail");
    assert_clean(&run, "1\n");
}

#[test]
fn s3_w1_fresh_ctor_argument_still_compiles() {
    // The trap-3 safe class survives the wall: a locally constructed
    // table argument's slots are the callee's to fill.
    let run = build_and_run_compiled(
        "s3_w1_fresh_ctor_arg",
        "\
local function fill(t, n)
    t[n] = { n * 10 }
    if n <= 1 then return 0 else return fill(t, n - 1) end
end
local r1 = fill({ {} }, 1)
print(r1)
",
    )
    .expect("a locally constructed table argument compiles");
    assert_clean(&run, "0\n");
}

// --- S3 W2: the captured-table row-store wall ---

#[test]
fn s3_w2_capture_row_store_refuses() {
    // closure_store_double_call's shape: the compiled body stores a
    // fresh row into a captured table whose row the caller holds.
    assert_refuses(
        "s3_w2_capture_store",
        "\
local a = { {1}, {2} }
local g = function() a[0] = {0, 7} end
local r = a[0]
g()
print(r[0])
",
        "stores a fresh row into the captured table",
    );
}

// --- S3 W3: the cross-frame release wall ---

#[test]
fn s3_w3_capture_nil_release_refuses() {
    // nil_through_closure_nokeep's shape: the compiled body releases
    // a captured table whose housing lives in the caller's frame.
    assert_refuses(
        "s3_w3_nil_release",
        "\
local a = { {5} }
local g = function() a = nil end
g()
g()
print(\"released\")
",
        "the table's housing lives in the caller's frame",
    );
}

// --- S3 W4: the interproc move/park wall ---

#[test]
fn s3_w4_param_park_refuses() {
    // p5c_move_policy_refuse's shape: the callee's param store moves
    // the caller's argument into a table slot.
    assert_refuses(
        "s3_w4_park",
        "\
local function park_it(t, u)
    t[100] = u
end
local u = {v = 1}
local t = {}
park_it(t, u)
print(u.v)
",
        "into a table slot",
    );
}

// --- S3 W5: the mixed-exit wall ---

#[test]
fn s3_w5_conditional_alias_rebind_refuses() {
    // alias_base_upval_mixed_exit_refuse's shape: the borrowed alias
    // owns a fresh row on one path and borrows the capture on the
    // other — the scope-exit ownership diverges.
    assert_refuses(
        "s3_w5_mixed_exit",
        "\
local t = { {1} }
local c = true
local f = function()
    local u = t
    if c then u = { {9} } end
end
f()
",
        "rebinds the borrowed alias",
    );
}

// --- S3 W6': the call-initialized capture wall ---

#[test]
fn s3_w6p_call_initialized_capture_refuses() {
    // cap_call_init_sever's shape: the captured binding's initializer
    // is a call — the capture's cell borrows the call's return and
    // the env-drain contract is per-creation.
    assert_refuses(
        "s3_w6p_call_init",
        "\
local function mk() return {1} end
local m = mk()
local g = function() print(m[0]) end
local h = g
g()
",
        "captures the call-initialized binding",
    );
}

// --- S3 G': the shared-capture wall ---

#[test]
fn s3_g_shared_capture_refuses() {
    // ffi_captured_alias_fill's shape: two compiled fns capture one
    // binding — each env mints its own box for it.
    assert_refuses(
        "s3_g_shared_capture",
        "\
local buf = { 0, 0 }
local g = function() buf[0] = 1 end
local f = function() local u = buf end
f()
g()
print(buf[0])
",
        "is shared by",
    );
}

// --- S3 W7: the same-frame borrow-then-store lift ---

#[test]
fn s3_w7_borrow_then_store_keeps() {
    // callee_swap_idiom's shape: the callee reads the record's row
    // into a local and stores over the slot. The Stage 2a keep plan
    // binds the borrower by scope depth and the store lowers with the
    // keep — the displaced row is spared and the read after the call
    // is honest.
    let run = build_and_run_compiled(
        "s3_w7_swap",
        "\
local a = { {1} }
local f = function(t)
    local q = t[0]
    t[0] = {0, 7}
    return q[0]
end
print(f(a))
",
    )
    .expect("the borrow-then-store shape lifts");
    assert_clean(&run, "1\n");
}

// --- S3 W7': the root-stream compiled-call-result store lift ---

#[test]
fn s3_w7p_root_call_result_store_keeps() {
    // pd_escape_tbl's shape: a root-level store over a compiled
    // call's fresh table while a same-frame local borrows the row it
    // held. The Stage 2a plan records the borrower and the root
    // frame's store lowers with the keep.
    let run = build_and_run_compiled(
        "s3_w7p_root_store",
        "\
local function mk() return { {1} } end
local m2 = mk
do
    local t = m2()
    local r = t[0]
    t[0] = {9}
    print(r[0])
end
",
    )
    .expect("the root-frame keep lifts");
    assert_clean(&run, "1\n");
}

// --- S3 W6: the severed-capture wall (live as of the Round-2 fixup) ---

#[test]
fn s3_w6_severed_capture_refuses() {
    // cap_rebind_root_two_readers' shape: the closure copies sever the
    // captured binding (two readers of one cell), and the root rebind
    // walks the poisoned shape — the compiled env drain's contract is
    // per-creation, so the capture refuses.
    assert_refuses(
        "s3_w6_severed",
        "\
local t = {1}
local g = function() print(t[0]) end
local h = g
t = {2}
h()
g()
",
        "captures the severed binding",
    );
}

// --- S3 W7: the dynamic-key store over a constant-key borrow lifts ---

#[test]
fn s3_w7_dynamic_key_over_borrow_keeps() {
    // The borrow pins a constant key; the store's key is dynamic —
    // the Stage 2a keep passes the borrower's row register and the
    // runtime's pointer-identity check detaches the displaced row
    // only when the store actually hits it: sound for every key the
    // store lands on, precise without a compile-time key.
    let run = build_and_run_compiled(
        "s3_w7_dynamic_key",
        "\
local a = { {1} }
local f = function(t, i)
    local r = t[0]
    t[i] = {9}
    return r[0]
end
print(f(a, 1))
",
    )
    .expect("the dynamic-key store over a borrow lifts");
    assert_clean(&run, "1\n");
}

// --- S3 W7: the conditional rebind rides the runtime-precise keep ---

#[test]
fn s3_w7_conditional_rebind_keeps() {
    // The borrower is re-bound inside a conditional arm — the arm may
    // not run. The Stage 2a keep passes the borrower's (join)
    // register and the runtime detaches the displaced row only when
    // that register still holds it: on the taken arm the re-bound
    // borrower holds another row and the store frees normally; on the
    // skipped arm (this spelling) the row is spared and the read is
    // honest. (The nil-retirement spelling of this shape is
    // unrepresentable — the dialect's nil law rejects the merge-point
    // read before any wall is reached.)
    let run = build_and_run_compiled(
        "s3_w7_cond_rebind",
        "\
local a = { {1}, {2} }
local f = function(t, c)
    local r = t[0]
    if c then r = t[1] end
    t[0] = {9}
    return r[0]
end
print(f(a, false))
",
    )
    .expect("the conditional-rebind shape lifts");
    assert_clean(&run, "1\n");
    // the taken arm too: the re-bound borrower holds another row, the
    // displaced row is nobody's, and the store frees normally — the
    // runtime-precise keep never spares an unowned row
    let run = build_and_run_compiled(
        "s3_w7_cond_rebind_taken",
        "\
local a = { {1}, {2} }
local f = function(t, c)
    local r = t[0]
    if c then r = t[1] end
    t[0] = {9}
    return r[0]
end
print(f(a, true))
",
    )
    .expect("the conditional-rebind shape lifts on the taken arm");
    assert_clean(&run, "2\n");
}

// --- the walls' safe faces stay open ---

#[test]
fn s3_scalar_capture_store_still_compiles() {
    // f6a_capture_table_mutated_across_frames' shape: scalar stores
    // into a captured table displace nothing — the wall stays shut.
    let run = build_and_run_compiled(
        "s3_scalar_capture",
        "\
local t = { 0, 0, 0 }
local function fill(n)
    t[n] = n
    if n <= 1 then return 0 else return fill(n - 1) end
end
print(fill(3))
print(t[0] + t[1] + t[2])
",
    )
    .expect("scalar stores into a capture compile");
    assert_clean(&run, "0\n3\n");
}
