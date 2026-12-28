//! End-to-end runtime pins for negative non-`STR_KEY_TAG` physical key
//! routing:
//!
//! 1. Genuine-null-row nested loop still aborts loud with the
//!    null-table-row guard under both exclusive and inclusive loops.
//! 2. `STR_KEY_TAG`-range integer keys still refuse and immediately
//!    reclaim `OwnedRow` children (including nested grandchildren) with
//!    zero leaks.
//! 3. Base-1 below-base keys (`t[0]`, `t[-5]`) store/read cleanly and
//!    never pollute `#t` under both `--len=reserve` and `--len=run`.
//! 4. Mixed base-1 constructors (`{[0] = 5}`, `{[0] = 5, 10, 20}`,
//!    `{10, [0] = 5, 20}`) keep positional order and `#t` intact under
//!    both `--len=reserve` and `--len=run`.
//! 5. `OwnedRow` stored at `t[0]`, overwritten, read back, and freed at
//!    exit leaks zero tables.

mod common;

use common::alm_bin_beside_tests;
use std::process::{Command, Output};

fn compile_and_run(tag: &str, flags: &[&str], source: &str) -> Output {
    let dir = std::env::temp_dir().join(format!("alm_neg_key_pin_{}_{}", std::process::id(), tag));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src_path = dir.join("prog.lua");
    let so_path = dir.join("libalm_out.so");
    std::fs::write(&src_path, source).unwrap();

    let mut cmd = Command::new(alm_bin_beside_tests());
    for flag in flags {
        cmd.arg(flag);
    }
    cmd.arg("-o").arg(&so_path).arg(&src_path);
    let out = cmd.output().expect("the alm binary runs");
    let _ = std::fs::remove_dir_all(&dir);
    out
}

fn stdout_lines(out: &Output) -> Vec<String> {
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter(|l| !l.starts_with("Success!") && !l.starts_with("[alm host]"))
        .map(ToOwned::to_owned)
        .collect()
}

#[test]
fn p20_genuine_null_row_loop_aborts_loud() {
    // A genuinely unpopulated row (`i == 1` skipped) inside a nested
    // loop must still trigger the checked-lane null-row-store guard,
    // never SIGSEGV on a fast-lane GEP.
    let source = "\
local t = {}
for i = 1, 3 do
  if i > 1 then
    t[i] = { i }
  end
  for j = 1, 2 do
    t[i][j] = i * 10 + j
  end
end
print(#t)
";
    for (tag, flags) in [
        ("p20_excl", &["--index-base=1"][..]),
        ("p20_incl", &["--index-base=1", "--for-limit=inclusive"][..]),
    ] {
        let out = compile_and_run(tag, flags, source);
        assert!(
            !out.status.success(),
            "{tag}: expected null-row abort, got exit 0 (stdout={})",
            String::from_utf8_lossy(&out.stdout)
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("alm runtime error: attempt to index a nil value (null table row)"),
            "{tag}: unexpected stderr: {stderr}"
        );
    }
}

#[test]
fn str_key_tag_range_row_store_reclaims_immediately_without_leaks() {
    // `-(1 << 62) - 1` = -4611686018427387905 sits inside `STR_KEY_TAG`
    // (`is_str_key(k) == true`): `set_core` refuses it and immediately
    // reclaims the incoming `OwnedRow` (and any nested grandchildren).
    let source = "\
local k = -4611686018427387905
local t = {}
t[k] = { { 1 } }
print(sys_alloc_count())
print(#t)
";
    let out = compile_and_run("str_key_reclaim", &[], source);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "unexpected failure: {stderr}");
    assert!(
        !stderr.contains("alm leak error"),
        "must not leak refused rows: {stderr}"
    );
    assert_eq!(stdout_lines(&out), vec!["1", "0"]);
}

#[test]
fn base1_mixed_zero_key_preserves_len_under_reserve_and_run() {
    let source = "\
local t = {}
t[0] = 5
t[-5] = 99
t[1] = 10
print(t[0], t[-5], t[1], #t)
";
    for (tag, flags) in [
        ("mixed_reserve", &["--index-base=1"][..]),
        ("mixed_run", &["--index-base=1", "--len=run"][..]),
    ] {
        let out = compile_and_run(tag, flags, source);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{tag}: unexpected failure: {stderr}");
        assert_eq!(stdout_lines(&out), vec!["5\t99\t10\t1"], "{tag}");
    }
}

#[test]
fn base1_ctor_zero_key_and_mixed_positional() {
    let source = "\
local a = { [0] = 5 }
print(#a, a[0])
local b = { [0] = 5, 10, 20 }
print(#b, b[0], b[1], b[2])
local c = { 10, [0] = 5, 20 }
print(#c, c[0], c[1], c[2])
";
    for (tag, flags) in [
        ("ctor_reserve", &["--index-base=1"][..]),
        ("ctor_run", &["--index-base=1", "--len=run"][..]),
    ] {
        let out = compile_and_run(tag, flags, source);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{tag}: unexpected failure: {stderr}");
        assert_eq!(
            stdout_lines(&out),
            vec!["0\t5", "2\t5\t10\t20", "2\t5\t10\t20"],
            "{tag}"
        );
    }
}

#[test]
fn base1_zero_key_owned_row_overwrite_and_exit_free_zero_leaks() {
    let source = "\
local t = {}
t[0] = { 1, 2 }
print(t[0][1], t[0][2], #t, sys_alloc_count())
t[0] = { 3, 4 }
print(t[0][1], t[0][2], #t, sys_alloc_count())
";
    for (tag, flags) in [
        ("row_reserve", &["--index-base=1"][..]),
        ("row_run", &["--index-base=1", "--len=run"][..]),
    ] {
        let out = compile_and_run(tag, flags, source);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{tag}: unexpected failure: {stderr}");
        assert!(
            !stderr.contains("alm leak error"),
            "{tag}: unexpected leak: {stderr}"
        );
        assert_eq!(
            stdout_lines(&out),
            vec!["1\t2\t0\t2", "3\t4\t0\t2"],
            "{tag}"
        );
    }
}

#[test]
fn string_keys_never_collide_with_same_text_negative_or_zero_int_keys() {
    // Top-two-bits partition of `i64`:
    //   00 / 01: [0, i64::MAX]              -> non-negative integer keys
    //   11:      [-(1 << 62), -1]           -> negative integer keys
    //   10:      [i64::MIN, -(1 << 62) - 1] -> `STR_KEY_TAG` string keys only
    // So string `"-1"` / `"0"` (top bits `10`) can never alias integer `-1` / `0`
    // (top bits `11` under base-1 physical shift `-2` / `-1`).
    let source = "\
local t = {}
t[\"-1\"] = 111
t[-1] = 222
t[\"0\"] = 333
t[0] = 444
t[1] = 555
print(t[\"-1\"], t[-1], t[\"0\"], t[0], t[1], #t)
";
    for (tag, flags) in [
        ("str_vs_neg_base0", &[][..]),
        ("str_vs_neg_base1", &["--index-base=1"][..]),
        ("str_vs_neg_base1_run", &["--index-base=1", "--len=run"][..]),
    ] {
        let out = compile_and_run(tag, flags, source);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{tag}: unexpected failure: {stderr}");
        let expected_len = if flags.is_empty() { "2" } else { "1" };
        assert_eq!(
            stdout_lines(&out),
            vec![format!("111\t222\t333\t444\t555\t{expected_len}")],
            "{tag}"
        );
    }
}
