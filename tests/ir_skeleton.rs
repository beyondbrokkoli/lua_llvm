//! The skeleton reader pin: the projection of the locks, checked
//! against the frozen census.

mod common;

use std::collections::BTreeMap;

/// The frozen symbol law: the runtime symbols the clean locks call in
/// `@alm_exec`. The first lock to call a name outside this set is an
/// ABI event — add the name here, with its derivation, alongside the
/// census receipt.
const CENSUS_SYMBOLS: &[&str] = &[
    "alm_any_eq",
    "alm_any_from_bool",
    "alm_any_from_float",
    "alm_any_from_int",
    "alm_any_from_str",
    "alm_any_len",
    "alm_any_print",
    "alm_assert_guard",
    "alm_async_resume",
    "alm_async_yield",
    "alm_div_zero_guard",
    "alm_error_raise",
    // Card F6a round 2: the compiled direct calls' PROGRAM-GENERATED
    // family — the skeleton canonicalizes every `@alm_fn_<digits>`
    // under this one name (the callee's node id is not a stable
    // census coordinate; the family is).
    "alm_fn_*",
    "alm_print_bool",
    "alm_print_float",
    "alm_print_int",
    "alm_print_nl",
    "alm_print_sep",
    "alm_print_string",
    "alm_str_concat",
    "alm_str_key",
    "alm_str_len",
    "alm_str_tonumber",
    "alm_tbl_free",
    "alm_tbl_free_except",
    "alm_tbl_free_except_n",
    "alm_tbl_free_detached",
    "alm_tbl_free_detached_keep",
    "alm_tbl_get",
    "alm_tbl_get_any",
    "alm_tbl_get_skey",
    "alm_tbl_get_trap",
    "alm_tbl_get_trap_skey",
    "alm_tbl_get_trap_store",
    "alm_tbl_has",
    "alm_tbl_len",
    "alm_tbl_new",
    "alm_tbl_reserve",
    "alm_tbl_reserve_widened",
    "alm_tbl_set",
    "alm_tbl_set_any",
    "alm_tbl_set_row",
    "alm_tbl_set_row_keep",
    "alm_tbl_set_row_skey",
    "alm_tbl_set_skey",
    "sys_alloc_count",
];

#[test]
fn lock_skeleton_reader_agrees_with_known_counts() {
    let s = common::lock_skeleton("24_pin_ctor_temp_lifetime");
    assert_eq!(s.calls, 27, "24 calls");
    assert_eq!(s.lines.len(), 44, "24 kept lines");
    for (sym, n) in [
        ("alm_tbl_free", 3),
        ("alm_tbl_set", 6),
        ("alm_tbl_new", 3),
        ("alm_tbl_get", 3),
        ("alm_tbl_has", 3),
        ("alm_any_from_int", 3),
        ("alm_any_print", 3),
        ("alm_print_nl", 3),
    ] {
        assert_eq!(s.symbols.get(sym), Some(&n), "24 {sym}");
    }
    assert_eq!((s.brs, s.rets, s.phis), (12, 1, 4), "24 br/ret/phi");

    let s = common::lock_skeleton("30_pin_cond_arm_temps");
    assert_eq!(s.calls, 41, "30 calls");
    assert_eq!(s.lines.len(), 82, "30 kept lines");
    for (sym, n) in [
        ("alm_tbl_free", 6),
        ("alm_tbl_set", 6),
        ("alm_tbl_new", 6),
        ("alm_tbl_get", 6),
        ("alm_tbl_has", 6),
        ("alm_print_bool", 2),
        ("alm_print_int", 3),
        ("alm_print_nl", 5),
        ("sys_alloc_count", 1),
    ] {
        assert_eq!(s.symbols.get(sym), Some(&n), "30 {sym}");
    }
    assert_eq!((s.brs, s.rets, s.phis), (31, 1, 9), "30 br/ret/phi");

    let s = common::lock_skeleton("38_pin_row_housing_origin_spare");
    assert_eq!(s.calls, 31, "38 calls");
    assert_eq!(s.lines.len(), 41, "38 kept lines");
    for (sym, n) in [
        ("alm_tbl_free", 1),
        ("alm_tbl_free_except", 1),
        ("alm_tbl_set", 3),
        ("alm_tbl_set_row", 3),
        ("alm_tbl_new", 4),
        ("alm_tbl_get", 4),
        ("alm_tbl_has", 2),
        ("alm_tbl_get_trap_store", 1),
        ("alm_any_from_int", 2),
        ("alm_any_print", 2),
        ("sys_alloc_count", 2),
    ] {
        assert_eq!(s.symbols.get(sym), Some(&n), "38 {sym}");
    }
    assert_eq!((s.brs, s.rets, s.phis), (7, 1, 2), "38 br/ret/phi");
}

#[test]
fn exe_locks_scope_out_the_main_wrapper() {
    for name in [
        "ffi_mint_reserve_roundtrip",
        "ffi_mint_escape_by_move",
        "ffi_sizeof_roundtrip",
        "ffi_second_writer_skip",
    ] {
        let s = common::lock_skeleton(name);
        assert!(
            !s.lines.iter().any(|line| line.contains("alm_exec")),
            "{name}: @main leaked into the skeleton: {:?}",
            s.lines
        );
        assert!(
            !s.symbols.contains_key("alm_exec"),
            "{name}: @main's call to @alm_exec was counted"
        );
    }
}

#[test]
fn the_lock_census_is_what_was_measured() {
    // The trustworthy set: the lock-store law's clean locks — the
    // len-family locks ride their own witness below.
    let clean = common::assert_lock_store_census(&common::lock_names());

    let mut total_calls = 0;
    let mut total_brs = 0;
    let mut total_rets = 0;
    let mut total_phis = 0;
    let mut total_lines = 0;
    let mut cases: BTreeMap<String, usize> = BTreeMap::new();
    let mut calls: BTreeMap<String, usize> = BTreeMap::new();
    let mut strregs = 0;
    let mut arg_kinds = 0;
    for name in &clean {
        let s = common::lock_skeleton(name);
        total_calls += s.calls;
        total_brs += s.brs;
        total_rets += s.rets;
        total_phis += s.phis;
        total_lines += s.lines.len();
        if s.strreg.is_some() {
            strregs += 1;
        }
        if s.arg_kind.is_some() {
            arg_kinds += 1;
        }
        for (sym, n) in &s.symbols {
            *cases.entry(sym.clone()).or_default() += 1;
            *calls.entry(sym.clone()).or_default() += *n;
        }
    }

    // The ABI law stays typed: the measured symbol set is exactly the
    // frozen names, named on both failure directions — a count could
    // not tell a new runtime symbol from a retired one.
    let added: Vec<String> = cases
        .keys()
        .filter(|s| !CENSUS_SYMBOLS.contains(&s.as_str()))
        .cloned()
        .collect();
    let missing: Vec<&str> = CENSUS_SYMBOLS
        .iter()
        .copied()
        .filter(|s| !cases.contains_key(*s))
        .collect();
    assert!(
        added.is_empty() && missing.is_empty(),
        "the lock symbol set moved — an ABI event — added {added:?}, missing {missing:?}"
    );

    // The census is the snapshot: totals, then one row per symbol,
    // symbol-sorted (the BTreeMap's own order).
    let mut snapshot = format!(
        "calls {total_calls}\nbrs {total_brs}\nrets {total_rets}\nphis {total_phis}\n\
         lines {total_lines}\nstrregs {strregs}\narg_kinds {arg_kinds}\n"
    );
    for (sym, n) in &cases {
        snapshot.push_str(&format!("{sym} {n} {}\n", calls[sym.as_str()]));
    }
    common::check("ir_symbols", &snapshot);
}

#[test]
fn the_len_family_locks_carry_the_run_surface_symbols() {
    // The run-surface lock pin, oracle-free: alm's len locks are the
    // run-surface mints in alm's own lock store — the run law's
    // `border_set` is in them and the older `_ns`/`_b` symbol
    // duplicates are not.
    let lock = common::lock_skeleton_lenient("len_runtime_border");
    for (sym, n) in [
        ("alm_tbl_border_set", 1),
        ("alm_tbl_set", 5),
        ("alm_tbl_reserve", 1),
    ] {
        assert_eq!(lock.symbols.get(sym), Some(&n), "lock {sym}");
    }
    assert!(
        !lock.symbols.contains_key("alm_tbl_reserve_ns"),
        "lock alm_tbl_reserve_ns"
    );
    assert!(
        !lock.symbols.contains_key("alm_tbl_set_b"),
        "lock alm_tbl_set_b"
    );
}

#[test]
fn every_lock_is_one_program() {
    let names = common::lock_names();
    common::assert_lock_store_census(&names);
    for name in &names {
        let _ = common::lock_skeleton_lenient(name);
    }
    println!(
        "{} locks, each one program's IR; every case is in alm's corpus",
        names.len()
    );
}

#[test]
fn the_skeleton_carries_operands_and_immediates() {
    let s = common::lock_skeleton("38_pin_row_housing_origin_spare");
    for line in [
        "call @alm_tbl_set_row %v1 0 %v2",
        // the flip's receipt on the pin-row-store case: the RHS read of
        // `u[j] = v[k]` rides the store trap on the default surface now
        // (the plain get it replaced zero-filled the read).
        "call @alm_tbl_get_trap_store %v15 %v1 0 8",
        "call @alm_tbl_new %v1 8 138",
    ] {
        assert!(
            s.lines.iter().any(|l| l == line),
            "missing {line:?} in {:?}",
            s.lines
        );
    }

    let s = common::lock_skeleton("assert_fail_msg");
    assert!(
        s.lines
            .iter()
            .any(|l| l == "call @alm_assert_guard %v1 %v6"),
        "assert guard resolved too little or too much: {:?}",
        s.lines
    );
}
