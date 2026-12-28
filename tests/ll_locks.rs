//! The lock test — the first place a mismatch can only be the emitter
//! or the debug facts the lowerer mints: every emitted `.ll` equals
//! its lock byte for byte, the clean locks and the nine
//! len-family locks alike, all against the frozen lock files.
//!
//! One normalization, on both sides (`common::normalize_lock_ir`, the
//! exact mirror of `conf.lua`'s `normalize_ir`): the `!DIFile`
//! directory, and — on `!DI...` metadata definition lines only — the
//! source positions `line:` / `scopeLine:`, so editing a comment or
//! pin header in a case never reads as lock drift. Everything else is
//! byte-identical: not a register, not a declare, not a `!dbg` id, not
//! a `column:` (the law itself is pinned by `the_normalization_law`
//! below).
//!
//! On a mismatch the report is the first differing line and its
//! neighbours, never the whole file; the IR dump line for that register
//! names the side.

mod common;

use alm::pipeline::Stage;
use common::{
    LEN_FAMILY_LOCKS, case_path, case_text_of, compiled, lock_names, normalize_lock_ir,
    read_lock_text,
};

/// The emitted `.ll` for a locked case — a refusal here is a bug,
/// and a `Panicked` is counted and asserted zero.
fn emitted(name: &str) -> String {
    let text = case_text_of(name);
    match compiled(case_path(name), text, true) {
        Ok(ir) => normalize_lock_ir(&ir),
        Err((Stage::Panicked, msg)) => {
            panic!("{name}: the backend panicked ({msg}) — panics must be 0")
        }
        Err((stage, msg)) => panic!("{name}: a locked case refused at {stage:?}: {msg}"),
    }
}

/// The failure's report: the first differing line with one neighbour
/// on each side, both texts, and the two line counts.
fn assert_byte_equal(name: &str, got: &str, want: &str) {
    if got == want {
        return;
    }
    let g: Vec<&str> = got.lines().collect();
    let w: Vec<&str> = want.lines().collect();
    let at = (0..g.len().min(w.len()))
        .find(|&i| g[i] != w[i])
        .unwrap_or_else(|| g.len().min(w.len()));
    let show = |side: &str, lines: &[&str]| {
        let from = at.saturating_sub(1);
        let to = (at + 2).min(lines.len());
        let rows: Vec<String> = (from..to)
            .map(|i| {
                let mark = if i == at { '>' } else { ' ' };
                format!("    {side}{mark} {:>4} {}", i + 1, lines[i])
            })
            .collect();
        rows.join("\n")
    };
    panic!(
        "{name}: the emission differs from the oracle at line {}\n{}\n{}",
        at + 1,
        show("alm : ", &g),
        show("lock: ", &w),
    );
}

#[test]
fn the_clean_locks_equal_the_emitted_ir_byte_for_byte() {
    // The trustworthy set: the lock store minus the nine len-family locks,
    // len_reserve_default_surface's included — its case lives in alm's
    // corpus and its lock is verified like the rest.
    let names = common::assert_lock_store_census(&lock_names());
    for name in &names {
        assert_byte_equal(
            name,
            &emitted(name),
            &normalize_lock_ir(&read_lock_text(name)),
        );
    }
}

#[test]
fn the_nine_len_family_locks_equal_the_emitted_ir_byte_for_byte() {
    // The len locks: alm's own lock store holds the run-surface
    // mints, so the law is lock byte-identity against alm's emitted
    // IR. The run surface stays oracle-free:
    // `the_len_family_locks_are_not_the_oracles` (ir_skeleton) keeps
    // that boundary pinned.
    for name in LEN_FAMILY_LOCKS {
        assert_byte_equal(
            name,
            &emitted(name),
            &normalize_lock_ir(&read_lock_text(name)),
        );
    }
}

#[test]
fn the_lock_census_is_what_was_measured() {
    common::assert_lock_store_census(&lock_names());
}

/// The normalization law itself, pinned on one synthetic module that
/// carries every `!DI` definition form the locks have, plus the lines
/// the law must not touch: (a) the `!DIFile` directory, (b) the three
/// source-position carriers (`!DISubprogram`, `!DILocalVariable` with
/// and without `arg:`, `!DILocation`), (c) everything else byte-for-
/// byte — `column:`, `runtimeVersion:`, `size:`, the `!dbg !N` ids on
/// instruction lines, a variable literally named `line`, the Dwarf
/// flags, the `!DIExpression()` riding a `llvm.dbg.value` call.
#[test]
fn the_normalization_law() {
    let raw = r#"!0 = !{!1}
!1 = !DIFile(filename: "the_case.lua", directory: "/machine/absolute/cases")
!2 = !{i32 2, !"Dwarf Version", i32 4}
!3 = distinct !DICompileUnit(language: DW_LANG_C99, file: !1, producer: "alm", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, enums: !4)
!4 = !{}
!5 = distinct !DISubprogram(name: "alm_exec", linkageName: "alm_exec", scope: !1, file: !1, line: 7, type: !6, scopeLine: 7, spFlags: DISPFlagDefinition, unit: !3)
!6 = !DISubroutineType(types: !{null, !7})
!7 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!8 = !DILocalVariable(name: "x", arg: 1, scope: !5, file: !1, line: 9, type: !7)
!9 = !DILocalVariable(name: "line", scope: !5, file: !1, line: 12, type: !7)
define i32 @alm_exec() {
entry:
  %v0 = alloca i32, !dbg !12
  call void @llvm.dbg.value(metadata i32 0, metadata !8, metadata !10), !dbg !12
  ret i32 0, !dbg !13
}
!10 = !DIExpression()
!11 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)
!12 = distinct !DILocation(line: 14, column: 5, scope: !5)
!13 = distinct !DILocation(line: 15, column: 1, scope: !5)
"#;
    let want = r#"!0 = !{!1}
!1 = !DIFile(filename: "the_case.lua", directory: "<CASES_DIR>")
!2 = !{i32 2, !"Dwarf Version", i32 4}
!3 = distinct !DICompileUnit(language: DW_LANG_C99, file: !1, producer: "alm", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, enums: !4)
!4 = !{}
!5 = distinct !DISubprogram(name: "alm_exec", linkageName: "alm_exec", scope: !1, file: !1, line: <LINE>, type: !6, scopeLine: <LINE>, spFlags: DISPFlagDefinition, unit: !3)
!6 = !DISubroutineType(types: !{null, !7})
!7 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!8 = !DILocalVariable(name: "x", arg: 1, scope: !5, file: !1, line: <LINE>, type: !7)
!9 = !DILocalVariable(name: "line", scope: !5, file: !1, line: <LINE>, type: !7)
define i32 @alm_exec() {
entry:
  %v0 = alloca i32, !dbg !12
  call void @llvm.dbg.value(metadata i32 0, metadata !8, metadata !10), !dbg !12
  ret i32 0, !dbg !13
}
!10 = !DIExpression()
!11 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)
!12 = distinct !DILocation(line: <LINE>, column: 5, scope: !5)
!13 = distinct !DILocation(line: <LINE>, column: 1, scope: !5)
"#;
    assert_eq!(normalize_lock_ir(raw), want);
    // Idempotence is what makes "both sides" sound: a lock minted by
    // the normalizer passes through unchanged a second time.
    assert_eq!(normalize_lock_ir(want), want);
}
