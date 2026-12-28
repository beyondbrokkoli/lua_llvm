//! The diagnostic-formatter and crossing-face pins: one formatter
//! renders every stage's refusal (the prefix is derived from the site
//! stamp alone), and the two `alm_exec`-crossing faces refuse under a
//! shared library in either refusal order the gate allows.

mod common;

use alm::diag::Diagnostic;
use alm::pipeline::{self, Stage};
use alm::source::SourceFile;
use alm::surface::Surface;
use std::path::Path;

/// The property compile: the whole pipeline with walk pins armed,
/// the diagnostics carried whole so the pins can render each one.
fn compile(source: &str) -> Result<String, (Stage, Vec<Diagnostic>)> {
    let src = SourceFile::new("property.lua", source.to_string());
    pipeline::analyze_stage(&src, &Surface::default(), None, true, false)
        .and_then(|a| {
            pipeline::lower_stage(&a, &Surface::default(), Path::new("property.lua"), false)
        })
        .and_then(|p| pipeline::backend_stage(&p))
}

fn diags_text(diags: &[Diagnostic]) -> String {
    diags
        .iter()
        .map(|d| d.render())
        .collect::<Vec<_>>()
        .join("; ")
}

/// `h11_one_formatter_shipped_path_pin`: the shipped faces —
/// one formatter, every stage, exact renderings.
#[test]
fn h11_one_formatter_shipped_path_pin() {
    let faces: &[(&str, Stage, &str)] = &[
        (
            "local a = 1\nlocal b =\n",
            Stage::Front,
            "line 2: Syntax Error: Expected expression",
        ),
        (
            "local a = 1\nlocal b = 1 $\n",
            Stage::Front,
            "line 2: Syntax Error: Lexer error",
        ),
        (
            "local t = {[1152921504606846976]=1}\n",
            Stage::Front,
            "line 1: Table Bounds Error: table index overflow",
        ),
        (
            "print(q)\n",
            Stage::Analyze,
            "line 1: Scope Error: reference to undeclared variable 'q'",
        ),
        (
            "local a = \"x\"\nlocal b = a + 1\n",
            Stage::Analyze,
            "line 2: Type Error: '+' requires numeric operands",
        ),
        (
            "local t = {1}\nlocal u = t\nlocal v = t\n",
            Stage::Analyze,
            "line 3: Lifetime Error: 't' may be moved here — reads through a \
             possibly-moved name are rejected at compile time",
        ),
        (
            "local t = {1}\nlocal u = {2}\nt[0] = u\n",
            Stage::Analyze,
            "line 1: Type Error: a table's cells hold one scalar kind — mixing scalar \
             kinds chooses the dynamic cell (Any), but a table value never rides a \
             cell (table site #0)",
        ),
        (
            "local t = {}\nprint(t[0])\n",
            Stage::Analyze,
            "line 1: Type Error: a table is read before it is ever given a value \
             (table site #0)",
        ),
        (
            "local ffi = require(\"ffi\")\nlocal lib = ffi.load(\"libm.so\")\n",
            Stage::Ffi,
            "alm compiler error: ffi.load is --exe-only — a shared object \
             may not load shared objects (the callee seam: a .so exposes \
             alm_arg_kind/alm_exec, it never loads)",
        ),
    ];
    for (source, want_stage, golden) in faces {
        let Err((stage, diags)) = compile(source) else {
            panic!("the face must reject: {golden:?}");
        };
        assert_eq!(
            stage.name(),
            want_stage.name(),
            "the face rejected at the wrong stage: {golden:?}"
        );
        let rendered: Vec<String> = diags.iter().map(|d| d.render()).collect();
        assert_eq!(
            rendered.first().map(String::as_str),
            Some(*golden),
            "the face's first diagnostic drifted: {rendered:?}"
        );
    }
}

/// `h11_site_derives_the_prefix_pin`: the prefix is derived
/// from the site stamp alone — one text, two sites, only the prefix
/// differs, and the site field rides the diagnostic.
#[test]
fn h11_site_derives_the_prefix_pin() {
    let d = Diagnostic::ty("'+' requires numeric operands");
    assert_eq!(
        d.render(),
        "Type Error: '+' requires numeric operands",
        "site None renders no line prefix"
    );
    assert_eq!(
        d.clone().with_site(Some(3)).render(),
        "line 3: Type Error: '+' requires numeric operands",
        "the prefix is derived from the stamp alone"
    );
    assert_eq!(
        d.with_site(Some(41)).render(),
        "line 41: Type Error: '+' requires numeric operands",
        "the text is unchanged by the stamp"
    );
    let near =
        compile("local t = {1}\nlocal u = t\nlocal v = t\n").expect_err("the double move rejects");
    let far = compile("local t = {1}\nlocal u = t\n\n\nlocal v = t\n")
        .expect_err("the same double move rejects three lines later");
    let render_near = near.1[0].render();
    let render_far = far.1[0].render();
    assert_eq!(
        render_near,
        "line 3: Lifetime Error: 't' may be moved here — reads through a \
         possibly-moved name are rejected at compile time"
    );
    assert_eq!(
        render_far,
        "line 5: Lifetime Error: 't' may be moved here — reads through a \
         possibly-moved name are rejected at compile time"
    );
    assert_eq!(
        render_near.replace("line 3: ", ""),
        render_far.replace("line 5: ", ""),
        "one text, two sites — only the derived prefix differs"
    );
    assert_eq!(near.1[0].site, Some(3));
    assert_eq!(far.1[0].site, Some(5));
}

/// `w3a_crossing_faces_reject_on_both_drive_and_spawn`: the
/// two `alm_exec`-crossing faces refuse under a shared library in
/// either refusal order the gate allows — the crossing law at
/// analysis, or the ffi.load gate (whose text names `--exe-only`).
#[test]
fn w3a_crossing_faces_reject_on_both_drive_and_spawn() {
    let drive_face = r#"
        local ffi = require("ffi")
        ffi.cdef("void* alm_exec(void*);")
        local lib = ffi.load(arg[0])
        local function Tick() return 1 end
        local pkt = { step = Tick, seed = 3 }
        lib.alm_exec(pkt)
    "#;
    let spawn_face = r#"
        local async = require("async")
        local ffi = require("ffi")
        ffi.cdef("void* alm_exec(void*);")
        local lib = ffi.load(arg[0])
        local co = async.create(lib)
        local function Tick() return 1 end
        local pkt = { step = Tick, seed = 3 }
        async.resume(co, pkt)
    "#;
    for (label, source, needle) in [
        (
            "drive",
            drive_face,
            "a closure cannot cross a module boundary — the drive table marshals flat \
             cells only",
        ),
        (
            "spawn",
            spawn_face,
            "a closure cannot cross a module boundary — the spawn table marshals flat \
             cells only",
        ),
    ] {
        // Under .so opts the face rejects one of two ways (either gate
        // order): the analyzer runs before the load gate, so the
        // crossing law may fire first at Stage::Analyze; otherwise the
        // ffi.load in the face trips the gate at Stage::Ffi. Either
        // law rejecting is the face refusing to cross under .so.
        match compile(source) {
            Err((Stage::Ffi, diags)) => {
                assert!(
                    diags
                        .iter()
                        .any(|d| d.render().contains("ffi.load")
                            && d.render().contains("--exe-only")),
                    "the {label} face's .so-opts rejection lost the gate text: {}",
                    diags_text(&diags)
                );
            }
            Err((Stage::Analyze, diags)) => {
                assert!(
                    diags.iter().any(|d| d.render().contains(needle)),
                    "the {label} face rejected at analysis with the wrong text: {}",
                    diags_text(&diags)
                );
            }
            Err((stage, diags)) => panic!(
                "the {label} face rejected at the wrong stage ({:?}): {}",
                stage.name(),
                diags_text(&diags)
            ),
            Ok(_) => panic!("the {label} face must reject under a shared library"),
        }
    }
}

#[test]
fn skey_row_overwrite_emits_row_skey_symbol() {
    let row_ir = compile(
        "local t = {}\n\
         t.x = {1}\n\
         t.x = {2}\n\
         print(t.x[0])\n",
    )
    .expect("string-keyed row overwrite must compile");
    assert!(
        row_ir.contains("declare void @alm_tbl_set_row_skey(ptr, i64, ptr)"),
        "expected @alm_tbl_set_row_skey declaration in emitted IR"
    );
    assert_eq!(
        row_ir.matches("call void @alm_tbl_set_row_skey(").count(),
        2,
        "expected both string-keyed row stores to call @alm_tbl_set_row_skey"
    );
    assert!(
        !row_ir.contains("@alm_tbl_set_skey("),
        "row-face string-key stores must not fall back to @alm_tbl_set_skey"
    );

    let handle_ir = compile(
        "local t = {}\n\
         t.x = \"a\"\n\
         t.x = \"b\"\n\
         print(t.x)\n",
    )
    .expect("string-keyed handle overwrite must compile");
    assert!(
        handle_ir.contains("call void @alm_tbl_set_skey("),
        "string handle stores must keep calling @alm_tbl_set_skey"
    );
    assert!(
        !handle_ir.contains("@alm_tbl_set_row_skey"),
        "string handle stores must not emit @alm_tbl_set_row_skey"
    );
}
