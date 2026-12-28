//! The single-site seam pins: each seam the run law edits across
//! lowerer and backend is pinned to one site, so the test fails loudly
//! the day a second site appears. Pinned: the sole `fast_stores`
//! reader (inside `choose_store_lane`), the sole `table_len(` mint
//! (inside `lower_expr`), the sole `NewFlags` bit reads (inside
//! `table_new`), the `table_reserve(` mints and their five callers,
//! the `Instruction(` seal (constructed only in
//! `src/ir/instr/bridges.rs`), the sole backend `Instr::TableLen` /
//! `SymId::TblLen` site, the `RT_ABI` registry's one-table/one-head
//! law, the `choose_len` witness's single mint and its two readers,
//! and the runtime's `tbl.border`/`t.border` writer census.
//!
//! This test reads `src/` directly through
//! `env!("CARGO_MANIFEST_DIR")` (the others read goldens and cases).
//! Comments and string/char literal bodies are stripped before counting
//! so prose mentions never spoof or hide a code site, while line numbers
//! stay 1-based exact.

use std::path::{Path, PathBuf};

fn manifest_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{} unreadable: {e}", dir.display()))
        .map(|entry| {
            entry
                .unwrap_or_else(|e| panic!("entry in {} unreadable: {e}", dir.display()))
                .path()
        })
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
}

fn rel_path(path: &Path) -> String {
    let rel = path
        .strip_prefix(manifest_dir())
        .unwrap_or_else(|_| panic!("{} is outside CARGO_MANIFEST_DIR", path.display()));
    rel.to_string_lossy().replace('\\', "/")
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Strip Rust `//` and nested `/* ... */` comments as well as string and
/// char literal bodies, preserving every `\n` so 1-based line numbers
/// match the original file verbatim.
fn strip_comments_and_literals(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0;
    let mut block_depth = 0usize;

    while i < len {
        if block_depth > 0 {
            if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < len && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }

        // Line comment: skip until newline (keep the newline).
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Block comment start.
        if i + 1 < len && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            block_depth = 1;
            i += 2;
            continue;
        }

        // Raw string literal: r"..." or r#"..."# (and byte raw br"..." / br#"..."#).
        if (bytes[i] == b'r' || (bytes[i] == b'b' && i + 1 < len && bytes[i + 1] == b'r'))
            && (i == 0 || !is_ident_byte(bytes[i - 1]))
        {
            let r_pos = if bytes[i] == b'b' { i + 1 } else { i };
            let mut j = r_pos + 1;
            let mut hashes = 0usize;
            while j < len && bytes[j] == b'#' {
                hashes += 1;
                j += 1;
            }
            if j < len && bytes[j] == b'"' {
                out.push_str("\"\"");
                j += 1;
                while j < len {
                    if bytes[j] == b'"' {
                        let mut k = j + 1;
                        let mut matched = 0;
                        while matched < hashes && k < len && bytes[k] == b'#' {
                            matched += 1;
                            k += 1;
                        }
                        if matched == hashes {
                            j = k;
                            break;
                        }
                    }
                    if bytes[j] == b'\n' {
                        out.push('\n');
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
        }

        // Normal string literal (and byte string b"...").
        if bytes[i] == b'"' {
            out.push_str("\"\"");
            i += 1;
            while i < len {
                if bytes[i] == b'\\' && i + 1 < len {
                    if bytes[i + 1] == b'\n' {
                        out.push('\n');
                    }
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }

        // Char literal (distinguished from lifetimes `'a` by a closing `'`).
        if bytes[i] == b'\'' {
            if i + 2 < len
                && bytes[i + 1] != b'\\'
                && bytes[i + 1] != b'\n'
                && bytes[i + 2] == b'\''
            {
                out.push_str("''");
                i += 3;
                continue;
            }
            if i + 3 < len && bytes[i + 1] == b'\\' {
                let mut j = i + 2;
                while j < len && bytes[j] != b'\'' && bytes[j] != b'\n' {
                    j += 1;
                }
                if j < len && bytes[j] == b'\'' {
                    out.push_str("''");
                    i = j + 1;
                    continue;
                }
            }
        }

        // Copy UTF-8 character verbatim.
        let ch = src[i..].chars().next().expect("valid utf-8 boundary");
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

fn code_lines(src: &str) -> Vec<(usize, String)> {
    strip_comments_and_literals(src)
        .lines()
        .enumerate()
        .map(|(idx, line)| (idx + 1, line.to_string()))
        .collect()
}

/// True when `needle` occurs in `line` not immediately preceded by an
/// identifier byte (`[A-Za-z0-9_]`).
fn contains_word_prefix(line: &str, needle: &str) -> bool {
    let bytes = line.as_bytes();
    let mut start = 0;
    while let Some(rel) = line[start..].find(needle) {
        let pos = start + rel;
        if pos == 0 || !is_ident_byte(bytes[pos - 1]) {
            return true;
        }
        start = pos + 1;
    }
    false
}

/// True when `ident` occurs in `line` bounded on both sides by non-ident bytes.
fn contains_ident(line: &str, ident: &str) -> bool {
    let bytes = line.as_bytes();
    let mut start = 0;
    while let Some(rel) = line[start..].find(ident) {
        let pos = start + rel;
        let end = pos + ident.len();
        let left_ok = pos == 0 || !is_ident_byte(bytes[pos - 1]);
        let right_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if left_ok && right_ok {
            return true;
        }
        start = pos + 1;
    }
    false
}

/// True when `.<field>` occurs in `line` as a field read (bounded on the
/// right by a non-ident byte, so `.sparse_mode` does not match `.sparse`).
fn contains_field_access(line: &str, field: &str) -> bool {
    let needle = format!(".{field}");
    let bytes = line.as_bytes();
    let mut start = 0;
    while let Some(rel) = line[start..].find(&needle) {
        let pos = start + rel;
        let end = pos + needle.len();
        if end == bytes.len() || !is_ident_byte(bytes[end]) {
            return true;
        }
        start = pos + 1;
    }
    false
}

/// Locate the 1-based `(start_line, end_line)` span of the single function
/// whose header contains `header_needle` in `lines` (already stripped of
/// comments and literals).
fn fn_body_range(file: &str, lines: &[(usize, String)], header_needle: &str) -> (usize, usize) {
    let starts: Vec<usize> = lines
        .iter()
        .filter(|(_, line)| contains_word_prefix(line, header_needle))
        .map(|(n, _)| *n)
        .collect();
    assert_eq!(
        starts.len(),
        1,
        "{file}: expected exactly one `{header_needle}` header, found {starts:?}"
    );
    let start_line = starts[0];

    let mut depth = 0usize;
    let mut opened = false;
    for (line_no, line) in lines.iter().skip(start_line - 1) {
        for ch in line.chars() {
            match ch {
                '{' => {
                    depth += 1;
                    opened = true;
                }
                '}' => {
                    assert!(
                        opened && depth > 0,
                        "{file}:{line_no}: unbalanced `}}` while scanning `{header_needle}`"
                    );
                    depth -= 1;
                    if depth == 0 {
                        return (start_line, *line_no);
                    }
                }
                _ => {}
            }
        }
    }
    panic!("{file}:{start_line}: `{header_needle}` never closed its body");
}

#[derive(Debug)]
struct Hit {
    file: String,
    line: usize,
    text: String,
}

fn scan_dir(sub_dir: &str, predicate: impl Fn(&str, usize, &str) -> bool) -> Vec<Hit> {
    let root = manifest_dir().join(sub_dir);
    let mut files = Vec::new();
    collect_rs_files(&root, &mut files);
    assert!(!files.is_empty(), "no .rs files found under {sub_dir}");

    let mut hits = Vec::new();
    for path in files {
        let rel = rel_path(&path);
        let raw =
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{rel} unreadable: {e}"));
        let stripped = code_lines(&raw);
        let raw_lines: Vec<&str> = raw.lines().collect();
        for (line_no, code) in stripped {
            if predicate(&rel, line_no, &code) {
                let text = raw_lines
                    .get(line_no - 1)
                    .copied()
                    .unwrap_or_default()
                    .trim()
                    .to_string();
                hits.push(Hit {
                    file: rel.clone(),
                    line: line_no,
                    text,
                });
            }
        }
    }
    hits
}

fn format_hits(hits: &[Hit]) -> String {
    if hits.is_empty() {
        return String::from("(none)");
    }
    hits.iter()
        .map(|h| format!("  {}:{}: {}", h.file, h.line, h.text))
        .collect::<Vec<_>>()
        .join("\n")
}

fn read_code_lines(rel: &str) -> Vec<(usize, String)> {
    let path = manifest_dir().join(rel);
    let raw = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{rel} unreadable: {e}"));
    code_lines(&raw)
}

#[test]
fn scanner_self_check() {
    let sample = r##"
// fast_stores in a line comment
/* table_len( in a /* nested */ block comment */
fn demo() {
    let s = "Instruction( { fast_stores";
    let r = r#"table_reserve( }"#;
    let c = '{';
    self.emit_table_reserve(a, b, None);
    self.emit(mint::table_reserve(a, b));
}
"##;
    let lines = code_lines(sample);
    assert!(
        lines.iter().all(|(_, l)| !contains_ident(l, "fast_stores")),
        "comments and strings must not match `fast_stores`"
    );
    assert!(
        lines
            .iter()
            .all(|(_, l)| !contains_word_prefix(l, "table_len(")),
        "nested block comments must not match `table_len(`"
    );
    assert!(
        lines
            .iter()
            .all(|(_, l)| !contains_word_prefix(l, "Instruction(")),
        "strings must not match `Instruction(`"
    );
    let raw_reserve_hits: Vec<usize> = lines
        .iter()
        .filter(|(_, l)| contains_word_prefix(l, "table_reserve("))
        .map(|(n, _)| *n)
        .collect();
    assert_eq!(
        raw_reserve_hits.len(),
        1,
        "word-prefixed `table_reserve(` must match mint call, not `emit_table_reserve(`"
    );
    assert!(
        contains_field_access("let b = flags.sparse as u8;", "sparse")
            && !contains_field_access("let b = flags.sparse_mode;", "sparse")
            && !contains_field_access("NewFlags { sparse: true }", "sparse"),
        "field access matcher must match `.sparse` and reject `.sparse_mode` and struct init"
    );
    let range = fn_body_range("<sample>", &lines, "fn demo(");
    assert!(
        range.0 < raw_reserve_hits[0] && raw_reserve_hits[0] < range.1,
        "brace tracking must survive braces inside string and char literals: {range:?}"
    );
}

#[test]
fn seam_1_fast_stores_single_reader_in_choose_store_lane() {
    let hits = scan_dir("src/lowerer", |_, _, line| {
        contains_ident(line, "fast_stores")
    });
    assert_eq!(
        hits.len(),
        1,
        "L7 law 5 / §9 seam 1: `fast_stores` in src/lowerer must appear on exactly 1 line:\n{}",
        format_hits(&hits)
    );
    let hit = &hits[0];
    assert_eq!(
        hit.file, "src/lowerer/bridges.rs",
        "the sole `fast_stores` reader must live in src/lowerer/bridges.rs, got {}:{}",
        hit.file, hit.line
    );
    let bridge_lines = read_code_lines("src/lowerer/bridges.rs");
    let (start, end) = fn_body_range(
        "src/lowerer/bridges.rs",
        &bridge_lines,
        "fn choose_store_lane(",
    );
    assert!(
        (start..=end).contains(&hit.line),
        "the sole `fast_stores` read ({}:{}: {}) must be inside `choose_store_lane` ({start}..={end})",
        hit.file,
        hit.line,
        hit.text
    );

    // No site outside `choose_store_lane` reads `elig.*` either.
    let elig_outside = scan_dir("src/lowerer", |rel, line_no, line| {
        contains_word_prefix(line, "elig.")
            && !(rel == "src/lowerer/bridges.rs" && (start..=end).contains(&line_no))
    });
    assert!(
        elig_outside.is_empty(),
        "no site outside `choose_store_lane` may read `elig.*`:\n{}",
        format_hits(&elig_outside)
    );
}

#[test]
fn seam_2_table_len_single_mint_in_lowerer() {
    let hits = scan_dir("src/lowerer", |_, _, line| {
        contains_word_prefix(line, "table_len(")
    });
    assert_eq!(
        hits.len(),
        1,
        "L7 §9 seam 2: `table_len(` in src/lowerer must appear on exactly 1 line:\n{}",
        format_hits(&hits)
    );
    let hit = &hits[0];
    assert_eq!(
        hit.file, "src/lowerer/impl_expr.rs",
        "the sole `table_len(` mint must live in src/lowerer/impl_expr.rs, got {}:{}",
        hit.file, hit.line
    );
    let expr_lines = read_code_lines("src/lowerer/impl_expr.rs");
    let (start, end) = fn_body_range("src/lowerer/impl_expr.rs", &expr_lines, "fn lower_expr(");
    assert!(
        (start..=end).contains(&hit.line),
        "the sole `table_len(` mint ({}:{}: {}) must be inside `lower_expr` ({start}..={end})",
        hit.file,
        hit.line,
        hit.text
    );
}

#[test]
fn seam_3_new_flags_assembled_only_in_table_new() {
    let hits = scan_dir("src", |_, _, line| {
        contains_field_access(line, "contains_tables") || contains_field_access(line, "sparse")
    });
    assert_eq!(
        hits.len(),
        1,
        "L7 law 6 / §9 seam 3: `NewFlags` bit reads (`flags.contains_tables` / `flags.sparse`) \
         in src/ must appear on exactly 1 line:\n{}",
        format_hits(&hits)
    );
    let hit = &hits[0];
    assert_eq!(
        hit.file, "src/ir/instr/bridges.rs",
        "the sole `NewFlags` reader must live in src/ir/instr/bridges.rs, got {}:{}",
        hit.file, hit.line
    );
    let bridge_lines = read_code_lines("src/ir/instr/bridges.rs");
    // Cards 71/72 extracted the shared mint body: `table_new` and
    // `table_new_record` are wrappers over `table_new_with_kind`, the
    // sole `NewFlags` assembly site. The anchor follows the body.
    let (start, end) = fn_body_range(
        "src/ir/instr/bridges.rs",
        &bridge_lines,
        "fn table_new_with_kind(",
    );
    assert!(
        (start..=end).contains(&hit.line),
        "the sole `NewFlags` read ({}:{}: {}) must be inside `table_new_with_kind` \
         ({start}..={end})",
        hit.file,
        hit.line,
        hit.text
    );
}

#[test]
fn seam_4_table_reserve_single_bridge_and_callers() {
    // Card 42b: the 6th caller is the wrapped-fill gate — the inclusive
    // for's fatal path calls the same single bridge with (MAX, MAX) so
    // the existing reserve-overflow fatal fires below the analyzer.
    let mints = scan_dir("src/lowerer", |_, _, line| {
        contains_word_prefix(line, "table_reserve(")
            || contains_word_prefix(line, "table_reserve_widened(")
    });
    assert_eq!(
        mints.len(),
        2,
        "L7 §9 seam 4: `table_reserve(` and `table_reserve_widened(` in src/lowerer must appear \
         on exactly 2 lines (both inside `emit_table_reserve`):\n{}",
        format_hits(&mints)
    );
    let bridge_lines = read_code_lines("src/lowerer/bridges.rs");
    let (start, end) = fn_body_range(
        "src/lowerer/bridges.rs",
        &bridge_lines,
        "fn emit_table_reserve(",
    );
    for hit in &mints {
        assert_eq!(
            hit.file, "src/lowerer/bridges.rs",
            "reserve mint outside bridges.rs: {}:{}",
            hit.file, hit.line
        );
        assert!(
            (start..=end).contains(&hit.line),
            "reserve mint ({}:{}: {}) must be inside `emit_table_reserve` ({start}..={end})",
            hit.file,
            hit.line,
            hit.text
        );
    }

    let callers = scan_dir("src/lowerer", |_, _, line| {
        contains_word_prefix(line, "emit_table_reserve(")
            && !contains_word_prefix(line, "fn emit_table_reserve(")
    });
    assert_eq!(
        callers.len(),
        6,
        "L7 §9 seam 4: `emit_table_reserve(` must have exactly 6 callers in src/lowerer:\n{}",
        format_hits(&callers)
    );
}

#[test]
fn seal_instruction_constructed_only_in_ir_bridges() {
    let outside = scan_dir("src", |rel, _, line| {
        if rel == "src/ir/instr/bridges.rs" {
            return false;
        }
        if !contains_word_prefix(line, "Instruction(") {
            return false;
        }
        // The newtype declaration itself in `src/ir/instr.rs`.
        !(rel == "src/ir/instr.rs" && line.contains("pub struct Instruction("))
    });
    assert_eq!(
        outside.len(),
        0,
        "L7 law 4: `Instruction(` outside src/ir/instr/bridges.rs must be 0:\n{}",
        format_hits(&outside)
    );

    let inside = scan_dir("src/ir/instr", |rel, _, line| {
        rel == "src/ir/instr/bridges.rs" && contains_word_prefix(line, "Instruction(")
    });
    assert!(
        !inside.is_empty(),
        "expected `Instruction(` mints inside src/ir/instr/bridges.rs"
    );
}

#[test]
fn seam_5_backend_table_len_single_site() {
    let matches = scan_dir("src/backend", |_, _, line| {
        contains_word_prefix(line, "Instr::TableLen")
    });
    assert_eq!(
        matches.len(),
        1,
        "L8.2 / L13 seam: `Instr::TableLen` in src/backend must appear on exactly 1 line:\n{}",
        format_hits(&matches)
    );
    assert_eq!(matches[0].file, "src/backend/mod.rs");

    let needs = scan_dir("src/backend", |_, _, line| {
        contains_word_prefix(line, "SymId::TblLen")
    });
    // One `need(SymId::TblLen)` in `mod.rs`; the registry row itself in
    // `decls.rs` writes the bare variant `TblLen`.
    assert_eq!(
        needs.len(),
        1,
        "L8.2 / L13 seam: `SymId::TblLen` in src/backend must appear on exactly 1 line:\n{}",
        format_hits(&needs)
    );
    assert_eq!(needs[0].file, "src/backend/mod.rs");

    let mod_lines = read_code_lines("src/backend/mod.rs");
    // Card F6a: the backend's instruction emitter moved out of
    // `generate_llvm_ir` into the shared `emit_instr` (one emitter
    // for the root body and every compiled fn body). The canary's
    // intent is unchanged — the len emission stays on exactly one
    // line of one function — so the positional containment follows
    // the shared emitter; the count assertions above are untouched.
    let (start, end) = fn_body_range("src/backend/mod.rs", &mod_lines, "fn emit_instr(");
    for hit in matches.iter().chain(needs.iter()) {
        assert!(
            (start..=end).contains(&hit.line),
            "backend len site ({}:{}: {}) must be inside `generate_llvm_ir` ({start}..={end})",
            hit.file,
            hit.line,
            hit.text
        );
    }
}

#[test]
fn seam_6_rt_abi_registry_is_one_table_and_one_head() {
    let tables = scan_dir("src/backend", |_, _, line| {
        contains_word_prefix(line, "pub const RT_ABI")
    });
    assert_eq!(
        tables.len(),
        1,
        "L8.2 P2(b): `pub const RT_ABI` must be defined at exactly 1 site:\n{}",
        format_hits(&tables)
    );
    assert_eq!(tables[0].file, "src/backend/decls.rs");

    let heads = scan_dir("src/backend", |rel, _, line| {
        rel != "src/backend/decls.rs" && line.contains(".head()")
    });
    assert_eq!(
        heads.len(),
        1,
        "L8.2 P2(b): `.head()` outside decls.rs must be called at exactly 1 site:\n{}",
        format_hits(&heads)
    );
    assert_eq!(heads[0].file, "src/backend/mod.rs");
}

/// [len-run] The witness's one-mint law: `choose_len` is minted once
/// (in the lowerer's bridges), read only at the two creation sites,
/// and the run law's border writer is the one `stamp_border` helper
/// beside the ctor's `alm_tbl_border_set` face.
#[test]
fn seam_7_len_witness_single_mint() {
    let defs = scan_dir("src", |_, _, line| {
        contains_word_prefix(line, "fn choose_len")
    });
    assert_eq!(
        defs.len(),
        1,
        "`choose_len` must be minted exactly once:\n{}",
        format_hits(&defs)
    );
    assert_eq!(
        defs[0].file, "src/lowerer/bridges.rs",
        "the witness mint must live in the lowerer's bridges, got {}:{}",
        defs[0].file, defs[0].line
    );
    let callers = scan_dir("src", |_, _, line| {
        contains_ident(line, "choose_len") && !contains_word_prefix(line, "fn choose_len")
    });
    let files: Vec<String> = callers.iter().map(|h| h.file.clone()).collect();
    assert_eq!(
        files,
        vec![
            "src/lowerer/impl_expr.rs".to_string(),
            "src/lowerer/impl_layout_ffi.rs".to_string(),
        ],
        "the witness is read only at the two table-creation sites:\n{}",
        format_hits(&callers)
    );
    let stamp_writers = scan_dir("crates/alm-rt/src", |_, _, line| {
        (contains_ident(line, "tbl.border") || contains_ident(line, "t.border"))
            && (line.contains("= ") || line.contains("> "))
            && !line.trim_start().starts_with("//")
    });
    // The exact border-touch census: the reserve arm (2 lines),
    // set_core's append stamp (2), stamp_border's two Run arms (4),
    // `alm_tbl_border_set` (2), and `lift_border_after_drain` (1 — Card
    // 49's drain-border lift; its `<` guard is outside the `= `/ `> `
    // filter) — every border touch inside the runtime's one law file,
    // none elsewhere. Card 34 retired Card 27's two ALM_DBG hole-probe
    // reads (the [hole] visibility line — a span hit beyond the border
    // now measures Run-prefix lag, never a hole), Card 30 unified
    // stamp_border's third arm into the two Run policies, Card 34's
    // span-first law added the append-time stamp, and Card 49's
    // drain-border law added `lift_border_after_drain`. Any new border
    // touch lands here and must be accounted by hand.
    assert_eq!(
        stamp_writers.len(),
        11,
        "the run law's border touches are exactly the runtime's own law \
         sites (the reserve arm, set_core's append stamp, stamp_border's \
         two Run arms, border_set, lift_border_after_drain):\n{}",
        format_hits(&stamp_writers)
    );
    assert!(
        stamp_writers
            .iter()
            .all(|h| h.file == "crates/alm-rt/src/rt/table.rs"),
        "every border writer must live in the runtime's table law file:\n{}",
        format_hits(&stamp_writers)
    );
    // The writers-only face of the same law, precise where it matters:
    // an assignment to border (`border = `, never a comparison) exists
    // exactly six times — the reserve arm, set_core's append stamp
    // (Card 34's span-first law), stamp_border's two Run arms,
    // border_set, and lift_border_after_drain (Card 49's drain-border
    // law). The retired Card 27 probe reads stayed out of this count by
    // construction.
    let stamp_writes = scan_dir("crates/alm-rt/src", |_, _, line| {
        (contains_ident(line, "tbl.border") || contains_ident(line, "t.border"))
            && line.contains("border = ")
            && !line.contains("== ")
            && !line.trim_start().starts_with("//")
    });
    assert_eq!(
        stamp_writes.len(),
        6,
        "border is ASSIGNED exactly at the runtime's own law sites \
         (the reserve arm, set_core's append stamp, stamp_border's two \
         Run arms, border_set, lift_border_after_drain):\n{}",
        format_hits(&stamp_writes)
    );
}
