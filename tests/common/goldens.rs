//! The golden line markers (I-41a, H9 route N): the two golden
//! comparisons mask the source-line markers both sides carry, so a pin
//! or comment edit never moves a golden again. The stored goldens keep
//! their real line numbers; only the comparison masks.
//!
//! Also here: the golden receipts' one writer. The test harness
//! captures `println!`/`eprintln!` on a passing run; a receipt that
//! must land in the console on a pass — the mint-new bless's receipt,
//! the `--pin` chain's evidence (I-39) — goes straight to the real
//! stderr, the same escape the census module's emitter uses.

/// Straight to the real stderr: the harness captures `println!` and
/// `eprintln!` inside a passing test, and a receipt must land in the
/// console on a passing bless too.
pub fn emit_receipt(text: &str) {
    use std::io::Write;
    let mut err = std::io::stderr().lock();
    let _ = err.write_all(text.as_bytes());
    let _ = err.write_all(b"\n");
}

/// Masks the golden line markers on both sides of a golden comparison:
/// (1) a statement header's `@<digits>` tail — the AST dump's
/// `Do @7`, `LocalDecl @7`, `TableCtor @7`; (2) `@line <digits>` — the
/// shape dump's node projection (`site 0 @line 7`, `fn @line 3 ->
/// (@line 3, arm 0)`, `Closure(@line 3)`); (3) a shape-diagnostics
/// entry's site, `  line 7: ` — the negative-lane goldens' refusal
/// sites; (4) the `at line <digits>` a diagnostic's text embeds —
/// `'t' went dynamic at line 3` (two goldens carry one). The
/// diagnostic text itself stays byte-compared around the masked line.
/// Everything else is byte-identical: not a `@d<digits>` capture
/// depth, not an `instance #N` / `-> #N` id, not an `entry key: slot
/// N`, not a `ghost N` keeps list, not a String literal's content (the
/// law itself is pinned by `the_line_marker_masking_law` below).
/// Idempotence is what makes "both sides" sound: a dump minted by the
/// mask passes through unchanged a second time.
pub fn mask_line_markers(text: &str) -> String {
    let final_newline = text.ends_with('\n');
    let mut out = String::with_capacity(text.len());
    for line in text.lines() {
        out.push_str(&mask_line(line));
        out.push('\n');
    }
    if !final_newline {
        out.pop();
    }
    out
}

/// The four masks over one line. They are disjoint by construction —
/// (1) ends the line, (2) sits mid-line behind a space, an open paren
/// or an open bracket, (3) opens the line, (4) is the `at line `
/// phrase mid-text — and the law pin carries a line of each shape
/// beside a line of every look-alike the masks must not touch.
fn mask_line(line: &str) -> String {
    let line = mask_entry_site(line);
    let line = mask_line_projection(&line);
    mask_header_tail(&mask_text_line(&line))
}

/// (4) The `at line <digits>` a diagnostic's text embeds —
/// `'t' went dynamic at line 3` — behind a space or at line start. A
/// quoted or otherwise-delimited look-alike stays byte-compared.
fn mask_text_line(line: &str) -> String {
    const KEY: &str = "at line ";
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    while let Some(at) = rest.find(KEY) {
        let before = if at == 0 {
            b' '
        } else {
            rest.as_bytes()[at - 1]
        };
        let after = at + KEY.len();
        let digits = rest[after..]
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(rest.len() - after);
        if before == b' ' && digits > 0 {
            out.push_str(&rest[..after]);
            out.push_str("<LINE>");
            rest = &rest[after + digits..];
        } else {
            out.push_str(&rest[..after]);
            rest = &rest[after..];
        }
    }
    out.push_str(rest);
    out
}

/// (3) A shape-diagnostics entry's site: the line opens with
/// `  line <digits>:` — `Diagnostic::render`'s `line N: ` prefix under
/// the section's two-space indent. A diagnostic without a site opens
/// with its prefix instead and never qualifies.
fn mask_entry_site(line: &str) -> String {
    const KEY: &str = "  line ";
    if !line.starts_with(KEY) {
        return line.to_string();
    }
    let after = KEY.len();
    let digits = line[after..]
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(line.len() - after);
    if digits == 0 || !line[after + digits..].starts_with(':') {
        return line.to_string();
    }
    format!("{KEY}<LINE>{}", &line[after + digits..])
}

/// (2) The shape dump's node projection: `@line <digits>`, every
/// occurrence, where the `@` sits at a marker frontier — line start, a
/// space, the open paren of `Closure(@line N)`, or the open bracket of
/// the reserve plan's `ctor-reserves [@line N @line N]`. A String
/// literal's `@line` (behind a quote) stays byte-compared.
fn mask_line_projection(line: &str) -> String {
    const KEY: &str = "@line ";
    let mut out = String::with_capacity(line.len());
    let mut rest = line;
    while let Some(at) = rest.find(KEY) {
        let before = if at == 0 {
            b' '
        } else {
            rest.as_bytes()[at - 1]
        };
        let frontier = before == b' ' || before == b'(' || before == b'[';
        let after = at + KEY.len();
        let digits = rest[after..]
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(rest.len() - after);
        if frontier && digits > 0 {
            out.push_str(&rest[..after]);
            out.push_str("<LINE>");
            rest = &rest[after + digits..];
        } else {
            out.push_str(&rest[..after]);
            rest = &rest[after..];
        }
    }
    out.push_str(rest);
    out
}

/// (1) A statement header's `@<digits>` tail: the line ends with a
/// digit run behind an `@` that sits behind a space — `Do @7`,
/// `LocalDecl @7`, `TableCtor @7`. An entry whose line ends in digits
/// behind anything else (`-> #2`, `ghost 3`, `entry-lb 5`, `@d1`)
/// never qualifies.
fn mask_header_tail(line: &str) -> String {
    let bytes = line.as_bytes();
    let mut end = bytes.len();
    while end > 0 && bytes[end - 1].is_ascii_digit() {
        end -= 1;
    }
    if end == bytes.len() || end == 0 || bytes[end - 1] != b'@' {
        return line.to_string();
    }
    if end < 2 || bytes[end - 2] != b' ' {
        return line.to_string();
    }
    format!("{}<LINE>", &line[..end])
}

#[cfg(test)]
mod tests {
    use super::mask_line_markers;

    /// The masking law, on one synthetic text that carries every
    /// marker form the two golden families mint, plus the lines the
    /// masks must not touch: the `@d<digits>` capture depths, the
    /// `instance #N` / `-> #N` ids, the `entry key: slot N` provenance,
    /// a `ghost N` keeps list, the `row_reserve` / `entry-lb` plan
    /// numbers, an `arm N` scope key, and two String literals whose
    /// content merely looks like a marker.
    #[test]
    fn the_line_marker_masking_law() {
        let raw = r#"LocalDecl @7
  names: y
  TableCtor @9
    entry key: slot 10 (explicit)
      Integer 1
  While @7
    cond:
      BinaryOp LessThan
  Print @12
    String "not a @13 header"
    String "@line 14 stays"
    String "at line 15 stays"
ExprStmt @15
Break @16
sites: 1
  site 0 @line 7 elem Int layout Dense
frees:
  @line 7
do-exit-frees:
  @line 9 arm 0 site 0 t keeps: ghost 3
stmt-temp-frees:
  @line 7 sites [0]
fn-scope-keys:
  fn @line 3 -> (@line 3, arm 0)
fn-capture-depths:
  fn @line 3 x @d1
fn-body-depths:
  fn @line 3 @d0
call-fns:
  call @line 5 -> fn @line 3
instances:
  instance #0 call @line 5 fn @line 3 ret Closure(@line 3)
    child call @line 6 -> #1
    key @line 6 Str
    access @line 6 Tbl(Int)
    creation @line 6 -> fn @line 3
    closure-call @line 6
reserve-plans:
  loop @line 5 pre [i] nested [—] ctor-reserves [@line 7 @line 8] entry-lb 5 key-offset —
fast-stores:
  store @line 7 t key Int row_reserve 1 loop @line 5
move-poisons:
  @line 11: x y
adopt-lines:
  t @line 2
rebind-grants:
  @line 4 x keeps: ghost 1
local-types:
  stmt @line 4 #0 t Int
diagnostics:
  line 2: Lifetime Error: the boundary table 'arg' is pinned
  line 5: Type Error: '+' requires numeric operands — 't' went dynamic at line 3 (the scalar-kind mix on its cells; adoption is name-global)
  alm compiler error: ffi.load is --exe-only
"#;
        let want = r#"LocalDecl @<LINE>
  names: y
  TableCtor @<LINE>
    entry key: slot 10 (explicit)
      Integer 1
  While @<LINE>
    cond:
      BinaryOp LessThan
  Print @<LINE>
    String "not a @13 header"
    String "@line 14 stays"
    String "at line 15 stays"
ExprStmt @<LINE>
Break @<LINE>
sites: 1
  site 0 @line <LINE> elem Int layout Dense
frees:
  @line <LINE>
do-exit-frees:
  @line <LINE> arm 0 site 0 t keeps: ghost 3
stmt-temp-frees:
  @line <LINE> sites [0]
fn-scope-keys:
  fn @line <LINE> -> (@line <LINE>, arm 0)
fn-capture-depths:
  fn @line <LINE> x @d1
fn-body-depths:
  fn @line <LINE> @d0
call-fns:
  call @line <LINE> -> fn @line <LINE>
instances:
  instance #0 call @line <LINE> fn @line <LINE> ret Closure(@line <LINE>)
    child call @line <LINE> -> #1
    key @line <LINE> Str
    access @line <LINE> Tbl(Int)
    creation @line <LINE> -> fn @line <LINE>
    closure-call @line <LINE>
reserve-plans:
  loop @line <LINE> pre [i] nested [—] ctor-reserves [@line <LINE> @line <LINE>] entry-lb 5 key-offset —
fast-stores:
  store @line <LINE> t key Int row_reserve 1 loop @line <LINE>
move-poisons:
  @line <LINE>: x y
adopt-lines:
  t @line <LINE>
rebind-grants:
  @line <LINE> x keeps: ghost 1
local-types:
  stmt @line <LINE> #0 t Int
diagnostics:
  line <LINE>: Lifetime Error: the boundary table 'arg' is pinned
  line <LINE>: Type Error: '+' requires numeric operands — 't' went dynamic at line <LINE> (the scalar-kind mix on its cells; adoption is name-global)
  alm compiler error: ffi.load is --exe-only
"#;
        assert_eq!(mask_line_markers(raw), want);
        // Idempotence is what makes "both sides" sound: a dump minted
        // by the mask passes through unchanged a second time.
        assert_eq!(mask_line_markers(want), want);

        // A dump without a trailing newline (the walk goldens'
        // diagnostics arm ends one) keeps its exact shape.
        assert_eq!(mask_line_markers("LocalDecl @7"), "LocalDecl @<LINE>");
        assert_eq!(
            mask_line_markers("diagnostics:\n  line 2: Type Error: x"),
            "diagnostics:\n  line <LINE>: Type Error: x"
        );
    }
}
