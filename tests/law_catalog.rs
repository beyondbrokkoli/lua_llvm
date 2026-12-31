//! The law catalog's Rust-side audit: every `cargo test` run checks that
//! `laws.lua` still parses, still satisfies its own schema (the kind and
//! status enums are read FROM the file — the catalog is self-describing),
//! and that every System-A trigger a law names still resolves against the
//! real harness.
//!
//! The systems split is the isolation law's: System A (run.lua + cases/)
//! and System B (test.lua + want_cases/) must not read each other's
//! corpora, and nothing in `tests/` reads `want_cases/`. So this audit
//! resolves the System-A vocabulary (case, pin, census, lock, golden)
//! natively and counts the System-B vocabulary (compile_diff,
//! want, dialect_law) as law_check.lua's domain — skipped on this side,
//! never silently: the summary names the count.
//!
//! The parser is fail-closed. It understands exactly the constructs
//! laws.lua uses — full-line `--` comments (a `--` inside a string is
//! content, not a comment), string literals
//! with escapes, `..` concatenation, tables, `M.field = value`,
//! `local M = {}`, `return M` — and dies on anything else. A catalog the
//! parser cannot read is a catalog that changed shape, and that is this
//! suite's finding, not an excuse to loosen the grammar.
//!
//! The DiagKind link: a refusal law may declare `diag = "<Variant>"`; the
//! legal vocabulary is derived from src/diag.rs's `pub enum DiagKind`
//! right here, so the catalog cannot name a diagnostic class the
//! compiler does not have. The grammar mirror for case pins is conf.lua's
//! `parse_pins`, stated here in Rust — three views (Lua harness, Lua
//! checker, this audit) of one grammar, each named.

use alm::ast::{CtorKey, Expr, Stmt};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

const ROOT: &str = env!("CARGO_MANIFEST_DIR");

// ------------------------------------------------------------ tokenizer

#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Id(String),
    Str(String),
    P(char),
    DotDot,
}

fn tokenize(src: &str, what: &str) -> Vec<Tok> {
    let ch: Vec<char> = src.chars().collect();
    let mut i = 0;
    let mut out = Vec::new();
    while i < ch.len() {
        let c = ch[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '-' && i + 1 < ch.len() && ch[i + 1] == '-' {
            while i < ch.len() && ch[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '"' {
            let (s, ni) = read_string(&ch, i, what);
            out.push(Tok::Str(s));
            i = ni;
            continue;
        }
        if c == '.' && i + 1 < ch.len() && ch[i + 1] == '.' {
            out.push(Tok::DotDot);
            i += 2;
            continue;
        }
        if "={},".contains(c) || c == '.' {
            out.push(Tok::P(c));
            i += 1;
            continue;
        }
        if c.is_alphabetic() || c == '_' {
            let s = i;
            while i < ch.len() && (ch[i].is_alphanumeric() || ch[i] == '_') {
                i += 1;
            }
            out.push(Tok::Id(ch[s..i].iter().collect()));
            continue;
        }
        panic!("{what}: unexpected character {c:?} — the law-catalog parser is fail-closed");
    }
    out
}

/// A Lua double-quoted string literal: `\\`, `\"`, `\'`, `\n`, `\t`, `\r`
/// map to their chars, any other escape is the escaped char itself
/// (Lua's own rule — notably `%` passes through untouched, which the
/// refusal patterns rely on). Fails closed on an unterminated string.
fn read_string(ch: &[char], start: usize, what: &str) -> (String, usize) {
    let mut i = start + 1;
    let mut out = String::new();
    while i < ch.len() {
        let c = ch[i];
        if c == '"' {
            return (out, i + 1);
        }
        if c == '\\' {
            i += 1;
            if i >= ch.len() {
                break;
            }
            let e = ch[i];
            out.push(match e {
                'n' => '\n',
                't' => '\t',
                'r' => '\r',
                other => other,
            });
            i += 1;
            continue;
        }
        out.push(c);
        i += 1;
    }
    panic!("{what}: unterminated string literal — fail-closed");
}

// ------------------------------------------------------------- values

#[derive(Debug, Clone)]
enum Val {
    S(String),
    T(Vec<(String, Val)>), // named field, or "" for a positional entry
}

struct P {
    toks: Vec<Tok>,
    i: usize,
}

impl P {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.i)
    }
    fn eat_p(&mut self, c: char) -> bool {
        if matches!(self.peek(), Some(Tok::P(x)) if *x == c) {
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn expect_p(&mut self, c: char, ctx: &str) {
        assert!(
            self.eat_p(c),
            "law_catalog: laws.lua {ctx}: expected '{c}' — fail-closed"
        );
    }
    fn ident(&mut self, ctx: &str) -> String {
        match self.peek() {
            Some(Tok::Id(s)) => {
                let s = s.clone();
                self.i += 1;
                s
            }
            other => {
                panic!("law_catalog: laws.lua {ctx}: expected a name, got {other:?} — fail-closed")
            }
        }
    }
    /// string-expr: Str (DotDot Str)* — the catalog's multi-line
    /// statement/rationale concatenations join into one value.
    fn string_expr(&mut self, ctx: &str) -> String {
        let mut parts = Vec::new();
        loop {
            match self.peek() {
                Some(Tok::Str(s)) => {
                    parts.push(s.clone());
                    self.i += 1;
                }
                other => panic!(
                    "law_catalog: laws.lua {ctx}: expected a string, got {other:?} — fail-closed"
                ),
            }
            if matches!(self.peek(), Some(Tok::DotDot)) {
                self.i += 1;
                continue;
            }
            break;
        }
        parts.concat()
    }
    fn value(&mut self, ctx: &str) -> Val {
        if self.eat_p('{') {
            let mut fields: Vec<(String, Val)> = Vec::new();
            loop {
                if self.eat_p('}') {
                    break;
                }
                // named field `name = value` or a positional value
                let named = matches!(self.peek(), Some(Tok::Id(_)))
                    && matches!(self.toks.get(self.i + 1), Some(Tok::P('=')));
                if named {
                    let name = self.ident(ctx);
                    self.expect_p('=', ctx);
                    let v = self.value(ctx);
                    fields.push((name, v));
                } else {
                    let v = self.value(ctx);
                    fields.push((String::new(), v));
                }
                if !self.eat_p(',') {
                    self.expect_p('}', ctx);
                    break;
                }
            }
            return Val::T(fields);
        }
        Val::S(self.string_expr(ctx))
    }
    fn str_array(&mut self, ctx: &str) -> Vec<String> {
        match self.value(ctx) {
            Val::T(items) => items
                .into_iter()
                .map(|(name, v)| match (name, v) {
                    (n, Val::S(s)) if n.is_empty() => s,
                    _ => {
                        panic!("law_catalog: laws.lua {ctx}: expected a string array — fail-closed")
                    }
                })
                .collect(),
            _ => panic!("law_catalog: laws.lua {ctx}: expected a table — fail-closed"),
        }
    }
}

// ------------------------------------------------ the catalog, parsed

#[derive(Debug, Clone)]
enum Trig {
    Case {
        name: String,
        pin: String,
        pattern: String,
    },
    Pin {
        suite: String,
        mentions: Option<String>,
    },
    Census {
        file: String,
        suite: String,
    },
    Lock {
        case: String,
    },
    Golden {
        store: String,
        path: String,
    },
    /// System B's vocabulary: resolved by law_check.lua. Counted here,
    /// never silently — the isolation law keeps want_cases/ out of tests/.
    BSide {
        kind: String,
    },
}

#[derive(Debug)]
struct Law {
    id: String,
    kind: String,
    status: String,
    statement: String,
    rationale: String,
    diag: Option<String>,
    scope: Vec<String>,
    enforced_by: Vec<Trig>,
    anchors: Vec<(String, String)>,
}

struct Catalog {
    kinds: Vec<String>,
    statuses: Vec<String>,
    laws: Vec<Law>,
}

fn parse_trigger(key: &str, t: &[(String, Val)], ctx: &str) -> Trig {
    let field = |name: &str| -> Option<String> {
        t.iter()
            .find(|(k, _)| k.as_str() == name)
            .map(|(_, v)| match v {
                Val::S(s) => s.clone(),
                _ => panic!("law_catalog: laws.lua {ctx}: {name} must be a string — fail-closed"),
            })
    };
    let need = |name: &str| -> String {
        field(name).unwrap_or_else(|| {
            panic!("law_catalog: laws.lua {ctx}: missing field '{name}' — fail-closed")
        })
    };
    match key {
        "case" => Trig::Case {
            name: need("name"),
            pin: need("pin"),
            pattern: need("pattern"),
        },
        "pin" => Trig::Pin {
            suite: need("suite"),
            mentions: field("mentions"),
        },
        "census" => Trig::Census {
            file: need("file"),
            suite: need("suite"),
        },
        "lock" => Trig::Lock { case: need("case") },
        "golden" => Trig::Golden {
            store: need("store"),
            path: need("path"),
        },
        "compile_diff" | "want" | "dialect_law" => Trig::BSide {
            kind: key.to_string(),
        },
        other => panic!(
            "law_catalog: laws.lua {ctx}: unknown trigger '{other}' — the vocabulary is closed; \
             extend this audit and law_check.lua together"
        ),
    }
}

fn parse_law(entry: &[(String, Val)], idx: usize) -> Law {
    let ctx = format!("law #{idx}");
    let str_of = |v: &Val| match v {
        Val::S(s) => s.clone(),
        _ => panic!("law_catalog: laws.lua {ctx}: expected a string — fail-closed"),
    };
    let mut id = None;
    let mut kind = None;
    let mut status = None;
    let mut statement = None;
    let mut rationale = None;
    let mut diag = None;
    let mut scope = Vec::new();
    let mut enforced_by = Vec::new();
    let mut anchors = Vec::new();
    for (name, v) in entry {
        match name.as_str() {
            "id" => id = Some(str_of(v)),
            "kind" => kind = Some(str_of(v)),
            "status" => status = Some(str_of(v)),
            "statement" => statement = Some(str_of(v)),
            "rationale" => rationale = Some(str_of(v)),
            "diag" => diag = Some(str_of(v)),
            "scope" => match v {
                Val::T(items) => {
                    for (n, item) in items {
                        assert!(
                            n.is_empty(),
                            "law_catalog: laws.lua {ctx}: scope is a string array — fail-closed"
                        );
                        scope.push(str_of(item));
                    }
                }
                _ => panic!("law_catalog: laws.lua {ctx}: scope must be a table — fail-closed"),
            },
            "enforced_by" => match v {
                Val::T(items) => {
                    for (n, item) in items {
                        assert!(
                            n.is_empty(),
                            "law_catalog: laws.lua {ctx}: enforced_by is a trigger array — fail-closed"
                        );
                        let fields = match item {
                            Val::T(f) => f.clone(),
                            _ => panic!(
                                "law_catalog: laws.lua {ctx}: each trigger is a table — fail-closed"
                            ),
                        };
                        let named: Vec<&(String, Val)> =
                            fields.iter().filter(|(k, _)| !k.is_empty()).collect();
                        assert!(
                            named.len() == 1,
                            "law_catalog: laws.lua {ctx}: a trigger has exactly one key — fail-closed"
                        );
                        let (key, inner) = match named[0] {
                            (k, Val::T(f)) => (k.clone(), f.clone()),
                            _ => panic!(
                                "law_catalog: laws.lua {ctx}: a trigger's payload must be a table — fail-closed"
                            ),
                        };
                        enforced_by.push(parse_trigger(&key, &inner, &ctx));
                    }
                }
                _ => {
                    panic!("law_catalog: laws.lua {ctx}: enforced_by must be a table — fail-closed")
                }
            },
            "anchors" => match v {
                Val::T(items) => {
                    for (n, item) in items {
                        assert!(
                            n.is_empty(),
                            "law_catalog: laws.lua {ctx}: anchors is an array — fail-closed"
                        );
                        let fields = match item {
                            Val::T(f) => f.clone(),
                            _ => panic!(
                                "law_catalog: laws.lua {ctx}: each anchor is a table — fail-closed"
                            ),
                        };
                        let get = |name: &str| -> String {
                            fields
                                .iter()
                                .find(|(k, _)| k == name)
                                .map(|(_, v)| str_of(v))
                                .unwrap_or_else(|| {
                                    panic!("law_catalog: laws.lua {ctx}: anchor missing '{name}' — fail-closed")
                                })
                        };
                        anchors.push((get("file"), get("needle")));
                    }
                }
                _ => panic!("law_catalog: laws.lua {ctx}: anchors must be a table — fail-closed"),
            },
            other => panic!(
                "law_catalog: laws.lua {ctx}: unknown law field '{other}' — the record shape is closed"
            ),
        }
    }
    Law {
        id: id.unwrap_or_else(|| panic!("law_catalog: laws.lua {ctx}: id missing — fail-closed")),
        kind: kind
            .unwrap_or_else(|| panic!("law_catalog: laws.lua {ctx}: kind missing — fail-closed")),
        status: status
            .unwrap_or_else(|| panic!("law_catalog: laws.lua {ctx}: status missing — fail-closed")),
        statement: statement.unwrap_or_default(),
        rationale: rationale.unwrap_or_default(),
        diag,
        scope,
        enforced_by,
        anchors,
    }
}

fn parse_catalog(src: &str) -> Catalog {
    let toks = tokenize(src, "laws.lua");
    let mut p = P { toks, i: 0 };
    let mut kinds = None;
    let mut statuses = None;
    let mut laws = None;
    p.ident("top");
    assert!(
        p.ident("top") == "M",
        "law_catalog: laws.lua: expected `local M` — fail-closed"
    );
    p.expect_p('=', "top");
    match p.value("top") {
        Val::T(f) => assert!(
            f.is_empty(),
            "law_catalog: laws.lua: `local M` must be empty — fail-closed"
        ),
        _ => panic!("law_catalog: laws.lua: `local M` must be a table — fail-closed"),
    }
    loop {
        match p.peek() {
            Some(Tok::Id(id)) if id == "return" => {
                p.i += 1;
                assert!(
                    p.ident("top") == "M",
                    "law_catalog: laws.lua: expected `return M` — fail-closed"
                );
                break;
            }
            Some(Tok::Id(id)) if id == "M" => {
                p.i += 1;
                p.expect_p('.', "top");
                let field = p.ident("top");
                p.expect_p('=', "top");
                match field.as_str() {
                    "meta" => {
                        p.value("meta"); // the self-description; contents free-form strings
                    }
                    "kinds" => kinds = Some(p.str_array("kinds")),
                    "statuses" => statuses = Some(p.str_array("statuses")),
                    "laws" => match p.value("laws") {
                        Val::T(items) => {
                            let mut out = Vec::new();
                            for (n, item) in items {
                                assert!(
                                    n.is_empty(),
                                    "law_catalog: laws.lua: laws is a table array — fail-closed"
                                );
                                let fields = match item {
                                    Val::T(f) => f,
                                    _ => panic!(
                                        "law_catalog: laws.lua: each law is a table — fail-closed"
                                    ),
                                };
                                out.push(parse_law(&fields, out.len() + 1));
                            }
                            laws = Some(out);
                        }
                        _ => panic!("law_catalog: laws.lua: laws must be a table — fail-closed"),
                    },
                    other => panic!(
                        "law_catalog: laws.lua: unknown catalog section '{other}' — fail-closed"
                    ),
                }
            }
            other => panic!(
                "law_catalog: laws.lua: expected `M.<field> =` or `return M`, got {other:?} — fail-closed"
            ),
        }
    }
    Catalog {
        kinds: kinds.expect("law_catalog: laws.lua: no M.kinds — fail-closed"),
        statuses: statuses.expect("law_catalog: laws.lua: no M.statuses — fail-closed"),
        laws: laws.expect("law_catalog: laws.lua: no M.laws — fail-closed"),
    }
}

// ------------------------------------------------- the harness face

fn repo(p: &str) -> PathBuf {
    Path::new(ROOT).join(p)
}

fn exists(p: &Path) -> bool {
    std::fs::File::open(p).is_ok()
}

fn is_dir(p: &Path) -> bool {
    std::fs::File::open(p.join(".")).is_ok()
}

fn read(p: &Path) -> Option<String> {
    std::fs::read_to_string(p).ok()
}

fn contains(relpath: &str, needle: &str) -> bool {
    let p = repo(relpath);
    if is_dir(&p) {
        let mut rs: Vec<PathBuf> = walk_rs(&p);
        rs.sort();
        return rs.iter().any(|f| {
            std::fs::read_to_string(f)
                .map(|t| t.contains(needle))
                .unwrap_or(false)
        });
    }
    read(&p).map(|t| t.contains(needle)).unwrap_or(false)
}

fn walk_rs(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    if let Ok(entries) = std::fs::read_dir(dir) {
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                out.extend(walk_rs(&p));
            } else if p.extension().map(|x| x == "rs").unwrap_or(false) {
                out.push(p);
            }
        }
    }
    out
}

/// conf.lua's `parse_pins`, stated in Rust — the audit's case triggers
/// resolve through the same grammar the Lua battery parses with. Buckets:
/// expect, expect_lua54, build_fail, panic.
fn case_pins(text: &str) -> Vec<(&'static str, String)> {
    let mut out = Vec::new();
    for line in text.lines() {
        let t = line.trim_start();
        if !t.starts_with("--") {
            continue;
        }
        let rest = t[2..].trim_start();
        let head = if rest.starts_with("EXPECT") {
            "EXPECT"
        } else {
            "CAPS"
        };
        let after = if head == "EXPECT" { 6 } else { 0 };
        let bytes: Vec<char> = rest.chars().collect();
        let mut j = after;
        while j < bytes.len()
            && (bytes[j].is_ascii_uppercase() || bytes[j] == '_' || bytes[j].is_ascii_digit())
        {
            j += 1;
        }
        let key: String = bytes[..j].iter().collect();
        if j >= bytes.len() || bytes[j] != ':' {
            continue; // a comment line, not a pin — conf.lua ignores it too
        }
        let mut value: String = bytes[j + 1..].iter().collect();
        if value.starts_with(' ') || value.starts_with('\t') {
            value.remove(0); // conf.lua's `%s?` — exactly one optional space
        }
        if head == "EXPECT" {
            let bucket = match key.as_str() {
                "EXPECT" => "expect",
                "EXPECT_LUA54" => "expect_lua54",
                "EXPECT_BUILD_FAIL" => "build_fail",
                "EXPECT_PANIC" => "panic",
                _ => continue, // unknown EXPECT_* — run.lua's surface, not ours
            };
            out.push((bucket, value));
        }
    }
    out
}

/// src/diag.rs is the DiagKind source of truth: the audit derives the
/// legal vocabulary from the enum itself, never from a typed copy.
fn diagkinds() -> BTreeSet<String> {
    let src = read(&repo("src/diag.rs")).expect("law_catalog: src/diag.rs unreadable");
    let mut out = BTreeSet::new();
    let mut inside = false;
    for line in src.lines() {
        if line.starts_with("pub enum DiagKind") {
            inside = true;
            continue;
        }
        if inside {
            if line.starts_with('}') {
                break;
            }
            let t = line.trim();
            let name: String = t
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            if !name.is_empty() && t.starts_with(name.as_str()) {
                out.insert(name);
            }
        }
    }
    assert!(
        !out.is_empty(),
        "law_catalog: src/diag.rs yielded no DiagKind variants"
    );
    out
}

// ------------------------------------------------- the ouroboros

/// The compiler reads its own constitution: laws.lua must parse clean
/// through alm's real front-end — in-process, the way every test reads
/// source, no binary, no ceremony. The catalog may never outgrow the
/// dialect the compiler would compile it with. And the differential:
/// the AST's M.laws table must carry exactly the laws the fail-closed
/// reader extracted — two readers, one truth.
#[test]
fn law_catalog_parses_through_alm_itself() {
    let text = read(&repo("laws.lua")).expect("law_catalog: laws.lua unreadable");
    let src = alm::source::SourceFile::new("laws.lua", text.as_str());
    let out = alm::pipeline::front(&src, &alm::surface::Surface::default());
    assert!(
        out.diagnostics.is_empty(),
        "the law source of truth must parse through alm itself: {:?}",
        out.diagnostics
    );

    let mut ast_laws = None;
    for stmt in &out.ast {
        if let Stmt::IndexAssign {
            obj, key, value, ..
        } = stmt
        {
            let obj_name = match obj {
                Expr::Identifier { name, .. } => Some(name.as_str()),
                _ => None,
            };
            let key_name = match key {
                Expr::String { value, .. } => Some(value.as_str()),
                _ => None,
            };
            if obj_name == Some("M") && key_name == Some("laws") {
                match value {
                    Expr::TableCtor { entries, .. } => {
                        let positional = entries
                            .iter()
                            .filter(|entry| {
                                matches!(
                                    entry.0,
                                    CtorKey::Const {
                                        positional: true,
                                        ..
                                    }
                                )
                            })
                            .count();
                        ast_laws = Some(positional);
                    }
                    _ => panic!(
                        "law_catalog: M.laws is not a table constructor — the catalog shape moved"
                    ),
                }
            }
        }
    }
    let ast_laws = ast_laws.unwrap_or_else(|| {
        panic!("law_catalog: the AST has no M.laws assignment — the catalog shape moved")
    });

    let cat = parse_catalog(&read(&repo("laws.lua")).expect("law_catalog: laws.lua unreadable"));
    let reader_laws = cat.laws.len();
    assert_eq!(
        ast_laws, reader_laws,
        "law_catalog: the two readers disagree on the law count — the compiler's AST says {ast_laws}, the fail-closed reader says {reader_laws}"
    );
}

// ------------------------------------------------------- the audit

#[test]
fn law_catalog_is_valid_and_system_a_triggers_resolve() {
    let src = read(&repo("laws.lua")).expect("law_catalog: laws.lua unreadable");
    let cat = parse_catalog(&src);

    let mut problems: Vec<String> = Vec::new();
    let mut ok = 0usize;
    let mut b_resolved = 0usize;
    let mut unenforced = 0usize;
    let mut dormant = 0usize;
    let mut residual = 0usize;
    let mut b_triggers = 0usize;
    let mut diag_laws = 0usize;

    let kinds: BTreeSet<String> = cat.kinds.iter().cloned().collect();
    let statuses: BTreeSet<String> = cat.statuses.iter().cloned().collect();
    let diagset = diagkinds();
    let mut ids: BTreeSet<String> = BTreeSet::new();

    for law in &cat.laws {
        let label = law.id.clone();
        // ---- schema (the enums come from the file itself)
        if !kinds.contains(&law.kind) {
            problems.push(format!(
                "SCHEMA    {label}: kind '{}' not in the catalog's own enum",
                law.kind
            ));
        }
        if !statuses.contains(&law.status) {
            problems.push(format!(
                "SCHEMA    {label}: status '{}' not in the catalog's own enum",
                law.status
            ));
        }
        if law.statement.is_empty() {
            problems.push(format!("SCHEMA    {label}: statement empty"));
        }
        if law.rationale.is_empty() {
            problems.push(format!("SCHEMA    {label}: rationale empty"));
        }
        if law.scope.is_empty() {
            problems.push(format!("SCHEMA    {label}: scope empty"));
        }
        if !ids.insert(label.clone()) {
            problems.push(format!("SCHEMA    {label}: duplicate id"));
        }
        if let Some(d) = &law.diag {
            diag_laws += 1;
            if !diagset.contains(d) {
                problems.push(format!(
                    "SCHEMA    {label}: diag '{}' is not a DiagKind in src/diag.rs ({:?})",
                    d,
                    diagset.iter().cloned().collect::<Vec<_>>()
                ));
            }
        }

        // ---- rot: scope paths and anchors must exist
        for p in &law.scope {
            if !exists(&repo(p)) {
                problems.push(format!("DORMANT    {label}: scope path vanished: {p}"));
            }
        }
        for (file, needle) in &law.anchors {
            if !contains(file, needle) {
                problems.push(format!(
                    "DORMANT    {label}: anchor gone: {file} no longer contains '{needle}'"
                ));
            }
        }

        if law.status == "residual" && law.enforced_by.is_empty() {
            residual += 1;
            continue;
        }
        if law.enforced_by.is_empty() {
            unenforced += 1;
            problems.push(format!("UNENFORCED {label}: enforced_by empty"));
            continue;
        }

        // ---- trigger resolution
        let mut n_ok = 0usize;
        let mut n_skip = 0usize;
        let mut n_fail = 0usize;
        for t in &law.enforced_by {
            match t {
                Trig::BSide { kind } => {
                    b_triggers += 1;
                    n_skip += 1; // resolved by law_check.lua, System B's side
                    let _ = kind;
                }
                Trig::Case { name, pin, pattern } => {
                    let bucket = match pin.as_str() {
                        "EXPECT" => "expect",
                        "EXPECT_LUA54" => "expect_lua54",
                        "EXPECT_BUILD_FAIL" => "build_fail",
                        "EXPECT_PANIC" => "panic",
                        other => {
                            n_fail += 1;
                            problems
                                .push(format!("DORMANT    {label}: unknown pin kind '{other}'"));
                            continue;
                        }
                    };
                    match read(&repo("cases").join(format!("{name}.lua"))) {
                        None => {
                            n_fail += 1;
                            problems.push(format!("DORMANT    {label}: cases/{name}.lua missing"));
                        }
                        Some(text) => {
                            let pins = case_pins(&text);
                            if pins.iter().any(|(b, v)| *b == bucket && v == pattern) {
                                n_ok += 1;
                            } else {
                                n_fail += 1;
                                problems.push(format!(
                                    "DORMANT    {label}: {pin} pin '{pattern}' not pinned verbatim in cases/{name}.lua"
                                ));
                            }
                        }
                    }
                }
                Trig::Pin { suite, mentions } => {
                    if !exists(&repo(suite)) {
                        n_fail += 1;
                        problems.push(format!("DORMANT    {label}: suite '{suite}' missing"));
                    } else if let Some(m) = mentions {
                        if contains(suite, m) {
                            n_ok += 1;
                        } else {
                            n_fail += 1;
                            problems.push(format!(
                                "DORMANT    {label}: suite '{suite}' no longer mentions '{m}'"
                            ));
                        }
                    } else {
                        n_ok += 1;
                    }
                }
                Trig::Census { file, suite } => {
                    // tests/census is tracked: a missing snapshot is rot, not a fresh clone
                    if !exists(&repo(file)) {
                        n_fail += 1;
                        problems.push(format!(
                            "DORMANT    {label}: census snapshot '{file}' missing"
                        ));
                    } else if !exists(&repo(suite)) {
                        n_fail += 1;
                        problems.push(format!(
                            "DORMANT    {label}: census suite '{suite}' missing"
                        ));
                    } else {
                        let stem = Path::new(file)
                            .file_stem()
                            .and_then(|s| s.to_str())
                            .unwrap_or("");
                        if contains(suite, stem) {
                            n_ok += 1;
                        } else {
                            n_fail += 1;
                            problems.push(format!(
                                "DORMANT    {label}: suite '{suite}' no longer reads census kind '{stem}'"
                            ));
                        }
                    }
                }
                Trig::Lock { case } => {
                    if !is_dir(&repo("lock")) {
                        n_skip += 1; // gitignored store, fresh clone — README §5
                    } else if exists(&repo("lock").join(format!("{case}.ll"))) {
                        n_ok += 1;
                    } else {
                        n_fail += 1;
                        problems.push(format!(
                            "DORMANT    {label}: lock/{case}.ll missing (store present)"
                        ));
                    }
                }
                Trig::Golden { store, path } => {
                    if !is_dir(&repo("tests/goldens")) {
                        n_skip += 1;
                    } else if exists(&repo("tests/goldens").join(store).join(path)) {
                        n_ok += 1;
                    } else {
                        n_fail += 1;
                        problems.push(format!(
                            "DORMANT    {label}: tests/goldens/{store}/{path} missing"
                        ));
                    }
                }
            }
        }
        if n_fail > 0 {
            dormant += 1;
        } else if n_ok == 0 && n_skip > 0 {
            // every System-A trigger skipped and no System-B trigger named
            let any_b = law
                .enforced_by
                .iter()
                .any(|t| matches!(t, Trig::BSide { .. }));
            if any_b {
                b_resolved += 1;
            } else {
                unenforced += 1;
                problems.push(format!(
                    "UNENFORCED {label}: no resolvable System-A trigger"
                ));
            }
        } else {
            ok += 1;
        }
    }

    println!(
        "law_catalog · laws={} · kinds={} · diag-linked={} · System-B triggers={} (law_check.lua's domain)",
        cat.laws.len(),
        cat.kinds.len(),
        diag_laws,
        b_triggers
    );
    println!(
        "law_catalog · ok {ok} · B-resolved {b_resolved} · unenforced {unenforced} · dormant {dormant} · residual {residual}"
    );
    assert!(
        problems.is_empty(),
        "law_catalog: the catalog and the tree disagree:\n{}",
        problems.join("\n")
    );
}
