use crate::source::SourceFile;
use logos::Logos;
use std::ops::Range;

pub fn rejected_match_text(slice: &str, off: usize) -> String {
    if slice.contains('\0') {
        format!(
            "Lexer error: embedded NUL byte in string literal at byte {off} \
             — alm strings are NUL-terminated, so the literal would \
             silently truncate at print time"
        )
    } else {
        "Lexer error".to_string()
    }
}

// Card 76: the dot-needs-digits numerals normalize before from_str —
// `.5` -> `0.5`, `5.` -> `5.0`, `1.e3` -> `1.0e3` (Rust's f64 grammar
// wants a digit on at least one side of every dot). The slice always
// carries exactly one dot: the regexes anchor it.
fn dot_numeral_float(slice: &str) -> Option<f64> {
    let dot = slice.find('.')?;
    let after = &slice[dot + 1..];
    let mut s = String::with_capacity(slice.len() + 2);
    if dot == 0 {
        s.push('0');
    }
    s.push_str(&slice[..=dot]);
    if after.is_empty() || after.starts_with('e') || after.starts_with('E') {
        s.push('0');
    }
    s.push_str(after);
    s.parse().ok()
}

#[derive(Logos, Debug, PartialEq, Clone)]
#[logos(skip(r"[ \t\n\r\f\v]+"))]
#[logos(skip(r"(?s)--\[\[.*?\]\]"))]
#[logos(skip(r"--[^\n]*|#![^\n]*", allow_greedy = true))]
pub enum Token<'a> {
    #[token("local")]
    Local,
    #[token("=")]
    Assign,
    #[token("do")]
    Do,
    #[token("end")]
    End,
    #[token("(")]
    LeftParen,
    #[token(")")]
    RightParen,
    #[token("true")]
    True,
    #[token("false")]
    False,
    #[token("nil")]
    Nil,
    #[token("print")]
    Print,
    #[token("if")]
    If,
    #[token("then")]
    Then,
    #[token("elseif")]
    ElseIf,
    #[token("else")]
    Else,
    #[token("while")]
    While,
    #[token("for")]
    For,
    #[token("break")]
    Break,
    #[token("return")]
    Return,
    #[token("function")]
    Function,
    #[token("not")]
    Not,
    #[token("and")]
    And,
    #[token("or")]
    Or,
    #[token("+")]
    Plus,
    #[token("-")]
    Minus,
    #[token("<")]
    LessThan,
    #[token("<=")]
    LessEq,
    #[token(">")]
    GreaterThan,
    #[token(">=")]
    GreaterEq,
    #[token("==")]
    Equal,
    #[token("~=")]
    NotEqual,
    #[token("*")]
    Star,
    #[token("/")]
    Slash,
    #[token("//")]
    DoubleSlash,
    #[token("%")]
    Percent,
    #[token(",")]
    Comma,
    #[token(".")]
    Dot,
    #[token("..")]
    DotDot,
    #[token(":")]
    Colon,
    #[token("{")]
    LeftBrace,
    #[token("}")]
    RightBrace,
    #[token("[")]
    LeftBracket,
    #[token("]")]
    RightBracket,
    #[token("#")]
    Len,

    #[regex(r"[a-zA-Z_][a-zA-Z0-9_]*")]
    Identifier(&'a str),

    #[regex(r"[0-9]+", |lex| lex.slice().parse().ok())]
    Integer(i64),

    #[regex(r"[0-9]+\.[0-9]+", |lex| lex.slice().parse().ok())]
    // Card 75: the exponent form — an int or frac mantissa rides one
    // [eE][+-]?digits tail into ONE Float literal (the S7 residual:
    // `1e18` used to split into Integer(1) + Identifier("e18")).
    #[regex(r"[0-9]+(\.[0-9]+)?[eE][+-]?[0-9]+", |lex| lex.slice().parse().ok())]
    // Card 76: the dot-needs-digits forms — a leading dot (`.5`,
    // `.5e-1`) and a trailing dot (`5.`, `1.e3`) lex as ONE Float
    // literal. `\.[0-9]+` can never match where the next char is
    // another dot, so `..` stays concat and spaced `1 ..5` is
    // untouched; `1..5` now munches as two adjacent Float literals —
    // the parser's syntax error, Lua's 'malformed number' class.
    #[regex(r"\.[0-9]+([eE][+-]?[0-9]+)?", |lex| dot_numeral_float(lex.slice()))]
    #[regex(r"[0-9]+\.([eE][+-]?[0-9]+)?", |lex| dot_numeral_float(lex.slice()))]
    Float(f64),

    #[regex(r#""[^"]*""#, |lex| {
        let s = lex.slice();
        (!s.contains('\0')).then_some(s)
    })]
    String(&'a str),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
    pub span: Range<usize>,
    pub line: usize,
    pub text: String,
}

#[derive(Debug, Clone, PartialEq)]
pub struct LexOutput<'a> {
    pub tokens: Vec<(Token<'a>, Range<usize>)>,
    pub error: Option<LexError>,
}

pub fn lex(src: &SourceFile) -> LexOutput<'_> {
    let mut tokens = Vec::new();
    let mut lexer = Token::lexer(src.text());
    loop {
        match lexer.next() {
            Some(Ok(token)) => tokens.push((token, lexer.span())),
            Some(Err(_)) => {
                let span = lexer.span();
                let error = LexError {
                    span: span.clone(),
                    line: src.line_of(span.start),
                    text: rejected_match_text(lexer.slice(), span.start),
                };
                return LexOutput {
                    tokens,
                    error: Some(error),
                };
            }
            None => {
                return LexOutput {
                    tokens,
                    error: None,
                };
            }
        }
    }
}

pub fn kind_name(token: &Token<'_>) -> String {
    let debug = format!("{token:?}");
    match debug.find('(') {
        Some(at) => debug[..at].to_string(),
        None => debug,
    }
}
