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

// Card 77: the hex-float parse — the mantissa's hex digits (before
// and after the dot) accumulate into a u128; the value is mantissa ×
// 2^(exp − 4·frac_len). Mantissas ≤ 2^53 are exact: the u128→f64
// conversion of a small integer is exact and scaling by a power of
// two shifts the exponent without touching the mantissa. Larger
// mantissas round to 53 bits — round-to-nearest-even, the dropped
// bits and any digits past the u128's 32-hex-digit capacity folding
// into the decision (strtod's own rounding face). Extreme exponents
// ride the edges (inf / 0, the measured 0x1p10000 face).
fn hex_float(slice: &str) -> Option<f64> {
    let bytes = slice.as_bytes();
    let mut mant: u128 = 0;
    let mut digits = 0usize;
    let mut frac_len: i64 = 0;
    let mut sticky = false;
    let mut exp: i64 = 0;
    let mut seen_dot = false;
    let mut i = 2usize; // past the `0x`/`0X` the regex anchored
    while i < bytes.len() {
        let c = bytes[i];
        if c == b'.' {
            if seen_dot {
                return None;
            }
            seen_dot = true;
            i += 1;
            continue;
        }
        if c == b'p' || c == b'P' {
            i += 1;
            let neg = i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-');
            if neg {
                i += 1;
            }
            let mut v: i64 = 0;
            let mut any = false;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                any = true;
                v = v
                    .saturating_mul(10)
                    .saturating_add((bytes[i] - b'0') as i64);
                i += 1;
            }
            if !any {
                return None;
            }
            exp += if neg { -v } else { v };
            break;
        }
        let d = (c as char).to_digit(16)?;
        digits += 1;
        if seen_dot {
            frac_len += 1;
        }
        if digits <= 32 {
            mant = (mant << 4) | u128::from(d);
        } else {
            if d != 0 {
                sticky = true;
            }
            // the dropped digit's scale shifts the exponent: the kept
            // mantissa represents the top 32 digits, each dropped
            // digit sits one hex place lower
            exp += 4;
        }
        i += 1;
    }
    let e = exp - 4 * frac_len;
    let bits = 128 - mant.leading_zeros();
    let (m53, e53) = if bits <= 53 {
        // exact: a u128 of ≤ 53 significant bits is representable in
        // f64 — the cast has nothing to round
        (mant as f64, e)
    } else {
        let shift = bits - 53;
        let dropped = mant & ((1u128 << shift) - 1);
        let half = 1u128 << (shift - 1);
        let mut m = mant >> shift;
        let round_up = dropped > half
            || (dropped == half && sticky)
            || (dropped == half && !sticky && (m & 1) == 1);
        if round_up {
            m += 1;
        }
        // m ≤ 2^53 (the carry tops out exactly at 2^53, still exact)
        (m as f64, e + i64::from(shift))
    };
    // the clamp keeps a giant `p` exponent from truncating through
    // i32; beyond ±100000 the power is certainly inf or 0
    let scale = 2f64.powi(e53.clamp(-100_000, 100_000) as i32);
    Some(m53 * scale)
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
    // Card 77: the hex integer — a bare `0x`-led digit run lexes as
    // ONE i64 (the Luas' integer face; `0x1e` is 30 — the `e` is a
    // hex digit, the hex exponent is `p`). The i64 overflow dies the
    // standing lexer error: the Luas split among THEMSELVES past
    // 2^63 (lua5.4 wraps the hex integer, luajit goes float), so the
    // overflow tail is an accepted oracle-split residual and the
    // lexer error is alm's third behavior there (documented, never a
    // wrong value).
    #[regex(r"0[xX][0-9a-fA-F]+", |lex| i64::from_str_radix(&lex.slice()[2..], 16).ok())]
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
    // Card 77: the hex floats — the dot form (0x.8, 0x1A.5, 0x1A.)
    // and the p form (0x1p2, 0x1P+1). The dot form requires a dot so
    // a pure hex integer never ties with it (0x1A stays an Integer);
    // the p form requires exponent digits so `0x8p` still splits into
    // the parser's syntax error (the Luas' 'malformed number' class).
    #[regex(
        r"0[xX]([0-9a-fA-F]+\.[0-9a-fA-F]*|\.[0-9a-fA-F]+)([pP][+-]?[0-9]+)?",
        |lex| hex_float(lex.slice())
    )]
    #[regex(r"0[xX][0-9a-fA-F]+[pP][+-]?[0-9]+", |lex| hex_float(lex.slice()))]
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
