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

fn hex_float(slice: &str) -> Option<f64> {
    let bytes = slice.as_bytes();
    let mut mant: u128 = 0;
    let mut digits = 0usize;
    let mut frac_len: i64 = 0;
    let mut sticky = false;
    let mut exp: i64 = 0;
    let mut seen_dot = false;
    let mut i = 2usize;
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
            exp += 4;
        }
        i += 1;
    }
    let e = exp - 4 * frac_len;
    let bits = 128 - mant.leading_zeros();
    let (m53, e53) = if bits <= 53 {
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
        (m as f64, e + i64::from(shift))
    };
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
    #[regex(r"0[xX][0-9a-fA-F]+", |lex| i64::from_str_radix(&lex.slice()[2..], 16).ok())]
    Integer(i64),

    #[regex(r"[0-9]+\.[0-9]+", |lex| lex.slice().parse().ok())]
    #[regex(r"[0-9]+(\.[0-9]+)?[eE][+-]?[0-9]+", |lex| lex.slice().parse().ok())]
    #[regex(r"\.[0-9]+([eE][+-]?[0-9]+)?", |lex| dot_numeral_float(lex.slice()))]
    #[regex(r"[0-9]+\.([eE][+-]?[0-9]+)?", |lex| dot_numeral_float(lex.slice()))]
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
