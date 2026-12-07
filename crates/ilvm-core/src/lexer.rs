use crate::ast::{Diagnostic, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TokenKind {
    // Keywords
    Module,
    Version,
    Type,
    Enum,
    State,
    Monotonic,
    Ghost,
    Effects,
    ReadOnly,
    Mutating,
    Apply,
    Invariant,
    Eventually,
    Flow,
    Requires,
    Let,
    Perform,
    On,
    If,
    Else,
    Return,
    Ok,
    Err,
    Migrate,
    True,
    False,
    None,
    Some,
    Rejected,
    Ambiguous,

    // Identifiers & literals
    Ident(String),
    Label(String),
    Int(u64),
    Str(String),

    // Punctuation & operators
    LBrace,
    RBrace,
    LParen,
    RParen,
    LAngle,
    RAngle,
    Comma,
    Colon,
    ColonColon,
    Semi,
    Dot,
    Underscore,
    Eq,
    EqEq,
    Bang,
    BangEq,
    Le,
    Ge,
    Plus,
    Minus,
    Arrow,
    FatArrow,
    TildeArrow,
    Pipe,
    AndAnd,
    OrOr,

    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, Diagnostic> {
    let mut tokens = Vec::new();
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;

    let advance = |i: &mut usize, line: &mut usize, col: &mut usize| -> Option<char> {
        if *i >= chars.len() {
            return None;
        }
        let ch = chars[*i];
        *i += 1;
        if ch == '\n' {
            *line += 1;
            *col = 1;
        } else {
            *col += 1;
        }
        Some(ch)
    };

    while i < chars.len() {
        let ch = chars[i];
        if ch.is_whitespace() {
            advance(&mut i, &mut line, &mut col);
            continue;
        }
        // Line comment //
        if ch == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
            while i < chars.len() && chars[i] != '\n' {
                advance(&mut i, &mut line, &mut col);
            }
            continue;
        }

        let span = Span { line, col };

        // Label: @ident
        if ch == '@' {
            advance(&mut i, &mut line, &mut col);
            let mut name = String::new();
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                name.push(chars[i]);
                advance(&mut i, &mut line, &mut col);
            }
            if name.is_empty() {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_LEX_LABEL",
                    "expected checkpoint label identifier after '@'",
                ));
            }
            tokens.push(Token {
                kind: TokenKind::Label(name),
                span,
            });
            continue;
        }

        // String literal "..."
        if ch == '"' {
            advance(&mut i, &mut line, &mut col);
            let mut s = String::new();
            let mut closed = false;
            while let Some(c) = advance(&mut i, &mut line, &mut col) {
                if c == '"' {
                    closed = true;
                    break;
                }
                if c == '\\' {
                    let Some(esc) = advance(&mut i, &mut line, &mut col) else {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_LEX_STR",
                            "unterminated escape sequence in string literal",
                        ));
                    };
                    match esc {
                        'n' => s.push('\n'),
                        't' => s.push('\t'),
                        '"' => s.push('"'),
                        '\\' => s.push('\\'),
                        other => {
                            return Err(Diagnostic::new(
                                Some(span),
                                "E_LEX_STR",
                                format!("unsupported escape sequence '\\{other}'"),
                            ));
                        }
                    }
                } else {
                    s.push(c);
                }
            }
            if !closed {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_LEX_STR",
                    "unterminated string literal",
                ));
            }
            tokens.push(Token {
                kind: TokenKind::Str(s),
                span,
            });
            continue;
        }

        // Integer literal
        if ch.is_ascii_digit() {
            let mut num_str = String::new();
            while i < chars.len() && (chars[i].is_ascii_digit() || chars[i] == '_') {
                if chars[i] != '_' {
                    num_str.push(chars[i]);
                }
                advance(&mut i, &mut line, &mut col);
            }
            let val = num_str.parse::<u64>().map_err(|_| {
                Diagnostic::new(
                    Some(span),
                    "E_LEX_INT",
                    format!("invalid u64 integer literal '{num_str}'"),
                )
            })?;
            tokens.push(Token {
                kind: TokenKind::Int(val),
                span,
            });
            continue;
        }

        // Identifier or keyword
        if ch.is_ascii_alphabetic() || ch == '_' {
            let mut ident = String::new();
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                ident.push(chars[i]);
                advance(&mut i, &mut line, &mut col);
            }
            let kind = match ident.as_str() {
                "_" => TokenKind::Underscore,
                "module" => TokenKind::Module,
                "version" => TokenKind::Version,
                "type" => TokenKind::Type,
                "enum" => TokenKind::Enum,
                "state" => TokenKind::State,
                "monotonic" => TokenKind::Monotonic,
                "ghost" => TokenKind::Ghost,
                "effects" => TokenKind::Effects,
                "readonly" => TokenKind::ReadOnly,
                "mutating" => TokenKind::Mutating,
                "apply" => TokenKind::Apply,
                "invariant" => TokenKind::Invariant,
                "eventually" => TokenKind::Eventually,
                "flow" => TokenKind::Flow,
                "requires" => TokenKind::Requires,
                "let" => TokenKind::Let,
                "perform" => TokenKind::Perform,
                "on" => TokenKind::On,
                "if" => TokenKind::If,
                "else" => TokenKind::Else,
                "return" => TokenKind::Return,
                "Ok" => TokenKind::Ok,
                "Err" => TokenKind::Err,
                "migrate" => TokenKind::Migrate,
                "true" => TokenKind::True,
                "false" => TokenKind::False,
                "None" => TokenKind::None,
                "Some" => TokenKind::Some,
                "Rejected" => TokenKind::Rejected,
                "Ambiguous" => TokenKind::Ambiguous,
                _ => TokenKind::Ident(ident),
            };
            tokens.push(Token { kind, span });
            continue;
        }

        // Two-char punctuation / operators
        let next = chars.get(i + 1).copied();
        let two_char = match (ch, next) {
            ('=', Some('=')) => Some(TokenKind::EqEq),
            ('=', Some('>')) => Some(TokenKind::FatArrow),
            ('!', Some('=')) => Some(TokenKind::BangEq),
            ('<', Some('=')) => Some(TokenKind::Le),
            ('>', Some('=')) => Some(TokenKind::Ge),
            ('-', Some('>')) => Some(TokenKind::Arrow),
            ('~', Some('>')) => Some(TokenKind::TildeArrow),
            (':', Some(':')) => Some(TokenKind::ColonColon),
            ('&', Some('&')) => Some(TokenKind::AndAnd),
            ('|', Some('|')) => Some(TokenKind::OrOr),
            _ => None,
        };
        if let Some(kind) = two_char {
            advance(&mut i, &mut line, &mut col);
            advance(&mut i, &mut line, &mut col);
            tokens.push(Token { kind, span });
            continue;
        }

        // Single-char punctuation / operators
        let one_char = match ch {
            '{' => TokenKind::LBrace,
            '}' => TokenKind::RBrace,
            '(' => TokenKind::LParen,
            ')' => TokenKind::RParen,
            '<' => TokenKind::LAngle,
            '>' => TokenKind::RAngle,
            ',' => TokenKind::Comma,
            ':' => TokenKind::Colon,
            ';' => TokenKind::Semi,
            '.' => TokenKind::Dot,
            '=' => TokenKind::Eq,
            '!' => TokenKind::Bang,
            '+' => TokenKind::Plus,
            '-' => TokenKind::Minus,
            '|' => TokenKind::Pipe,
            other => {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_LEX_CHAR",
                    format!("unexpected character '{other}'"),
                ));
            }
        };
        advance(&mut i, &mut line, &mut col);
        tokens.push(Token {
            kind: one_char,
            span,
        });
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span { line, col },
    });
    Ok(tokens)
}
