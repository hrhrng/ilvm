//! Pure 5-Language Concrete Invariant Compiler & Real-Repo Concretization Helpers (Issue #6).
//!
//! Compiles normalized `@ilvm-invariant` / `--invariant` / mined `assert` / `FAULT_BROKEN(...)`
//! boolean formulas into concrete host-language runtime assertions across Rust, TypeScript/JS,
//! Python, Go, and Java — with zero user-identifier wordlists (100% alpha-invariant).

use std::collections::BTreeSet;

use oxc_allocator::Allocator;
use oxc_ast::ast::{ClassElement, Declaration, ExportDefaultDeclarationKind, Statement};
use oxc_parser::Parser;
use oxc_span::SourceType;

use crate::extract::{ExtractedField, ExtractedFieldDomain, ExtractedFsm};
use crate::go_parser::parse_go_file;
use crate::model::Language;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum InvExpr {
    BoolLit(bool),
    Ident(String),
    Not(Box<InvExpr>),
    And(Box<InvExpr>, Box<InvExpr>),
    Or(Box<InvExpr>, Box<InvExpr>),
    Implies(Box<InvExpr>, Box<InvExpr>),
    Eq(Box<InvExpr>, Box<InvExpr>),
    Ne(Box<InvExpr>, Box<InvExpr>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Not,
    And,
    Or,
    Implies,
    Eq,
    Ne,
    LParen,
    RParen,
}

fn tokenize_inv(raw: &str) -> Option<Vec<Tok>> {
    let chars: Vec<char> = raw.chars().collect();
    let mut toks = Vec::new();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            toks.push(Tok::Ident(chars[start..i].iter().collect()));
            continue;
        }
        if i + 1 < chars.len() {
            match (c, chars[i + 1]) {
                ('=', '>') => {
                    toks.push(Tok::Implies);
                    i += 2;
                    continue;
                }
                ('&', '&') => {
                    toks.push(Tok::And);
                    i += 2;
                    continue;
                }
                ('|', '|') => {
                    toks.push(Tok::Or);
                    i += 2;
                    continue;
                }
                ('=', '=') => {
                    toks.push(Tok::Eq);
                    i += 2;
                    continue;
                }
                ('!', '=') => {
                    toks.push(Tok::Ne);
                    i += 2;
                    continue;
                }
                _ => {}
            }
        }
        match c {
            '!' => toks.push(Tok::Not),
            '(' => toks.push(Tok::LParen),
            ')' => toks.push(Tok::RParen),
            _ => return None,
        }
        i += 1;
    }
    Some(toks)
}

struct InvParser<'a> {
    toks: &'a [Tok],
    pos: usize,
}

impl<'a> InvParser<'a> {
    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.pos)
    }

    fn bump(&mut self) -> Option<&'a Tok> {
        let t = self.toks.get(self.pos)?;
        self.pos += 1;
        Some(t)
    }

    fn parse_implies(&mut self) -> Option<InvExpr> {
        let lhs = self.parse_or()?;
        if matches!(self.peek(), Some(Tok::Implies)) {
            self.bump();
            let rhs = self.parse_implies()?;
            Some(InvExpr::Implies(Box::new(lhs), Box::new(rhs)))
        } else {
            Some(lhs)
        }
    }

    fn parse_or(&mut self) -> Option<InvExpr> {
        let mut lhs = self.parse_and()?;
        while matches!(self.peek(), Some(Tok::Or)) {
            self.bump();
            let rhs = self.parse_and()?;
            lhs = InvExpr::Or(Box::new(lhs), Box::new(rhs));
        }
        Some(lhs)
    }

    fn parse_and(&mut self) -> Option<InvExpr> {
        let mut lhs = self.parse_eq()?;
        while matches!(self.peek(), Some(Tok::And)) {
            self.bump();
            let rhs = self.parse_eq()?;
            lhs = InvExpr::And(Box::new(lhs), Box::new(rhs));
        }
        Some(lhs)
    }

    fn parse_eq(&mut self) -> Option<InvExpr> {
        let mut lhs = self.parse_unary()?;
        while matches!(self.peek(), Some(Tok::Eq | Tok::Ne)) {
            let is_eq = matches!(self.bump(), Some(Tok::Eq));
            let rhs = self.parse_unary()?;
            lhs = if is_eq {
                InvExpr::Eq(Box::new(lhs), Box::new(rhs))
            } else {
                InvExpr::Ne(Box::new(lhs), Box::new(rhs))
            };
        }
        Some(lhs)
    }

    fn parse_unary(&mut self) -> Option<InvExpr> {
        if matches!(self.peek(), Some(Tok::Not)) {
            self.bump();
            let inner = self.parse_unary()?;
            Some(InvExpr::Not(Box::new(inner)))
        } else {
            self.parse_atom()
        }
    }

    fn parse_atom(&mut self) -> Option<InvExpr> {
        match self.bump()? {
            Tok::LParen => {
                let inner = self.parse_implies()?;
                if !matches!(self.bump(), Some(Tok::RParen)) {
                    return None;
                }
                Some(inner)
            }
            Tok::Ident(s) if s == "true" => Some(InvExpr::BoolLit(true)),
            Tok::Ident(s) if s == "false" => Some(InvExpr::BoolLit(false)),
            Tok::Ident(s) => Some(InvExpr::Ident(s.clone())),
            _ => None,
        }
    }
}

pub(crate) fn parse_inv_expr(raw: &str) -> Option<InvExpr> {
    let toks = tokenize_inv(raw)?;
    if toks.is_empty() {
        return None;
    }
    let mut p = InvParser {
        toks: &toks,
        pos: 0,
    };
    let expr = p.parse_implies()?;
    if p.pos != toks.len() {
        return None;
    }
    Some(expr)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExprKind {
    Bool,
    EnumStr,
}

fn compile_inv_node(
    node: &InvExpr,
    fsm: &ExtractedFsm,
    lang: Language,
    known_variants: &BTreeSet<String>,
) -> Option<(String, ExprKind)> {
    match node {
        InvExpr::BoolLit(b) => {
            let lit = match lang {
                Language::Python => if *b { "True" } else { "False" },
                _ => if *b { "true" } else { "false" },
            };
            Some((lit.to_string(), ExprKind::Bool))
        }
        InvExpr::Ident(name) => {
            if name == "torn_down" || name == "dropped" {
                let v = match lang {
                    Language::Rust => "__torn_down_now",
                    Language::TypeScript => "currTornDown",
                    Language::Python => "curr_torn_down",
                    Language::Go => "currTornDown",
                    Language::Java => "currTornDown",
                };
                return Some((v.to_string(), ExprKind::Bool));
            }
            if let Some(fld) = fsm.fields.iter().find(|f| f.ilvm_name == *name) {
                let is_enum = matches!(fld.domain, ExtractedFieldDomain::Enum { .. });
                let expr = match (lang, is_enum) {
                    (Language::Rust, false) => format!("curr.get_bool({:?})", fld.ilvm_name),
                    (Language::Rust, true) => format!("curr.get_enum({:?})", fld.ilvm_name),
                    (Language::TypeScript, false) => {
                        format!("Boolean(curr.fields[{:?}])", fld.ilvm_name)
                    }
                    (Language::TypeScript, true) => {
                        format!("String(curr.fields[{:?}] ?? \"\")", fld.ilvm_name)
                    }
                    (Language::Python, false) => {
                        format!("bool(curr_fields.get({:?}, False))", fld.ilvm_name)
                    }
                    (Language::Python, true) => {
                        format!("str(curr_fields.get({:?}, \"\"))", fld.ilvm_name)
                    }
                    (Language::Go, false) => {
                        format!("(currFields[{:?}] == \"true\")", fld.ilvm_name)
                    }
                    (Language::Go, true) => format!("currFields[{:?}]", fld.ilvm_name),
                    (Language::Java, false) => {
                        format!("Boolean.TRUE.equals(curr.bools.get({:?}))", fld.ilvm_name)
                    }
                    (Language::Java, true) => {
                        format!("curr.enums.getOrDefault({:?}, \"\")", fld.ilvm_name)
                    }
                };
                return Some((
                    expr,
                    if is_enum {
                        ExprKind::EnumStr
                    } else {
                        ExprKind::Bool
                    },
                ));
            }
            if known_variants.contains(name) {
                return Some((format!("{name:?}"), ExprKind::EnumStr));
            }
            None
        }
        InvExpr::Not(inner) => {
            let (s, k) = compile_inv_node(inner, fsm, lang, known_variants)?;
            if k != ExprKind::Bool {
                return None;
            }
            let out = match lang {
                Language::Python => format!("(not ({s}))"),
                _ => format!("(!({s}))"),
            };
            Some((out, ExprKind::Bool))
        }
        InvExpr::And(a, b) => {
            let (sa, ka) = compile_inv_node(a, fsm, lang, known_variants)?;
            let (sb, kb) = compile_inv_node(b, fsm, lang, known_variants)?;
            if ka != ExprKind::Bool || kb != ExprKind::Bool {
                return None;
            }
            let out = match lang {
                Language::Python => format!("(({sa}) and ({sb}))"),
                _ => format!("(({sa}) && ({sb}))"),
            };
            Some((out, ExprKind::Bool))
        }
        InvExpr::Or(a, b) => {
            let (sa, ka) = compile_inv_node(a, fsm, lang, known_variants)?;
            let (sb, kb) = compile_inv_node(b, fsm, lang, known_variants)?;
            if ka != ExprKind::Bool || kb != ExprKind::Bool {
                return None;
            }
            let out = match lang {
                Language::Python => format!("(({sa}) or ({sb}))"),
                _ => format!("(({sa}) || ({sb}))"),
            };
            Some((out, ExprKind::Bool))
        }
        InvExpr::Implies(a, b) => {
            let (sa, ka) = compile_inv_node(a, fsm, lang, known_variants)?;
            let (sb, kb) = compile_inv_node(b, fsm, lang, known_variants)?;
            if ka != ExprKind::Bool || kb != ExprKind::Bool {
                return None;
            }
            let out = match lang {
                Language::Python => format!("((not ({sa})) or ({sb}))"),
                _ => format!("((!({sa})) || ({sb}))"),
            };
            Some((out, ExprKind::Bool))
        }
        InvExpr::Eq(a, b) | InvExpr::Ne(a, b) => {
            let is_eq = matches!(node, InvExpr::Eq(_, _));
            let (sa, ka) = compile_inv_node(a, fsm, lang, known_variants)?;
            let (sb, kb) = compile_inv_node(b, fsm, lang, known_variants)?;
            if ka != kb {
                return None;
            }
            let out = match (lang, ka, is_eq) {
                (Language::Rust, _, true) => format!("(({sa}) == ({sb}))"),
                (Language::Rust, _, false) => format!("(({sa}) != ({sb}))"),
                (Language::TypeScript, ExprKind::EnumStr, true) => {
                    format!("(({sa}).toLowerCase() === ({sb}).toLowerCase())")
                }
                (Language::TypeScript, ExprKind::EnumStr, false) => {
                    format!("(({sa}).toLowerCase() !== ({sb}).toLowerCase())")
                }
                (Language::TypeScript, ExprKind::Bool, true) => format!("(({sa}) === ({sb}))"),
                (Language::TypeScript, ExprKind::Bool, false) => format!("(({sa}) !== ({sb}))"),
                (Language::Python, ExprKind::EnumStr, true) => {
                    format!("(({sa}).lower() == ({sb}).lower())")
                }
                (Language::Python, ExprKind::EnumStr, false) => {
                    format!("(({sa}).lower() != ({sb}).lower())")
                }
                (Language::Python, ExprKind::Bool, true) => format!("(({sa}) == ({sb}))"),
                (Language::Python, ExprKind::Bool, false) => format!("(({sa}) != ({sb}))"),
                (Language::Go, ExprKind::EnumStr, true) => {
                    format!("strings.EqualFold({sa}, {sb})")
                }
                (Language::Go, ExprKind::EnumStr, false) => {
                    format!("(!strings.EqualFold({sa}, {sb}))")
                }
                (Language::Go, ExprKind::Bool, true) => format!("(({sa}) == ({sb}))"),
                (Language::Go, ExprKind::Bool, false) => format!("(({sa}) != ({sb}))"),
                (Language::Java, ExprKind::EnumStr, true) => {
                    format!("({sa}).equalsIgnoreCase({sb})")
                }
                (Language::Java, ExprKind::EnumStr, false) => {
                    format!("(!({sa}).equalsIgnoreCase({sb}))")
                }
                (Language::Java, ExprKind::Bool, true) => format!("(({sa}) == ({sb}))"),
                (Language::Java, ExprKind::Bool, false) => format!("(({sa}) != ({sb}))"),
            };
            Some((out, ExprKind::Bool))
        }
    }
}

/// Compile a normalized boolean invariant expression into a host-language boolean expression
/// evaluated against the projected concrete snapshot (`curr` + `currTornDown`).
pub(crate) fn compile_inv_expr(
    raw_expr: &str,
    fsm: &ExtractedFsm,
    lang: Language,
) -> Option<String> {
    let ast = parse_inv_expr(raw_expr)?;
    let mut known_variants = BTreeSet::new();
    for vars in fsm.enums.values() {
        for v in vars {
            known_variants.insert(v.clone());
        }
    }
    let (code, kind) = compile_inv_node(&ast, fsm, lang, &known_variants)?;
    if kind == ExprKind::Bool {
        Some(code)
    } else {
        None
    }
}

/// Resolve concrete `(inv_id, normalized_expr)` targets for a specific violation plan
/// (user `@ilvm-invariant` / `--invariant` / mined `assert` OR `FAULT_BROKEN(...)`).
pub(crate) fn resolve_violation_invariant_specs(
    fsm: &ExtractedFsm,
    v_id: &str,
    v_kind: &str,
) -> Vec<(String, String)> {
    let mut out = Vec::new();
    if v_kind == "FAULT_BROKEN_INVARIANT"
        || v_id.starts_with("FAULT_BROKEN(")
        || v_id.starts_with("CONCURRENT_FAULT_BROKEN(")
    {
        let inner = v_id
            .strip_prefix("CONCURRENT_FAULT_BROKEN(")
            .or_else(|| v_id.strip_prefix("FAULT_BROKEN("))
            .and_then(|s| s.strip_suffix(')'));
        if let Some(expr) = inner
            && !expr.trim().is_empty()
        {
            out.push((v_id.to_string(), expr.trim().to_string()));
        }
        return out;
    }
    let base_id = v_id.strip_prefix("CONCURRENT_").unwrap_or(v_id);
    for inv in &fsm.user_invariants {
        if inv.id == base_id || inv.id == v_id {
            out.push((inv.id.clone(), inv.expr.clone()));
        }
    }
    out
}

/// Resolve the specific field targeted by `INV_CANCEL_SAFE_<FIELD>` (if any).
pub(crate) fn resolve_cancel_safe_field<'a>(
    fsm: &'a ExtractedFsm,
    v_id: &str,
) -> Option<&'a ExtractedField> {
    let base = v_id.strip_prefix("CONCURRENT_").unwrap_or(v_id);
    let suffix = base.strip_prefix("INV_CANCEL_SAFE_")?;
    fsm.fields.iter().find(|f| {
        !matches!(f.domain, ExtractedFieldDomain::Enum { .. })
            && f.ilvm_name.to_ascii_uppercase() == suffix
    })
}

/// Returns true if a violation ID explicitly targets a user `@ilvm-invariant` or `FAULT_BROKEN`.
pub(crate) fn is_user_or_fault_invariant_case(
    fsm: &ExtractedFsm,
    v_id: &str,
    v_kind: &str,
) -> bool {
    !resolve_violation_invariant_specs(fsm, v_id, v_kind).is_empty()
}

/// Parse an abstract `state_summary` (`"a=true, b=false, st=Open"`) into tracked `(ilvm_name, expected, is_enum)`
/// pairs so concrete harnesses can detect which symbolic step diverged from the abstract trace.
pub(crate) fn parse_expected_state_fields(
    summary: &str,
    fsm: &ExtractedFsm,
) -> Vec<(String, String, bool)> {
    let mut out = Vec::new();
    for part in summary.split(',') {
        let trimmed = part.trim();
        let Some((k, v)) = trimmed.split_once('=') else {
            continue;
        };
        let key = k.trim();
        let val = v.trim();
        if let Some(fld) = fsm.fields.iter().find(|f| f.ilvm_name == key) {
            let is_enum = matches!(fld.domain, ExtractedFieldDomain::Enum { .. });
            out.push((fld.ilvm_name.clone(), val.to_string(), is_enum));
        }
    }
    out
}

/// Compile a host-language boolean expression that returns `true` iff `curr` matches all tracked
/// field values in `expected_state_summary` (used to emit `refuted_step=<k> flow=<ilvm_name>`).
pub(crate) fn compile_expected_state_match_expr(
    summary: &str,
    fsm: &ExtractedFsm,
    lang: Language,
) -> Option<String> {
    let items = parse_expected_state_fields(summary, fsm);
    if items.is_empty() {
        return None;
    }
    let mut clauses = Vec::with_capacity(items.len());
    for (fname, val, is_enum) in items {
        let clause = match (lang, is_enum) {
            (Language::Rust, false) => {
                let b = val == "true";
                format!("(__curr.get_bool({fname:?}) == {b})")
            }
            (Language::Rust, true) => format!("(__curr.get_enum({fname:?}) == {val:?})"),
            (Language::TypeScript, false) => {
                let b = val == "true";
                format!("(Boolean(curr.fields[{fname:?}]) === {b})")
            }
            (Language::TypeScript, true) => {
                format!("(String(curr.fields[{fname:?}] ?? \"\").toLowerCase() === {:?})", val.to_ascii_lowercase())
            }
            (Language::Python, false) => {
                let b = if val == "true" { "True" } else { "False" };
                format!("(bool(curr_fields.get({fname:?}, False)) == {b})")
            }
            (Language::Python, true) => {
                format!("(str(curr_fields.get({fname:?}, \"\")).lower() == {:?})", val.to_ascii_lowercase())
            }
            (Language::Go, false) => {
                let want = if val == "true" { "true" } else { "false" };
                format!("(currFields[{fname:?}] == {want:?})")
            }
            (Language::Go, true) => format!("strings.EqualFold(currFields[{fname:?}], {val:?})"),
            (Language::Java, false) => {
                let b = val == "true";
                format!("(Boolean.TRUE.equals(curr.bools.get({fname:?})) == {b})")
            }
            (Language::Java, true) => {
                format!("(curr.enums.getOrDefault({fname:?}, \"\").equalsIgnoreCase({val:?}))")
            }
        };
        clauses.push(clause);
    }
    let joiner = match lang {
        Language::Python => " and ",
        _ => " && ",
    };
    Some(clauses.join(joiner))
}

/// Detect whether TypeScript class `type_name` is declared `abstract class` and collect its
/// abstract method names using `oxc_parser` (100% AST-accurate, zero wordlists).
pub(crate) fn detect_ts_abstract_methods(src: &str, type_name: &str) -> Option<Vec<String>> {
    if src.trim().is_empty() {
        return None;
    }
    let alloc = Allocator::default();
    let parsed = Parser::new(&alloc, src, SourceType::ts()).parse();
    for stmt in &parsed.program.body {
        let cls_opt = match stmt {
            Statement::ClassDeclaration(c) => Some(c.as_ref()),
            Statement::ExportDeclaration(e) => match &e.declaration {
                Declaration::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                ExportDefaultDeclarationKind::ClassDeclaration(c) => Some(c.as_ref()),
                _ => None,
            },
            _ => None,
        };
        let Some(cls) = cls_opt else {
            continue;
        };
        let Some(id) = &cls.id else {
            continue;
        };
        if id.name.as_str() != type_name {
            continue;
        }
        if !cls.r#abstract {
            return None;
        }
        let mut methods = BTreeSet::new();
        for elem in &cls.body.body {
            if let ClassElement::MethodDefinition(m) = elem
                && m.r#type.is_abstract()
                && let Some(name) = m.key.static_name()
                && let Some(n) = name.as_str()
                && n != "constructor"
            {
                methods.insert(n.to_string());
            }
        }
        return Some(methods.into_iter().collect());
    }
    None
}

/// Return-signature metadata for a Go constructor or receiver method parsed via `tree-sitter-go`.
#[derive(Debug, Clone, Copy, Default)]
pub(crate) struct GoReturnInfo {
    pub num_returns: usize,
    pub last_is_error: bool,
    pub first_is_ptr: bool,
}

pub(crate) fn detect_go_return_info(
    src: &str,
    type_name: &str,
    func_name: &str,
    is_method: bool,
) -> Option<GoReturnInfo> {
    if src.trim().is_empty() {
        return None;
    }
    let gf = parse_go_file(src).ok()?;
    for func in &gf.funcs {
        if func.name != func_name {
            continue;
        }
        if is_method {
            let Some(ref recv) = func.receiver else {
                continue;
            };
            if recv.type_name != type_name {
                continue;
            }
        } else if func.receiver.is_some() {
            continue;
        }
        let num_returns = func.return_types.len();
        let last_is_error = func
            .return_types
            .last()
            .is_some_and(|t| t.trim() == "error");
        let first_is_ptr = func
            .return_types
            .first()
            .is_some_and(|t| t.trim().starts_with('*'));
        return Some(GoReturnInfo {
            num_returns,
            last_is_error,
            first_is_ptr,
        });
    }
    None
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RustCtorWrap {
    Direct,
    Result,
    Option,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct RustFallbackCtor {
    pub name: String,
    pub param_tys: Vec<String>,
    pub wrap: RustCtorWrap,
}

fn rust_type_returns_self(ret: &syn::ReturnType, type_name: &str) -> Option<RustCtorWrap> {
    let syn::ReturnType::Type(_, ret_ty) = ret else {
        return None;
    };
    let syn::Type::Path(tp) = ret_ty.as_ref() else {
        return None;
    };
    let seg = tp.path.segments.last()?;
    let ident = seg.ident.to_string();
    if ident == "Self" || ident == type_name {
        return Some(RustCtorWrap::Direct);
    }
    if ident == "Result" || ident == "Option" {
        let wrap = if ident == "Result" {
            RustCtorWrap::Result
        } else {
            RustCtorWrap::Option
        };
        if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments
            && let Some(syn::GenericArgument::Type(syn::Type::Path(inner))) = ab.args.first()
            && let Some(iseg) = inner.path.segments.last()
        {
            let iname = iseg.ident.to_string();
            if iname == "Self" || iname == type_name {
                return Some(wrap);
            }
        }
    }
    None
}

fn rust_syn_type_name(ty: &syn::Type) -> String {
    match ty {
        syn::Type::Path(tp) => tp
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::"),
        syn::Type::Reference(tr) => {
            let inner = rust_syn_type_name(&tr.elem);
            if tr.mutability.is_some() {
                format!("&mut {inner}")
            } else {
                format!("&{inner}")
            }
        }
        syn::Type::Slice(ts) => format!("[{}]", rust_syn_type_name(&ts.elem)),
        _ => "Default".to_string(),
    }
}

/// Discover an associated constructor (`fn(...) -> Self | Result<Self, _> | Option<Self>`)
/// directly from the Rust AST when `fsm.ctor_name` was not populated (e.g., fallible `Result<Self>` ctors).
pub(crate) fn detect_rust_fallback_ctor(src: &str, type_name: &str) -> Option<RustFallbackCtor> {
    let file = syn::parse_file(src).ok()?;
    let mut best: Option<RustFallbackCtor> = None;
    for item in &file.items {
        let syn::Item::Impl(imp) = item else {
            continue;
        };
        if imp.trait_.is_some() {
            continue;
        }
        let self_ty = match imp.self_ty.as_ref() {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default(),
            _ => String::new(),
        };
        if self_ty != type_name {
            continue;
        }
        for impl_item in &imp.items {
            let syn::ImplItem::Fn(func) = impl_item else {
                continue;
            };
            if func
                .sig
                .inputs
                .iter()
                .any(|arg| matches!(arg, syn::FnArg::Receiver(_)))
            {
                continue;
            }
            let Some(wrap) = rust_type_returns_self(&func.sig.output, type_name) else {
                continue;
            };
            let mut param_tys = Vec::new();
            for arg in &func.sig.inputs {
                if let syn::FnArg::Typed(pt) = arg {
                    param_tys.push(rust_syn_type_name(&pt.ty));
                }
            }
            let cand = RustFallbackCtor {
                name: func.sig.ident.to_string(),
                param_tys,
                wrap,
            };
            let replace = match &best {
                None => true,
                Some(prev) => {
                    (cand.name == "new" && prev.name != "new")
                        || (cand.name != "new"
                            && prev.name != "new"
                            && cand.param_tys.len() < prev.param_tys.len())
                }
            };
            if replace {
                best = Some(cand);
            }
        }
    }
    best
}

/// Detect whether `impl <type_name> { fn <ctor_name>(...) -> Result<...> | Option<...> }`
/// wraps `Self` so the Rust concrete harness unwraps it cleanly.
pub(crate) fn detect_rust_ctor_wrap(
    src: &str,
    type_name: &str,
    ctor_name: &str,
) -> RustCtorWrap {
    let Ok(file) = syn::parse_file(src) else {
        return RustCtorWrap::Direct;
    };
    for item in &file.items {
        let syn::Item::Impl(imp) = item else {
            continue;
        };
        let self_ty = match imp.self_ty.as_ref() {
            syn::Type::Path(tp) => tp
                .path
                .segments
                .last()
                .map(|s| s.ident.to_string())
                .unwrap_or_default(),
            _ => String::new(),
        };
        if self_ty != type_name {
            continue;
        }
        for impl_item in &imp.items {
            let syn::ImplItem::Fn(func) = impl_item else {
                continue;
            };
            if func.sig.ident != ctor_name {
                continue;
            }
            if let syn::ReturnType::Type(_, ret_ty) = &func.sig.output
                && let syn::Type::Path(tp) = ret_ty.as_ref()
                && let Some(seg) = tp.path.segments.last()
            {
                let name = seg.ident.to_string();
                if name == "Result" {
                    return RustCtorWrap::Result;
                }
                if name == "Option" {
                    return RustCtorWrap::Option;
                }
            }
        }
    }
    RustCtorWrap::Direct
}
