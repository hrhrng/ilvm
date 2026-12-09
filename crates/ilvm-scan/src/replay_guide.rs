//! Control-Plane & AST Branch-Threshold Guidance for Stateless Replay (Issue #7).
//!
//! Pure, `#![forbid(unsafe_code)]`, 100% alpha-invariant (zero user-identifier wordlists):
//! - Bridges Tier 2 abstract BFS (`ilvm_core::graph_lint::StateGraphAnalysis`) into concrete
//!   stateless replay harnesses (`ReplayControlGuidance`):
//!   - Normalizes all BFS-reachable abstract `Idle` control states into exact concrete
//!     fingerprint strings so replay knows which abstract states remain uncovered.
//!   - Extracts shortest BFS `call <flow>(...)` sequences reaching every non-Init control state
//!     to seed deep multi-step protocols immediately.
//! - Extracts numeric comparison/arithmetic thresholds (`c - 1, c, c + 1`) and string comparison /
//!   map-key literals directly from the real host-language AST (`syn`, `oxc_parser`,
//!   `rustpython-parser`, `tree-sitter-go`, `tree-sitter-java`) to generate targeted data-plane
//!   boundary inputs without any production intrusion.

use std::collections::{BTreeMap, BTreeSet};

use ilvm_core::graph_lint::StateGraphAnalysis;
use oxc_allocator::Allocator;
use oxc_ast::ast::{
    BinaryOperator, BindingPattern, Class, ClassElement, Declaration, ExportDefaultDeclarationKind,
    Expression, FunctionBody, MethodDefinitionKind, PropertyKey, Statement, TSAccessibility,
    TSType, UnaryOperator,
};
use oxc_parser::Parser;
use oxc_span::SourceType;
use rustpython_parser::ast::{self as py_ast, Constant, Expr as PyExpr, Mod as PyMod, Stmt as PyStmt};
use rustpython_parser::{Mode, parse as parse_python};
use syn::visit::Visit;

use crate::extract::{AbsStmt, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm, ExtractedParam};
use crate::model::Language;

/// Control-plane guidance bridge from Tier 2 abstract BFS (`StateGraphAnalysis`)
/// to Tier 2.8 concrete stateless replay & seeded DST.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ReplayControlGuidance {
    /// Abstract BFS-reachable Idle control fingerprints normalized to the exact
    /// concrete `project_state(sut)` fingerprint format for the target language.
    pub target_states: Vec<String>,
    /// Shortest abstract BFS sequences of `ExtractedFlow::ilvm_name`s reaching each
    /// reachable non-Init `Idle` state.
    pub seed_sequences: Vec<Vec<String>>,
}

/// AST-extracted data-plane boundary input hints (100% alpha-invariant, zero wordlists).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ReplayInputHints {
    /// Numeric thresholds observed in comparisons, arithmetic expressions, and constants.
    pub int_thresholds: Vec<i64>,
    /// Short printable string literals observed in comparisons, switches, and map lookups.
    pub string_literals: Vec<String>,
    /// True when the AST references explicit integer max bounds or checked/wrapping overflow ops.
    pub has_max_boundary: bool,
}

/// Build [`ReplayControlGuidance`] from an [`ExtractedFsm`] and its abstract BFS
/// [`StateGraphAnalysis`].
pub fn build_control_guidance(
    fsm: &ExtractedFsm,
    analysis: &StateGraphAnalysis,
) -> ReplayControlGuidance {
    let mut target_states = Vec::new();
    let mut seen_targets = BTreeSet::new();
    let mut seed_sequences: Vec<Vec<String>> = Vec::new();
    let mut seen_seqs: BTreeSet<Vec<String>> = BTreeSet::new();

    let known_flows: BTreeSet<&str> = fsm.flows.iter().map(|f| f.ilvm_name.as_str()).collect();
    let is_py = fsm.language == Language::Python;

    for st in &analysis.discovered_states {
        let mut parts = Vec::with_capacity(fsm.fields.len());
        for fld in &fsm.fields {
            let raw = st
                .fields
                .get(&fld.ilvm_name)
                .map(String::as_str)
                .unwrap_or_else(|| fld.init_expr.as_str());
            let formatted = format_abstract_field_for_lang(raw, &fld.domain, is_py);
            parts.push(format!("{}={}", fld.ilvm_name, formatted));
        }
        let fp = parts.join(",");
        if !fp.is_empty() && seen_targets.insert(fp.clone()) {
            target_states.push(fp);
        }

        if !st.is_init && !st.shortest_trace.is_empty() {
            let mut seq = Vec::new();
            for step in &st.shortest_trace {
                if let Some(flow_name) = parse_call_flow_name(&step.event)
                    && known_flows.contains(flow_name.as_str())
                {
                    seq.push(flow_name);
                }
            }
            if !seq.is_empty() && seen_seqs.insert(seq.clone()) {
                seed_sequences.push(seq);
            }
        }
    }

    seed_sequences.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    seed_sequences.truncate(64);

    ReplayControlGuidance {
        target_states,
        seed_sequences,
    }
}

fn format_abstract_field_for_lang(
    raw: &str,
    domain: &ExtractedFieldDomain,
    is_python: bool,
) -> String {
    match domain {
        ExtractedFieldDomain::Enum { .. } => raw.to_string(),
        _ => {
            if is_python {
                if raw == "true" {
                    "True".to_string()
                } else {
                    "False".to_string()
                }
            } else if raw == "true" {
                "true".to_string()
            } else {
                "false".to_string()
            }
        }
    }
}

fn parse_call_flow_name(event: &str) -> Option<String> {
    let trimmed = event.trim();
    let rest = trimmed
        .strip_prefix("call ")
        .or_else(|| trimmed.strip_prefix("concurrent call "))?;
    let name = rest.split('(').next()?.trim();
    if name.is_empty() {
        None
    } else {
        Some(name.to_string())
    }
}

/// Extract AST-level data-plane numeric thresholds and string literals from `source_text`.
pub fn extract_replay_input_hints(lang: Language, source_text: &str) -> ReplayInputHints {
    if source_text.trim().is_empty() {
        return ReplayInputHints::default();
    }
    let mut collector = HintCollector::default();
    match lang {
        Language::Rust => collect_rust_hints(source_text, &mut collector),
        Language::TypeScript => collect_ts_hints(source_text, &mut collector),
        Language::Python => collect_py_hints(source_text, &mut collector),
        Language::Go => collect_treesitter_hints(source_text, true, &mut collector),
        Language::Java => collect_treesitter_hints(source_text, false, &mut collector),
    }
    collector.finish()
}

#[derive(Default)]
struct HintCollector {
    /// Thresholds directly in comparison / guard / const contexts (highest priority).
    primary_ints: Vec<i64>,
    primary_int_set: BTreeSet<i64>,
    /// Numeric literals in general arithmetic / assignment contexts.
    secondary_ints: Vec<i64>,
    secondary_int_set: BTreeSet<i64>,
    /// String literals observed in comparisons / map accesses / call arguments.
    strings: Vec<String>,
    string_set: BTreeSet<String>,
    has_max_boundary: bool,
}

impl HintCollector {
    fn push_int(&mut self, v: i64, primary: bool) {
        if v == 0 || v == 1 {
            return;
        }
        if v >= i32::MAX as i64 - 1 || v == 65535 || v == 0xffff_ffff {
            self.has_max_boundary = true;
        }
        if primary {
            if self.primary_int_set.insert(v) {
                self.primary_ints.push(v);
            }
        } else if self.secondary_int_set.insert(v) {
            self.secondary_ints.push(v);
        }
    }

    fn push_str(&mut self, s: &str) {
        if s.is_empty() || s.len() > 32 {
            return;
        }
        if !s
            .chars()
            .all(|c| c.is_ascii_graphic() || c == ' ')
            || s.contains('"')
            || s.contains('\\')
        {
            return;
        }
        if self.string_set.insert(s.to_string()) {
            self.strings.push(s.to_string());
        }
    }

    fn finish(self) -> ReplayInputHints {
        let mut ints = Vec::new();
        let mut seen = BTreeSet::new();
        for v in self.primary_ints.into_iter().chain(self.secondary_ints) {
            if seen.insert(v) {
                ints.push(v);
                if ints.len() >= 12 {
                    break;
                }
            }
        }
        let mut strings = self.strings;
        strings.truncate(6);
        ReplayInputHints {
            int_thresholds: ints,
            string_literals: strings,
            has_max_boundary: self.has_max_boundary,
        }
    }
}

// ---------------------------------------------------------------------------
// 1. Rust AST Hint Extractor (`syn`)
// ---------------------------------------------------------------------------

struct RustHintVisitor<'a> {
    out: &'a mut HintCollector,
    in_primary: bool,
}

impl<'a> RustHintVisitor<'a> {
    fn extract_signed_int(expr: &syn::Expr) -> Option<i64> {
        match expr {
            syn::Expr::Lit(el) => match &el.lit {
                syn::Lit::Int(li) => li.base10_parse::<i64>().ok().or_else(|| {
                    li.base10_parse::<u64>()
                        .ok()
                        .map(|u| u.min(i64::MAX as u64) as i64)
                }),
                _ => None,
            },
            syn::Expr::Unary(u) if matches!(u.op, syn::UnOp::Neg(_)) => {
                Self::extract_signed_int(&u.expr).and_then(i64::checked_neg)
            }
            syn::Expr::Paren(p) => Self::extract_signed_int(&p.expr),
            syn::Expr::Cast(c) => Self::extract_signed_int(&c.expr),
            _ => None,
        }
    }
}

impl<'ast, 'a> Visit<'ast> for RustHintVisitor<'a> {
    fn visit_item_const(&mut self, node: &'ast syn::ItemConst) {
        if let Some(v) = Self::extract_signed_int(&node.expr) {
            self.out.push_int(v, true);
        }
        let prev = self.in_primary;
        self.in_primary = true;
        syn::visit::visit_item_const(self, node);
        self.in_primary = prev;
    }

    fn visit_expr_binary(&mut self, node: &'ast syn::ExprBinary) {
        let is_cmp_or_arith = matches!(
            node.op,
            syn::BinOp::Lt(_)
                | syn::BinOp::Le(_)
                | syn::BinOp::Gt(_)
                | syn::BinOp::Ge(_)
                | syn::BinOp::Eq(_)
                | syn::BinOp::Ne(_)
                | syn::BinOp::Add(_)
                | syn::BinOp::Sub(_)
                | syn::BinOp::Rem(_)
                | syn::BinOp::AddAssign(_)
                | syn::BinOp::SubAssign(_)
        );
        if is_cmp_or_arith {
            let is_cmp = matches!(
                node.op,
                syn::BinOp::Lt(_)
                    | syn::BinOp::Le(_)
                    | syn::BinOp::Gt(_)
                    | syn::BinOp::Ge(_)
                    | syn::BinOp::Eq(_)
                    | syn::BinOp::Ne(_)
            );
            if let Some(v) = Self::extract_signed_int(&node.left) {
                self.out.push_int(v, is_cmp);
            }
            if let Some(v) = Self::extract_signed_int(&node.right) {
                self.out.push_int(v, is_cmp);
            }
        }
        let prev = self.in_primary;
        if is_cmp_or_arith {
            self.in_primary = true;
        }
        syn::visit::visit_expr_binary(self, node);
        self.in_primary = prev;
    }

    fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
        if let Some(last) = node.path.segments.last()
            && last.ident == "MAX"
        {
            self.out.has_max_boundary = true;
        }
        syn::visit::visit_expr_path(self, node);
    }

    fn visit_expr_method_call(&mut self, node: &'ast syn::ExprMethodCall) {
        let m = node.method.to_string();
        if matches!(
            m.as_str(),
            "checked_add"
                | "checked_sub"
                | "saturating_add"
                | "saturating_sub"
                | "wrapping_add"
                | "wrapping_sub"
                | "overflowing_add"
                | "overflowing_sub"
        ) {
            self.out.has_max_boundary = true;
        }
        syn::visit::visit_expr_method_call(self, node);
    }

    fn visit_expr_lit(&mut self, node: &'ast syn::ExprLit) {
        match &node.lit {
            syn::Lit::Int(li) => {
                if let Ok(v) = li.base10_parse::<i64>() {
                    self.out.push_int(v, self.in_primary);
                } else if let Ok(u) = li.base10_parse::<u64>() {
                    self.out
                        .push_int(u.min(i64::MAX as u64) as i64, self.in_primary);
                }
            }
            syn::Lit::Str(ls) if self.in_primary => {
                self.out.push_str(&ls.value());
            }
            _ => {}
        }
    }
}

fn collect_rust_hints(source_text: &str, out: &mut HintCollector) {
    let Ok(file) = syn::parse_file(source_text) else {
        return;
    };
    let mut visitor = RustHintVisitor {
        out,
        in_primary: false,
    };
    visitor.visit_file(&file);
}

// ---------------------------------------------------------------------------
// 2. TypeScript / JavaScript AST Hint Extractor (`oxc_parser`)
// ---------------------------------------------------------------------------

fn collect_ts_hints(source_text: &str, out: &mut HintCollector) {
    let alloc = Allocator::default();
    let parsed = Parser::new(&alloc, source_text, SourceType::ts()).parse();
    for stmt in &parsed.program.body {
        walk_ts_stmt(stmt, out, false);
    }
}

fn walk_ts_stmt(stmt: &Statement<'_>, out: &mut HintCollector, in_primary: bool) {
    match stmt {
        Statement::VariableDeclaration(vd) => {
            let is_const = vd.kind.is_const();
            for decl in &vd.declarations {
                if let BindingPattern::BindingIdentifier(_) = &decl.id
                    && let Some(init) = &decl.init
                {
                    walk_ts_expr(init, out, in_primary || is_const);
                }
            }
        }
        Statement::ExpressionStatement(es) => walk_ts_expr(&es.expression, out, in_primary),
        Statement::IfStatement(ifs) => {
            walk_ts_expr(&ifs.test, out, true);
            walk_ts_stmt(&ifs.consequent, out, in_primary);
            if let Some(alt) = &ifs.alternate {
                walk_ts_stmt(alt, out, in_primary);
            }
        }
        Statement::BlockStatement(bs) => {
            for s in &bs.body {
                walk_ts_stmt(s, out, in_primary);
            }
        }
        Statement::ReturnStatement(rs) => {
            if let Some(arg) = &rs.argument {
                walk_ts_expr(arg, out, in_primary);
            }
        }
        Statement::ForStatement(fs) => {
            if let Some(test) = &fs.test {
                walk_ts_expr(test, out, true);
            }
            walk_ts_stmt(&fs.body, out, in_primary);
        }
        Statement::WhileStatement(ws) => {
            walk_ts_expr(&ws.test, out, true);
            walk_ts_stmt(&ws.body, out, in_primary);
        }
        Statement::TryStatement(ts) => {
            for s in &ts.block.body {
                walk_ts_stmt(s, out, in_primary);
            }
            if let Some(h) = &ts.handler {
                for s in &h.body.body {
                    walk_ts_stmt(s, out, in_primary);
                }
            }
            if let Some(f) = &ts.finalizer {
                for s in &f.body {
                    walk_ts_stmt(s, out, in_primary);
                }
            }
        }
        Statement::SwitchStatement(ss) => {
            walk_ts_expr(&ss.discriminant, out, true);
            for case in &ss.cases {
                if let Some(test) = &case.test {
                    walk_ts_expr(test, out, true);
                }
                for s in &case.consequent {
                    walk_ts_stmt(s, out, in_primary);
                }
            }
        }
        Statement::FunctionDeclaration(fd) => {
            if let Some(body) = &fd.body {
                walk_ts_fn_body(body, out);
            }
        }
        Statement::ClassDeclaration(cd) => {
            for el in &cd.body.body {
                walk_ts_class_el(el, out);
            }
        }
        Statement::ExportDeclaration(ed) => {
            walk_ts_decl(&ed.declaration, out);
        }
        Statement::ExportDefaultDeclaration(ed) => match &ed.declaration {
            ExportDefaultDeclarationKind::ClassDeclaration(cd) => {
                for el in &cd.body.body {
                    walk_ts_class_el(el, out);
                }
            }
            ExportDefaultDeclarationKind::FunctionDeclaration(fd) => {
                if let Some(body) = &fd.body {
                    walk_ts_fn_body(body, out);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn walk_ts_decl(decl: &Declaration<'_>, out: &mut HintCollector) {
    match decl {
        Declaration::VariableDeclaration(vd) => {
            let is_const = vd.kind.is_const();
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    walk_ts_expr(init, out, is_const);
                }
            }
        }
        Declaration::FunctionDeclaration(fd) => {
            if let Some(body) = &fd.body {
                walk_ts_fn_body(body, out);
            }
        }
        Declaration::ClassDeclaration(cd) => {
            for el in &cd.body.body {
                walk_ts_class_el(el, out);
            }
        }
        _ => {}
    }
}

fn walk_ts_class_el(el: &ClassElement<'_>, out: &mut HintCollector) {
    match el {
        ClassElement::MethodDefinition(md) => {
            if let Some(body) = &md.value.body {
                walk_ts_fn_body(body, out);
            }
        }
        ClassElement::PropertyDefinition(pd) => {
            let is_const_prop = pd.readonly;
            if let Some(v) = &pd.value {
                walk_ts_expr(v, out, is_const_prop);
            }
        }
        _ => {}
    }
}

fn walk_ts_fn_body(body: &FunctionBody<'_>, out: &mut HintCollector) {
    for s in &body.statements {
        walk_ts_stmt(s, out, false);
    }
}

fn walk_ts_expr(expr: &Expression<'_>, out: &mut HintCollector, in_primary: bool) {
    match expr {
        Expression::NumericLiteral(nl) => {
            if nl.value.fract() == 0.0 && nl.value.is_finite() {
                let v = nl.value as i64;
                out.push_int(v, in_primary);
            }
        }
        Expression::StringLiteral(sl) => {
            if in_primary
                && let Some(s) = sl.value.as_str()
            {
                out.push_str(s);
            }
        }
        Expression::UnaryExpression(ue) => {
            if ue.operator == UnaryOperator::UnaryNegation
                && let Expression::NumericLiteral(nl) = &ue.argument
                && nl.value.fract() == 0.0
                && nl.value.is_finite()
            {
                out.push_int(-(nl.value as i64), in_primary);
                return;
            }
            walk_ts_expr(&ue.argument, out, in_primary);
        }
        Expression::BinaryExpression(be) => {
            let is_cmp = matches!(
                be.operator,
                BinaryOperator::Equality
                    | BinaryOperator::Inequality
                    | BinaryOperator::StrictEquality
                    | BinaryOperator::StrictInequality
                    | BinaryOperator::LessThan
                    | BinaryOperator::LessEqualThan
                    | BinaryOperator::GreaterThan
                    | BinaryOperator::GreaterEqualThan
            );
            let is_arith = matches!(
                be.operator,
                BinaryOperator::Addition
                    | BinaryOperator::Subtraction
                    | BinaryOperator::Remainder
                    | BinaryOperator::Multiplication
                    | BinaryOperator::Division
            );
            walk_ts_expr(&be.left, out, in_primary || is_cmp);
            walk_ts_expr(&be.right, out, in_primary || is_cmp || is_arith);
        }
        Expression::LogicalExpression(le) => {
            walk_ts_expr(&le.left, out, in_primary);
            walk_ts_expr(&le.right, out, in_primary);
        }
        Expression::ConditionalExpression(ce) => {
            walk_ts_expr(&ce.test, out, true);
            walk_ts_expr(&ce.consequent, out, in_primary);
            walk_ts_expr(&ce.alternate, out, in_primary);
        }
        Expression::AssignmentExpression(ae) => {
            walk_ts_expr(&ae.right, out, in_primary);
        }
        Expression::CallExpression(ce) => {
            walk_ts_expr(&ce.callee, out, false);
            for arg in &ce.arguments {
                if let Some(ae) = arg.as_expression() {
                    walk_ts_expr(ae, out, false);
                }
            }
        }
        Expression::StaticMemberExpression(sm) => {
            if matches!(
                sm.property.name.as_str(),
                "MAX_SAFE_INTEGER" | "MAX_VALUE" | "MAX"
            ) {
                out.has_max_boundary = true;
            }
            walk_ts_expr(&sm.object, out, in_primary);
        }
        Expression::ParenthesizedExpression(pe) => walk_ts_expr(&pe.expression, out, in_primary),
        Expression::ArrowFunctionExpression(af) => match &af.body {
            oxc_ast::ast::ArrowFunctionBody::FunctionBody(fb) => walk_ts_fn_body(fb, out),
            other => {
                if let Some(e) = other.as_expression() {
                    walk_ts_expr(e, out, false);
                }
            }
        },
        Expression::FunctionExpression(fe) => {
            if let Some(body) = &fe.body {
                walk_ts_fn_body(body, out);
            }
        }
        Expression::ObjectExpression(oe) => {
            for prop in &oe.properties {
                if let oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) = prop {
                    if let PropertyKey::StringLiteral(sl) = &op.key
                        && in_primary
                        && let Some(s) = sl.value.as_str()
                    {
                        out.push_str(s);
                    }
                    walk_ts_expr(&op.value, out, false);
                }
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 3. Python AST Hint Extractor (`rustpython_parser`)
// ---------------------------------------------------------------------------

fn collect_py_hints(source_text: &str, out: &mut HintCollector) {
    let Ok(parsed) = parse_python(source_text, Mode::Module, "<replay_guide>") else {
        return;
    };
    if let PyMod::Module(m) = parsed {
        for stmt in &m.body {
            walk_py_stmt(stmt, out);
        }
    }
}

fn walk_py_stmt(stmt: &PyStmt, out: &mut HintCollector) {
    match stmt {
        PyStmt::ClassDef(c) => {
            for s in &c.body {
                walk_py_stmt(s, out);
            }
        }
        PyStmt::FunctionDef(f) => {
            for s in &f.body {
                walk_py_stmt(s, out);
            }
        }
        PyStmt::AsyncFunctionDef(f) => {
            for s in &f.body {
                walk_py_stmt(s, out);
            }
        }
        PyStmt::If(i) => {
            walk_py_expr(&i.test, out, true);
            for s in &i.body {
                walk_py_stmt(s, out);
            }
            for s in &i.orelse {
                walk_py_stmt(s, out);
            }
        }
        PyStmt::While(w) => {
            walk_py_expr(&w.test, out, true);
            for s in &w.body {
                walk_py_stmt(s, out);
            }
        }
        PyStmt::For(f) => {
            walk_py_expr(&f.iter, out, false);
            for s in &f.body {
                walk_py_stmt(s, out);
            }
        }
        PyStmt::Try(t) => {
            for s in &t.body {
                walk_py_stmt(s, out);
            }
            for h in &t.handlers {
                let py_ast::ExceptHandler::ExceptHandler(eh) = h;
                for s in &eh.body {
                    walk_py_stmt(s, out);
                }
            }
            for s in &t.finalbody {
                walk_py_stmt(s, out);
            }
        }
        PyStmt::Assign(a) => {
            // Class/module-level constant assignments like `MAX_WINDOW = 65535`
            let is_upper_target = a.targets.iter().any(|t| {
                matches!(t, PyExpr::Name(n) if n.id.chars().all(|c| !c.is_ascii_lowercase()))
            });
            walk_py_expr(&a.value, out, is_upper_target);
        }
        PyStmt::AnnAssign(a) => {
            if let Some(v) = &a.value {
                walk_py_expr(v, out, false);
            }
        }
        PyStmt::AugAssign(a) => walk_py_expr(&a.value, out, false),
        PyStmt::Assert(a) => walk_py_expr(&a.test, out, true),
        PyStmt::Expr(e) => walk_py_expr(&e.value, out, false),
        PyStmt::Return(r) => {
            if let Some(v) = &r.value {
                walk_py_expr(v, out, false);
            }
        }
        _ => {}
    }
}

fn walk_py_expr(expr: &PyExpr, out: &mut HintCollector, in_primary: bool) {
    match expr {
        PyExpr::Constant(c) => match &c.value {
            Constant::Int(bi) => {
                if let Ok(v) = i64::try_from(bi) {
                    out.push_int(v, in_primary);
                }
            }
            Constant::Str(s) if in_primary => {
                out.push_str(s);
            }
            _ => {}
        },
        PyExpr::UnaryOp(u) if matches!(u.op, py_ast::UnaryOp::USub) => {
            if let PyExpr::Constant(c) = u.operand.as_ref()
                && let Constant::Int(bi) = &c.value
                && let Ok(v) = i64::try_from(bi)
                && let Some(neg) = v.checked_neg()
            {
                out.push_int(neg, in_primary);
                return;
            }
            walk_py_expr(&u.operand, out, in_primary);
        }
        PyExpr::Compare(cmp) => {
            walk_py_expr(&cmp.left, out, true);
            for comp in &cmp.comparators {
                walk_py_expr(comp, out, true);
            }
        }
        PyExpr::BinOp(b) => {
            walk_py_expr(&b.left, out, in_primary);
            walk_py_expr(&b.right, out, in_primary);
        }
        PyExpr::BoolOp(b) => {
            for v in &b.values {
                walk_py_expr(v, out, in_primary);
            }
        }
        PyExpr::UnaryOp(u) => walk_py_expr(&u.operand, out, in_primary),
        PyExpr::Call(c) => {
            for a in &c.args {
                walk_py_expr(a, out, false);
            }
        }
        PyExpr::IfExp(i) => {
            walk_py_expr(&i.test, out, true);
            walk_py_expr(&i.body, out, in_primary);
            walk_py_expr(&i.orelse, out, in_primary);
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 4. Go & Java AST Hint Extractor (`tree-sitter-go` / `tree-sitter-java`)
// ---------------------------------------------------------------------------

fn collect_treesitter_hints(source_text: &str, is_go: bool, out: &mut HintCollector) {
    let mut parser = tree_sitter::Parser::new();
    let lang = if is_go {
        tree_sitter_go::LANGUAGE.into()
    } else {
        tree_sitter_java::LANGUAGE.into()
    };
    if parser.set_language(&lang).is_err() {
        return;
    }
    let Some(tree) = parser.parse(source_text, None) else {
        return;
    };
    walk_tsitter_node(tree.root_node(), source_text.as_bytes(), false, out);
}

fn walk_tsitter_node(
    node: tree_sitter::Node<'_>,
    src: &[u8],
    in_primary: bool,
    out: &mut HintCollector,
) {
    let kind = node.kind();
    let next_primary = in_primary
        || matches!(
            kind,
            "binary_expression"
                | "const_spec"
                | "if_statement"
                | "expression_case"
                | "switch_label"
                | "assert_statement"
        );
    match kind {
        "int_literal" | "decimal_integer_literal" | "hex_integer_literal" => {
            if let Ok(txt) = node.utf8_text(src)
                && let Some(v) = parse_int_literal(txt)
            {
                out.push_int(v, in_primary);
            }
        }
        "unary_expression" => {
            if let Ok(txt) = node.utf8_text(src)
                && let Some(rest) = txt.trim().strip_prefix('-')
                && let Some(v) = parse_int_literal(rest.trim())
                && let Some(neg) = v.checked_neg()
            {
                out.push_int(neg, in_primary);
                return;
            }
        }
        "interpreted_string_literal" | "raw_string_literal" | "string_literal" => {
            if in_primary
                && let Ok(txt) = node.utf8_text(src)
            {
                let trimmed = txt.trim_matches(|c| c == '"' || c == '`');
                out.push_str(trimmed);
            }
        }
        "identifier" | "field_identifier" => {
            if let Ok(txt) = node.utf8_text(src)
                && matches!(
                    txt,
                    "MAX_VALUE" | "MaxInt" | "MaxInt32" | "MaxInt64" | "MaxUint32" | "MaxUint64"
                )
            {
                out.has_max_boundary = true;
            }
        }
        _ => {}
    }

    let mut cursor = node.walk();
    for child in node.children(&mut cursor) {
        walk_tsitter_node(child, src, next_primary, out);
    }
}

fn parse_int_literal(raw: &str) -> Option<i64> {
    let cleaned = raw
        .trim()
        .trim_end_matches(['l', 'L', 'u', 'U'])
        .replace('_', "");
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        i64::from_str_radix(hex, 16).ok().or_else(|| {
            u64::from_str_radix(hex, 16)
                .ok()
                .map(|u| u.min(i64::MAX as u64) as i64)
        })
    } else {
        cleaned.parse::<i64>().ok().or_else(|| {
            cleaned
                .parse::<u64>()
                .ok()
                .map(|u| u.min(i64::MAX as u64) as i64)
        })
    }
}

// ---------------------------------------------------------------------------
// Targeted Boundary Candidate Synthesis (Ablation OFF vs ON)
// ---------------------------------------------------------------------------

/// Synthesize bounded integer candidates around AST thresholds (`c - 1, c, c + 1`)
/// within `[min_v, max_v]`.
pub(crate) fn guided_int_values(
    hints: &ReplayInputHints,
    signed: bool,
    min_v: i128,
    max_v: i128,
    limit: usize,
) -> Vec<i128> {
    let mut vals: Vec<i128> = Vec::new();
    let mut seen: BTreeSet<i128> = BTreeSet::new();
    let push = |v: i128, vals: &mut Vec<i128>, seen: &mut BTreeSet<i128>| {
        if v >= min_v && v <= max_v && seen.insert(v) {
            vals.push(v);
        }
    };

    // Prioritize AST-extracted branch thresholds first (c, c+1, c-1), then core edges (0, 1, -1).
    push(1, &mut vals, &mut seen);
    for &c in hints.int_thresholds.iter().take(4) {
        let ci = c as i128;
        push(ci, &mut vals, &mut seen);
        push(ci.saturating_add(1), &mut vals, &mut seen);
        if ci > min_v {
            push(ci.saturating_sub(1), &mut vals, &mut seen);
        }
        if vals.len() >= limit {
            break;
        }
    }
    push(0, &mut vals, &mut seen);
    if signed {
        push(-1, &mut vals, &mut seen);
    } else {
        push(2, &mut vals, &mut seen);
    }
    if hints.has_max_boundary {
        push(max_v.min(i32::MAX as i128), &mut vals, &mut seen);
    }
    vals.truncate(limit);
    vals
}

/// Synthesize guided string key/literal candidates (AST literals + colliding/distinct pair `"k1"`, `"k2"`).
pub(crate) fn guided_string_values(hints: &ReplayInputHints, limit: usize) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut push = |s: &str| {
        if seen.insert(s.to_string()) {
            out.push(s.to_string());
        }
    };
    push("k1");
    push("k2");
    for lit in hints.string_literals.iter().take(3) {
        push(lit);
    }
    push("");
    out.truncate(limit);
    out
}

/// Compute guided Rust argument candidates for `param`, returning `(candidates, has_guided_extras)`.
pub(crate) fn guided_rust_arg_candidates(
    param: &ExtractedParam,
    enums: &BTreeMap<String, Vec<String>>,
    baseline: Vec<String>,
    hints: &ReplayInputHints,
    disable_guided: bool,
) -> Vec<String> {
    if disable_guided {
        return baseline;
    }
    let ty = param.ty.trim();
    let base = ty
        .split('<')
        .next()
        .unwrap_or(ty)
        .rsplit("::")
        .next()
        .unwrap_or(ty)
        .trim();
    if enums.contains_key(base) {
        return baseline;
    }
    match ty {
        "u8" => guided_int_values(hints, false, 0, u8::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect(),
        "u16" => guided_int_values(hints, false, 0, u16::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect(),
        "u32" => guided_int_values(hints, false, 0, u32::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect(),
        "u64" | "u128" | "usize" => guided_int_values(hints, false, 0, i64::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect(),
        "i8" => guided_int_values(hints, true, i8::MIN as i128, i8::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect(),
        "i16" => guided_int_values(hints, true, i16::MIN as i128, i16::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect(),
        "i32" => guided_int_values(hints, true, i32::MIN as i128, i32::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect(),
        "i64" | "i128" | "isize" => {
            guided_int_values(hints, true, i64::MIN as i128, i64::MAX as i128, 6)
                .into_iter()
                .map(|v| v.to_string())
                .collect()
        }
        "&str" | "&'static str" => guided_string_values(hints, 5)
            .into_iter()
            .map(|s| format!("{s:?}"))
            .collect(),
        "String" => guided_string_values(hints, 5)
            .into_iter()
            .map(|s| format!("String::from({s:?})"))
            .collect(),
        _ => baseline,
    }
}

/// Compute guided TypeScript/JavaScript argument candidates for `param`.
pub(crate) fn guided_js_arg_candidates(
    param: &ExtractedParam,
    baseline: Vec<String>,
    hints: &ReplayInputHints,
    disable_guided: bool,
) -> Vec<String> {
    if disable_guided || param.has_default {
        return baseline;
    }
    let ty = param.ty.trim().to_ascii_lowercase();
    if ty == "number" {
        guided_int_values(hints, true, i32::MIN as i128, i32::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect()
    } else if ty == "string" {
        guided_string_values(hints, 5)
            .into_iter()
            .map(|s| format!("{s:?}"))
            .collect()
    } else if ty.is_empty() || ty == "any" || ty == "unknown" {
        // Untyped JS method parameters: prioritize AST threshold ints when present,
        // otherwise prioritize distinct string keys ("k1", "k2") first.
        let mut cands = Vec::new();
        if !hints.int_thresholds.is_empty() {
            for v in guided_int_values(hints, true, i32::MIN as i128, i32::MAX as i128, 4) {
                cands.push(v.to_string());
            }
            for s in guided_string_values(hints, 2) {
                cands.push(format!("{s:?}"));
            }
        } else {
            for s in guided_string_values(hints, 3) {
                cands.push(format!("{s:?}"));
            }
            for v in guided_int_values(hints, true, i32::MIN as i128, i32::MAX as i128, 2) {
                cands.push(v.to_string());
            }
        }
        cands
    } else {
        baseline
    }
}

/// Compute guided Python argument candidates for `param`.
pub(crate) fn guided_py_arg_candidates(
    param: &ExtractedParam,
    baseline: Vec<String>,
    hints: &ReplayInputHints,
    disable_guided: bool,
) -> Vec<String> {
    if disable_guided || param.has_default {
        return baseline;
    }
    let ty = param.ty.trim().to_ascii_lowercase();
    if ty == "int" {
        guided_int_values(hints, true, i32::MIN as i128, i32::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect()
    } else if ty == "str" {
        guided_string_values(hints, 5)
            .into_iter()
            .map(|s| format!("{s:?}"))
            .collect()
    } else if ty.is_empty() || ty == "any" {
        let mut cands = Vec::new();
        if !hints.int_thresholds.is_empty() {
            for v in guided_int_values(hints, true, i32::MIN as i128, i32::MAX as i128, 4) {
                cands.push(v.to_string());
            }
            for s in guided_string_values(hints, 2) {
                cands.push(format!("{s:?}"));
            }
        } else {
            for s in guided_string_values(hints, 3) {
                cands.push(format!("{s:?}"));
            }
            for v in guided_int_values(hints, true, i32::MIN as i128, i32::MAX as i128, 2) {
                cands.push(v.to_string());
            }
        }
        cands
    } else {
        baseline
    }
}

/// Compute guided Go argument candidates for `param`.
pub(crate) fn guided_go_arg_candidates(
    param: &ExtractedParam,
    baseline: Vec<String>,
    hints: &ReplayInputHints,
    disable_guided: bool,
) -> Vec<String> {
    if disable_guided {
        return baseline;
    }
    let ty = param.ty.trim();
    match ty {
        "int" | "int32" | "int64" | "int16" | "int8" => {
            let (min_v, max_v) = match ty {
                "int8" => (i8::MIN as i128, i8::MAX as i128),
                "int16" => (i16::MIN as i128, i16::MAX as i128),
                _ => (i32::MIN as i128, i32::MAX as i128),
            };
            guided_int_values(hints, true, min_v, max_v, 6)
                .into_iter()
                .map(|v| format!("{ty}({v})"))
                .collect()
        }
        "uint" | "uint32" | "uint64" | "uint16" | "uint8" | "byte" => {
            let max_v = match ty {
                "uint8" | "byte" => u8::MAX as i128,
                "uint16" => u16::MAX as i128,
                _ => u32::MAX as i128,
            };
            guided_int_values(hints, false, 0, max_v, 6)
                .into_iter()
                .map(|v| format!("{ty}({v})"))
                .collect()
        }
        "string" => guided_string_values(hints, 5)
            .into_iter()
            .map(|s| format!("{s:?}"))
            .collect(),
        _ => baseline,
    }
}

/// Compute guided Java argument candidates for `param`.
pub(crate) fn guided_java_arg_candidates(
    param: &ExtractedParam,
    baseline: Vec<String>,
    hints: &ReplayInputHints,
    disable_guided: bool,
) -> Vec<String> {
    if disable_guided {
        return baseline;
    }
    let ty = param.ty.trim();
    match ty {
        "int" | "Integer" => guided_int_values(hints, true, i32::MIN as i128, i32::MAX as i128, 6)
            .into_iter()
            .map(|v| v.to_string())
            .collect(),
        "long" | "Long" => guided_int_values(hints, true, i32::MIN as i128, i32::MAX as i128, 6)
            .into_iter()
            .map(|v| format!("{v}L"))
            .collect(),
        "String" => guided_string_values(hints, 5)
            .into_iter()
            .map(|s| format!("{s:?}"))
            .collect(),
        _ => baseline,
    }
}

// ---------------------------------------------------------------------------
// Control-Plane Seed Action Sequence Mapping & `.ilvm` JSONL Metadata Helpers
// ---------------------------------------------------------------------------

/// Map BFS control-plane `seed_sequences` (lists of `ilvm_name`s) into concrete action-index
/// seed prefixes, prioritizing boundary variants at the tail of reached control states so
/// multi-step guarded data-plane bugs are hit immediately.
pub(crate) fn build_concrete_seed_prefixes(
    guidance: &ReplayControlGuidance,
    action_flows: &[(&str, bool, bool)], // (ilvm_name, is_boundary, is_teardown)
    disable_guided: bool,
) -> Vec<Vec<usize>> {
    if disable_guided || action_flows.is_empty() {
        return Vec::new();
    }
    // Map flow ilvm_name -> (first/default action index, boundary action indices)
    let mut default_idx: BTreeMap<&str, usize> = BTreeMap::new();
    let mut boundary_idxs: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (idx, &(fname, is_boundary, _is_td)) in action_flows.iter().enumerate() {
        default_idx.entry(fname).or_insert(idx);
        if is_boundary {
            boundary_idxs.entry(fname).or_default().push(idx);
        }
    }

    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut seen: BTreeSet<Vec<usize>> = BTreeSet::new();

    // Also collect boundary actions (including data-plane extra methods with `fname == ""`)
    // so deep non-teardown BFS control states immediately probe data-plane boundaries!
    let dp_boundary_idxs: Vec<usize> = action_flows
        .iter()
        .enumerate()
        .filter(|(_, (fname, is_b, is_td))| !*is_td && *is_b && fname.is_empty())
        .map(|(i, _)| i)
        .collect();

    for seq in &guidance.seed_sequences {
        let mut base = Vec::with_capacity(seq.len());
        let mut ok = true;
        for fname in seq {
            if let Some(&idx) = default_idx.get(fname.as_str()) {
                base.push(idx);
            } else {
                ok = false;
                break;
            }
        }
        if !ok || base.is_empty() {
            continue;
        }
        if seen.insert(base.clone()) {
            out.push(base.clone());
        }
        // Also seed boundary variants of the final step of this control-plane sequence.
        if let Some(last_name) = seq.last()
            && let Some(bidxs) = boundary_idxs.get(last_name.as_str())
        {
            for &bidx in bidxs.iter().take(2) {
                let mut variant = base.clone();
                if let Some(slot) = variant.last_mut() {
                    *slot = bidx;
                }
                if seen.insert(variant.clone()) {
                    out.push(variant);
                }
            }
        }
        // If this BFS sequence does not end in a teardown, immediately probe top data-plane
        // boundary actions from the reached control-plane state!
        let ends_in_teardown = base
            .last()
            .and_then(|&i| action_flows.get(i))
            .is_some_and(|&(_, _, is_td)| is_td);
        if !ends_in_teardown {
            for &dp_idx in dp_boundary_idxs.iter().take(6) {
                let mut probe = base.clone();
                probe.push(dp_idx);
                if seen.insert(probe.clone()) {
                    out.push(probe);
                }
            }
        }
    }

    out.truncate(128);
    out
}

/// Render a valid `.ilvm` `args` JSON object string for `flow.ext_params` (all `Bool` in extracted IR).
pub(crate) fn flow_ilvm_args_json(flow: &ExtractedFlow) -> String {
    if flow.ext_params.is_empty() {
        return "{}".to_string();
    }
    let entries: Vec<String> = flow
        .ext_params
        .iter()
        .map(|(p, _)| format!("\"{}\":false", p.replace('"', "")))
        .collect();
    format!("{{{}}}", entries.join(","))
}

/// Count top-level unconditional `IoCheckpoint`s in `flow.body`.
pub(crate) fn flow_unconditional_io_count(flow: &ExtractedFlow) -> usize {
    flow.body
        .iter()
        .filter(|s| matches!(s, AbsStmt::IoCheckpoint { .. }))
        .count()
}

/// Collect compiled user `@ilvm-invariant` / `--invariant` / mined `assert` predicates for replay
/// harnesses across all 5 languages (skipping JS ES `#private` fields that are unobservable externally).
pub(crate) fn compile_replay_user_invariants(
    fsm: &ExtractedFsm,
) -> Vec<(String, String, String)> {
    let mut out = Vec::new();
    for inv in &fsm.user_invariants {
        if fsm.language == Language::TypeScript {
            let uses_private = fsm.fields.iter().any(|f| {
                f.source_name.starts_with('#') && inv.expr.contains(&f.ilvm_name)
            });
            if uses_private {
                continue;
            }
        }
        if let Some(compiled) = crate::repro_inv::compile_inv_expr(&inv.expr, fsm, fsm.language) {
            out.push((inv.id.clone(), inv.expr.clone(), compiled));
        }
    }
    out
}

// ---------------------------------------------------------------------------
// 5-Language AST Data-Plane Method Discovery (for Replay Action Catalog)
// ---------------------------------------------------------------------------

/// Discover additional callable data-plane methods on `fsm.type_name` that do not mutate
/// control-plane boolean/Option/enum fields (and were therefore pruned from `fsm.flows` by
/// Tier 2 abstract extraction), so concrete stateless replay can exercise data-plane arithmetic,
/// counters, buffers, and maps once control-plane prefixes reach guarded states.
///
/// 100% pure AST, zero user-identifier wordlists (alpha-invariant).
pub(crate) fn extract_replay_extra_methods(
    fsm: &ExtractedFsm,
    source_text: &str,
) -> Vec<ExtractedFlow> {
    if source_text.trim().is_empty() {
        return Vec::new();
    }
    let existing: BTreeSet<&str> = fsm
        .flows
        .iter()
        .map(|f| f.source_name.as_str())
        .collect();
    let mut extra = match fsm.language {
        Language::Rust => extract_rust_extra_methods(fsm, source_text, &existing),
        Language::TypeScript => extract_ts_extra_methods(fsm, source_text, &existing),
        Language::Python => extract_py_extra_methods(fsm, source_text, &existing),
        Language::Go => extract_go_extra_methods(fsm, source_text, &existing),
        Language::Java => extract_java_extra_methods(fsm, source_text, &existing),
    };
    extra.truncate(16);
    extra
}

fn rust_ty_simple_str(ty: &syn::Type) -> Option<String> {
    match ty {
        syn::Type::Path(tp) if tp.qself.is_none() => {
            let seg = tp.path.segments.last()?;
            let ident = seg.ident.to_string();
            Some(ident)
        }
        syn::Type::Reference(tr) => {
            let inner = rust_ty_simple_str(&tr.elem)?;
            if tr.mutability.is_some() {
                None
            } else if inner == "str" {
                Some("&str".to_string())
            } else {
                None
            }
        }
        syn::Type::Slice(_) => None,
        _ => None,
    }
}

fn rust_param_is_synthesizable(ty: &str, enums: &BTreeMap<String, Vec<String>>) -> bool {
    matches!(
        ty,
        "bool"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "f32"
            | "f64"
            | "&str"
            | "String"
            | "Duration"
            | "PathBuf"
    ) || enums.contains_key(ty)
}

fn rust_impl_target_matches(self_ty: &syn::Type, target: &str) -> bool {
    if let syn::Type::Path(tp) = self_ty
        && let Some(seg) = tp.path.segments.last()
    {
        return seg.ident == target;
    }
    false
}

fn extract_rust_extra_methods(
    fsm: &ExtractedFsm,
    source_text: &str,
    existing: &BTreeSet<&str>,
) -> Vec<ExtractedFlow> {
    let Ok(file) = syn::parse_file(source_text) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for item in &file.items {
        let syn::Item::Impl(ii) = item else {
            continue;
        };
        if ii.trait_.is_some() || !rust_impl_target_matches(&ii.self_ty, &fsm.type_name) {
            continue;
        }
        for impl_item in &ii.items {
            let syn::ImplItem::Fn(m) = impl_item else {
                continue;
            };
            let name = m.sig.ident.to_string();
            if existing.contains(name.as_str()) || !seen.insert(name.clone()) {
                continue;
            }
            if m.sig.generics.type_params().next().is_some() {
                continue;
            }
            let Some(syn::FnArg::Receiver(recv)) = m.sig.inputs.first() else {
                continue;
            };
            // Only pick `&mut self` mutating methods (avoids pure read-only getters and consuming methods).
            if recv.reference.is_none() || recv.mutability.is_none() {
                continue;
            }
            let mut params = Vec::new();
            let mut all_ok = true;
            for arg in m.sig.inputs.iter().skip(1) {
                let syn::FnArg::Typed(pt) = arg else {
                    all_ok = false;
                    break;
                };
                let Some(ty_str) = rust_ty_simple_str(&pt.ty) else {
                    all_ok = false;
                    break;
                };
                if !rust_param_is_synthesizable(&ty_str, &fsm.enums) {
                    all_ok = false;
                    break;
                }
                let pname = match pt.pat.as_ref() {
                    syn::Pat::Ident(pi) => pi.ident.to_string(),
                    _ => format!("arg{}", params.len()),
                };
                params.push(ExtractedParam {
                    name: pname,
                    ty: ty_str,
                    has_default: false,
                });
            }
            if !all_ok {
                continue;
            }
            let returns_result = match &m.sig.output {
                syn::ReturnType::Type(_, rty) => rust_ty_simple_str(rty).as_deref() == Some("Result"),
                syn::ReturnType::Default => false,
            };
            out.push(ExtractedFlow {
                source_name: name,
                ilvm_name: String::new(),
                line: 0,
                is_async: m.sig.asyncness.is_some(),
                is_teardown: false,
                is_drop: false,
                is_mut_self: true,
                consumes_self: false,
                consumes_self_terminally: false,
                returns_result,
                params,
                ext_params: Vec::new(),
                body: Vec::new(),
            });
        }
    }
    out
}

fn ts_type_name(ty: &TSType<'_>) -> String {
    match ty {
        TSType::TSNumberKeyword(_) => "number".to_string(),
        TSType::TSStringKeyword(_) => "string".to_string(),
        TSType::TSBooleanKeyword(_) => "boolean".to_string(),
        TSType::TSAnyKeyword(_) => "any".to_string(),
        TSType::TSUnknownKeyword(_) => "unknown".to_string(),
        TSType::TSVoidKeyword(_) => "void".to_string(),
        _ => "any".to_string(),
    }
}

fn collect_ts_class_extra_methods(
    cls: &Class<'_>,
    target: &str,
    existing: &BTreeSet<&str>,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<ExtractedFlow>,
) {
    let Some(id) = &cls.id else {
        return;
    };
    if id.name.as_str() != target {
        return;
    }
    for el in &cls.body.body {
        let ClassElement::MethodDefinition(md) = el else {
            continue;
        };
        if md.r#static || md.kind != MethodDefinitionKind::Method {
            continue;
        }
        if matches!(
            md.accessibility,
            Some(TSAccessibility::Private | TSAccessibility::Protected)
        ) {
            continue;
        }
        let Some(name_cow) = md.key.static_name() else {
            continue;
        };
        let Some(name_s) = name_cow.as_str() else {
            continue;
        };
        let name = name_s.to_string();
        if name.starts_with('#') || name.starts_with('_') || name == "constructor" {
            continue;
        }
        if existing.contains(name.as_str()) || !seen.insert(name.clone()) {
            continue;
        }
        let mut params = Vec::new();
        for p in &md.value.params.items {
            let (pname, has_default) = match &p.pattern {
                BindingPattern::BindingIdentifier(bi) => (bi.name.to_string(), p.optional),
                BindingPattern::AssignmentPattern(ap) => {
                    let n = match &ap.left {
                        BindingPattern::BindingIdentifier(bi) => bi.name.to_string(),
                        _ => format!("arg{}", params.len()),
                    };
                    (n, true)
                }
                _ => (format!("arg{}", params.len()), p.optional),
            };
            let ty = p
                .type_annotation
                .as_ref()
                .map(|ta| ts_type_name(&ta.type_annotation))
                .unwrap_or_default();
            params.push(ExtractedParam {
                name: pname,
                ty,
                has_default,
            });
        }
        out.push(ExtractedFlow {
            source_name: name,
            ilvm_name: String::new(),
            line: 0,
            is_async: md.value.r#async,
            is_teardown: false,
            is_drop: false,
            is_mut_self: true,
            consumes_self: false,
            consumes_self_terminally: false,
            returns_result: false,
            params,
            ext_params: Vec::new(),
            body: Vec::new(),
        });
    }
}

fn extract_ts_extra_methods(
    fsm: &ExtractedFsm,
    source_text: &str,
    existing: &BTreeSet<&str>,
) -> Vec<ExtractedFlow> {
    let alloc = Allocator::default();
    let parsed = Parser::new(&alloc, source_text, SourceType::ts()).parse();
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for stmt in &parsed.program.body {
        match stmt {
            Statement::ClassDeclaration(cd) => {
                collect_ts_class_extra_methods(cd, &fsm.type_name, existing, &mut seen, &mut out);
            }
            Statement::ExportDeclaration(ed) => {
                if let Declaration::ClassDeclaration(cd) = &ed.declaration {
                    collect_ts_class_extra_methods(
                        cd,
                        &fsm.type_name,
                        existing,
                        &mut seen,
                        &mut out,
                    );
                }
            }
            Statement::ExportDefaultDeclaration(ed) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(cd) = &ed.declaration {
                    collect_ts_class_extra_methods(
                        cd,
                        &fsm.type_name,
                        existing,
                        &mut seen,
                        &mut out,
                    );
                }
            }
            _ => {}
        }
    }
    out
}

fn py_ann_type_name(ann: Option<&PyExpr>) -> String {
    match ann {
        Some(PyExpr::Name(n)) => n.id.to_string(),
        _ => String::new(),
    }
}

fn extract_py_extra_methods(
    fsm: &ExtractedFsm,
    source_text: &str,
    existing: &BTreeSet<&str>,
) -> Vec<ExtractedFlow> {
    let Ok(PyMod::Module(m)) = parse_python(source_text, Mode::Module, "<replay_extra>") else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for stmt in &m.body {
        let PyStmt::ClassDef(cls) = stmt else {
            continue;
        };
        if cls.name.as_str() != fsm.type_name {
            continue;
        }
        for member in &cls.body {
            let (name, args, is_async, decs) = match member {
                PyStmt::FunctionDef(f) => (f.name.as_str(), &f.args, false, &f.decorator_list),
                PyStmt::AsyncFunctionDef(f) => (f.name.as_str(), &f.args, true, &f.decorator_list),
                _ => continue,
            };
            if name.starts_with('_') || existing.contains(name) || !seen.insert(name.to_string()) {
                continue;
            }
            let is_non_instance = decs.iter().any(|d| {
                matches!(
                    d,
                    PyExpr::Name(n) if matches!(n.id.as_str(), "staticmethod" | "classmethod" | "property")
                )
            });
            if is_non_instance {
                continue;
            }
            if args.args.first().map(|a| a.def.arg.as_str()) != Some("self") {
                continue;
            }
            let mut params = Vec::new();
            for a in args.args.iter().skip(1) {
                params.push(ExtractedParam {
                    name: a.def.arg.to_string(),
                    ty: py_ann_type_name(a.def.annotation.as_deref()),
                    has_default: a.default.is_some(),
                });
            }
            out.push(ExtractedFlow {
                source_name: name.to_string(),
                ilvm_name: String::new(),
                line: 0,
                is_async,
                is_teardown: false,
                is_drop: false,
                is_mut_self: true,
                consumes_self: false,
                consumes_self_terminally: false,
                returns_result: false,
                params,
                ext_params: Vec::new(),
                body: Vec::new(),
            });
        }
    }
    out
}

fn go_param_is_synthesizable(ty: &str) -> bool {
    matches!(
        ty,
        "bool"
            | "int"
            | "int8"
            | "int16"
            | "int32"
            | "int64"
            | "uint"
            | "uint8"
            | "uint16"
            | "uint32"
            | "uint64"
            | "byte"
            | "float32"
            | "float64"
            | "string"
            | "[]byte"
            | "context.Context"
    )
}

fn extract_go_extra_methods(
    fsm: &ExtractedFsm,
    source_text: &str,
    existing: &BTreeSet<&str>,
) -> Vec<ExtractedFlow> {
    let mut parser = tree_sitter::Parser::new();
    if parser.set_language(&tree_sitter_go::LANGUAGE.into()).is_err() {
        return Vec::new();
    }
    let Some(tree) = parser.parse(source_text, None) else {
        return Vec::new();
    };
    let src = source_text.as_bytes();
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let root = tree.root_node();
    let mut cursor = root.walk();
    for child in root.children(&mut cursor) {
        if child.kind() != "method_declaration" {
            continue;
        }
        let Some(recv) = child.child_by_field_name("receiver") else {
            continue;
        };
        let recv_txt = recv.utf8_text(src).unwrap_or("");
        if !recv_txt.contains(&fsm.type_name) {
            continue;
        }
        let Some(name_node) = child.child_by_field_name("name") else {
            continue;
        };
        let name = name_node.utf8_text(src).unwrap_or("").trim().to_string();
        if name.is_empty() || existing.contains(name.as_str()) || !seen.insert(name.clone()) {
            continue;
        }
        let mut params = Vec::new();
        let mut all_ok = true;
        if let Some(plist) = child.child_by_field_name("parameters") {
            let mut pc = plist.walk();
            for pnode in plist.children(&mut pc) {
                if pnode.kind() == "variadic_parameter_declaration" {
                    all_ok = false;
                    break;
                }
                if pnode.kind() != "parameter_declaration" {
                    continue;
                }
                let ty = pnode
                    .child_by_field_name("type")
                    .and_then(|n| n.utf8_text(src).ok())
                    .unwrap_or("")
                    .trim()
                    .to_string();
                if !go_param_is_synthesizable(&ty) {
                    all_ok = false;
                    break;
                }
                let mut names = Vec::new();
                let mut nc = pnode.walk();
                for ch in pnode.children(&mut nc) {
                    if ch.kind() == "identifier"
                        && let Ok(t) = ch.utf8_text(src)
                    {
                        names.push(t.to_string());
                    }
                }
                if names.is_empty() {
                    params.push(ExtractedParam {
                        name: format!("arg{}", params.len()),
                        ty,
                        has_default: false,
                    });
                } else {
                    for n in names {
                        params.push(ExtractedParam {
                            name: n,
                            ty: ty.clone(),
                            has_default: false,
                        });
                    }
                }
            }
        }
        if !all_ok {
            continue;
        }
        let returns_result = child
            .child_by_field_name("result")
            .and_then(|r| r.utf8_text(src).ok())
            .is_some_and(|t| t.contains("error"));
        out.push(ExtractedFlow {
            source_name: name,
            ilvm_name: String::new(),
            line: 0,
            is_async: false,
            is_teardown: false,
            is_drop: false,
            is_mut_self: true,
            consumes_self: false,
            consumes_self_terminally: false,
            returns_result,
            params,
            ext_params: Vec::new(),
            body: Vec::new(),
        });
    }
    out
}

fn java_param_is_synthesizable(ty: &str) -> bool {
    let base = crate::workspace::java_simple_type_name(ty);
    matches!(
        base.as_str(),
        "boolean"
            | "Boolean"
            | "int"
            | "Integer"
            | "short"
            | "byte"
            | "long"
            | "Long"
            | "double"
            | "Double"
            | "float"
            | "Float"
            | "String"
            | "Optional"
            | "List"
            | "ArrayList"
            | "Map"
            | "HashMap"
            | "Set"
            | "HashSet"
    )
}

fn extract_java_extra_methods(
    fsm: &ExtractedFsm,
    source_text: &str,
    existing: &BTreeSet<&str>,
) -> Vec<ExtractedFlow> {
    let mut parser = tree_sitter::Parser::new();
    if parser.set_language(&tree_sitter_java::LANGUAGE.into()).is_err() {
        return Vec::new();
    }
    let Some(tree) = parser.parse(source_text, None) else {
        return Vec::new();
    };
    let src = source_text.as_bytes();
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    collect_java_class_methods(
        tree.root_node(),
        src,
        &fsm.type_name,
        existing,
        &mut seen,
        &mut out,
    );
    out
}

fn collect_java_class_methods(
    node: tree_sitter::Node<'_>,
    src: &[u8],
    target: &str,
    existing: &BTreeSet<&str>,
    seen: &mut BTreeSet<String>,
    out: &mut Vec<ExtractedFlow>,
) {
    if node.kind() == "class_declaration"
        && node
            .child_by_field_name("name")
            .and_then(|n| n.utf8_text(src).ok())
            == Some(target)
        && let Some(body) = node.child_by_field_name("body")
    {
        let mut bc = body.walk();
        for member in body.children(&mut bc) {
            if member.kind() != "method_declaration" {
                continue;
            }
            let raw_text = member.utf8_text(src).unwrap_or("");
            let header = raw_text.split('{').next().unwrap_or(raw_text);
            if header.contains("private ") || header.contains("static ") {
                continue;
            }
            let Some(name_node) = member.child_by_field_name("name") else {
                continue;
            };
            let name = name_node.utf8_text(src).unwrap_or("").trim().to_string();
            if name.is_empty() || existing.contains(name.as_str()) || !seen.insert(name.clone()) {
                continue;
            }
            let mut params = Vec::new();
            let mut all_ok = true;
            if let Some(plist) = member.child_by_field_name("parameters") {
                let mut pc = plist.walk();
                for pnode in plist.children(&mut pc) {
                    if pnode.kind() == "spread_parameter" {
                        all_ok = false;
                        break;
                    }
                    if pnode.kind() != "formal_parameter" {
                        continue;
                    }
                    let ty = pnode
                        .child_by_field_name("type")
                        .and_then(|n| n.utf8_text(src).ok())
                        .unwrap_or("")
                        .trim()
                        .to_string();
                    if !java_param_is_synthesizable(&ty) {
                        all_ok = false;
                        break;
                    }
                    let pname = pnode
                        .child_by_field_name("name")
                        .and_then(|n| n.utf8_text(src).ok())
                        .unwrap_or("arg")
                        .trim()
                        .to_string();
                    params.push(ExtractedParam {
                        name: pname,
                        ty,
                        has_default: false,
                    });
                }
            }
            if !all_ok {
                continue;
            }
            out.push(ExtractedFlow {
                source_name: name,
                ilvm_name: String::new(),
                line: 0,
                is_async: false,
                is_teardown: false,
                is_drop: false,
                is_mut_self: true,
                consumes_self: false,
                consumes_self_terminally: false,
                returns_result: false,
                params,
                ext_params: Vec::new(),
                body: Vec::new(),
            });
        }
        return;
    }
    let mut cursor = node.walk();
    for ch in node.children(&mut cursor) {
        collect_java_class_methods(ch, src, target, existing, seen, out);
    }
}
