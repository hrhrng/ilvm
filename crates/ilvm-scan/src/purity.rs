//! Multi-Language Sans-I/O Pure-Core Purity Checker (TypeScript/JS, Python, Go, Java).
//!
//! Strictly pure, zero-I/O, `#![forbid(unsafe_code)]`, and zero user-identifier wordlists:
//! checks only standard language, Web, Node.js, and stdlib impure APIs (clocks, RNG, network,
//! filesystem, subprocesses, timers, environment variables, OS/threads).
//!
//! Rust pure-core checks continue to run through `ilvm-core`'s zero-dependency `scan_rust_files`;
//! this module extends `--purity-check` to TypeScript/JS (`oxc_parser` AST), Python
//! (`rustpython-parser` AST), Go (`tree-sitter-go` AST), and Java (`tree-sitter-java` AST).

use std::path::Path;

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, ClassElement, Declaration, ExportDefaultDeclarationKind, Expression,
    ImportDeclarationSpecifier, ObjectPropertyKind, Statement,
};
use oxc_parser::Parser;
use oxc_span::SourceType;

use crate::detect_language;
use crate::extract::byte_offset_to_line;
use crate::model::Language;

/// A single forbidden impure construct inside a designated pure functional-core file.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ScanPurityViolation {
    pub file: String,
    pub line: usize,
    pub language: Language,
    pub rule: String,
    pub token: String,
}

/// Aggregated multi-language purity-check report (non-Rust languages).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MultiLangPurityReport {
    pub files_scanned: usize,
    pub ts_files: usize,
    pub py_files: usize,
    pub go_files: usize,
    pub java_files: usize,
    pub violations: Vec<ScanPurityViolation>,
}

/// Check purity across a slice of `(relative_path, source_text)` files for TypeScript/JS,
/// Python, Go, and Java. Rust files are ignored here (handled by `ilvm-core::fsm_scan`).
pub fn check_multilang_purity<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str)>,
) -> MultiLangPurityReport {
    let mut report = MultiLangPurityReport::default();
    for (file, src) in files {
        match detect_language(file) {
            Some(Language::TypeScript) => {
                report.files_scanned += 1;
                report.ts_files += 1;
                check_ts_purity(file, src, &mut report.violations);
            }
            Some(Language::Python) => {
                report.files_scanned += 1;
                report.py_files += 1;
                check_py_purity(file, src, &mut report.violations);
            }
            Some(Language::Go) => {
                report.files_scanned += 1;
                report.go_files += 1;
                check_go_purity(file, src, &mut report.violations);
            }
            Some(Language::Java) => {
                report.files_scanned += 1;
                report.java_files += 1;
                check_java_purity(file, src, &mut report.violations);
            }
            Some(Language::Rust) | None => {}
        }
    }
    report.violations.sort();
    report.violations.dedup();
    report
}

// ---------------------------------------------------------------------------
// 1. TypeScript / JavaScript AST Purity Checker (`oxc_parser`)
// ---------------------------------------------------------------------------

fn check_ts_purity(file: &str, src: &str, out: &mut Vec<ScanPurityViolation>) {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(Path::new(file)).unwrap_or_else(|_| SourceType::ts());
    let ret = Parser::new(&allocator, src, source_type).parse();
    if !ret.diagnostics.is_empty() && ret.program.body.is_empty() {
        return;
    }

    for stmt in &ret.program.body {
        visit_ts_stmt_purity(file, src, stmt, out);
    }
}

fn ts_forbidden_module_rule(spec: &str) -> Option<&'static str> {
    let bare = spec.strip_prefix("node:").unwrap_or(spec);
    match bare {
        "fs" | "fs/promises" => Some("filesystem_io"),
        "http" | "https" | "http2" | "net" | "dgram" | "tls" | "dns" => Some("network_io"),
        "child_process" => Some("process_io"),
        "worker_threads" | "cluster" => Some("concurrency_io"),
        "os" => Some("os_env"),
        _ => None,
    }
}

fn ts_is_impure_crypto_ident(name: &str) -> bool {
    matches!(
        name,
        "randomBytes"
            | "randomUUID"
            | "randomInt"
            | "randomFill"
            | "randomFillSync"
            | "getRandomValues"
            | "generateKeyPair"
            | "generateKeyPairSync"
    )
}

fn push_ts_v(
    out: &mut Vec<ScanPurityViolation>,
    file: &str,
    src: &str,
    offset: u32,
    rule: &str,
    token: &str,
) {
    out.push(ScanPurityViolation {
        file: file.to_string(),
        line: byte_offset_to_line(src, offset as usize),
        language: Language::TypeScript,
        rule: rule.to_string(),
        token: token.to_string(),
    });
}

fn visit_ts_stmt_purity(
    file: &str,
    src: &str,
    stmt: &Statement<'_>,
    out: &mut Vec<ScanPurityViolation>,
) {
    match stmt {
        Statement::ImportDeclaration(imp) => {
            if !imp.import_kind.is_value() {
                return; // `import type ...` is purely compile-time
            }
            let Some(spec) = imp.source.value.as_str() else {
                return;
            };
            if let Some(rule) = ts_forbidden_module_rule(spec) {
                push_ts_v(out, file, src, imp.span.start, rule, spec);
                return;
            }
            if matches!(spec, "crypto" | "node:crypto")
                && let Some(specs) = &imp.specifiers
            {
                for s in specs {
                    if let ImportDeclarationSpecifier::ImportSpecifier(is) = s
                        && is.import_kind.is_value()
                        && ts_is_impure_crypto_ident(is.imported.name().as_str())
                    {
                        push_ts_v(
                            out,
                            file,
                            src,
                            is.span.start,
                            "non_deterministic_rng",
                            is.imported.name().as_str(),
                        );
                    }
                }
            }
        }
        Statement::ExportDeclaration(exp) => {
            visit_ts_decl_purity(file, src, &exp.declaration, out);
        }
        Statement::ExportDefaultDeclaration(exp) => match &exp.declaration {
            ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                if let Some(body) = &f.body {
                    for s in &body.statements {
                        visit_ts_stmt_purity(file, src, s, out);
                    }
                }
            }
            ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                visit_ts_class_purity(file, src, c, out);
            }
            other => {
                if let Some(e) = other.as_expression() {
                    visit_ts_expr_purity(file, src, e, out);
                }
            }
        },
        Statement::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    visit_ts_expr_purity(file, src, init, out);
                }
            }
        }
        Statement::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    visit_ts_stmt_purity(file, src, s, out);
                }
            }
        }
        Statement::ClassDeclaration(c) => visit_ts_class_purity(file, src, c, out),
        Statement::ExpressionStatement(es) => visit_ts_expr_purity(file, src, &es.expression, out),
        Statement::ReturnStatement(r) => {
            if let Some(e) = &r.argument {
                visit_ts_expr_purity(file, src, e, out);
            }
        }
        Statement::ThrowStatement(t) => visit_ts_expr_purity(file, src, &t.argument, out),
        Statement::BlockStatement(b) => {
            for s in &b.body {
                visit_ts_stmt_purity(file, src, s, out);
            }
        }
        Statement::IfStatement(ifs) => {
            visit_ts_expr_purity(file, src, &ifs.test, out);
            visit_ts_stmt_purity(file, src, &ifs.consequent, out);
            if let Some(alt) = &ifs.alternate {
                visit_ts_stmt_purity(file, src, alt, out);
            }
        }
        Statement::SwitchStatement(sw) => {
            visit_ts_expr_purity(file, src, &sw.discriminant, out);
            for c in &sw.cases {
                if let Some(t) = &c.test {
                    visit_ts_expr_purity(file, src, t, out);
                }
                for s in &c.consequent {
                    visit_ts_stmt_purity(file, src, s, out);
                }
            }
        }
        Statement::ForStatement(fs) => {
            if let Some(test) = &fs.test {
                visit_ts_expr_purity(file, src, test, out);
            }
            if let Some(upd) = &fs.update {
                visit_ts_expr_purity(file, src, upd, out);
            }
            visit_ts_stmt_purity(file, src, &fs.body, out);
        }
        Statement::ForOfStatement(fo) => {
            visit_ts_expr_purity(file, src, &fo.right, out);
            visit_ts_stmt_purity(file, src, &fo.body, out);
        }
        Statement::ForInStatement(fi) => {
            visit_ts_expr_purity(file, src, &fi.right, out);
            visit_ts_stmt_purity(file, src, &fi.body, out);
        }
        Statement::WhileStatement(ws) => {
            visit_ts_expr_purity(file, src, &ws.test, out);
            visit_ts_stmt_purity(file, src, &ws.body, out);
        }
        Statement::DoWhileStatement(dw) => {
            visit_ts_stmt_purity(file, src, &dw.body, out);
            visit_ts_expr_purity(file, src, &dw.test, out);
        }
        Statement::TryStatement(ts) => {
            for s in &ts.block.body {
                visit_ts_stmt_purity(file, src, s, out);
            }
            if let Some(h) = &ts.handler {
                for s in &h.body.body {
                    visit_ts_stmt_purity(file, src, s, out);
                }
            }
            if let Some(f) = &ts.finalizer {
                for s in &f.body {
                    visit_ts_stmt_purity(file, src, s, out);
                }
            }
        }
        _ => {}
    }
}

fn visit_ts_decl_purity(
    file: &str,
    src: &str,
    decl: &Declaration<'_>,
    out: &mut Vec<ScanPurityViolation>,
) {
    match decl {
        Declaration::VariableDeclaration(vd) => {
            for d in &vd.declarations {
                if let Some(init) = &d.init {
                    visit_ts_expr_purity(file, src, init, out);
                }
            }
        }
        Declaration::FunctionDeclaration(f) => {
            if let Some(body) = &f.body {
                for s in &body.statements {
                    visit_ts_stmt_purity(file, src, s, out);
                }
            }
        }
        Declaration::ClassDeclaration(c) => visit_ts_class_purity(file, src, c, out),
        _ => {}
    }
}

fn visit_ts_class_purity(
    file: &str,
    src: &str,
    cls: &oxc_ast::ast::Class<'_>,
    out: &mut Vec<ScanPurityViolation>,
) {
    for el in &cls.body.body {
        match el {
            ClassElement::MethodDefinition(m) => {
                if let Some(body) = &m.value.body {
                    for s in &body.statements {
                        visit_ts_stmt_purity(file, src, s, out);
                    }
                }
            }
            ClassElement::PropertyDefinition(p) => {
                if let Some(v) = &p.value {
                    visit_ts_expr_purity(file, src, v, out);
                }
            }
            ClassElement::StaticBlock(sb) => {
                for s in &sb.body {
                    visit_ts_stmt_purity(file, src, s, out);
                }
            }
            _ => {}
        }
    }
}

fn visit_ts_expr_purity(
    file: &str,
    src: &str,
    expr: &Expression<'_>,
    out: &mut Vec<ScanPurityViolation>,
) {
    match expr {
        Expression::CallExpression(ce) => {
            match &ce.callee {
                Expression::Identifier(id) => match id.name.as_str() {
                    "fetch" => push_ts_v(out, file, src, ce.span.start, "network_io", "fetch"),
                    "setTimeout" | "setInterval" | "setImmediate" => {
                        push_ts_v(out, file, src, ce.span.start, "timer_io", id.name.as_str())
                    }
                    "require" => {
                        if let Some(arg) = ce.arguments.first().and_then(|a| a.as_expression())
                            && let Expression::StringLiteral(s) = arg
                            && let Some(spec) = s.value.as_str()
                            && let Some(rule) = ts_forbidden_module_rule(spec)
                        {
                            push_ts_v(out, file, src, ce.span.start, rule, spec);
                        }
                    }
                    _ => {}
                },
                Expression::StaticMemberExpression(sm) => {
                    if let Expression::Identifier(obj) = &sm.object {
                        match (obj.name.as_str(), sm.property.name.as_str()) {
                            ("Date", "now") => {
                                push_ts_v(out, file, src, ce.span.start, "wall_clock", "Date.now")
                            }
                            ("performance", "now") => push_ts_v(
                                out,
                                file,
                                src,
                                ce.span.start,
                                "wall_clock",
                                "performance.now",
                            ),
                            ("Math", "random") => push_ts_v(
                                out,
                                file,
                                src,
                                ce.span.start,
                                "non_deterministic_rng",
                                "Math.random",
                            ),
                            ("crypto", m) if ts_is_impure_crypto_ident(m) => push_ts_v(
                                out,
                                file,
                                src,
                                ce.span.start,
                                "non_deterministic_rng",
                                &format!("crypto.{m}"),
                            ),
                            ("process", "hrtime" | "uptime" | "cwd" | "exit") => push_ts_v(
                                out,
                                file,
                                src,
                                ce.span.start,
                                "os_env",
                                &format!("process.{}", sm.property.name),
                            ),
                            ("globalThis", "fetch") => push_ts_v(
                                out,
                                file,
                                src,
                                ce.span.start,
                                "network_io",
                                "globalThis.fetch",
                            ),
                            ("console", "log" | "warn" | "error" | "info" | "debug") => push_ts_v(
                                out,
                                file,
                                src,
                                ce.span.start,
                                "stdio_io",
                                &format!("console.{}", sm.property.name),
                            ),
                            _ => {}
                        }
                    }
                    visit_ts_expr_purity(file, src, &sm.object, out);
                }
                other => visit_ts_expr_purity(file, src, other, out),
            }
            for arg in &ce.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_ts_expr_purity(file, src, e, out);
                }
            }
        }
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = &ne.callee {
                match id.name.as_str() {
                    "Date" if ne.arguments.is_empty() => {
                        push_ts_v(out, file, src, ne.span.start, "wall_clock", "new Date()")
                    }
                    "WebSocket" | "XMLHttpRequest" | "EventSource" => push_ts_v(
                        out,
                        file,
                        src,
                        ne.span.start,
                        "network_io",
                        &format!("new {}", id.name),
                    ),
                    "Worker" => push_ts_v(
                        out,
                        file,
                        src,
                        ne.span.start,
                        "concurrency_io",
                        "new Worker",
                    ),
                    _ => {}
                }
            }
            for arg in &ne.arguments {
                if let Some(e) = arg.as_expression() {
                    visit_ts_expr_purity(file, src, e, out);
                }
            }
        }
        Expression::StaticMemberExpression(sm) => {
            if let Expression::Identifier(obj) = &sm.object {
                match (obj.name.as_str(), sm.property.name.as_str()) {
                    ("process", "env") => {
                        push_ts_v(out, file, src, sm.span.start, "os_env", "process.env")
                    }
                    ("localStorage" | "sessionStorage", _) => push_ts_v(
                        out,
                        file,
                        src,
                        sm.span.start,
                        "storage_io",
                        &format!("{}.{}", obj.name, sm.property.name),
                    ),
                    _ => {}
                }
            }
            visit_ts_expr_purity(file, src, &sm.object, out);
        }
        Expression::ArrowFunctionExpression(af) => match &af.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for s in &fb.statements {
                    visit_ts_stmt_purity(file, src, s, out);
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    visit_ts_expr_purity(file, src, e, out);
                }
            }
        },
        Expression::FunctionExpression(fe) => {
            if let Some(body) = &fe.body {
                for s in &body.statements {
                    visit_ts_stmt_purity(file, src, s, out);
                }
            }
        }
        Expression::AssignmentExpression(ae) => visit_ts_expr_purity(file, src, &ae.right, out),
        Expression::BinaryExpression(be) => {
            visit_ts_expr_purity(file, src, &be.left, out);
            visit_ts_expr_purity(file, src, &be.right, out);
        }
        Expression::LogicalExpression(le) => {
            visit_ts_expr_purity(file, src, &le.left, out);
            visit_ts_expr_purity(file, src, &le.right, out);
        }
        Expression::ConditionalExpression(ce) => {
            visit_ts_expr_purity(file, src, &ce.test, out);
            visit_ts_expr_purity(file, src, &ce.consequent, out);
            visit_ts_expr_purity(file, src, &ce.alternate, out);
        }
        Expression::UnaryExpression(ue) => visit_ts_expr_purity(file, src, &ue.argument, out),
        Expression::AwaitExpression(aw) => visit_ts_expr_purity(file, src, &aw.argument, out),
        Expression::ParenthesizedExpression(pe) => {
            visit_ts_expr_purity(file, src, &pe.expression, out)
        }
        Expression::TSAsExpression(a) => visit_ts_expr_purity(file, src, &a.expression, out),
        Expression::TSSatisfiesExpression(s) => visit_ts_expr_purity(file, src, &s.expression, out),
        Expression::TSNonNullExpression(n) => visit_ts_expr_purity(file, src, &n.expression, out),
        Expression::ObjectExpression(oe) => {
            for p in &oe.properties {
                match p {
                    ObjectPropertyKind::ObjectProperty(op) => {
                        visit_ts_expr_purity(file, src, &op.value, out);
                    }
                    ObjectPropertyKind::SpreadProperty(sp) => {
                        visit_ts_expr_purity(file, src, &sp.argument, out);
                    }
                    ObjectPropertyKind::MethodProperty(mp) => {
                        if let Some(body) = &mp.value.body {
                            for s in &body.statements {
                                visit_ts_stmt_purity(file, src, s, out);
                            }
                        }
                    }
                }
            }
        }
        Expression::ArrayExpression(ae) => {
            for el in &ae.elements {
                if let Some(e) = el.as_expression() {
                    visit_ts_expr_purity(file, src, e, out);
                }
            }
        }
        Expression::TemplateLiteral(tl) => {
            for e in &tl.expressions {
                visit_ts_expr_purity(file, src, e, out);
            }
        }
        Expression::SequenceExpression(se) => {
            for e in &se.expressions {
                visit_ts_expr_purity(file, src, e, out);
            }
        }
        Expression::ChainExpression(ch) => {
            if let Some(e) = ch.expression.as_member_expression() {
                visit_ts_expr_purity(file, src, e.object(), out);
            } else if let oxc_ast::ast::ChainElement::CallExpression(ce) = &ch.expression {
                visit_ts_expr_purity(file, src, &ce.callee, out);
                for arg in &ce.arguments {
                    if let Some(e) = arg.as_expression() {
                        visit_ts_expr_purity(file, src, e, out);
                    }
                }
            }
        }
        Expression::ImportExpression(ie) => {
            push_ts_v(out, file, src, ie.span.start, "dynamic_import", "import(...)");
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 2. Python AST Purity Checker (`rustpython-parser`)
// ---------------------------------------------------------------------------

fn check_py_purity(file: &str, src: &str, out: &mut Vec<ScanPurityViolation>) {
    use rustpython_parser::{Parse, ast};
    let Ok(suite) = ast::Suite::parse(src, file) else {
        return;
    };
    for stmt in &suite {
        visit_py_stmt(file, src, stmt, out);
    }
}

fn py_forbidden_module_rule(m: &str) -> Option<&'static str> {
    let top = m.split('.').next().unwrap_or(m);
    match top {
        "subprocess" => Some("process_io"),
        "socket" | "urllib" | "http" | "requests" | "httpx" | "aiohttp" => Some("network_io"),
        "random" | "secrets" => Some("non_deterministic_rng"),
        "threading" | "multiprocessing" => Some("concurrency_io"),
        "shutil" | "tempfile" | "pathlib" => Some("filesystem_io"),
        _ => None,
    }
}

fn visit_py_stmt(
    file: &str,
    src: &str,
    stmt: &rustpython_parser::ast::Stmt,
    out: &mut Vec<ScanPurityViolation>,
) {
    use rustpython_parser::ast::{Ranged, Stmt};
    let line = byte_offset_to_line(src, stmt.range().start().to_usize());
    match stmt {
        Stmt::Import(imp) => {
            for alias in &imp.names {
                if let Some(rule) = py_forbidden_module_rule(alias.name.as_str()) {
                    out.push(ScanPurityViolation {
                        file: file.to_string(),
                        line,
                        language: Language::Python,
                        rule: rule.to_string(),
                        token: alias.name.to_string(),
                    });
                }
            }
        }
        Stmt::ImportFrom(imp) => {
            if let Some(m) = &imp.module
                && let Some(rule) = py_forbidden_module_rule(m.as_str())
            {
                out.push(ScanPurityViolation {
                    file: file.to_string(),
                    line,
                    language: Language::Python,
                    rule: rule.to_string(),
                    token: m.to_string(),
                });
            }
        }
        Stmt::FunctionDef(f) => {
            for s in &f.body {
                visit_py_stmt(file, src, s, out);
            }
        }
        Stmt::AsyncFunctionDef(f) => {
            for s in &f.body {
                visit_py_stmt(file, src, s, out);
            }
        }
        Stmt::ClassDef(c) => {
            for s in &c.body {
                visit_py_stmt(file, src, s, out);
            }
        }
        Stmt::If(s) => {
            visit_py_expr(file, src, &s.test, out);
            for b in &s.body {
                visit_py_stmt(file, src, b, out);
            }
            for b in &s.orelse {
                visit_py_stmt(file, src, b, out);
            }
        }
        Stmt::For(s) => {
            visit_py_expr(file, src, &s.iter, out);
            for b in &s.body {
                visit_py_stmt(file, src, b, out);
            }
        }
        Stmt::While(s) => {
            visit_py_expr(file, src, &s.test, out);
            for b in &s.body {
                visit_py_stmt(file, src, b, out);
            }
        }
        Stmt::Try(s) => {
            for b in &s.body {
                visit_py_stmt(file, src, b, out);
            }
            for h in &s.handlers {
                let rustpython_parser::ast::ExceptHandler::ExceptHandler(eh) = h;
                for b in &eh.body {
                    visit_py_stmt(file, src, b, out);
                }
            }
            for b in &s.finalbody {
                visit_py_stmt(file, src, b, out);
            }
        }
        Stmt::With(s) => {
            for item in &s.items {
                visit_py_expr(file, src, &item.context_expr, out);
            }
            for b in &s.body {
                visit_py_stmt(file, src, b, out);
            }
        }
        Stmt::Assign(s) => visit_py_expr(file, src, &s.value, out),
        Stmt::AnnAssign(s) => {
            if let Some(v) = &s.value {
                visit_py_expr(file, src, v, out);
            }
        }
        Stmt::Return(s) => {
            if let Some(v) = &s.value {
                visit_py_expr(file, src, v, out);
            }
        }
        Stmt::Expr(s) => visit_py_expr(file, src, &s.value, out),
        _ => {}
    }
}

fn visit_py_expr(
    file: &str,
    src: &str,
    expr: &rustpython_parser::ast::Expr,
    out: &mut Vec<ScanPurityViolation>,
) {
    use rustpython_parser::ast::{Expr, Ranged};
    let line = byte_offset_to_line(src, expr.range().start().to_usize());
    match expr {
        Expr::Call(c) => {
            match &*c.func {
                Expr::Name(n) => match n.id.as_str() {
                    "open" => out.push(ScanPurityViolation {
                        file: file.to_string(),
                        line,
                        language: Language::Python,
                        rule: "filesystem_io".to_string(),
                        token: "open".to_string(),
                    }),
                    "print" => out.push(ScanPurityViolation {
                        file: file.to_string(),
                        line,
                        language: Language::Python,
                        rule: "stdio_io".to_string(),
                        token: "print".to_string(),
                    }),
                    _ => {}
                },
                Expr::Attribute(attr) => {
                    if let Expr::Name(obj) = &*attr.value {
                        let pair = (obj.id.as_str(), attr.attr.as_str());
                        let hit = match pair {
                            ("time", "time" | "monotonic" | "perf_counter" | "time_ns")
                            | ("datetime", "now" | "utcnow" | "today") => Some("wall_clock"),
                            ("time" | "asyncio", "sleep") => Some("timer_io"),
                            ("os", "getenv" | "system" | "popen") => Some("os_env"),
                            ("os", "open" | "remove" | "unlink" | "mkdir" | "makedirs") => {
                                Some("filesystem_io")
                            }
                            _ => None,
                        };
                        if let Some(rule) = hit {
                            out.push(ScanPurityViolation {
                                file: file.to_string(),
                                line,
                                language: Language::Python,
                                rule: rule.to_string(),
                                token: format!("{}.{}", obj.id, attr.attr),
                            });
                        }
                    }
                    visit_py_expr(file, src, &attr.value, out);
                }
                other => visit_py_expr(file, src, other, out),
            }
            for arg in &c.args {
                visit_py_expr(file, src, arg, out);
            }
            for kw in &c.keywords {
                visit_py_expr(file, src, &kw.value, out);
            }
        }
        Expr::Attribute(attr) => {
            if let Expr::Name(obj) = &*attr.value
                && obj.id.as_str() == "os"
                && attr.attr.as_str() == "environ"
            {
                out.push(ScanPurityViolation {
                    file: file.to_string(),
                    line,
                    language: Language::Python,
                    rule: "os_env".to_string(),
                    token: "os.environ".to_string(),
                });
            }
            visit_py_expr(file, src, &attr.value, out);
        }
        Expr::BinOp(b) => {
            visit_py_expr(file, src, &b.left, out);
            visit_py_expr(file, src, &b.right, out);
        }
        Expr::BoolOp(b) => {
            for v in &b.values {
                visit_py_expr(file, src, v, out);
            }
        }
        Expr::IfExp(i) => {
            visit_py_expr(file, src, &i.test, out);
            visit_py_expr(file, src, &i.body, out);
            visit_py_expr(file, src, &i.orelse, out);
        }
        Expr::Await(a) => visit_py_expr(file, src, &a.value, out),
        Expr::List(l) => {
            for e in &l.elts {
                visit_py_expr(file, src, e, out);
            }
        }
        Expr::Tuple(t) => {
            for e in &t.elts {
                visit_py_expr(file, src, e, out);
            }
        }
        Expr::Dict(d) => {
            for v in &d.values {
                visit_py_expr(file, src, v, out);
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------
// 3. Go & Java AST Purity Checkers (`tree-sitter-go` / `tree-sitter-java`)
// ---------------------------------------------------------------------------

fn check_go_purity(file: &str, src: &str, out: &mut Vec<ScanPurityViolation>) {
    let mut parser = tree_sitter::Parser::new();
    if parser
        .set_language(&tree_sitter_go::LANGUAGE.into())
        .is_err()
    {
        return;
    }
    let Some(tree) = parser.parse(src, None) else {
        return;
    };
    let mut cursor = tree.root_node().walk();
    walk_tree_sitter(file, src, Language::Go, &mut cursor, out);
}

fn check_java_purity(file: &str, src: &str, out: &mut Vec<ScanPurityViolation>) {
    let mut parser = tree_sitter::Parser::new();
    if parser
        .set_language(&tree_sitter_java::LANGUAGE.into())
        .is_err()
    {
        return;
    }
    let Some(tree) = parser.parse(src, None) else {
        return;
    };
    let mut cursor = tree.root_node().walk();
    walk_tree_sitter(file, src, Language::Java, &mut cursor, out);
}

fn walk_tree_sitter(
    file: &str,
    src: &str,
    lang: Language,
    cursor: &mut tree_sitter::TreeCursor<'_>,
    out: &mut Vec<ScanPurityViolation>,
) {
    loop {
        let node = cursor.node();
        let kind = node.kind();
        let line = node.start_position().row + 1;
        let text = node.utf8_text(src.as_bytes()).unwrap_or("");
        match lang {
            Language::Go => {
                if kind == "import_spec" {
                    let pkg = text.trim().trim_matches('"').trim_matches('`');
                    let pkg = pkg
                        .split_whitespace()
                        .last()
                        .unwrap_or(pkg)
                        .trim_matches('"');
                    let rule = match pkg {
                        "os" | "io/fs" | "syscall" => Some("filesystem_io"),
                        "net" | "net/http" => Some("network_io"),
                        "os/exec" => Some("process_io"),
                        "math/rand" | "math/rand/v2" | "crypto/rand" => {
                            Some("non_deterministic_rng")
                        }
                        "sync" | "sync/atomic" => Some("concurrency_io"),
                        _ => None,
                    };
                    if let Some(r) = rule {
                        out.push(ScanPurityViolation {
                            file: file.to_string(),
                            line,
                            language: Language::Go,
                            rule: r.to_string(),
                            token: pkg.to_string(),
                        });
                    }
                } else if kind == "selector_expression" {
                    let rule = match text {
                        "time.Now" => Some("wall_clock"),
                        "time.Sleep" | "time.After" | "time.NewTimer" | "time.NewTicker" => {
                            Some("timer_io")
                        }
                        "fmt.Print" | "fmt.Println" | "fmt.Printf" => Some("stdio_io"),
                        _ => None,
                    };
                    if let Some(r) = rule {
                        out.push(ScanPurityViolation {
                            file: file.to_string(),
                            line,
                            language: Language::Go,
                            rule: r.to_string(),
                            token: text.to_string(),
                        });
                    }
                }
            }
            Language::Java => {
                if kind == "import_declaration" {
                    let cleaned = text
                        .trim()
                        .trim_start_matches("import")
                        .trim_start_matches("static")
                        .trim()
                        .trim_end_matches(';');
                    let rule = if cleaned.starts_with("java.io.File")
                        || cleaned.starts_with("java.nio.file.")
                    {
                        Some("filesystem_io")
                    } else if cleaned.starts_with("java.net.") {
                        Some("network_io")
                    } else if cleaned.starts_with("java.util.Random")
                        || cleaned.starts_with("java.security.SecureRandom")
                    {
                        Some("non_deterministic_rng")
                    } else if cleaned.starts_with("java.util.concurrent.") {
                        Some("concurrency_io")
                    } else {
                        None
                    };
                    if let Some(r) = rule {
                        out.push(ScanPurityViolation {
                            file: file.to_string(),
                            line,
                            language: Language::Java,
                            rule: r.to_string(),
                            token: cleaned.to_string(),
                        });
                    }
                } else if kind == "method_invocation" {
                    let head = text.split('(').next().unwrap_or("").trim();
                    let rule = match head {
                        "System.currentTimeMillis"
                        | "System.nanoTime"
                        | "Instant.now"
                        | "LocalDateTime.now"
                        | "ZonedDateTime.now" => Some("wall_clock"),
                        "Math.random" => Some("non_deterministic_rng"),
                        "Thread.sleep" => Some("timer_io"),
                        "System.getenv" => Some("os_env"),
                        "System.out.print"
                        | "System.out.println"
                        | "System.err.print"
                        | "System.err.println" => Some("stdio_io"),
                        _ => None,
                    };
                    if let Some(r) = rule {
                        out.push(ScanPurityViolation {
                            file: file.to_string(),
                            line,
                            language: Language::Java,
                            rule: r.to_string(),
                            token: head.to_string(),
                        });
                    }
                }
            }
            _ => {}
        }

        if cursor.goto_first_child() {
            walk_tree_sitter(file, src, lang, cursor, out);
            cursor.goto_parent();
        }
        if !cursor.goto_next_sibling() {
            break;
        }
    }
}
