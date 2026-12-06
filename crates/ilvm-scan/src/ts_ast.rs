use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    Argument, AssignmentTarget, Class, ClassElement, Declaration, ExportDefaultDeclarationKind,
    Expression, MemberExpression, PropertyKey, SimpleAssignmentTarget, Statement, TSType,
};
use oxc_parser::Parser;
use oxc_span::{GetSpan, SourceType};

use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, Language, MethodFieldSummary, Severity,
    TypeStateMatrix, is_constructor_name, is_dto_or_config_name, is_teardown_method_name,
    is_telemetry_or_cache_field,
};

/// Pure, zero-I/O TypeScript / JavaScript AST + intra-procedural CFG analyzer powered by `oxc_parser`.
pub fn scan_ts_file(file: &str, src: &str, report: &mut AstScanReport) {
    report.files_scanned += 1;
    report.ts_files += 1;

    let allocator = Allocator::default();
    let source_type = SourceType::from_path(Path::new(file)).unwrap_or_else(|_| SourceType::ts());
    let ret = Parser::new(&allocator, src, source_type).parse();

    if !ret.diagnostics.is_empty() && ret.program.body.is_empty() {
        report.parse_errors.push(format!(
            "{file}: oxc_parser failed with {} diagnostic(s)",
            ret.diagnostics.len()
        ));
        return;
    }

    let line_index = LineIndex::new(src);
    let mut classes: Vec<&Class<'_>> = Vec::new();
    collect_classes(&ret.program.body, &mut classes);

    for class in classes {
        analyze_ts_class(file, src, &line_index, class, report);
    }
}

struct LineIndex {
    line_starts: Vec<u32>,
}

impl LineIndex {
    fn new(src: &str) -> Self {
        let mut starts = vec![0u32];
        for (idx, b) in src.bytes().enumerate() {
            if b == b'\n' {
                starts.push((idx + 1) as u32);
            }
        }
        Self {
            line_starts: starts,
        }
    }

    fn line_of(&self, offset: u32) -> usize {
        match self.line_starts.binary_search(&offset) {
            Ok(i) => i + 1,
            Err(i) => i.max(1),
        }
    }
}

fn collect_classes<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<&'a Class<'a>>) {
    for stmt in stmts {
        match stmt {
            Statement::ClassDeclaration(c) => out.push(c),
            Statement::ExportDeclaration(exp) => {
                if let Declaration::ClassDeclaration(c) = &exp.declaration {
                    out.push(c);
                }
            }
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::ClassDeclaration(c) = &exp.declaration {
                    out.push(c);
                }
            }
            _ => {}
        }
    }
}

fn analyze_ts_class(
    file: &str,
    src: &str,
    lines: &LineIndex,
    class: &Class<'_>,
    report: &mut AstScanReport,
) {
    let Some(id) = &class.id else {
        return;
    };
    let class_name = id.name.as_str().to_string();
    if is_dto_or_config_name(&class_name) {
        return;
    }
    let class_line = lines.line_of(class.span.start);

    // 1. Collect declared state properties on the class
    let mut field_defs: BTreeMap<String, (String, &'static str)> = BTreeMap::new();
    for elem in &class.body.body {
        if let ClassElement::PropertyDefinition(prop) = elem
            && let Some(prop_name) = property_key_name(&prop.key)
        {
            let ty_str = prop
                .type_annotation
                .as_ref()
                .map(|ann| summarize_ts_type(&ann.type_annotation, src))
                .unwrap_or_else(|| {
                    prop.value
                        .as_ref()
                        .map(infer_ts_expr_type)
                        .unwrap_or_else(|| "unknown".to_string())
                });
            if let Some(kind) = classify_ts_field(&prop_name, &ty_str) {
                field_defs.insert(prop_name, (ty_str, kind));
            }
        }
    }

    // 2. Also pick up `this._foo = ...` fields initialized in constructor (handles plain JS / untyped TS)
    for elem in &class.body.body {
        if let ClassElement::MethodDefinition(md) = elem
            && property_key_name(&md.key).as_deref() == Some("constructor")
            && let Some(body) = &md.value.body
        {
            for stmt in &body.statements {
                if let Statement::ExpressionStatement(es) = stmt
                    && let Expression::AssignmentExpression(ae) = &es.expression
                    && let Some(prop_name) = extract_this_assign_prop(&ae.left)
                    && !field_defs.contains_key(&prop_name)
                {
                    let ty_str = infer_ts_expr_type(&ae.right);
                    if let Some(kind) = classify_ts_field(&prop_name, &ty_str) {
                        field_defs.insert(prop_name, (ty_str, kind));
                    }
                }
            }
        }
    }

    if field_defs.is_empty() {
        return;
    }

    let known_fields: BTreeMap<String, &'static str> = field_defs
        .iter()
        .map(|(k, (_, kind))| (k.clone(), *kind))
        .collect();

    let mut field_tracks: BTreeMap<String, AstStateField> = field_defs
        .iter()
        .map(|(name, (ty, kind))| {
            (
                name.clone(),
                AstStateField {
                    name: name.clone(),
                    ty: ty.clone(),
                    kind: (*kind).to_string(),
                    populated_in: BTreeSet::new(),
                    cleared_in: BTreeSet::new(),
                    read_in: BTreeSet::new(),
                },
            )
        })
        .collect();

    let mut methods: Vec<MethodFieldSummary> = Vec::new();
    let mut armed_local_timers_in: BTreeSet<String> = BTreeSet::new();
    let mut cleared_timers_anywhere = false;

    // 3. Analyze every method with intra-procedural CFG
    for elem in &class.body.body {
        let ClassElement::MethodDefinition(md) = elem else {
            continue;
        };
        let Some(mname) = property_key_name(&md.key) else {
            continue;
        };
        let Some(body) = &md.value.body else {
            continue;
        };
        let mline = lines.line_of(md.span.start);
        let is_async = md.value.r#async;
        let is_ctor = is_constructor_name(&mname);
        let is_teardown = is_teardown_method_name(&mname);

        let mut cfg = TsMethodCfg::new(&known_fields, lines);
        cfg.analyze_stmts(&body.statements, false);

        if cfg.armed_timer {
            armed_local_timers_in.insert(mname.clone());
        }
        if cfg.cleared_timer {
            cleared_timers_anywhere = true;
        }

        for f in &cfg.populates {
            if let Some(sf) = field_tracks.get_mut(f)
                && !is_ctor
            {
                sf.populated_in.insert(mname.clone());
            }
        }
        for f in &cfg.clears {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.cleared_in.insert(mname.clone());
            }
        }
        for f in &cfg.reads {
            if let Some(sf) = field_tracks.get_mut(f) {
                sf.read_in.insert(mname.clone());
            }
        }

        methods.push(MethodFieldSummary {
            method_name: mname.clone(),
            line: mline,
            is_async,
            is_constructor: is_ctor,
            is_teardown,
            reads: cfg.reads.clone(),
            populates: cfg.populates.clone(),
            clears: cfg.clears.clone(),
            await_points: cfg.await_points,
            early_exits: cfg.early_exits,
        });

        // Pass C: Early throw state tear outside try/finally
        if !cfg.early_throw_torn_fields.is_empty() && !is_ctor {
            let fields: Vec<String> = cfg.early_throw_torn_fields.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::EarlyReturnStateTear,
                patterns: Vec::new(),
                language: Language::TypeScript,
                file: file.to_string(),
                line: cfg.first_throw_line.unwrap_or(mline),
                type_name: class_name.clone(),
                method_name: Some(mname.clone()),
                fields: fields.clone(),
                summary: format!(
                    "`{class_name}.{mname}()` mutates [{}] before an unguarded `throw` without `try/finally` rollback",
                    fields.join(", ")
                ),
                fix_hint: "Wrap state mutation + fallible operations in `try { ... } finally { ... }` or defer state commit until after validation/I/O succeeds.".to_string(),
            });
        }

        // Pass D: Async `await` cancel-safety CFG hazard
        if is_async && !cfg.await_cancel_torn_fields.is_empty() {
            let fields: Vec<String> = cfg.await_cancel_torn_fields.iter().cloned().collect();
            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::AsyncAwaitCancelUnsafe,
                patterns: Vec::new(),
                language: Language::TypeScript,
                file: file.to_string(),
                line: cfg.first_await_hazard_line.unwrap_or(mline),
                type_name: class_name.clone(),
                method_name: Some(mname.clone()),
                fields: fields.clone(),
                summary: format!(
                    "async `{class_name}.{mname}()` mutates [{}] before `await` and clears/restores after `await` without `try/finally` — rejection or abort leaves torn/leaked state",
                    fields.join(", ")
                ),
                fix_hint: "Move cleanup into a `finally` block or model pending in-flight state explicitly with idempotent cancellation.".to_string(),
            });
        }
    }

    // 4. Emit Pass A (Implicit Multi-Flag Class State Machine) & Pass B (Asymmetric Cleanup)
    let relevant_fields: Vec<AstStateField> = field_tracks
        .values()
        .filter(|sf| sf.is_mutated() || is_ts_lifecycle_name(&sf.name))
        .cloned()
        .collect();
    let mutated_fields: Vec<&AstStateField> =
        relevant_fields.iter().filter(|f| f.is_mutated()).collect();
    let has_teardown = methods.iter().any(|m| m.is_teardown);

    if mutated_fields.len() >= 2 {
        let bits = mutated_fields.len().max(relevant_fields.len()).min(30) as u32;
        let combo_states = 1u64 << bits;
        let field_names: Vec<String> = relevant_fields
            .iter()
            .map(|f| format!("{}:{}", f.name, f.kind))
            .collect();

        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::ImplicitFsm,
            patterns: vec!["multi_flag".to_string()],
            language: Language::TypeScript,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: None,
            fields: field_names.clone(),
            summary: format!(
                "class `{class_name}` [multi_flag]: ~{combo_states} implicit states across {} mutated fields [{}]",
                mutated_fields.len(),
                field_names.join(", ")
            ),
            fix_hint: format!(
                "Extract lifecycle flags/maps/timers into an explicit discriminated-union FSM (run `ilvm fsm-scan --scaffold {class_name}`)."
            ),
        });

        report.matrices.push(TypeStateMatrix {
            file: file.to_string(),
            line: class_line,
            language: Language::TypeScript,
            type_name: class_name.clone(),
            suppressed_clippy_bools: false,
            has_teardown_method: has_teardown,
            state_fields: relevant_fields.clone(),
            methods: methods.clone(),
            combo_states,
        });
    }

    // Pass B: Asymmetric Init/Teardown Cleanup
    let teardown_methods: Vec<&MethodFieldSummary> =
        methods.iter().filter(|m| m.is_teardown).collect();
    if !teardown_methods.is_empty() {
        let mut cleared_in_teardown: BTreeSet<String> = BTreeSet::new();
        for tm in &teardown_methods {
            cleared_in_teardown.extend(tm.clears.iter().cloned());
        }
        let populated_resources: Vec<String> = relevant_fields
            .iter()
            .filter(|f| {
                matches!(f.kind.as_str(), "collection" | "timer" | "handle" | "option")
                    && !f.populated_in.is_empty()
            })
            .map(|f| f.name.clone())
            .collect();

        if !populated_resources.is_empty() {
            let uncleaned: Vec<String> = populated_resources
                .into_iter()
                .filter(|name| !cleared_in_teardown.contains(name))
                .collect();
            if !uncleaned.is_empty() {
                let td_names: Vec<&str> = teardown_methods
                    .iter()
                    .map(|m| m.method_name.as_str())
                    .collect();
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::AsymmetricCleanup,
                    patterns: Vec::new(),
                    language: Language::TypeScript,
                    file: file.to_string(),
                    line: class_line,
                    type_name: class_name.clone(),
                    method_name: Some(td_names.join(",")),
                    fields: uncleaned.clone(),
                    summary: format!(
                        "class `{class_name}` teardown [{}] does not clear populated resource(s)/map(s)/timer(s) [{}]",
                        td_names.join(", "),
                        uncleaned.join(", ")
                    ),
                    fix_hint: "Clear all Maps/Sets, abort AbortControllers, and clearInterval/clearTimeout in close()/cleanup().".to_string(),
                });
            }
        }
    } else if !armed_local_timers_in.is_empty() && !cleared_timers_anywhere {
        let armed_in: Vec<String> = armed_local_timers_in.into_iter().collect();
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::AsymmetricCleanup,
            patterns: Vec::new(),
            language: Language::TypeScript,
            file: file.to_string(),
            line: class_line,
            type_name: class_name.clone(),
            method_name: Some(armed_in.join(",")),
            fields: vec!["timer".to_string()],
            summary: format!(
                "class `{class_name}` arms `setInterval`/`setTimeout` in [{}] without any `clearInterval`/`clearTimeout` cleanup",
                armed_in.join(", ")
            ),
            fix_hint: "Store timer handles per-stream/session and guarantee `clearInterval`/`clearTimeout` on close and error paths.".to_string(),
        });
    }
}

struct TsMethodCfg<'a> {
    known_fields: &'a BTreeMap<String, &'static str>,
    lines: &'a LineIndex,
    reads: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    await_points: usize,
    early_exits: usize,
    armed_timer: bool,
    cleared_timer: bool,

    currently_mutated: BTreeSet<String>,
    mutated_before_await: BTreeSet<String>,
    early_throw_torn_fields: BTreeSet<String>,
    first_throw_line: Option<usize>,
    await_cancel_torn_fields: BTreeSet<String>,
    first_await_hazard_line: Option<usize>,
}

impl<'a> TsMethodCfg<'a> {
    fn new(known_fields: &'a BTreeMap<String, &'static str>, lines: &'a LineIndex) -> Self {
        Self {
            known_fields,
            lines,
            reads: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            await_points: 0,
            early_exits: 0,
            armed_timer: false,
            cleared_timer: false,
            currently_mutated: BTreeSet::new(),
            mutated_before_await: BTreeSet::new(),
            early_throw_torn_fields: BTreeSet::new(),
            first_throw_line: None,
            await_cancel_torn_fields: BTreeSet::new(),
            first_await_hazard_line: None,
        }
    }

    fn analyze_stmts(&mut self, stmts: &[Statement<'_>], in_try_finally: bool) {
        for stmt in stmts {
            self.analyze_stmt(stmt, in_try_finally);
        }
    }

    fn analyze_stmt(&mut self, stmt: &Statement<'_>, in_try_finally: bool) {
        match stmt {
            Statement::BlockStatement(b) => self.analyze_stmts(&b.body, in_try_finally),
            Statement::ExpressionStatement(es) => self.analyze_expr(&es.expression, in_try_finally),
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let Some(init) = &decl.init {
                        self.analyze_expr(init, in_try_finally);
                    }
                }
            }
            Statement::ReturnStatement(ret) => {
                self.early_exits += 1;
                if let Some(arg) = &ret.argument {
                    self.analyze_expr(arg, in_try_finally);
                }
            }
            Statement::ThrowStatement(th) => {
                self.early_exits += 1;
                self.analyze_expr(&th.argument, in_try_finally);
                if !in_try_finally && !self.currently_mutated.is_empty() {
                    let line = self.lines.line_of(th.span.start);
                    for f in &self.currently_mutated {
                        self.early_throw_torn_fields.insert(f.clone());
                    }
                    if self.first_throw_line.is_none() {
                        self.first_throw_line = Some(line);
                    }
                }
            }
            Statement::IfStatement(ifs) => {
                self.analyze_expr(&ifs.test, in_try_finally);
                self.analyze_stmt(&ifs.consequent, in_try_finally);
                if let Some(alt) = &ifs.alternate {
                    self.analyze_stmt(alt, in_try_finally);
                }
            }
            Statement::TryStatement(ts) => {
                let has_finally = ts.finalizer.is_some();
                self.analyze_stmts(&ts.block.body, in_try_finally || has_finally);
                if let Some(handler) = &ts.handler {
                    self.analyze_stmts(&handler.body.body, in_try_finally || has_finally);
                }
                if let Some(fin) = &ts.finalizer {
                    self.analyze_stmts(&fin.body, true);
                }
            }
            Statement::ForStatement(fs) => {
                if let Some(test) = &fs.test {
                    self.analyze_expr(test, in_try_finally);
                }
                self.analyze_stmt(&fs.body, in_try_finally);
            }
            Statement::ForOfStatement(fo) => {
                self.analyze_expr(&fo.right, in_try_finally);
                self.analyze_stmt(&fo.body, in_try_finally);
            }
            Statement::ForInStatement(fi) => {
                self.analyze_expr(&fi.right, in_try_finally);
                self.analyze_stmt(&fi.body, in_try_finally);
            }
            Statement::WhileStatement(ws) => {
                self.analyze_expr(&ws.test, in_try_finally);
                self.analyze_stmt(&ws.body, in_try_finally);
            }
            Statement::SwitchStatement(sw) => {
                self.analyze_expr(&sw.discriminant, in_try_finally);
                for case in &sw.cases {
                    self.analyze_stmts(&case.consequent, in_try_finally);
                }
            }
            _ => {}
        }
    }

    fn analyze_expr(&mut self, expr: &Expression<'_>, in_try_finally: bool) {
        match expr {
            Expression::AssignmentExpression(ae) => {
                self.analyze_expr(&ae.right, in_try_finally);
                if let Some(prop) = extract_this_assign_prop(&ae.left) {
                    let line = self.lines.line_of(ae.span.start);
                    if expr_is_ts_clear(&ae.right) {
                        self.record_clear(&prop, line, in_try_finally);
                    } else {
                        self.record_populate(&prop);
                    }
                }
            }
            Expression::AwaitExpression(aw) => {
                self.analyze_expr(&aw.argument, in_try_finally);
                self.await_points += 1;
                if !in_try_finally && !self.currently_mutated.is_empty() {
                    let line = self.lines.line_of(aw.span.start);
                    for f in &self.currently_mutated {
                        self.mutated_before_await.insert(f.clone());
                    }
                    if self.first_await_hazard_line.is_none() {
                        self.first_await_hazard_line = Some(line);
                    }
                }
            }
            Expression::CallExpression(call) => {
                // Check global `setInterval` / `setTimeout` / `clearInterval` / `clearTimeout`
                if let Expression::Identifier(id) = &call.callee {
                    let name = id.name.as_str();
                    let line = self.lines.line_of(call.span.start);
                    if matches!(name, "setInterval" | "setTimeout") {
                        self.armed_timer = true;
                    } else if matches!(name, "clearInterval" | "clearTimeout") {
                        self.cleared_timer = true;
                        for arg in &call.arguments {
                            if let Some(expr_arg) = arg.as_expression()
                                && let Some(prop) = extract_this_prop(expr_arg)
                            {
                                self.record_clear(&prop, line, in_try_finally);
                            }
                        }
                    }
                }

                // Check `this.<field>.<method>(...)` (e.g. Map.set / Map.delete / Map.clear / AbortController.abort)
                if let Some((obj, method)) = extract_member_call(&call.callee) {
                    let line = self.lines.line_of(call.span.start);
                    if let Some(prop) = extract_this_prop(obj) {
                        for arg in &call.arguments {
                            self.analyze_arg(arg, in_try_finally);
                        }
                        match method.as_str() {
                            "set" | "add" | "push" | "unshift" => {
                                self.record_populate(&prop);
                                return;
                            }
                            "delete" | "clear" | "abort" | "close" | "cancel" | "dispose" => {
                                self.record_clear(&prop, line, in_try_finally);
                                return;
                            }
                            _ => {
                                self.record_read(&prop);
                            }
                        }
                    }
                }

                self.analyze_expr(&call.callee, in_try_finally);
                for arg in &call.arguments {
                    self.analyze_arg(arg, in_try_finally);
                }
            }
            Expression::ChainExpression(ch) => {
                // Optional chaining like `this._timer?.unref?.()` or `this._ctrl?.abort()`
                if let oxc_ast::ast::ChainElement::CallExpression(call) = &ch.expression {
                    let line = self.lines.line_of(call.span.start);
                    if let Some((obj, method)) = extract_member_call(&call.callee)
                        && let Some(prop) = extract_this_prop(obj)
                        && matches!(
                            method.as_str(),
                            "delete" | "clear" | "abort" | "close" | "cancel" | "dispose"
                        )
                    {
                        self.record_clear(&prop, line, in_try_finally);
                        return;
                    }
                    self.analyze_expr(&call.callee, in_try_finally);
                    for arg in &call.arguments {
                        self.analyze_arg(arg, in_try_finally);
                    }
                }
            }
            Expression::StaticMemberExpression(sm) => {
                if let Some(prop) = extract_this_prop(expr) {
                    self.record_read(&prop);
                } else {
                    self.analyze_expr(&sm.object, in_try_finally);
                }
            }
            Expression::LogicalExpression(le) => {
                self.analyze_expr(&le.left, in_try_finally);
                self.analyze_expr(&le.right, in_try_finally);
            }
            Expression::BinaryExpression(be) => {
                self.analyze_expr(&be.left, in_try_finally);
                self.analyze_expr(&be.right, in_try_finally);
            }
            Expression::ConditionalExpression(ce) => {
                self.analyze_expr(&ce.test, in_try_finally);
                self.analyze_expr(&ce.consequent, in_try_finally);
                self.analyze_expr(&ce.alternate, in_try_finally);
            }
            Expression::UnaryExpression(ue) => self.analyze_expr(&ue.argument, in_try_finally),
            Expression::ParenthesizedExpression(pe) => {
                self.analyze_expr(&pe.expression, in_try_finally);
            }
            Expression::SequenceExpression(se) => {
                for e in &se.expressions {
                    self.analyze_expr(e, in_try_finally);
                }
            }
            Expression::NewExpression(ne) => {
                for arg in &ne.arguments {
                    self.analyze_arg(arg, in_try_finally);
                }
            }
            Expression::TSAsExpression(t) => self.analyze_expr(&t.expression, in_try_finally),
            Expression::TSNonNullExpression(t) => self.analyze_expr(&t.expression, in_try_finally),
            _ => {}
        }
    }

    fn analyze_arg(&mut self, arg: &Argument<'_>, in_try_finally: bool) {
        if let Some(e) = arg.as_expression() {
            self.analyze_expr(e, in_try_finally);
        }
    }

    fn record_populate(&mut self, field: &str) {
        if self.known_fields.contains_key(field) {
            self.populates.insert(field.to_string());
            self.currently_mutated.insert(field.to_string());
        }
    }

    fn record_clear(&mut self, field: &str, line: usize, in_try_finally: bool) {
        if self.known_fields.contains_key(field) {
            self.clears.insert(field.to_string());
            self.currently_mutated.remove(field);
            if !in_try_finally && self.mutated_before_await.contains(field) {
                self.await_cancel_torn_fields.insert(field.to_string());
                if self.first_await_hazard_line.is_none() {
                    self.first_await_hazard_line = Some(line);
                }
            }
        }
    }

    fn record_read(&mut self, field: &str) {
        if self.known_fields.contains_key(field) {
            self.reads.insert(field.to_string());
        }
    }
}

fn property_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::PrivateIdentifier(id) => Some(format!("#{}", id.name.as_str())),
        _ => None,
    }
}

fn extract_this_assign_prop(target: &AssignmentTarget<'_>) -> Option<String> {
    match target {
        AssignmentTarget::StaticMemberExpression(sm) => {
            if matches!(sm.object, Expression::ThisExpression(_)) {
                Some(sm.property.name.as_str().to_string())
            } else {
                None
            }
        }
        AssignmentTarget::PrivateFieldExpression(pf) => {
            if matches!(pf.object, Expression::ThisExpression(_)) {
                Some(format!("#{}", pf.field.name.as_str()))
            } else {
                None
            }
        }
        AssignmentTarget::TSAsExpression(t) => match &t.expression {
            Expression::StaticMemberExpression(sm)
                if matches!(sm.object, Expression::ThisExpression(_)) =>
            {
                Some(sm.property.name.as_str().to_string())
            }
            _ => None,
        },
        _ => None,
    }
}

fn extract_this_prop(expr: &Expression<'_>) -> Option<String> {
    match expr {
        Expression::StaticMemberExpression(sm)
            if matches!(sm.object, Expression::ThisExpression(_)) =>
        {
            Some(sm.property.name.as_str().to_string())
        }
        Expression::PrivateFieldExpression(pf)
            if matches!(pf.object, Expression::ThisExpression(_)) =>
        {
            Some(format!("#{}", pf.field.name.as_str()))
        }
        Expression::TSNonNullExpression(t) => extract_this_prop(&t.expression),
        Expression::ParenthesizedExpression(p) => extract_this_prop(&p.expression),
        _ => None,
    }
}

fn extract_member_call<'a>(callee: &'a Expression<'a>) -> Option<(&'a Expression<'a>, String)> {
    match callee {
        Expression::StaticMemberExpression(sm) => {
            Some((&sm.object, sm.property.name.as_str().to_string()))
        }
        Expression::ChainExpression(ch) => match &ch.expression {
            oxc_ast::ast::ChainElement::StaticMemberExpression(sm) => {
                Some((&sm.object, sm.property.name.as_str().to_string()))
            }
            _ => None,
        },
        _ => None,
    }
}

fn expr_is_ts_clear(expr: &Expression<'_>) -> bool {
    match expr {
        Expression::BooleanLiteral(b) => !b.value,
        Expression::NullLiteral(_) => true,
        Expression::Identifier(id) => id.name.as_str() == "undefined",
        _ => false,
    }
}

fn summarize_ts_type(ty: &TSType<'_>, src: &str) -> String {
    let sp = ty.span();
    let start = sp.start as usize;
    let end = (sp.end as usize).min(src.len());
    if start < end {
        src[start..end]
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" ")
    } else {
        "unknown".to_string()
    }
}

fn infer_ts_expr_type(expr: &Expression<'_>) -> String {
    match expr {
        Expression::BooleanLiteral(_) => "boolean".to_string(),
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = &ne.callee {
                id.name.as_str().to_string()
            } else {
                "object".to_string()
            }
        }
        Expression::NullLiteral(_) => "null".to_string(),
        Expression::Identifier(id) if id.name.as_str() == "undefined" => "undefined".to_string(),
        _ => "unknown".to_string(),
    }
}

fn classify_ts_field(name: &str, ty: &str) -> Option<&'static str> {
    if is_telemetry_or_cache_field(name) {
        return None;
    }
    let lower_name = name.to_ascii_lowercase();
    let lower_ty = ty.to_ascii_lowercase();

    // Ignore pure callback function fields and numeric config/duration fields
    if lower_ty.contains("=>")
        || lower_ty == "number"
        || lower_ty == "number | undefined"
        || lower_name.ends_with("ms")
        || lower_name.starts_with("on")
        || lower_name.starts_with("_on")
    {
        return None;
    }

    if lower_ty == "boolean" {
        return Some("bool");
    }
    if (lower_ty.contains("setinterval")
        || lower_ty.contains("settimeout")
        || lower_ty.contains("timer")
        || lower_ty.contains("timeout")
        || lower_name.contains("timer")
        || lower_name.contains("keepalive")
        || lower_name.contains("keep_alive"))
        && !lower_name.ends_with("interval")
    {
        return Some("timer");
    }
    if lower_ty.starts_with("map<")
        || lower_ty == "map"
        || lower_ty.starts_with("set<")
        || lower_ty == "set"
    {
        return Some("collection");
    }
    if lower_ty.contains("abortcontroller")
        || lower_ty.contains("websocket")
        || lower_ty.contains("eventsource")
        || lower_ty.contains("stream")
        || lower_ty.contains("socket")
        || lower_ty.contains("childprocess")
        || lower_ty.contains("transport")
    {
        return Some("handle");
    }
    if (lower_ty.contains("undefined") || lower_ty.contains("null"))
        && !lower_ty.starts_with("string |")
        && !lower_ty.starts_with("number |")
        && is_ts_lifecycle_name(name)
    {
        return Some("option");
    }
    if is_ts_lifecycle_name(name) && lower_ty == "unknown" {
        return Some("bool");
    }
    None
}

fn is_ts_lifecycle_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    const HINTS: &[&str] = &[
        "started",
        "initialized",
        "closed",
        "closing",
        "connected",
        "connecting",
        "reconnecting",
        "draining",
        "pending",
        "inflight",
        "in_flight",
        "aborted",
        "cancelled",
        "canceled",
        "paused",
        "stopped",
        "stopping",
        "active",
        "disposed",
        "destroyed",
        "sessionid",
        "session_id",
        "hashandled",
        "has_handled",
        "abortcontroller",
        "mapping",
        "timer",
        "keepalive",
    ];
    HINTS.iter().any(|h| lower.contains(h))
}

// Keep `MemberExpression` and `SimpleAssignmentTarget` silence-free if not needed directly
#[allow(dead_code)]
fn _keep_imports(_: Option<&MemberExpression<'_>>, _: Option<&SimpleAssignmentTarget<'_>>) {}
