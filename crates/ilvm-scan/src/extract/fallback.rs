use std::collections::{BTreeMap, BTreeSet};

use oxc_allocator::Allocator;
use oxc_ast::ast::{ClassElement, Expression, Statement};
use oxc_parser::Parser;
use oxc_span::SourceType;
use rustpython_parser::ast::{self as py, Expr as PyExpr, Stmt as PyStmt};
use rustpython_parser::{Mode, parse as py_parse};
use syn::Item;

use crate::go_ast::classify_go_field_type;
use crate::go_parser::parse_go_file;
use crate::java_ast::classify_java_field_type;
use crate::java_parser::parse_java_file;
use crate::model::{AstStateField, Language, ScanOptions, TypeStateMatrix};
use crate::ts_ast::{extract_react_state_object_entries, is_react_component_class};
use crate::ts_closure::{
    collect_closure_slots, collect_top_level_units, collect_ts_enums_from_program,
};
use super::ir_render::byte_offset_to_line;
use super::py_extract::py_expr_self_attr;
use super::ts_extract::{ts_assign_target_this_prop, ts_prop_key_name};

// ---------------------------------------------------------------------------
// Rust AST -> Abstract FSM Extractor (`syn`)
// ---------------------------------------------------------------------------

pub(super) fn find_fallback_type_matrix(
    all_files: &[(&str, &str)],
    target_type: &str,
    options: ScanOptions,
) -> Option<TypeStateMatrix> {
    for &(path, src) in all_files {
        if !src.contains(target_type) {
            continue;
        }
        if path.ends_with(".rs") {
            let Ok(file) = syn::parse_file(src) else {
                continue;
            };
            for item in &file.items {
                if let Item::Struct(st) = item
                    && st.ident == target_type
                {
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: st.ident.span().start().line,
                        language: Language::Rust,
                        type_name: target_type.to_string(),
                        suppressed_clippy_bools: false,
                        has_teardown_method: false,
                        state_fields: Vec::new(),
                        methods: Vec::new(),
                        combo_states: 1,
                    });
                }
            }
        } else if path.ends_with(".ts")
            || path.ends_with(".tsx")
            || path.ends_with(".mts")
            || path.ends_with(".cts")
            || path.ends_with(".js")
            || path.ends_with(".jsx")
            || path.ends_with(".mjs")
            || path.ends_with(".cjs")
        {
            let alloc = Allocator::default();
            let st = SourceType::from_path(path).unwrap_or_else(|_| SourceType::ts());
            let parsed = Parser::new(&alloc, src, st).parse();
            for stmt in &parsed.program.body {
                let cls_opt = match stmt {
                    Statement::ClassDeclaration(c) => Some(c.as_ref()),
                    Statement::ExportDeclaration(e) => match &e.declaration {
                        oxc_ast::ast::Declaration::ClassDeclaration(c) => Some(c.as_ref()),
                        _ => None,
                    },
                    Statement::ExportDefaultDeclaration(e) => match &e.declaration {
                        oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                            Some(c.as_ref())
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(cls) = cls_opt
                    && cls.id.as_ref().is_some_and(|i| i.name.as_str() == target_type)
                {
                    let is_react_component =
                        options.v06_frontend_lifecycle_enabled() && is_react_component_class(cls);
                    let mut fields_map: BTreeMap<String, &'static str> = BTreeMap::new();
                    for elem in &cls.body.body {
                        if let ClassElement::PropertyDefinition(pd) = elem
                            && let Some(pname) = ts_prop_key_name(&pd.key)
                        {
                            if is_react_component
                                && pname == "state"
                                && let Some(val) = &pd.value
                            {
                                for (k, vexpr) in extract_react_state_object_entries(val) {
                                    fields_map
                                        .entry(k)
                                        .or_insert_with(|| infer_ts_expr_field_kind(vexpr));
                                }
                                continue;
                            }
                            let kind = pd
                                .value
                                .as_ref()
                                .map(infer_ts_expr_field_kind)
                                .unwrap_or("bool");
                            fields_map.insert(pname, kind);
                        } else if let ClassElement::MethodDefinition(md) = elem
                            && let Some(body) = &md.value.body
                        {
                            for s in &body.statements {
                                if let Statement::ExpressionStatement(es) = s
                                    && let Expression::AssignmentExpression(ae) = &es.expression
                                    && let Some(pname) = ts_assign_target_this_prop(&ae.left)
                                {
                                    if is_react_component && pname == "state" {
                                        for (k, vexpr) in
                                            extract_react_state_object_entries(&ae.right)
                                        {
                                            fields_map
                                                .entry(k)
                                                .or_insert_with(|| infer_ts_expr_field_kind(vexpr));
                                        }
                                        continue;
                                    }
                                    fields_map
                                        .entry(pname)
                                        .or_insert_with(|| infer_ts_expr_field_kind(&ae.right));
                                }
                            }
                        }
                    }
                    let state_fields = fields_map
                        .into_iter()
                        .map(|(name, kind)| {
                            let mut f = AstStateField {
                                name,
                                ty: kind.to_string(),
                                kind: kind.to_string(),
                                populated_in: BTreeSet::new(),
                                cleared_in: BTreeSet::new(),
                                read_in: BTreeSet::new(),
                                guarded_in: BTreeSet::new(),
                            };
                            f.populated_in.insert("<ast>".to_string());
                            f.guarded_in.insert("<ast>".to_string());
                            f
                        })
                        .collect();
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: byte_offset_to_line(src, cls.span.start as usize),
                        language: Language::TypeScript,
                        type_name: target_type.to_string(),
                        suppressed_clippy_bools: false,
                        has_teardown_method: false,
                        state_fields,
                        methods: Vec::new(),
                        combo_states: 1,
                    });
                }
            }
            // Also support top-level closure / Hooks / Vue composable StateUnits when `--type <fn>` is passed.
            let mut units = Vec::new();
            collect_top_level_units(&parsed.program.body, &mut units);
            if let Some(unit) = units.into_iter().find(|u| u.name == target_type) {
                let ts_enums = collect_ts_enums_from_program(&parsed.program.body);
                let slots = collect_closure_slots(unit.stmts, src, &ts_enums, true);
                let state_fields = slots
                    .into_values()
                    .map(|s| {
                        let mut f = AstStateField {
                            name: s.name,
                            ty: s.ty,
                            kind: s.kind.to_string(),
                            populated_in: BTreeSet::new(),
                            cleared_in: BTreeSet::new(),
                            read_in: BTreeSet::new(),
                            guarded_in: BTreeSet::new(),
                        };
                        f.populated_in.insert("<ast>".to_string());
                        f.guarded_in.insert("<ast>".to_string());
                        f
                    })
                    .collect();
                return Some(TypeStateMatrix {
                    file: path.to_string(),
                    line: byte_offset_to_line(src, unit.start_offset as usize),
                    language: Language::TypeScript,
                    type_name: target_type.to_string(),
                    suppressed_clippy_bools: false,
                    has_teardown_method: false,
                    state_fields,
                    methods: Vec::new(),
                    combo_states: 1,
                });
            }
        } else if path.ends_with(".py") {
            let Ok(py::Mod::Module(module)) = py_parse(src, Mode::Module, path) else {
                continue;
            };
            for st in &module.body {
                if let PyStmt::ClassDef(cls) = st
                    && cls.name.as_str() == target_type
                {
                    let mut fields_map: BTreeMap<String, &'static str> = BTreeMap::new();
                    collect_py_class_attr_kinds(&cls.body, &mut fields_map);
                    let state_fields = fields_map
                        .into_iter()
                        .map(|(name, kind)| {
                            let mut f = AstStateField {
                                name,
                                ty: kind.to_string(),
                                kind: kind.to_string(),
                                populated_in: BTreeSet::new(),
                                cleared_in: BTreeSet::new(),
                                read_in: BTreeSet::new(),
                                guarded_in: BTreeSet::new(),
                            };
                            f.populated_in.insert("<ast>".to_string());
                            f.guarded_in.insert("<ast>".to_string());
                            f
                        })
                        .collect();
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: byte_offset_to_line(src, cls.range.start().to_usize()),
                        language: Language::Python,
                        type_name: target_type.to_string(),
                        suppressed_clippy_bools: false,
                        has_teardown_method: false,
                        state_fields,
                        methods: Vec::new(),
                        combo_states: 1,
                    });
                }
            }
        } else if path.ends_with(".go") {
            let Ok(gf) = parse_go_file(src) else {
                continue;
            };
            for st in &gf.structs {
                if st.name == target_type {
                    let mut state_fields = Vec::new();
                    for f in &st.fields {
                        if let Some(ref fname) = f.name
                            && let Some(kind) = classify_go_field_type(
                                &f.ty,
                                &gf.enums,
                                options.v06_go_java_precision_enabled(),
                            )
                        {
                            let mut sf = AstStateField {
                                name: fname.clone(),
                                ty: f.ty.clone(),
                                kind: kind.to_string(),
                                populated_in: BTreeSet::new(),
                                cleared_in: BTreeSet::new(),
                                read_in: BTreeSet::new(),
                                guarded_in: BTreeSet::new(),
                            };
                            sf.populated_in.insert("<ast>".to_string());
                            sf.guarded_in.insert("<ast>".to_string());
                            state_fields.push(sf);
                        }
                    }
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: st.line,
                        language: Language::Go,
                        type_name: target_type.to_string(),
                        suppressed_clippy_bools: false,
                        has_teardown_method: false,
                        state_fields,
                        methods: Vec::new(),
                        combo_states: 1,
                    });
                }
            }
        } else if path.ends_with(".java") {
            let Ok(jf) = parse_java_file(src) else {
                continue;
            };
            for cls in &jf.classes {
                if cls.name == target_type {
                    let mut state_fields = Vec::new();
                    for f in &cls.fields {
                        if f.is_static {
                            continue;
                        }
                        if let Some(kind) = classify_java_field_type(
                            &f.ty,
                            f.init.as_ref(),
                            &jf.enums,
                            &cls.nested_enums,
                            &jf.enums,
                            options.v06_go_java_precision_enabled(),
                        ) {
                            let mut sf = AstStateField {
                                name: f.name.clone(),
                                ty: f.ty.clone(),
                                kind: kind.to_string(),
                                populated_in: BTreeSet::new(),
                                cleared_in: BTreeSet::new(),
                                read_in: BTreeSet::new(),
                                guarded_in: BTreeSet::new(),
                            };
                            sf.populated_in.insert("<ast>".to_string());
                            sf.guarded_in.insert("<ast>".to_string());
                            state_fields.push(sf);
                        }
                    }
                    return Some(TypeStateMatrix {
                        file: path.to_string(),
                        line: cls.line,
                        language: Language::Java,
                        type_name: target_type.to_string(),
                        suppressed_clippy_bools: false,
                        has_teardown_method: false,
                        state_fields,
                        methods: Vec::new(),
                        combo_states: 1,
                    });
                }
            }
        }
    }
    None
}

pub(super) fn infer_ts_expr_field_kind(expr: &Expression<'_>) -> &'static str {
    match expr {
        Expression::BooleanLiteral(_) => "bool",
        Expression::NullLiteral(_) => "option",
        Expression::Identifier(id) if id.name == "undefined" => "option",
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = &ne.callee
                && matches!(id.name.as_str(), "Map" | "Set" | "WeakMap" | "WeakSet" | "Array")
            {
                return "collection";
            }
            "option"
        }
        Expression::ArrayExpression(_) => "collection",
        _ => "option",
    }
}

pub(super) fn collect_py_class_attr_kinds(stmts: &[PyStmt], out: &mut BTreeMap<String, &'static str>) {
    for st in stmts {
        match st {
            PyStmt::FunctionDef(f) => collect_py_class_attr_kinds(&f.body, out),
            PyStmt::AsyncFunctionDef(f) => collect_py_class_attr_kinds(&f.body, out),
            PyStmt::If(i) => {
                collect_py_class_attr_kinds(&i.body, out);
                collect_py_class_attr_kinds(&i.orelse, out);
            }
            PyStmt::Try(t) => {
                collect_py_class_attr_kinds(&t.body, out);
                for h in &t.handlers {
                    let py::ExceptHandler::ExceptHandler(eh) = h;
                    collect_py_class_attr_kinds(&eh.body, out);
                }
                collect_py_class_attr_kinds(&t.finalbody, out);
            }
            PyStmt::Assign(a) => {
                let kind = infer_py_expr_field_kind(&a.value);
                for t in &a.targets {
                    if let Some(fname) = py_expr_self_attr(t) {
                        out.entry(fname).or_insert(kind);
                    }
                }
            }
            PyStmt::AnnAssign(a) => {
                if let Some(val) = &a.value
                    && let Some(fname) = py_expr_self_attr(&a.target)
                {
                    out.entry(fname).or_insert(infer_py_expr_field_kind(val));
                }
            }
            _ => {}
        }
    }
}

pub(super) fn infer_py_expr_field_kind(expr: &PyExpr) -> &'static str {
    match expr {
        PyExpr::Constant(c) => match &c.value {
            py::Constant::Bool(_) => "bool",
            py::Constant::None => "option",
            _ => "option",
        },
        PyExpr::Dict(_) | PyExpr::List(_) | PyExpr::Set(_) => "collection",
        PyExpr::Call(c) => {
            if let PyExpr::Name(n) = &*c.func
                && matches!(n.id.as_str(), "dict" | "set" | "list" | "deque")
            {
                return "collection";
            }
            "option"
        }
        _ => "option",
    }
}

