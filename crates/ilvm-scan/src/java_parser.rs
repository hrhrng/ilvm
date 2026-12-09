//! Java AST adapter backed by the official `tree-sitter-java` grammar (`#![forbid(unsafe_code)]`).
//!
//! Lowers `tree-sitter-java` parse trees into clean, strongly-typed Java AST structures shared by
//! workspace CFG scanning (`java_ast.rs`) and SLAM-style `.ilvm` extraction (`extract.rs`).
//! Supports classes, abstract/final classes, records, enums, nested classes/enums, generics,
//! annotations, `try`/`catch`/`finally`, try-with-resources, `synchronized`, `assert`, `switch`
//! (classic & arrow), lambdas, and exact 1-based line numbers.

use std::collections::BTreeMap;

use tree_sitter::{Node, Parser};

#[derive(Debug, Clone, Default)]
pub struct JavaFile {
    pub package: String,
    pub imports: Vec<JavaImport>,
    pub classes: Vec<JavaClassDecl>,
    pub enums: BTreeMap<String, Vec<String>>,
}

#[derive(Debug, Clone)]
pub struct JavaImport {
    pub path: String,
    pub is_wildcard: bool,
    pub is_static: bool,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct JavaFieldDecl {
    pub name: String,
    pub ty: String,
    pub is_static: bool,
    pub is_final: bool,
    pub is_volatile: bool,
    pub init: Option<JavaExpr>,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct JavaParam {
    pub name: String,
    pub ty: String,
}

#[derive(Debug, Clone)]
pub struct JavaMethodDecl {
    pub name: String,
    pub line: usize,
    pub end_line: usize,
    pub is_constructor: bool,
    pub is_static: bool,
    pub is_synchronized: bool,
    pub is_public: bool,
    pub is_private: bool,
    pub return_type: String,
    pub params: Vec<JavaParam>,
    pub throws: Vec<String>,
    pub body: Vec<JavaStmt>,
}

#[derive(Debug, Clone)]
pub struct JavaClassDecl {
    pub name: String,
    pub line: usize,
    pub end_line: usize,
    pub is_record: bool,
    pub is_abstract: bool,
    pub superclass: Option<String>,
    pub interfaces: Vec<String>,
    pub fields: Vec<JavaFieldDecl>,
    pub methods: Vec<JavaMethodDecl>,
    pub nested_enums: BTreeMap<String, Vec<String>>,
}

#[derive(Debug, Clone)]
pub struct JavaCatchClause {
    pub line: usize,
    pub types: Vec<String>,
    pub var_name: String,
    pub body: Vec<JavaStmt>,
}

#[derive(Debug, Clone)]
pub struct JavaSwitchCase {
    pub line: usize,
    pub is_default: bool,
    pub labels: Vec<JavaExpr>,
    pub body: Vec<JavaStmt>,
}

#[derive(Debug, Clone)]
pub enum JavaStmt {
    Block {
        line: usize,
        stmts: Vec<JavaStmt>,
    },
    LocalVar {
        line: usize,
        ty: String,
        decls: Vec<(String, Option<JavaExpr>)>,
    },
    Expr {
        line: usize,
        expr: JavaExpr,
    },
    If {
        line: usize,
        cond: JavaExpr,
        then_body: Vec<JavaStmt>,
        else_body: Vec<JavaStmt>,
    },
    Loop {
        line: usize,
        cond: Option<JavaExpr>,
        body: Vec<JavaStmt>,
    },
    Switch {
        line: usize,
        selector: JavaExpr,
        cases: Vec<JavaSwitchCase>,
    },
    Try {
        line: usize,
        resources: Vec<JavaStmt>,
        body: Vec<JavaStmt>,
        catches: Vec<JavaCatchClause>,
        finally_body: Vec<JavaStmt>,
    },
    Synchronized {
        line: usize,
        lock: Option<JavaExpr>,
        body: Vec<JavaStmt>,
    },
    Return {
        line: usize,
        value: Option<JavaExpr>,
    },
    Throw {
        line: usize,
        expr: JavaExpr,
    },
    Assert {
        line: usize,
        cond: JavaExpr,
    },
    Branch {
        line: usize,
        kind: String,
    },
}

#[derive(Debug, Clone)]
pub enum JavaExpr {
    Ident {
        line: usize,
        name: String,
    },
    This {
        line: usize,
    },
    Super {
        line: usize,
    },
    Bool {
        line: usize,
        value: bool,
    },
    Int {
        line: usize,
        raw: String,
    },
    Float {
        line: usize,
        raw: String,
    },
    Str {
        line: usize,
        value: String,
    },
    Null {
        line: usize,
    },
    FieldAccess {
        line: usize,
        object: Box<JavaExpr>,
        field: String,
    },
    ArrayAccess {
        line: usize,
        array: Box<JavaExpr>,
        index: Box<JavaExpr>,
    },
    Call {
        line: usize,
        receiver: Option<Box<JavaExpr>>,
        method: String,
        args: Vec<JavaExpr>,
    },
    New {
        line: usize,
        ty: String,
        args: Vec<JavaExpr>,
    },
    Unary {
        line: usize,
        op: String,
        expr: Box<JavaExpr>,
    },
    Binary {
        line: usize,
        op: String,
        left: Box<JavaExpr>,
        right: Box<JavaExpr>,
    },
    Assign {
        line: usize,
        op: String,
        left: Box<JavaExpr>,
        right: Box<JavaExpr>,
    },
    Ternary {
        line: usize,
        cond: Box<JavaExpr>,
        then_expr: Box<JavaExpr>,
        else_expr: Box<JavaExpr>,
    },
    Cast {
        line: usize,
        ty: String,
        expr: Box<JavaExpr>,
    },
    InstanceOf {
        line: usize,
        expr: Box<JavaExpr>,
        ty: String,
    },
    Lambda {
        line: usize,
        body: Vec<JavaStmt>,
    },
}

impl JavaExpr {
    pub fn line(&self) -> usize {
        match self {
            Self::Ident { line, .. }
            | Self::This { line }
            | Self::Super { line }
            | Self::Bool { line, .. }
            | Self::Int { line, .. }
            | Self::Float { line, .. }
            | Self::Str { line, .. }
            | Self::Null { line }
            | Self::FieldAccess { line, .. }
            | Self::ArrayAccess { line, .. }
            | Self::Call { line, .. }
            | Self::New { line, .. }
            | Self::Unary { line, .. }
            | Self::Binary { line, .. }
            | Self::Assign { line, .. }
            | Self::Ternary { line, .. }
            | Self::Cast { line, .. }
            | Self::InstanceOf { line, .. }
            | Self::Lambda { line, .. } => *line,
        }
    }

    pub fn compact_text(&self) -> String {
        match self {
            Self::Ident { name, .. } => name.clone(),
            Self::This { .. } => "this".to_string(),
            Self::Super { .. } => "super".to_string(),
            Self::Bool { value, .. } => value.to_string(),
            Self::Int { raw, .. } | Self::Float { raw, .. } => raw.clone(),
            Self::Str { value, .. } => format!("{value:?}"),
            Self::Null { .. } => "null".to_string(),
            Self::FieldAccess { object, field, .. } => format!("{}.{field}", object.compact_text()),
            Self::ArrayAccess { array, index, .. } => {
                format!("{}[{}]", array.compact_text(), index.compact_text())
            }
            Self::Call {
                receiver,
                method,
                args,
                ..
            } => {
                let a: Vec<String> = args.iter().map(Self::compact_text).collect();
                match receiver {
                    Some(r) => format!("{}.{method}({})", r.compact_text(), a.join(",")),
                    None => format!("{method}({})", a.join(",")),
                }
            }
            Self::New { ty, args, .. } => {
                let a: Vec<String> = args.iter().map(Self::compact_text).collect();
                format!("new {ty}({})", a.join(","))
            }
            Self::Unary { op, expr, .. } => format!("{op}{}", expr.compact_text()),
            Self::Binary { op, left, right, .. } => {
                format!("({}{op}{})", left.compact_text(), right.compact_text())
            }
            Self::Assign { op, left, right, .. } => {
                format!("({}{op}{})", left.compact_text(), right.compact_text())
            }
            Self::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => format!(
                "({}?{}:{})",
                cond.compact_text(),
                then_expr.compact_text(),
                else_expr.compact_text()
            ),
            Self::Cast { ty, expr, .. } => format!("({ty}){}", expr.compact_text()),
            Self::InstanceOf { expr, ty, .. } => format!("({} instanceof {ty})", expr.compact_text()),
            Self::Lambda { .. } => "()->{...}".to_string(),
        }
    }
}

pub fn parse_java_file(src: &str) -> Result<JavaFile, String> {
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_java::LANGUAGE.into())
        .map_err(|e| format!("failed to load tree-sitter-java grammar: {e}"))?;
    let tree = parser
        .parse(src, None)
        .ok_or_else(|| "tree-sitter-java returned no parse tree".to_string())?;
    let root = tree.root_node();
    let bytes = src.as_bytes();

    if root.has_error() && root.named_child_count() == 0 {
        return Err("java syntax error".to_string());
    }

    let mut file = JavaFile::default();
    let mut cursor = root.walk();
    for child in root.named_children(&mut cursor) {
        match child.kind() {
            "package_declaration" => {
                let raw = node_text(child, bytes);
                let pkg = raw
                    .trim_start_matches("package")
                    .trim()
                    .trim_end_matches(';')
                    .trim();
                file.package = pkg.to_string();
            }
            "import_declaration" => {
                let raw = node_text(child, bytes);
                let mut rest = raw.trim_start_matches("import").trim();
                let is_static = rest.starts_with("static ");
                if is_static {
                    rest = rest.trim_start_matches("static").trim();
                }
                rest = rest.trim_end_matches(';').trim();
                let is_wildcard = rest.ends_with(".*");
                file.imports.push(JavaImport {
                    path: rest.to_string(),
                    is_wildcard,
                    is_static,
                    line: node_line(child),
                });
            }
            "class_declaration" | "record_declaration" => {
                collect_java_class(child, bytes, &mut file.classes, &mut file.enums);
            }
            "enum_declaration" => {
                if let Some((ename, variants)) = lower_java_enum(child, bytes) {
                    file.enums.insert(ename, variants);
                }
            }
            _ => {}
        }
    }
    Ok(file)
}

fn node_text<'a>(node: Node<'_>, bytes: &'a [u8]) -> &'a str {
    node.utf8_text(bytes).unwrap_or("").trim()
}

fn node_line(node: Node<'_>) -> usize {
    node.start_position().row + 1
}

fn node_end_line(node: Node<'_>) -> usize {
    node.end_position().row + 1
}

fn has_modifier(node: Node<'_>, bytes: &[u8], modifier: &str) -> bool {
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        if child.kind() == "modifiers" {
            let mut mc = child.walk();
            for m in child.children(&mut mc) {
                if node_text(m, bytes) == modifier {
                    return true;
                }
            }
        }
    }
    false
}

fn lower_java_enum(node: Node<'_>, bytes: &[u8]) -> Option<(String, Vec<String>)> {
    let name = node_text(node.child_by_field_name("name")?, bytes).to_string();
    let mut variants = Vec::new();
    if let Some(body) = node.child_by_field_name("body") {
        let mut c = body.walk();
        for child in body.named_children(&mut c) {
            if child.kind() == "enum_constant"
                && let Some(n) = child.child_by_field_name("name")
            {
                let v = node_text(n, bytes).to_string();
                if !v.is_empty() && !variants.contains(&v) {
                    variants.push(v);
                }
            }
        }
    }
    Some((name, variants))
}

fn collect_java_class(
    node: Node<'_>,
    bytes: &[u8],
    out_classes: &mut Vec<JavaClassDecl>,
    file_enums: &mut BTreeMap<String, Vec<String>>,
) {
    let Some(name_node) = node.child_by_field_name("name") else {
        return;
    };
    let name = node_text(name_node, bytes).to_string();
    let is_record = node.kind() == "record_declaration";
    let is_abstract = has_modifier(node, bytes, "abstract");

    let superclass = node.child_by_field_name("superclass").and_then(|sc| {
        let mut c = sc.walk();
        sc.named_children(&mut c)
            .next()
            .map(|t| crate::workspace::java_simple_type_name(node_text(t, bytes)))
    });

    let mut interfaces = Vec::new();
    if let Some(ifaces) = node.child_by_field_name("interfaces") {
        let raw = node_text(ifaces, bytes)
            .trim_start_matches("implements")
            .trim();
        for part in raw.split(',') {
            let s = crate::workspace::java_simple_type_name(part);
            if !s.is_empty() {
                interfaces.push(s);
            }
        }
    }

    let mut fields = Vec::new();
    let mut methods = Vec::new();
    let mut nested_enums = BTreeMap::new();

    // Record components act as final fields
    if is_record && let Some(params) = node.child_by_field_name("parameters") {
        for p in lower_java_params(params, bytes) {
            fields.push(JavaFieldDecl {
                name: p.name,
                ty: p.ty,
                is_static: false,
                is_final: true,
                is_volatile: false,
                init: None,
                line: node_line(params),
            });
        }
    }

    if let Some(body) = node.child_by_field_name("body") {
        let mut c = body.walk();
        for child in body.named_children(&mut c) {
            match child.kind() {
                "field_declaration" => {
                    let is_static = has_modifier(child, bytes, "static");
                    let is_final = has_modifier(child, bytes, "final");
                    let is_volatile = has_modifier(child, bytes, "volatile");
                    let ty = child
                        .child_by_field_name("type")
                        .map(|t| node_text(t, bytes).to_string())
                        .unwrap_or_default();
                    let mut dc = child.walk();
                    for decl in child.children_by_field_name("declarator", &mut dc) {
                        if let Some(fname_node) = decl.child_by_field_name("name") {
                            let fname = node_text(fname_node, bytes).to_string();
                            let init = decl
                                .child_by_field_name("value")
                                .map(|v| lower_java_expr(v, bytes));
                            fields.push(JavaFieldDecl {
                                name: fname,
                                ty: ty.clone(),
                                is_static,
                                is_final,
                                is_volatile,
                                init,
                                line: node_line(decl),
                            });
                        }
                    }
                }
                "constructor_declaration" | "compact_constructor_declaration" => {
                    let cname = child
                        .child_by_field_name("name")
                        .map(|n| node_text(n, bytes).to_string())
                        .unwrap_or_else(|| name.clone());
                    let params = child
                        .child_by_field_name("parameters")
                        .map(|p| lower_java_params(p, bytes))
                        .unwrap_or_default();
                    let body_stmts = child
                        .child_by_field_name("body")
                        .map(|b| lower_java_block_stmts(b, bytes))
                        .unwrap_or_default();
                    methods.push(JavaMethodDecl {
                        name: cname,
                        line: node_line(child),
                        end_line: node_end_line(child),
                        is_constructor: true,
                        is_static: false,
                        is_synchronized: false,
                        is_public: has_modifier(child, bytes, "public"),
                        is_private: has_modifier(child, bytes, "private"),
                        return_type: name.clone(),
                        params,
                        throws: collect_throws(child, bytes),
                        body: body_stmts,
                    });
                }
                "method_declaration" => {
                    if let Some(m) = lower_java_method(child, bytes) {
                        methods.push(m);
                    }
                }
                "enum_declaration" => {
                    if let Some((ename, variants)) = lower_java_enum(child, bytes) {
                        nested_enums.insert(ename.clone(), variants.clone());
                        file_enums.entry(ename).or_insert(variants);
                    }
                }
                "class_declaration" | "record_declaration" => {
                    collect_java_class(child, bytes, out_classes, file_enums);
                }
                _ => {}
            }
        }
    }

    out_classes.push(JavaClassDecl {
        name,
        line: node_line(node),
        end_line: node_end_line(node),
        is_record,
        is_abstract,
        superclass,
        interfaces,
        fields,
        methods,
        nested_enums,
    });
}

fn collect_throws(node: Node<'_>, bytes: &[u8]) -> Vec<String> {
    let mut out = Vec::new();
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        if child.kind() == "throws" {
            let raw = node_text(child, bytes).trim_start_matches("throws").trim();
            for part in raw.split(',') {
                let s = crate::workspace::java_simple_type_name(part);
                if !s.is_empty() {
                    out.push(s);
                }
            }
        }
    }
    out
}

fn lower_java_method(node: Node<'_>, bytes: &[u8]) -> Option<JavaMethodDecl> {
    let name = node_text(node.child_by_field_name("name")?, bytes).to_string();
    let return_type = node
        .child_by_field_name("type")
        .map(|t| node_text(t, bytes).to_string())
        .unwrap_or_else(|| "void".to_string());
    let params = node
        .child_by_field_name("parameters")
        .map(|p| lower_java_params(p, bytes))
        .unwrap_or_default();
    let body = node
        .child_by_field_name("body")
        .map(|b| lower_java_block_stmts(b, bytes))
        .unwrap_or_default();

    Some(JavaMethodDecl {
        name,
        line: node_line(node),
        end_line: node_end_line(node),
        is_constructor: false,
        is_static: has_modifier(node, bytes, "static"),
        is_synchronized: has_modifier(node, bytes, "synchronized"),
        is_public: has_modifier(node, bytes, "public"),
        is_private: has_modifier(node, bytes, "private"),
        return_type,
        params,
        throws: collect_throws(node, bytes),
        body,
    })
}

fn lower_java_params(node: Node<'_>, bytes: &[u8]) -> Vec<JavaParam> {
    let mut out = Vec::new();
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        match child.kind() {
            "formal_parameter" => {
                let ty = child
                    .child_by_field_name("type")
                    .map(|t| node_text(t, bytes).to_string())
                    .unwrap_or_default();
                let name = child
                    .child_by_field_name("name")
                    .map(|n| node_text(n, bytes).to_string())
                    .unwrap_or_default();
                if !name.is_empty() {
                    out.push(JavaParam { name, ty });
                }
            }
            "spread_parameter" => {
                let mut ty = String::new();
                let mut name = String::new();
                let mut sc = child.walk();
                for sub in child.named_children(&mut sc) {
                    if sub.kind() == "variable_declarator" {
                        if let Some(n) = sub.child_by_field_name("name") {
                            name = node_text(n, bytes).to_string();
                        }
                    } else if sub.kind() != "modifiers" && ty.is_empty() {
                        ty = format!("{}...", node_text(sub, bytes));
                    }
                }
                if !name.is_empty() {
                    out.push(JavaParam { name, ty });
                }
            }
            _ => {}
        }
    }
    out
}

fn lower_java_block_stmts(node: Node<'_>, bytes: &[u8]) -> Vec<JavaStmt> {
    let mut out = Vec::new();
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        if let Some(st) = lower_java_stmt(child, bytes) {
            out.push(st);
        }
    }
    out
}

fn lower_java_stmt_as_vec(node: Node<'_>, bytes: &[u8]) -> Vec<JavaStmt> {
    if node.kind() == "block" || node.kind() == "constructor_body" {
        lower_java_block_stmts(node, bytes)
    } else {
        lower_java_stmt(node, bytes).into_iter().collect()
    }
}

fn lower_java_stmt(node: Node<'_>, bytes: &[u8]) -> Option<JavaStmt> {
    let line = node_line(node);
    match node.kind() {
        "block" | "constructor_body" => Some(JavaStmt::Block {
            line,
            stmts: lower_java_block_stmts(node, bytes),
        }),
        "labeled_statement" => {
            let mut c = node.walk();
            let mut children = node.named_children(&mut c);
            let _label = children.next();
            children.next().and_then(|s| lower_java_stmt(s, bytes))
        }
        "local_variable_declaration" => {
            let ty = node
                .child_by_field_name("type")
                .map(|t| node_text(t, bytes).to_string())
                .unwrap_or_default();
            let mut decls = Vec::new();
            let mut dc = node.walk();
            for decl in node.children_by_field_name("declarator", &mut dc) {
                if let Some(n) = decl.child_by_field_name("name") {
                    let init = decl
                        .child_by_field_name("value")
                        .map(|v| lower_java_expr(v, bytes));
                    decls.push((node_text(n, bytes).to_string(), init));
                }
            }
            Some(JavaStmt::LocalVar { line, ty, decls })
        }
        "expression_statement" => {
            let mut c = node.walk();
            let expr = node
                .named_children(&mut c)
                .next()
                .map(|n| lower_java_expr(n, bytes))?;
            Some(JavaStmt::Expr { line, expr })
        }
        "explicit_constructor_invocation" => {
            let method = node
                .child_by_field_name("constructor")
                .map(|n| node_text(n, bytes).to_string())
                .unwrap_or_else(|| "super".to_string());
            let args = node
                .child_by_field_name("arguments")
                .map(|a| lower_java_args(a, bytes))
                .unwrap_or_default();
            Some(JavaStmt::Expr {
                line,
                expr: JavaExpr::Call {
                    line,
                    receiver: None,
                    method,
                    args,
                },
            })
        }
        "if_statement" => {
            let cond = node
                .child_by_field_name("condition")
                .map(|c| lower_java_expr(c, bytes))
                .unwrap_or(JavaExpr::Bool { line, value: true });
            let then_body = node
                .child_by_field_name("consequence")
                .map(|b| lower_java_stmt_as_vec(b, bytes))
                .unwrap_or_default();
            let else_body = node
                .child_by_field_name("alternative")
                .map(|b| lower_java_stmt_as_vec(b, bytes))
                .unwrap_or_default();
            Some(JavaStmt::If {
                line,
                cond,
                then_body,
                else_body,
            })
        }
        "while_statement" | "do_statement" | "for_statement" | "enhanced_for_statement" => {
            let cond = node
                .child_by_field_name("condition")
                .map(|c| lower_java_expr(c, bytes));
            let body = node
                .child_by_field_name("body")
                .map(|b| lower_java_stmt_as_vec(b, bytes))
                .unwrap_or_default();
            Some(JavaStmt::Loop { line, cond, body })
        }
        "switch_expression" => {
            let selector = node
                .child_by_field_name("condition")
                .map(|c| lower_java_expr(c, bytes))
                .unwrap_or(JavaExpr::Null { line });
            let mut cases = Vec::new();
            if let Some(body) = node.child_by_field_name("body") {
                let mut bc = body.walk();
                for child in body.named_children(&mut bc) {
                    match child.kind() {
                        "switch_block_statement_group" | "switch_rule" => {
                            let mut is_default = false;
                            let mut labels = Vec::new();
                            let mut stmts = Vec::new();
                            let mut gc = child.walk();
                            for sub in child.named_children(&mut gc) {
                                if sub.kind() == "switch_label" {
                                    let txt = node_text(sub, bytes);
                                    if txt.starts_with("default") {
                                        is_default = true;
                                    } else {
                                        let mut lc = sub.walk();
                                        for lexpr in sub.named_children(&mut lc) {
                                            labels.push(lower_java_expr(lexpr, bytes));
                                        }
                                    }
                                } else if let Some(st) = lower_java_stmt(sub, bytes) {
                                    stmts.push(st);
                                }
                            }
                            cases.push(JavaSwitchCase {
                                line: node_line(child),
                                is_default,
                                labels,
                                body: stmts,
                            });
                        }
                        _ => {}
                    }
                }
            }
            Some(JavaStmt::Switch {
                line,
                selector,
                cases,
            })
        }
        "try_statement" | "try_with_resources_statement" => {
            let mut resources = Vec::new();
            if let Some(res_spec) = node.child_by_field_name("resources") {
                let mut rc = res_spec.walk();
                for r in res_spec.named_children(&mut rc) {
                    if r.kind() == "resource" {
                        let rline = node_line(r);
                        let rty = r
                            .child_by_field_name("type")
                            .map(|t| node_text(t, bytes).to_string())
                            .unwrap_or_default();
                        let rname = r
                            .child_by_field_name("name")
                            .map(|n| node_text(n, bytes).to_string())
                            .unwrap_or_default();
                        let rval = r
                            .child_by_field_name("value")
                            .map(|v| lower_java_expr(v, bytes));
                        if !rname.is_empty() {
                            resources.push(JavaStmt::LocalVar {
                                line: rline,
                                ty: rty,
                                decls: vec![(rname, rval)],
                            });
                        }
                    }
                }
            }
            let body = node
                .child_by_field_name("body")
                .map(|b| lower_java_block_stmts(b, bytes))
                .unwrap_or_default();
            let mut catches = Vec::new();
            let mut finally_body = Vec::new();
            let mut c = node.walk();
            for child in node.named_children(&mut c) {
                match child.kind() {
                    "catch_clause" => {
                        let cline = node_line(child);
                        let mut types = Vec::new();
                        let mut var_name = String::new();
                        let mut cc = child.walk();
                        for sub in child.named_children(&mut cc) {
                            if sub.kind() == "catch_formal_parameter" {
                                if let Some(n) = sub.child_by_field_name("name") {
                                    var_name = node_text(n, bytes).to_string();
                                }
                                let mut tc = sub.walk();
                                for tchild in sub.named_children(&mut tc) {
                                    if tchild.kind() == "catch_type" {
                                        for part in node_text(tchild, bytes).split('|') {
                                            let s = crate::workspace::java_simple_type_name(part);
                                            if !s.is_empty() {
                                                types.push(s);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let cbody = child
                            .child_by_field_name("body")
                            .map(|b| lower_java_block_stmts(b, bytes))
                            .unwrap_or_default();
                        catches.push(JavaCatchClause {
                            line: cline,
                            types,
                            var_name,
                            body: cbody,
                        });
                    }
                    "finally_clause" => {
                        let mut fc = child.walk();
                        for sub in child.named_children(&mut fc) {
                            if sub.kind() == "block" {
                                finally_body = lower_java_block_stmts(sub, bytes);
                            }
                        }
                    }
                    _ => {}
                }
            }
            Some(JavaStmt::Try {
                line,
                resources,
                body,
                catches,
                finally_body,
            })
        }
        "synchronized_statement" => {
            let mut lock = None;
            let mut c = node.walk();
            for ch in node.named_children(&mut c) {
                if ch.kind() == "parenthesized_expression" {
                    lock = Some(lower_java_expr(ch, bytes));
                    break;
                }
            }
            let body = node
                .child_by_field_name("body")
                .map(|b| lower_java_block_stmts(b, bytes))
                .unwrap_or_default();
            Some(JavaStmt::Synchronized { line, lock, body })
        }
        "return_statement" => {
            let mut c = node.walk();
            let value = node
                .named_children(&mut c)
                .next()
                .map(|n| lower_java_expr(n, bytes));
            Some(JavaStmt::Return { line, value })
        }
        "throw_statement" => {
            let mut c = node.walk();
            let expr = node
                .named_children(&mut c)
                .next()
                .map(|n| lower_java_expr(n, bytes))
                .unwrap_or(JavaExpr::Null { line });
            Some(JavaStmt::Throw { line, expr })
        }
        "assert_statement" => {
            let mut c = node.walk();
            let cond = node
                .named_children(&mut c)
                .next()
                .map(|n| lower_java_expr(n, bytes))?;
            Some(JavaStmt::Assert { line, cond })
        }
        "break_statement" => Some(JavaStmt::Branch {
            line,
            kind: "break".to_string(),
        }),
        "continue_statement" => Some(JavaStmt::Branch {
            line,
            kind: "continue".to_string(),
        }),
        "line_comment" | "block_comment" | "empty_statement" => None,
        _ => None,
    }
}

fn lower_java_args(node: Node<'_>, bytes: &[u8]) -> Vec<JavaExpr> {
    let mut out = Vec::new();
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        if !matches!(child.kind(), "line_comment" | "block_comment") {
            out.push(lower_java_expr(child, bytes));
        }
    }
    out
}

fn lower_java_expr(node: Node<'_>, bytes: &[u8]) -> JavaExpr {
    let line = node_line(node);
    match node.kind() {
        "parenthesized_expression" => {
            let mut c = node.walk();
            if let Some(inner) = node.named_children(&mut c).next() {
                lower_java_expr(inner, bytes)
            } else {
                JavaExpr::Null { line }
            }
        }
        "identifier" | "type_identifier" => JavaExpr::Ident {
            line,
            name: node_text(node, bytes).to_string(),
        },
        "scoped_identifier" => {
            let scope = node
                .child_by_field_name("scope")
                .map(|s| lower_java_expr(s, bytes))
                .unwrap_or(JavaExpr::Null { line });
            let field = node
                .child_by_field_name("name")
                .map(|n| node_text(n, bytes).to_string())
                .unwrap_or_default();
            JavaExpr::FieldAccess {
                line,
                object: Box::new(scope),
                field,
            }
        }
        "this" => JavaExpr::This { line },
        "super" => JavaExpr::Super { line },
        "true" => JavaExpr::Bool { line, value: true },
        "false" => JavaExpr::Bool { line, value: false },
        "null_literal" => JavaExpr::Null { line },
        "decimal_integer_literal"
        | "hex_integer_literal"
        | "octal_integer_literal"
        | "binary_integer_literal" => JavaExpr::Int {
            line,
            raw: node_text(node, bytes).to_string(),
        },
        "decimal_floating_point_literal" | "hex_floating_point_literal" => JavaExpr::Float {
            line,
            raw: node_text(node, bytes).to_string(),
        },
        "string_literal" | "character_literal" => {
            let raw = node_text(node, bytes);
            let stripped = raw
                .strip_prefix("\"\"\"")
                .and_then(|s| s.strip_suffix("\"\"\""))
                .or_else(|| raw.strip_prefix('"').and_then(|s| s.strip_suffix('"')))
                .or_else(|| raw.strip_prefix('\'').and_then(|s| s.strip_suffix('\'')))
                .unwrap_or(raw);
            JavaExpr::Str {
                line,
                value: stripped.to_string(),
            }
        }
        "field_access" => {
            let object = node
                .child_by_field_name("object")
                .map(|o| lower_java_expr(o, bytes))
                .unwrap_or(JavaExpr::This { line });
            let field = node
                .child_by_field_name("field")
                .map(|f| node_text(f, bytes).to_string())
                .unwrap_or_default();
            JavaExpr::FieldAccess {
                line,
                object: Box::new(object),
                field,
            }
        }
        "array_access" => {
            let array = node
                .child_by_field_name("array")
                .map(|a| lower_java_expr(a, bytes))
                .unwrap_or(JavaExpr::Null { line });
            let index = node
                .child_by_field_name("index")
                .map(|i| lower_java_expr(i, bytes))
                .unwrap_or(JavaExpr::Int {
                    line,
                    raw: "0".to_string(),
                });
            JavaExpr::ArrayAccess {
                line,
                array: Box::new(array),
                index: Box::new(index),
            }
        }
        "method_invocation" => {
            let receiver = node
                .child_by_field_name("object")
                .map(|o| Box::new(lower_java_expr(o, bytes)));
            let method = node
                .child_by_field_name("name")
                .map(|n| node_text(n, bytes).to_string())
                .unwrap_or_default();
            let args = node
                .child_by_field_name("arguments")
                .map(|a| lower_java_args(a, bytes))
                .unwrap_or_default();
            JavaExpr::Call {
                line,
                receiver,
                method,
                args,
            }
        }
        "object_creation_expression" => {
            let ty = node
                .child_by_field_name("type")
                .map(|t| node_text(t, bytes).to_string())
                .unwrap_or_default();
            let args = node
                .child_by_field_name("arguments")
                .map(|a| lower_java_args(a, bytes))
                .unwrap_or_default();
            JavaExpr::New { line, ty, args }
        }
        "array_creation_expression" => {
            let ty = node
                .child_by_field_name("type")
                .map(|t| format!("{}[]", node_text(t, bytes)))
                .unwrap_or_else(|| "Object[]".to_string());
            JavaExpr::New {
                line,
                ty,
                args: Vec::new(),
            }
        }
        "unary_expression" => {
            let op = node
                .child_by_field_name("operator")
                .map(|o| node_text(o, bytes).to_string())
                .unwrap_or_default();
            let expr = node
                .child_by_field_name("operand")
                .map(|e| lower_java_expr(e, bytes))
                .unwrap_or(JavaExpr::Null { line });
            JavaExpr::Unary {
                line,
                op,
                expr: Box::new(expr),
            }
        }
        "update_expression" => {
            let raw = node_text(node, bytes);
            let op = if raw.contains("++") { "++" } else { "--" }.to_string();
            let mut c = node.walk();
            let inner = node
                .named_children(&mut c)
                .next()
                .map(|n| lower_java_expr(n, bytes))
                .unwrap_or(JavaExpr::Null { line });
            JavaExpr::Unary {
                line,
                op,
                expr: Box::new(inner),
            }
        }
        "binary_expression" => {
            let op = node
                .child_by_field_name("operator")
                .map(|o| node_text(o, bytes).to_string())
                .unwrap_or_default();
            let left = node
                .child_by_field_name("left")
                .map(|l| lower_java_expr(l, bytes))
                .unwrap_or(JavaExpr::Null { line });
            let right = node
                .child_by_field_name("right")
                .map(|r| lower_java_expr(r, bytes))
                .unwrap_or(JavaExpr::Null { line });
            JavaExpr::Binary {
                line,
                op,
                left: Box::new(left),
                right: Box::new(right),
            }
        }
        "assignment_expression" => {
            let op = node
                .child_by_field_name("operator")
                .map(|o| node_text(o, bytes).to_string())
                .unwrap_or_else(|| "=".to_string());
            let left = node
                .child_by_field_name("left")
                .map(|l| lower_java_expr(l, bytes))
                .unwrap_or(JavaExpr::Null { line });
            let right = node
                .child_by_field_name("right")
                .map(|r| lower_java_expr(r, bytes))
                .unwrap_or(JavaExpr::Null { line });
            JavaExpr::Assign {
                line,
                op,
                left: Box::new(left),
                right: Box::new(right),
            }
        }
        "ternary_expression" => {
            let cond = node
                .child_by_field_name("condition")
                .map(|c| lower_java_expr(c, bytes))
                .unwrap_or(JavaExpr::Bool { line, value: true });
            let then_expr = node
                .child_by_field_name("consequence")
                .map(|c| lower_java_expr(c, bytes))
                .unwrap_or(JavaExpr::Null { line });
            let else_expr = node
                .child_by_field_name("alternative")
                .map(|c| lower_java_expr(c, bytes))
                .unwrap_or(JavaExpr::Null { line });
            JavaExpr::Ternary {
                line,
                cond: Box::new(cond),
                then_expr: Box::new(then_expr),
                else_expr: Box::new(else_expr),
            }
        }
        "cast_expression" => {
            let ty = node
                .child_by_field_name("type")
                .map(|t| node_text(t, bytes).to_string())
                .unwrap_or_default();
            let expr = node
                .child_by_field_name("value")
                .map(|v| lower_java_expr(v, bytes))
                .unwrap_or(JavaExpr::Null { line });
            JavaExpr::Cast {
                line,
                ty,
                expr: Box::new(expr),
            }
        }
        "instanceof_expression" => {
            let expr = node
                .child_by_field_name("left")
                .map(|l| lower_java_expr(l, bytes))
                .unwrap_or(JavaExpr::Null { line });
            let ty = node
                .child_by_field_name("right")
                .map(|r| node_text(r, bytes).to_string())
                .unwrap_or_default();
            JavaExpr::InstanceOf {
                line,
                expr: Box::new(expr),
                ty,
            }
        }
        "lambda_expression" => {
            let body = match node.child_by_field_name("body") {
                Some(b) if b.kind() == "block" => lower_java_block_stmts(b, bytes),
                Some(b) => vec![JavaStmt::Expr {
                    line: node_line(b),
                    expr: lower_java_expr(b, bytes),
                }],
                None => Vec::new(),
            };
            JavaExpr::Lambda { line, body }
        }
        _ => JavaExpr::Ident {
            line,
            name: node_text(node, bytes).to_string(),
        },
    }
}
