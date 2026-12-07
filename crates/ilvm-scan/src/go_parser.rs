//! Go AST adapter backed by the official `tree-sitter-go` grammar (`#![forbid(unsafe_code)]`).
//!
//! Lowers `tree-sitter-go` parse trees into clean, strongly-typed Go AST structures shared by
//! workspace CFG scanning (`go_ast.rs`) and SLAM-style `.ilvm` extraction (`extract.rs`).

use std::collections::BTreeMap;

use tree_sitter::{Node, Parser};

#[derive(Debug, Clone, Default)]
pub struct GoFile {
    pub package: String,
    pub imports: Vec<GoImport>,
    pub structs: Vec<GoStructDecl>,
    pub type_aliases: BTreeMap<String, String>,
    pub enums: BTreeMap<String, Vec<String>>,
    pub funcs: Vec<GoFuncDecl>,
}

#[derive(Debug, Clone)]
pub struct GoImport {
    pub alias: Option<String>,
    pub path: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct GoStructField {
    /// Field name; `None` when the field is an embedded type (e.g. `sync.Mutex` or `*BaseConn`).
    pub name: Option<String>,
    pub ty: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct GoStructDecl {
    pub name: String,
    pub line: usize,
    pub end_line: usize,
    pub fields: Vec<GoStructField>,
}

#[derive(Debug, Clone)]
pub struct GoParam {
    pub name: String,
    pub ty: String,
}

#[derive(Debug, Clone)]
pub struct GoReceiver {
    pub var_name: Option<String>,
    pub type_name: String,
    pub is_ptr: bool,
}

#[derive(Debug, Clone)]
pub struct GoFuncDecl {
    pub receiver: Option<GoReceiver>,
    pub name: String,
    pub line: usize,
    pub end_line: usize,
    pub params: Vec<GoParam>,
    pub return_types: Vec<String>,
    pub body: Vec<GoStmt>,
}

#[derive(Debug, Clone)]
pub struct GoCaseClause {
    pub line: usize,
    pub is_default: bool,
    pub exprs: Vec<GoExpr>,
    /// For `select`: optional comm statement (`<-ctx.Done()`, `v := <-ch`, `ch <- x`).
    pub comm: Option<Box<GoStmt>>,
    pub body: Vec<GoStmt>,
}

#[derive(Debug, Clone)]
pub enum GoStmt {
    Block {
        line: usize,
        stmts: Vec<GoStmt>,
    },
    VarDecl {
        line: usize,
        names: Vec<String>,
        ty: Option<String>,
        values: Vec<GoExpr>,
    },
    ShortVarDecl {
        line: usize,
        lhs: Vec<String>,
        rhs: Vec<GoExpr>,
    },
    Assign {
        line: usize,
        op: String,
        lhs: Vec<GoExpr>,
        rhs: Vec<GoExpr>,
    },
    IncDec {
        line: usize,
        expr: GoExpr,
        is_inc: bool,
    },
    Send {
        line: usize,
        chan: GoExpr,
        value: GoExpr,
    },
    Expr {
        line: usize,
        expr: GoExpr,
    },
    If {
        line: usize,
        init: Option<Box<GoStmt>>,
        cond: GoExpr,
        then_body: Vec<GoStmt>,
        else_body: Vec<GoStmt>,
    },
    For {
        line: usize,
        init: Option<Box<GoStmt>>,
        cond: Option<GoExpr>,
        post: Option<Box<GoStmt>>,
        range_expr: Option<GoExpr>,
        body: Vec<GoStmt>,
    },
    Switch {
        line: usize,
        init: Option<Box<GoStmt>>,
        tag: Option<GoExpr>,
        cases: Vec<GoCaseClause>,
    },
    Select {
        line: usize,
        cases: Vec<GoCaseClause>,
    },
    Defer {
        line: usize,
        call: GoExpr,
    },
    GoSpawn {
        line: usize,
        call: GoExpr,
    },
    Return {
        line: usize,
        values: Vec<GoExpr>,
    },
    Branch {
        line: usize,
        kind: String,
    },
}

#[derive(Debug, Clone)]
pub enum GoExpr {
    Ident {
        line: usize,
        name: String,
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
    Nil {
        line: usize,
    },
    Selector {
        line: usize,
        base: Box<GoExpr>,
        field: String,
    },
    Index {
        line: usize,
        base: Box<GoExpr>,
        index: Box<GoExpr>,
    },
    Slice {
        line: usize,
        base: Box<GoExpr>,
        low: Option<Box<GoExpr>>,
        high: Option<Box<GoExpr>>,
    },
    Call {
        line: usize,
        callee: Box<GoExpr>,
        args: Vec<GoExpr>,
    },
    Unary {
        line: usize,
        op: String,
        expr: Box<GoExpr>,
    },
    Binary {
        line: usize,
        op: String,
        left: Box<GoExpr>,
        right: Box<GoExpr>,
    },
    CompositeLit {
        line: usize,
        ty: String,
        fields: Vec<(Option<String>, GoExpr)>,
    },
    FuncLit {
        line: usize,
        params: Vec<GoParam>,
        body: Vec<GoStmt>,
    },
    TypeExpr {
        line: usize,
        ty: String,
    },
    TypeAssert {
        line: usize,
        base: Box<GoExpr>,
        ty: String,
    },
}

impl GoExpr {
    pub fn line(&self) -> usize {
        match self {
            Self::Ident { line, .. }
            | Self::Bool { line, .. }
            | Self::Int { line, .. }
            | Self::Float { line, .. }
            | Self::Str { line, .. }
            | Self::Nil { line }
            | Self::Selector { line, .. }
            | Self::Index { line, .. }
            | Self::Slice { line, .. }
            | Self::Call { line, .. }
            | Self::Unary { line, .. }
            | Self::Binary { line, .. }
            | Self::CompositeLit { line, .. }
            | Self::FuncLit { line, .. }
            | Self::TypeExpr { line, .. }
            | Self::TypeAssert { line, .. } => *line,
        }
    }

    pub fn compact_text(&self) -> String {
        match self {
            Self::Ident { name, .. } => name.clone(),
            Self::Bool { value, .. } => value.to_string(),
            Self::Int { raw, .. } | Self::Float { raw, .. } => raw.clone(),
            Self::Str { value, .. } => format!("{value:?}"),
            Self::Nil { .. } => "nil".to_string(),
            Self::Selector { base, field, .. } => format!("{}.{field}", base.compact_text()),
            Self::Index { base, index, .. } => {
                format!("{}[{}]", base.compact_text(), index.compact_text())
            }
            Self::Slice { base, low, high, .. } => {
                let l = low.as_ref().map(|e| e.compact_text()).unwrap_or_default();
                let h = high.as_ref().map(|e| e.compact_text()).unwrap_or_default();
                format!("{}[{l}:{h}]", base.compact_text())
            }
            Self::Call { callee, args, .. } => {
                let a: Vec<String> = args.iter().map(Self::compact_text).collect();
                format!("{}({})", callee.compact_text(), a.join(","))
            }
            Self::Unary { op, expr, .. } => format!("{op}{}", expr.compact_text()),
            Self::Binary { op, left, right, .. } => {
                format!("({}{op}{})", left.compact_text(), right.compact_text())
            }
            Self::CompositeLit { ty, .. } => format!("{ty}{{...}}"),
            Self::FuncLit { .. } => "func(){...}".to_string(),
            Self::TypeExpr { ty, .. } => ty.clone(),
            Self::TypeAssert { base, ty, .. } => format!("{}.({ty})", base.compact_text()),
        }
    }
}

pub fn parse_go_file(src: &str) -> Result<GoFile, String> {
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_go::LANGUAGE.into())
        .map_err(|e| format!("failed to load tree-sitter-go grammar: {e}"))?;
    let tree = parser
        .parse(src, None)
        .ok_or_else(|| "tree-sitter-go returned no parse tree".to_string())?;
    let root = tree.root_node();
    let bytes = src.as_bytes();

    if root.has_error() && root.named_child_count() == 0 {
        return Err("go syntax error".to_string());
    }

    let mut file = GoFile::default();
    let mut cursor = root.walk();
    for child in root.named_children(&mut cursor) {
        match child.kind() {
            "package_clause" => {
                let mut pc = child.walk();
                for sub in child.named_children(&mut pc) {
                    if sub.kind() == "package_identifier" {
                        file.package = node_text(sub, bytes).to_string();
                    }
                }
            }
            "import_declaration" => collect_imports(child, bytes, &mut file.imports),
            "type_declaration" => collect_type_decl(child, bytes, &mut file),
            "const_declaration" => collect_const_decl(child, bytes, &mut file),
            "function_declaration" => {
                if let Some(f) = lower_func_decl(child, bytes, false) {
                    file.funcs.push(f);
                }
            }
            "method_declaration" => {
                if let Some(f) = lower_func_decl(child, bytes, true) {
                    file.funcs.push(f);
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

fn unquote_go_string(raw: &str) -> String {
    let trimmed = raw.trim();
    if trimmed.len() >= 2
        && ((trimmed.starts_with('"') && trimmed.ends_with('"'))
            || (trimmed.starts_with('`') && trimmed.ends_with('`')))
    {
        trimmed[1..trimmed.len() - 1].to_string()
    } else {
        trimmed.to_string()
    }
}

fn collect_imports(node: Node<'_>, bytes: &[u8], out: &mut Vec<GoImport>) {
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        match child.kind() {
            "import_spec" => {
                let alias = child
                    .child_by_field_name("name")
                    .map(|n| node_text(n, bytes).to_string());
                if let Some(pnode) = child.child_by_field_name("path") {
                    out.push(GoImport {
                        alias,
                        path: unquote_go_string(node_text(pnode, bytes)),
                        line: node_line(child),
                    });
                }
            }
            "import_spec_list" => collect_imports(child, bytes, out),
            _ => {}
        }
    }
}

fn collect_type_decl(node: Node<'_>, bytes: &[u8], file: &mut GoFile) {
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        match child.kind() {
            "type_spec" | "type_alias" => {
                let Some(name_node) = child.child_by_field_name("name") else {
                    continue;
                };
                let name = node_text(name_node, bytes).to_string();
                let Some(ty_node) = child.child_by_field_name("type") else {
                    continue;
                };
                if ty_node.kind() == "struct_type" {
                    let fields = collect_struct_fields(ty_node, bytes);
                    file.structs.push(GoStructDecl {
                        name,
                        line: node_line(child),
                        end_line: node_end_line(ty_node),
                        fields,
                    });
                } else {
                    let ty_str = node_text(ty_node, bytes).to_string();
                    if !ty_str.is_empty() {
                        file.type_aliases.insert(name, ty_str);
                    }
                }
            }
            _ => {}
        }
    }
}

fn collect_struct_fields(struct_node: Node<'_>, bytes: &[u8]) -> Vec<GoStructField> {
    let mut fields = Vec::new();
    let mut c = struct_node.walk();
    for child in struct_node.named_children(&mut c) {
        if child.kind() != "field_declaration_list" {
            continue;
        }
        let mut fc = child.walk();
        for fdecl in child.named_children(&mut fc) {
            if fdecl.kind() != "field_declaration" {
                continue;
            }
            let line = node_line(fdecl);
            let ty = fdecl
                .child_by_field_name("type")
                .map(|t| node_text(t, bytes).to_string())
                .unwrap_or_default();
            // A `field_declaration` can declare multiple names (`a, b bool`) or zero names (embedded)
            let mut names = Vec::new();
            let mut nc = fdecl.walk();
            for sub in fdecl.children_by_field_name("name", &mut nc) {
                let n = node_text(sub, bytes).to_string();
                if !n.is_empty() {
                    names.push(n);
                }
            }
            if names.is_empty() {
                if !ty.is_empty() {
                    fields.push(GoStructField {
                        name: None,
                        ty,
                        line,
                    });
                }
            } else {
                for n in names {
                    fields.push(GoStructField {
                        name: Some(n),
                        ty: ty.clone(),
                        line,
                    });
                }
            }
        }
    }
    fields
}

fn collect_const_decl(node: Node<'_>, bytes: &[u8], file: &mut GoFile) {
    let mut active_enum_ty: Option<String> = None;
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        if child.kind() != "const_spec" {
            continue;
        }
        let mut names = Vec::new();
        let mut nc = child.walk();
        for n in child.children_by_field_name("name", &mut nc) {
            let s = node_text(n, bytes).to_string();
            if !s.is_empty() {
                names.push(s);
            }
        }
        let explicit_ty = child
            .child_by_field_name("type")
            .map(|t| node_text(t, bytes).to_string());
        let has_val = child.child_by_field_name("value").is_some();
        if let Some(ty) = explicit_ty {
            active_enum_ty = Some(ty);
        } else if has_val {
            // Reset enum type if a new untyped value starts (unless previous was typed iota block)
            if let Some(vnode) = child.child_by_field_name("value") {
                let vtxt = node_text(vnode, bytes);
                if !vtxt.contains("iota") {
                    active_enum_ty = None;
                }
            }
        }
        if let Some(ref ety) = active_enum_ty
            && file.type_aliases.contains_key(ety)
        {
            let entry = file.enums.entry(ety.clone()).or_default();
            for n in names {
                if n != "_" && !entry.contains(&n) {
                    entry.push(n);
                }
            }
        }
    }
}

fn lower_func_decl(node: Node<'_>, bytes: &[u8], is_method: bool) -> Option<GoFuncDecl> {
    let name_node = node.child_by_field_name("name")?;
    let name = node_text(name_node, bytes).to_string();
    let receiver = if is_method {
        node.child_by_field_name("receiver")
            .and_then(|r| lower_receiver(r, bytes))
    } else {
        None
    };
    let params = node
        .child_by_field_name("parameters")
        .map(|p| lower_param_list(p, bytes))
        .unwrap_or_default();
    let return_types = node
        .child_by_field_name("result")
        .map(|r| lower_result_types(r, bytes))
        .unwrap_or_default();
    let body = node
        .child_by_field_name("body")
        .map(|b| lower_block_stmts(b, bytes))
        .unwrap_or_default();

    Some(GoFuncDecl {
        receiver,
        name,
        line: node_line(node),
        end_line: node_end_line(node),
        params,
        return_types,
        body,
    })
}

fn lower_receiver(param_list: Node<'_>, bytes: &[u8]) -> Option<GoReceiver> {
    let params = lower_param_list(param_list, bytes);
    let first = params.into_iter().next()?;
    let trimmed = first.ty.trim();
    let is_ptr = trimmed.starts_with('*');
    let base = crate::workspace::go_base_type_name(trimmed);
    if base.is_empty() {
        return None;
    }
    Some(GoReceiver {
        var_name: if first.name.is_empty() {
            None
        } else {
            Some(first.name)
        },
        type_name: base,
        is_ptr,
    })
}

fn lower_param_list(node: Node<'_>, bytes: &[u8]) -> Vec<GoParam> {
    let mut out = Vec::new();
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        if !matches!(
            child.kind(),
            "parameter_declaration" | "variadic_parameter_declaration"
        ) {
            continue;
        }
        let ty = child
            .child_by_field_name("type")
            .map(|t| node_text(t, bytes).to_string())
            .unwrap_or_default();
        let mut names = Vec::new();
        let mut nc = child.walk();
        for n in child.children_by_field_name("name", &mut nc) {
            let s = node_text(n, bytes).to_string();
            if !s.is_empty() {
                names.push(s);
            }
        }
        if names.is_empty() {
            if !ty.is_empty() {
                out.push(GoParam {
                    name: String::new(),
                    ty,
                });
            }
        } else {
            for n in names {
                out.push(GoParam {
                    name: n,
                    ty: ty.clone(),
                });
            }
        }
    }
    out
}

fn lower_result_types(node: Node<'_>, bytes: &[u8]) -> Vec<String> {
    if node.kind() == "parameter_list" {
        lower_param_list(node, bytes)
            .into_iter()
            .filter(|p| !p.ty.is_empty())
            .map(|p| p.ty)
            .collect()
    } else {
        let s = node_text(node, bytes).to_string();
        if s.is_empty() { Vec::new() } else { vec![s] }
    }
}

fn lower_block_stmts(node: Node<'_>, bytes: &[u8]) -> Vec<GoStmt> {
    let mut out = Vec::new();
    let mut c = node.walk();
    for child in node.named_children(&mut c) {
        if child.kind() == "statement_list" {
            out.extend(lower_block_stmts(child, bytes));
        } else if let Some(st) = lower_stmt(child, bytes) {
            out.push(st);
        }
    }
    out
}

fn lower_stmt(node: Node<'_>, bytes: &[u8]) -> Option<GoStmt> {
    let line = node_line(node);
    match node.kind() {
        "block" => Some(GoStmt::Block {
            line,
            stmts: lower_block_stmts(node, bytes),
        }),
        "labeled_statement" => {
            let mut c = node.walk();
            for child in node.named_children(&mut c) {
                if child.kind() != "label_name"
                    && let Some(st) = lower_stmt(child, bytes)
                {
                    return Some(st);
                }
            }
            None
        }
        "var_declaration" => {
            let mut stmts = Vec::new();
            let mut c = node.walk();
            for child in node.named_children(&mut c) {
                if child.kind() == "var_spec" {
                    stmts.push(lower_var_spec(child, bytes));
                } else if child.kind() == "var_spec_list" {
                    let mut sc = child.walk();
                    for sub in child.named_children(&mut sc) {
                        if sub.kind() == "var_spec" {
                            stmts.push(lower_var_spec(sub, bytes));
                        }
                    }
                }
            }
            if stmts.len() == 1 {
                stmts.into_iter().next()
            } else {
                Some(GoStmt::Block { line, stmts })
            }
        }
        "short_var_declaration" => {
            let lhs = node
                .child_by_field_name("left")
                .map(|l| lower_expr_list(l, bytes))
                .unwrap_or_default()
                .into_iter()
                .map(|e| e.compact_text())
                .collect();
            let rhs = node
                .child_by_field_name("right")
                .map(|r| lower_expr_list(r, bytes))
                .unwrap_or_default();
            Some(GoStmt::ShortVarDecl { line, lhs, rhs })
        }
        "assignment_statement" => {
            let op = node
                .child_by_field_name("operator")
                .map(|o| node_text(o, bytes).to_string())
                .unwrap_or_else(|| "=".to_string());
            let lhs = node
                .child_by_field_name("left")
                .map(|l| lower_expr_list(l, bytes))
                .unwrap_or_default();
            let rhs = node
                .child_by_field_name("right")
                .map(|r| lower_expr_list(r, bytes))
                .unwrap_or_default();
            Some(GoStmt::Assign { line, op, lhs, rhs })
        }
        "inc_statement" | "dec_statement" => {
            let is_inc = node.kind() == "inc_statement";
            let mut c = node.walk();
            let expr = node
                .named_children(&mut c)
                .next()
                .map(|n| lower_expr(n, bytes))?;
            Some(GoStmt::IncDec { line, expr, is_inc })
        }
        "send_statement" => {
            let chan = lower_expr(node.child_by_field_name("channel")?, bytes);
            let value = lower_expr(node.child_by_field_name("value")?, bytes);
            Some(GoStmt::Send { line, chan, value })
        }
        "receive_statement" => {
            let rhs = node
                .child_by_field_name("right")
                .map(|r| lower_expr(r, bytes))?;
            if let Some(lnode) = node.child_by_field_name("left") {
                let lhs: Vec<String> = lower_expr_list(lnode, bytes)
                    .into_iter()
                    .map(|e| e.compact_text())
                    .collect();
                Some(GoStmt::ShortVarDecl {
                    line,
                    lhs,
                    rhs: vec![rhs],
                })
            } else {
                Some(GoStmt::Expr { line, expr: rhs })
            }
        }
        "expression_statement" => {
            let mut c = node.walk();
            let expr = node
                .named_children(&mut c)
                .next()
                .map(|n| lower_expr(n, bytes))?;
            Some(GoStmt::Expr { line, expr })
        }
        "if_statement" => {
            let init = node
                .child_by_field_name("initializer")
                .and_then(|n| lower_stmt(n, bytes))
                .map(Box::new);
            let cond = node
                .child_by_field_name("condition")
                .map(|c| lower_expr(c, bytes))
                .unwrap_or(GoExpr::Bool { line, value: true });
            let then_body = node
                .child_by_field_name("consequence")
                .map(|b| lower_block_stmts(b, bytes))
                .unwrap_or_default();
            let else_body = match node.child_by_field_name("alternative") {
                Some(alt) if alt.kind() == "block" => lower_block_stmts(alt, bytes),
                Some(alt) => lower_stmt(alt, bytes).into_iter().collect(),
                None => Vec::new(),
            };
            Some(GoStmt::If {
                line,
                init,
                cond,
                then_body,
                else_body,
            })
        }
        "for_statement" => {
            let mut init = None;
            let mut cond = None;
            let mut post = None;
            let mut range_expr = None;
            let body = node
                .child_by_field_name("body")
                .map(|b| lower_block_stmts(b, bytes))
                .unwrap_or_default();
            let mut c = node.walk();
            for child in node.named_children(&mut c) {
                match child.kind() {
                    "block" => {}
                    "for_clause" => {
                        init = child
                            .child_by_field_name("initializer")
                            .and_then(|n| lower_stmt(n, bytes))
                            .map(Box::new);
                        cond = child
                            .child_by_field_name("condition")
                            .map(|n| lower_expr(n, bytes));
                        post = child
                            .child_by_field_name("update")
                            .and_then(|n| lower_stmt(n, bytes))
                            .map(Box::new);
                    }
                    "range_clause" => {
                        range_expr = child
                            .child_by_field_name("right")
                            .map(|n| lower_expr(n, bytes));
                    }
                    _ => {
                        cond = Some(lower_expr(child, bytes));
                    }
                }
            }
            Some(GoStmt::For {
                line,
                init,
                cond,
                post,
                range_expr,
                body,
            })
        }
        "expression_switch_statement" | "type_switch_statement" => {
            let init = node
                .child_by_field_name("initializer")
                .and_then(|n| lower_stmt(n, bytes))
                .map(Box::new);
            let tag = node
                .child_by_field_name("value")
                .map(|n| lower_expr(n, bytes));
            let mut cases = Vec::new();
            let mut c = node.walk();
            for child in node.named_children(&mut c) {
                match child.kind() {
                    "expression_case" => {
                        let exprs = child
                            .child_by_field_name("value")
                            .map(|v| lower_expr_list(v, bytes))
                            .unwrap_or_default();
                        let body = lower_case_body(child, bytes);
                        cases.push(GoCaseClause {
                            line: node_line(child),
                            is_default: false,
                            exprs,
                            comm: None,
                            body,
                        });
                    }
                    "type_case" => {
                        let body = lower_case_body(child, bytes);
                        cases.push(GoCaseClause {
                            line: node_line(child),
                            is_default: false,
                            exprs: Vec::new(),
                            comm: None,
                            body,
                        });
                    }
                    "default_case" => {
                        let body = lower_case_body(child, bytes);
                        cases.push(GoCaseClause {
                            line: node_line(child),
                            is_default: true,
                            exprs: Vec::new(),
                            comm: None,
                            body,
                        });
                    }
                    _ => {}
                }
            }
            Some(GoStmt::Switch {
                line,
                init,
                tag,
                cases,
            })
        }
        "select_statement" => {
            let mut cases = Vec::new();
            let mut c = node.walk();
            for child in node.named_children(&mut c) {
                match child.kind() {
                    "communication_case" => {
                        let comm = child
                            .child_by_field_name("communication")
                            .and_then(|n| lower_stmt(n, bytes))
                            .map(Box::new);
                        let body = lower_case_body(child, bytes);
                        cases.push(GoCaseClause {
                            line: node_line(child),
                            is_default: false,
                            exprs: Vec::new(),
                            comm,
                            body,
                        });
                    }
                    "default_case" => {
                        let body = lower_case_body(child, bytes);
                        cases.push(GoCaseClause {
                            line: node_line(child),
                            is_default: true,
                            exprs: Vec::new(),
                            comm: None,
                            body,
                        });
                    }
                    _ => {}
                }
            }
            Some(GoStmt::Select { line, cases })
        }
        "defer_statement" => {
            let mut c = node.walk();
            let call = node
                .named_children(&mut c)
                .next()
                .map(|n| lower_expr(n, bytes))?;
            Some(GoStmt::Defer { line, call })
        }
        "go_statement" => {
            let mut c = node.walk();
            let call = node
                .named_children(&mut c)
                .next()
                .map(|n| lower_expr(n, bytes))?;
            Some(GoStmt::GoSpawn { line, call })
        }
        "return_statement" => {
            let mut values = Vec::new();
            let mut c = node.walk();
            for child in node.named_children(&mut c) {
                values.extend(lower_expr_list(child, bytes));
            }
            Some(GoStmt::Return { line, values })
        }
        "break_statement" => Some(GoStmt::Branch {
            line,
            kind: "break".to_string(),
        }),
        "continue_statement" => Some(GoStmt::Branch {
            line,
            kind: "continue".to_string(),
        }),
        "fallthrough_statement" => Some(GoStmt::Branch {
            line,
            kind: "fallthrough".to_string(),
        }),
        "comment" | "empty_statement" | "const_declaration" | "type_declaration" => None,
        _ => {
            // Fallback: if a statement wraps an expression directly (e.g. inside `select` comm)
            if node.is_named() {
                Some(GoStmt::Expr {
                    line,
                    expr: lower_expr(node, bytes),
                })
            } else {
                None
            }
        }
    }
}

fn lower_var_spec(node: Node<'_>, bytes: &[u8]) -> GoStmt {
    let line = node_line(node);
    let mut names = Vec::new();
    let mut nc = node.walk();
    for n in node.children_by_field_name("name", &mut nc) {
        names.push(node_text(n, bytes).to_string());
    }
    let ty = node
        .child_by_field_name("type")
        .map(|t| node_text(t, bytes).to_string());
    let values = node
        .child_by_field_name("value")
        .map(|v| lower_expr_list(v, bytes))
        .unwrap_or_default();
    GoStmt::VarDecl {
        line,
        names,
        ty,
        values,
    }
}

fn lower_case_body(case_node: Node<'_>, bytes: &[u8]) -> Vec<GoStmt> {
    let mut body = Vec::new();
    let comm_id = case_node.child_by_field_name("communication").map(|n| n.id());
    let val_id = case_node.child_by_field_name("value").map(|n| n.id());
    let mut c = case_node.walk();
    for child in case_node.named_children(&mut c) {
        if Some(child.id()) == comm_id || Some(child.id()) == val_id {
            continue;
        }
        if child.kind() == "statement_list" {
            body.extend(lower_block_stmts(child, bytes));
        } else if let Some(st) = lower_stmt(child, bytes) {
            body.push(st);
        }
    }
    body
}

fn lower_expr_list(node: Node<'_>, bytes: &[u8]) -> Vec<GoExpr> {
    if node.kind() == "expression_list" {
        let mut out = Vec::new();
        let mut c = node.walk();
        for child in node.named_children(&mut c) {
            out.push(lower_expr(child, bytes));
        }
        out
    } else {
        vec![lower_expr(node, bytes)]
    }
}

fn lower_expr(node: Node<'_>, bytes: &[u8]) -> GoExpr {
    let line = node_line(node);
    match node.kind() {
        "parenthesized_expression" => {
            let mut c = node.walk();
            if let Some(inner) = node.named_children(&mut c).next() {
                lower_expr(inner, bytes)
            } else {
                GoExpr::Nil { line }
            }
        }
        "identifier" | "field_identifier" | "package_identifier" | "type_identifier"
        | "blank_identifier" => GoExpr::Ident {
            line,
            name: node_text(node, bytes).to_string(),
        },
        "true" => GoExpr::Bool { line, value: true },
        "false" => GoExpr::Bool { line, value: false },
        "nil" => GoExpr::Nil { line },
        "int_literal" => GoExpr::Int {
            line,
            raw: node_text(node, bytes).to_string(),
        },
        "float_literal" | "imaginary_literal" => GoExpr::Float {
            line,
            raw: node_text(node, bytes).to_string(),
        },
        "interpreted_string_literal" | "raw_string_literal" | "rune_literal" => GoExpr::Str {
            line,
            value: unquote_go_string(node_text(node, bytes)),
        },
        "selector_expression" => {
            let base = node
                .child_by_field_name("operand")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Nil { line });
            let field = node
                .child_by_field_name("field")
                .map(|n| node_text(n, bytes).to_string())
                .unwrap_or_default();
            GoExpr::Selector {
                line,
                base: Box::new(base),
                field,
            }
        }
        "index_expression" => {
            let base = node
                .child_by_field_name("operand")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Nil { line });
            let index = node
                .child_by_field_name("index")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Int {
                    line,
                    raw: "0".to_string(),
                });
            GoExpr::Index {
                line,
                base: Box::new(base),
                index: Box::new(index),
            }
        }
        "slice_expression" => {
            let base = node
                .child_by_field_name("operand")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Nil { line });
            let low = node
                .child_by_field_name("start")
                .map(|n| Box::new(lower_expr(n, bytes)));
            let high = node
                .child_by_field_name("end")
                .map(|n| Box::new(lower_expr(n, bytes)));
            GoExpr::Slice {
                line,
                base: Box::new(base),
                low,
                high,
            }
        }
        "call_expression" => {
            let callee = node
                .child_by_field_name("function")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Nil { line });
            let mut args = Vec::new();
            if let Some(arg_list) = node.child_by_field_name("arguments") {
                let mut ac = arg_list.walk();
                for arg in arg_list.named_children(&mut ac) {
                    if arg.kind() == "variadic_argument" {
                        let mut vc = arg.walk();
                        if let Some(inner) = arg.named_children(&mut vc).next() {
                            args.push(lower_expr(inner, bytes));
                        }
                    } else if arg.kind() != "comment" {
                        args.push(lower_expr(arg, bytes));
                    }
                }
            }
            GoExpr::Call {
                line,
                callee: Box::new(callee),
                args,
            }
        }
        "unary_expression" => {
            let op = node
                .child_by_field_name("operator")
                .map(|o| node_text(o, bytes).to_string())
                .unwrap_or_default();
            let expr = node
                .child_by_field_name("operand")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Nil { line });
            GoExpr::Unary {
                line,
                op,
                expr: Box::new(expr),
            }
        }
        "binary_expression" => {
            let op = node
                .child_by_field_name("operator")
                .map(|o| node_text(o, bytes).to_string())
                .unwrap_or_default();
            let left = node
                .child_by_field_name("left")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Nil { line });
            let right = node
                .child_by_field_name("right")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Nil { line });
            GoExpr::Binary {
                line,
                op,
                left: Box::new(left),
                right: Box::new(right),
            }
        }
        "composite_literal" => {
            let ty = node
                .child_by_field_name("type")
                .map(|t| node_text(t, bytes).to_string())
                .unwrap_or_default();
            let mut fields = Vec::new();
            if let Some(body) = node.child_by_field_name("body") {
                let mut bc = body.walk();
                for elem in body.named_children(&mut bc) {
                    if elem.kind() == "keyed_element" {
                        let k = elem
                            .child_by_field_name("key")
                            .map(|kn| node_text(kn, bytes).to_string());
                        if let Some(vnode) = elem.child_by_field_name("value") {
                            let val = lower_literal_element(vnode, bytes);
                            fields.push((k, val));
                        }
                    } else if elem.kind() == "literal_element" {
                        fields.push((None, lower_literal_element(elem, bytes)));
                    }
                }
            }
            GoExpr::CompositeLit { line, ty, fields }
        }
        "func_literal" => {
            let params = node
                .child_by_field_name("parameters")
                .map(|p| lower_param_list(p, bytes))
                .unwrap_or_default();
            let body = node
                .child_by_field_name("body")
                .map(|b| lower_block_stmts(b, bytes))
                .unwrap_or_default();
            GoExpr::FuncLit { line, params, body }
        }
        "type_assertion_expression" => {
            let base = node
                .child_by_field_name("operand")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Nil { line });
            let ty = node
                .child_by_field_name("type")
                .map(|t| node_text(t, bytes).to_string())
                .unwrap_or_default();
            GoExpr::TypeAssert {
                line,
                base: Box::new(base),
                ty,
            }
        }
        "type_conversion_expression" => {
            let ty = node
                .child_by_field_name("type")
                .map(|t| node_text(t, bytes).to_string())
                .unwrap_or_default();
            let arg = node
                .child_by_field_name("operand")
                .map(|n| lower_expr(n, bytes))
                .unwrap_or(GoExpr::Nil { line });
            GoExpr::Call {
                line,
                callee: Box::new(GoExpr::TypeExpr { line, ty }),
                args: vec![arg],
            }
        }
        "map_type" | "slice_type" | "array_type" | "channel_type" | "pointer_type"
        | "struct_type" | "interface_type" | "qualified_type" | "generic_type" => {
            GoExpr::TypeExpr {
                line,
                ty: node_text(node, bytes).to_string(),
            }
        }
        _ => GoExpr::Ident {
            line,
            name: node_text(node, bytes).to_string(),
        },
    }
}

fn lower_literal_element(node: Node<'_>, bytes: &[u8]) -> GoExpr {
    if node.kind() == "literal_element" {
        let mut c = node.walk();
        if let Some(child) = node.named_children(&mut c).next() {
            return lower_expr(child, bytes);
        }
    }
    lower_expr(node, bytes)
}
