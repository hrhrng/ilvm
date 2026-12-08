//! 5-Language Workspace Trait / Interface / Base-Class Scope Resolver for Compiled
//! Liskov-Wing Behavioral Subtyping (`INV-ILVM-37`).
//!
//! Zero identifier wordlists, 100% alpha-invariant, `#![forbid(unsafe_code)]`.
//! Resolves concrete implementing/extending types across:
//! - Rust (`syn`: `impl <Trait> for <Type>` + `struct <Type>`)
//! - TypeScript / JS (`oxc_parser`: `class C implements I`, `class C extends B`)
//! - Python (`rustpython-parser`: `class C(Base, ...)`)
//! - Go (`tree-sitter-go` via `go_parser`: embedded structs & named structs)
//! - Java (`tree-sitter-java` via `java_parser`: `class C implements I`, `class C extends B`)

use std::collections::BTreeSet;

use oxc_allocator::Allocator;
use oxc_ast::ast::{Class, Declaration, ExportDefaultDeclarationKind, Expression, Statement};
use oxc_parser::Parser;
use oxc_span::SourceType;
use rustpython_parser::ast::{Expr as PyExpr, Stmt as PyStmt};
use rustpython_parser::{Mode, parse as py_parse};
use syn::{Item, Type};

use crate::detect_language;
use crate::go_parser::parse_go_file;
use crate::java_parser::parse_java_file;
use crate::model::Language;
use crate::workspace::{go_base_type_name, java_simple_type_name, normalize_rel_path};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScopeMatcher {
    Implements(String),
    Extends(String),
    TypeName(String),
    PathPrefix(String),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MatchedScopeType {
    pub type_name: String,
    pub file: String,
    pub language: Language,
}

/// Find every concrete class/struct in `sources` matching `matcher`.
/// Returns deterministically sorted deduplicated matches.
pub fn find_types_matching_scope<'a>(
    sources: &[(&'a str, &'a str)],
    matcher: &ScopeMatcher,
) -> Vec<MatchedScopeType> {
    let mut matched: BTreeSet<MatchedScopeType> = BTreeSet::new();

    for &(file, src) in sources {
        let norm_file = normalize_rel_path(file);
        let Some(lang) = detect_language(file) else {
            continue;
        };

        match lang {
            Language::Rust => collect_rust_matches(&norm_file, src, matcher, &mut matched),
            Language::TypeScript => collect_ts_matches(&norm_file, src, matcher, &mut matched),
            Language::Python => collect_py_matches(&norm_file, src, matcher, &mut matched),
            Language::Go => collect_go_matches(&norm_file, src, matcher, &mut matched),
            Language::Java => collect_java_matches(&norm_file, src, matcher, &mut matched),
        }
    }

    matched.into_iter().collect()
}

fn rust_type_base_name(ty: &Type) -> Option<String> {
    if let Type::Path(tp) = ty {
        return tp.path.segments.last().map(|s| s.ident.to_string());
    }
    None
}

fn collect_rust_matches(
    file: &str,
    src: &str,
    matcher: &ScopeMatcher,
    out: &mut BTreeSet<MatchedScopeType>,
) {
    let Ok(parsed) = syn::parse_file(src) else {
        return;
    };
    for item in &parsed.items {
        match item {
            Item::Impl(imp) => {
                if let Some((_, trait_path, _)) = &imp.trait_
                    && let Some(trait_ident) = trait_path.segments.last().map(|s| s.ident.to_string())
                    && let Some(self_name) = rust_type_base_name(&imp.self_ty)
                    && matches!(matcher, ScopeMatcher::Implements(t) if t == &trait_ident)
                {
                    out.insert(MatchedScopeType {
                        type_name: self_name,
                        file: file.to_string(),
                        language: Language::Rust,
                    });
                }
            }
            Item::Struct(st) => {
                let name = st.ident.to_string();
                let hit = match matcher {
                    ScopeMatcher::TypeName(target) => &name == target,
                    ScopeMatcher::PathPrefix(prefix) => path_matches_prefix(file, prefix),
                    _ => false,
                };
                if hit {
                    out.insert(MatchedScopeType {
                        type_name: name,
                        file: file.to_string(),
                        language: Language::Rust,
                    });
                }
            }
            _ => {}
        }
    }
}

fn collect_ts_classes<'a>(stmts: &'a [Statement<'a>], out: &mut Vec<&'a Class<'a>>) {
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

fn ts_type_name_str(tn: &oxc_ast::ast::TSTypeName<'_>) -> Option<String> {
    match tn {
        oxc_ast::ast::TSTypeName::IdentifierReference(id) => Some(id.name.as_str().to_string()),
        oxc_ast::ast::TSTypeName::QualifiedName(q) => Some(q.right.name.as_str().to_string()),
        oxc_ast::ast::TSTypeName::ThisExpression(_) => None,
    }
}

fn collect_ts_matches(
    file: &str,
    src: &str,
    matcher: &ScopeMatcher,
    out: &mut BTreeSet<MatchedScopeType>,
) {
    let allocator = Allocator::default();
    let st = SourceType::from_path(file).unwrap_or_else(|_| SourceType::ts());
    let ret = Parser::new(&allocator, src, st).parse();
    let mut classes = Vec::new();
    collect_ts_classes(&ret.program.body, &mut classes);

    for class in classes {
        let Some(id) = &class.id else {
            continue;
        };
        let cname = id.name.as_str().to_string();
        let hit = match matcher {
            ScopeMatcher::TypeName(t) => &cname == t,
            ScopeMatcher::PathPrefix(p) => path_matches_prefix(file, p),
            ScopeMatcher::Extends(target) => class.heritage.as_ref().is_some_and(|h| match &h.expression {
                Expression::Identifier(sup) => sup.name.as_str() == target,
                Expression::StaticMemberExpression(sm) => sm.property.name.as_str() == target,
                _ => false,
            }),
            ScopeMatcher::Implements(target) => {
                let impl_hit = class.implements.iter().any(|imp| {
                    ts_type_name_str(&imp.expression).is_some_and(|n| &n == target)
                });
                let ext_hit = class.heritage.as_ref().is_some_and(|h| match &h.expression {
                    Expression::Identifier(sup) => sup.name.as_str() == target,
                    Expression::StaticMemberExpression(sm) => sm.property.name.as_str() == target,
                    _ => false,
                });
                impl_hit || ext_hit
            }
        };
        if hit {
            out.insert(MatchedScopeType {
                type_name: cname,
                file: file.to_string(),
                language: Language::TypeScript,
            });
        }
    }
}

fn collect_py_matches(
    file: &str,
    src: &str,
    matcher: &ScopeMatcher,
    out: &mut BTreeSet<MatchedScopeType>,
) {
    let Ok(parsed) = py_parse(src, Mode::Module, file) else {
        return;
    };
    let rustpython_parser::ast::Mod::Module(m) = parsed else {
        return;
    };
    for stmt in &m.body {
        if let PyStmt::ClassDef(cls) = stmt {
            let cname = cls.name.to_string();
            let bases: Vec<String> = cls
                .bases
                .iter()
                .filter_map(|b| match b {
                    PyExpr::Name(n) => Some(n.id.to_string()),
                    PyExpr::Attribute(a) => Some(a.attr.to_string()),
                    PyExpr::Subscript(s) => match s.value.as_ref() {
                        PyExpr::Name(n) => Some(n.id.to_string()),
                        PyExpr::Attribute(a) => Some(a.attr.to_string()),
                        _ => None,
                    },
                    _ => None,
                })
                .collect();
            let hit = match matcher {
                ScopeMatcher::TypeName(t) => &cname == t,
                ScopeMatcher::PathPrefix(p) => path_matches_prefix(file, p),
                ScopeMatcher::Extends(t) | ScopeMatcher::Implements(t) => {
                    bases.iter().any(|b| b == t)
                }
            };
            if hit {
                out.insert(MatchedScopeType {
                    type_name: cname,
                    file: file.to_string(),
                    language: Language::Python,
                });
            }
        }
    }
}

fn collect_go_matches(
    file: &str,
    src: &str,
    matcher: &ScopeMatcher,
    out: &mut BTreeSet<MatchedScopeType>,
) {
    let Ok(parsed) = parse_go_file(src) else {
        return;
    };
    for st in &parsed.structs {
        let hit = match matcher {
            ScopeMatcher::TypeName(t) => &st.name == t,
            ScopeMatcher::PathPrefix(p) => path_matches_prefix(file, p),
            ScopeMatcher::Extends(t) | ScopeMatcher::Implements(t) => st
                .fields
                .iter()
                .filter(|f| f.name.is_none())
                .any(|f| go_base_type_name(&f.ty) == *t),
        };
        if hit {
            out.insert(MatchedScopeType {
                type_name: st.name.clone(),
                file: file.to_string(),
                language: Language::Go,
            });
        }
    }
}

fn collect_java_matches(
    file: &str,
    src: &str,
    matcher: &ScopeMatcher,
    out: &mut BTreeSet<MatchedScopeType>,
) {
    let Ok(parsed) = parse_java_file(src) else {
        return;
    };
    for cls in &parsed.classes {
        let hit = match matcher {
            ScopeMatcher::TypeName(t) => &cls.name == t,
            ScopeMatcher::PathPrefix(p) => path_matches_prefix(file, p),
            ScopeMatcher::Extends(t) => cls
                .superclass
                .as_deref()
                .is_some_and(|s| java_simple_type_name(s) == *t),
            ScopeMatcher::Implements(t) => {
                cls.interfaces
                    .iter()
                    .any(|i| java_simple_type_name(i) == *t)
                    || cls
                        .superclass
                        .as_deref()
                        .is_some_and(|s| java_simple_type_name(s) == *t)
            }
        };
        if hit {
            out.insert(MatchedScopeType {
                type_name: cls.name.clone(),
                file: file.to_string(),
                language: Language::Java,
            });
        }
    }
}

fn path_matches_prefix(file: &str, raw_prefix: &str) -> bool {
    let norm_prefix = normalize_rel_path(raw_prefix)
        .trim_end_matches("/**")
        .trim_end_matches("/*")
        .trim_end_matches('*')
        .to_string();
    file == norm_prefix || file.starts_with(&norm_prefix)
}
