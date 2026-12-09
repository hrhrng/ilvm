//! TypeScript / JavaScript Pure-Function Discriminated-Union FSM Extractor & Spread-Leak Analyzer.
//!
//! Strictly pure, zero-I/O, `#![forbid(unsafe_code)]`, and 100% alpha-invariant on user
//! identifiers (zero domain/identifier wordlists).
//!
//! Discovers Sans-I/O pure-function reducers and transition-table state machines:
//!   `(state: DiscriminatedUnion, action: ActionUnion, ...) => DiscriminatedUnion | Wrapper | null`
//!
//! Capabilities:
//! 1. **Discriminated-Union ADT Resolution**: resolves `type` unions, intersections
//!    (`BaseFields & { tag: "a" }`), nested aliases, interfaces, and multi-literal tags
//!    (`tag: "completed" | "failed" | "cancelled"`) to discover the discriminant property key,
//!    all finite variants, and per-variant exclusive keys.
//! 2. **Transition Extraction (Table + Branching)**: extracts both:
//!    - Style A: transition tables (`TABLE[action.tag][state.tag]` with literal targets, arrow
//!      rules, helper rule functions, conditional guards, and identity `(s) => s` entries);
//!    - Style B: direct `if` / `else if` / `switch` / ternary reducers (optionally gated by
//!      `!(action.tag in TABLE[state.tag])`) into valid, BFS-checkable `.ilvm` models.
//! 3. **Structural Cross-Variant Spread Leak Detection (`cross_variant_field_leak`)**:
//!    flags pure transitions that spread `...state` (directly or via a copied base object) into a
//!    different union variant without stripping keys exclusive to other source variants.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, BinaryOperator, Declaration, ExportDefaultDeclarationKind, Expression,
    Function, LogicalOperator, ObjectPropertyKind, PropertyKey, Statement, TSInterfaceDeclaration,
    TSLiteral, TSSignature, TSType, TSTypeName, UnaryOperator, VariableDeclaration,
};
use oxc_parser::Parser;
use oxc_span::SourceType;

use crate::extract::{
    AbsCond, AbsStmt, ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm,
    byte_offset_to_line, collect_annotation_invariants, render_extracted_ilvm,
    sanitize_lower_ident, to_snake_module,
};
use crate::model::{AstFinding, AstScanReport, FindingKind, Language, Severity};
use crate::ts_closure::sanitize_ts_enum_variant;

const MAX_TYPE_RESOLVE_DEPTH: usize = 8;
const MAX_UNION_BRANCHES: usize = 32;

// ---------------------------------------------------------------------------
// 1. Discriminated Union & Interface Type Index
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
struct PropSpec {
    literal_strings: Vec<String>,
    is_optional: bool,
}

type BranchProps = BTreeMap<String, PropSpec>;

#[derive(Debug, Clone)]
struct DiscriminatedUnionDef {
    name: String,
    tag_key: String,
    /// Ordered `(raw_literal, ilvm_pascal_variant)` pairs.
    variants: Vec<(String, String)>,
    /// `raw_literal -> set of property keys valid on this variant`.
    variant_keys: BTreeMap<String, BTreeSet<String>>,
    /// `prop_key -> set of raw_literals` for keys that exist on SOME variants and NOT all.
    exclusive_keys: BTreeMap<String, BTreeSet<String>>,
}

struct TsTypeIndex<'a> {
    aliases: BTreeMap<String, &'a TSType<'a>>,
    interfaces: BTreeMap<String, &'a TSInterfaceDeclaration<'a>>,
    unions: BTreeMap<String, DiscriminatedUnionDef>,
}

impl<'a> TsTypeIndex<'a> {
    fn build(stmts: &'a [Statement<'a>]) -> Self {
        let mut aliases = BTreeMap::new();
        let mut interfaces = BTreeMap::new();
        for stmt in stmts {
            match stmt {
                Statement::TSTypeAliasDeclaration(ta) => {
                    aliases.insert(ta.id.name.as_str().to_string(), &ta.type_annotation);
                }
                Statement::TSInterfaceDeclaration(iface) => {
                    interfaces.insert(iface.id.name.as_str().to_string(), iface.as_ref());
                }
                Statement::ExportDeclaration(exp) => match &exp.declaration {
                    Declaration::TSTypeAliasDeclaration(ta) => {
                        aliases.insert(ta.id.name.as_str().to_string(), &ta.type_annotation);
                    }
                    Declaration::TSInterfaceDeclaration(iface) => {
                        interfaces.insert(iface.id.name.as_str().to_string(), iface.as_ref());
                    }
                    _ => {}
                },
                _ => {}
            }
        }

        let mut idx = Self {
            aliases,
            interfaces,
            unions: BTreeMap::new(),
        };

        let alias_names: Vec<String> = idx.aliases.keys().cloned().collect();
        for name in alias_names {
            if let Some(ty) = idx.aliases.get(&name).copied()
                && let Some(def) = idx.analyze_discriminated_union(&name, ty)
            {
                idx.unions.insert(name, def);
            }
        }
        idx
    }

    fn resolve_branches(&self, ty: &'a TSType<'a>, depth: usize) -> Option<Vec<BranchProps>> {
        if depth > MAX_TYPE_RESOLVE_DEPTH {
            return None;
        }
        match ty {
            TSType::TSParenthesizedType(p) => self.resolve_branches(&p.type_annotation, depth + 1),
            TSType::TSTypeLiteral(lit) => {
                let mut base: BranchProps = BTreeMap::new();
                let mut split_prop: Option<(String, Vec<String>)> = None;
                for member in &lit.members {
                    let TSSignature::TSPropertySignature(ps) = member else {
                        continue;
                    };
                    let Some(k) = prop_key_name(&ps.key) else {
                        continue;
                    };
                    let lits = ps
                        .type_annotation
                        .as_ref()
                        .map(|ann| self.extract_prop_type(&ann.type_annotation, depth + 1))
                        .unwrap_or_default();
                    if !ps.optional
                        && lits.len() >= 2
                        && lits.len() <= MAX_UNION_BRANCHES
                        && split_prop.is_none()
                    {
                        split_prop = Some((k.clone(), lits.clone()));
                    }
                    base.insert(
                        k,
                        PropSpec {
                            literal_strings: lits,
                            is_optional: ps.optional,
                        },
                    );
                }
                if let Some((sk, vals)) = split_prop {
                    let mut branches = Vec::with_capacity(vals.len());
                    for v in vals {
                        let mut b = base.clone();
                        b.insert(
                            sk.clone(),
                            PropSpec {
                                literal_strings: vec![v],
                                is_optional: false,
                            },
                        );
                        branches.push(b);
                    }
                    Some(branches)
                } else {
                    Some(vec![base])
                }
            }
            TSType::TSUnionType(u) => {
                let mut out = Vec::new();
                for member in &u.types {
                    if matches!(member, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_)) {
                        continue;
                    }
                    let sub = self.resolve_branches(member, depth + 1)?;
                    out.extend(sub);
                    if out.len() > MAX_UNION_BRANCHES {
                        return None;
                    }
                }
                if out.is_empty() { None } else { Some(out) }
            }
            TSType::TSIntersectionType(inter) => {
                let mut acc: Vec<BranchProps> = vec![BTreeMap::new()];
                for member in &inter.types {
                    let sub = self.resolve_branches(member, depth + 1)?;
                    let mut next = Vec::new();
                    for left in &acc {
                        for right in &sub {
                            let mut merged = left.clone();
                            for (k, v) in right {
                                merged.insert(k.clone(), v.clone());
                            }
                            next.push(merged);
                            if next.len() > MAX_UNION_BRANCHES {
                                return None;
                            }
                        }
                    }
                    acc = next;
                }
                Some(acc)
            }
            TSType::TSTypeReference(tr) => {
                let name = ts_type_name_ident(&tr.type_name)?;
                if let Some(target) = self.aliases.get(name).copied() {
                    return self.resolve_branches(target, depth + 1);
                }
                if let Some(iface) = self.interfaces.get(name).copied() {
                    let mut props = BTreeMap::new();
                    for member in &iface.body.body {
                        if let TSSignature::TSPropertySignature(ps) = member
                            && let Some(k) = prop_key_name(&ps.key)
                        {
                            let lits = ps
                                .type_annotation
                                .as_ref()
                                .map(|ann| self.extract_prop_type(&ann.type_annotation, depth + 1))
                                .unwrap_or_default();
                            props.insert(
                                k,
                                PropSpec {
                                    literal_strings: lits,
                                    is_optional: ps.optional,
                                },
                            );
                        }
                    }
                    return Some(vec![props]);
                }
                None
            }
            _ => None,
        }
    }

    fn extract_prop_type(&self, ty: &'a TSType<'a>, depth: usize) -> Vec<String> {
        if depth > MAX_TYPE_RESOLVE_DEPTH {
            return Vec::new();
        }
        match ty {
            TSType::TSParenthesizedType(p) => self.extract_prop_type(&p.type_annotation, depth + 1),
            TSType::TSLiteralType(lit) => match &lit.literal {
                TSLiteral::StringLiteral(s) => s
                    .value
                    .as_str()
                    .map(|v| vec![v.to_string()])
                    .unwrap_or_default(),
                _ => Vec::new(),
            },
            TSType::TSUnionType(u) => {
                let mut lits = Vec::new();
                for m in &u.types {
                    if matches!(m, TSType::TSNullKeyword(_) | TSType::TSUndefinedKeyword(_)) {
                        continue;
                    }
                    let sub_lits = self.extract_prop_type(m, depth + 1);
                    if sub_lits.is_empty() {
                        return Vec::new();
                    }
                    lits.extend(sub_lits);
                }
                lits
            }
            TSType::TSTypeReference(tr) => {
                if let Some(name) = ts_type_name_ident(&tr.type_name)
                    && let Some(target) = self.aliases.get(name).copied()
                {
                    return self.extract_prop_type(target, depth + 1);
                }
                Vec::new()
            }
            _ => Vec::new(),
        }
    }

    fn analyze_discriminated_union(
        &self,
        name: &str,
        ty: &'a TSType<'a>,
    ) -> Option<DiscriminatedUnionDef> {
        let branches = self.resolve_branches(ty, 0)?;
        if branches.len() < 2 || branches.len() > MAX_UNION_BRANCHES {
            return None;
        }
        // Find a property key present (non-optional) in EVERY branch with a single distinct string literal.
        let candidate_keys: Vec<String> = branches[0]
            .iter()
            .filter(|(_, spec)| !spec.is_optional && spec.literal_strings.len() == 1)
            .map(|(k, _)| k.clone())
            .collect();

        let mut chosen_tag: Option<(String, Vec<(String, String)>)> = None;
        for key in candidate_keys {
            let mut raw_seen = BTreeSet::new();
            let mut ilvm_seen = BTreeSet::new();
            let mut pairs = Vec::new();
            let mut ok = true;
            for b in &branches {
                let Some(spec) = b.get(&key) else {
                    ok = false;
                    break;
                };
                if spec.is_optional || spec.literal_strings.len() != 1 {
                    ok = false;
                    break;
                }
                let raw = &spec.literal_strings[0];
                let Some(ilvm_v) = sanitize_ts_enum_variant(raw) else {
                    ok = false;
                    break;
                };
                if !raw_seen.insert(raw.clone()) || !ilvm_seen.insert(ilvm_v.clone()) {
                    ok = false;
                    break;
                }
                pairs.push((raw.clone(), ilvm_v));
            }
            if ok && pairs.len() >= 2 {
                chosen_tag = Some((key, pairs));
                break;
            }
        }

        let (tag_key, variants) = chosen_tag?;
        let mut variant_keys: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut key_owners: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

        for (b, (raw_lit, _)) in branches.iter().zip(variants.iter()) {
            let keys: BTreeSet<String> = b.keys().cloned().collect();
            for k in b.keys() {
                key_owners
                    .entry(k.clone())
                    .or_default()
                    .insert(raw_lit.clone());
            }
            variant_keys.insert(raw_lit.clone(), keys);
        }

        let total = variants.len();
        let exclusive_keys: BTreeMap<String, BTreeSet<String>> = key_owners
            .into_iter()
            .filter(|(k, owners)| k != &tag_key && !owners.is_empty() && owners.len() < total)
            .collect();

        Some(DiscriminatedUnionDef {
            name: name.to_string(),
            tag_key,
            variants,
            variant_keys,
            exclusive_keys,
        })
    }

    /// True if `ret_ty` returns `target_union` directly, in a nullable union (`T | null`),
    /// or inside a wrapper object/interface that has a property typed as `target_union`.
    fn return_type_carries_union(&self, ret_ty: &'a TSType<'a>, target_union: &str, depth: usize) -> bool {
        if depth > 4 {
            return false;
        }
        match ret_ty {
            TSType::TSParenthesizedType(p) => {
                self.return_type_carries_union(&p.type_annotation, target_union, depth + 1)
            }
            TSType::TSUnionType(u) => u
                .types
                .iter()
                .any(|m| self.return_type_carries_union(m, target_union, depth + 1)),
            TSType::TSTypeReference(tr) => {
                let Some(name) = ts_type_name_ident(&tr.type_name) else {
                    return false;
                };
                if name == target_union {
                    return true;
                }
                if let Some(iface) = self.interfaces.get(name).copied() {
                    return iface.body.body.iter().any(|m| {
                        matches!(m, TSSignature::TSPropertySignature(ps)
                            if ps.type_annotation.as_ref().is_some_and(|a| {
                                self.return_type_carries_union(&a.type_annotation, target_union, depth + 1)
                            }))
                    });
                }
                if let Some(alias) = self.aliases.get(name).copied() {
                    return self.return_type_carries_union(alias, target_union, depth + 1);
                }
                false
            }
            TSType::TSTypeLiteral(lit) => lit.members.iter().any(|m| {
                matches!(m, TSSignature::TSPropertySignature(ps)
                    if ps.type_annotation.as_ref().is_some_and(|a| {
                        self.return_type_carries_union(&a.type_annotation, target_union, depth + 1)
                    }))
            }),
            _ => false,
        }
    }
}

// ---------------------------------------------------------------------------
// 2. Top-Level Constants (Transition Tables, Helper Rules, Initializers)
// ---------------------------------------------------------------------------

struct PureFileContext<'a> {
    type_index: TsTypeIndex<'a>,
    /// `const NAME = { k1: { k2: expr } }`
    nested_tables: BTreeMap<String, BTreeMap<String, BTreeMap<String, &'a Expression<'a>>>>,
    /// `const NAME = (state, action) => ...`
    helper_exprs: BTreeMap<String, &'a Expression<'a>>,
    /// `state_union_name -> initial raw variant literal` from 0-arg initializer functions.
    initial_variants: BTreeMap<String, String>,
}

impl<'a> PureFileContext<'a> {
    fn build(stmts: &'a [Statement<'a>]) -> Self {
        let type_index = TsTypeIndex::build(stmts);
        let mut nested_tables = BTreeMap::new();
        let mut helper_exprs = BTreeMap::new();
        let mut initial_variants = BTreeMap::new();

        for stmt in stmts {
            match stmt {
                Statement::VariableDeclaration(vd) => {
                    collect_var_tables_and_helpers(vd, &mut nested_tables, &mut helper_exprs);
                }
                Statement::FunctionDeclaration(f) => {
                    collect_initializer_fn(f, &type_index, &mut initial_variants);
                }
                Statement::ExportDeclaration(exp) => match &exp.declaration {
                    Declaration::VariableDeclaration(vd) => {
                        collect_var_tables_and_helpers(vd, &mut nested_tables, &mut helper_exprs);
                    }
                    Declaration::FunctionDeclaration(f) => {
                        collect_initializer_fn(f, &type_index, &mut initial_variants);
                    }
                    _ => {}
                },
                _ => {}
            }
        }

        Self {
            type_index,
            nested_tables,
            helper_exprs,
            initial_variants,
        }
    }
}

fn collect_var_tables_and_helpers<'a>(
    vd: &'a VariableDeclaration<'a>,
    tables: &mut BTreeMap<String, BTreeMap<String, BTreeMap<String, &'a Expression<'a>>>>,
    helpers: &mut BTreeMap<String, &'a Expression<'a>>,
) {
    for decl in &vd.declarations {
        let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id else {
            continue;
        };
        let Some(init) = &decl.init else {
            continue;
        };
        let unwrapped = unwrap_ts_expr(init);
        let name = id.name.as_str().to_string();
        if let Expression::ObjectExpression(outer) = unwrapped {
            let mut outer_map: BTreeMap<String, BTreeMap<String, &'a Expression<'a>>> =
                BTreeMap::new();
            for prop in &outer.properties {
                let ObjectPropertyKind::ObjectProperty(op) = prop else {
                    continue;
                };
                let Some(ok) = prop_key_name(&op.key) else {
                    continue;
                };
                if let Expression::ObjectExpression(inner) = unwrap_ts_expr(&op.value) {
                    let mut inner_map = BTreeMap::new();
                    for ip in &inner.properties {
                        let ObjectPropertyKind::ObjectProperty(iop) = ip else {
                            continue;
                        };
                        if let Some(ik) = prop_key_name(&iop.key) {
                            inner_map.insert(ik, unwrap_ts_expr(&iop.value));
                        }
                    }
                    outer_map.insert(ok, inner_map);
                }
            }
            if outer_map.len() >= 2 {
                tables.insert(name, outer_map);
                continue;
            }
        }
        if matches!(
            unwrapped,
            Expression::ArrowFunctionExpression(_) | Expression::FunctionExpression(_)
        ) {
            helpers.insert(name, unwrapped);
        }
    }
}

fn collect_initializer_fn<'a>(
    f: &'a Function<'a>,
    type_index: &TsTypeIndex<'a>,
    out: &mut BTreeMap<String, String>,
) {
    if f.r#async || !f.params.items.is_empty() {
        return;
    }
    let Some(ret_ty) = f.return_type.as_ref().map(|r| &r.type_annotation) else {
        return;
    };
    let Some(ret_name) = extract_direct_type_ref(ret_ty) else {
        return;
    };
    let Some(union) = type_index.unions.get(ret_name) else {
        return;
    };
    let Some(body) = &f.body else {
        return;
    };
    for stmt in &body.statements {
        if let Statement::ReturnStatement(ret) = stmt
            && let Some(arg) = &ret.argument
            && let Some(lit) = extract_tag_literal_from_obj(unwrap_ts_expr(arg), &union.tag_key)
            && union.variant_keys.contains_key(&lit)
        {
            out.entry(union.name.clone()).or_insert(lit);
            return;
        }
    }
}

// ---------------------------------------------------------------------------
// 3. Discovered Pure Transition Function Descriptor
// ---------------------------------------------------------------------------

struct PureTransitionFn<'a> {
    name: String,
    start_offset: u32,
    end_offset: u32,
    state_param_name: String,
    state_union: DiscriminatedUnionDef,
    action_param_name: Option<String>,
    action_union: Option<DiscriminatedUnionDef>,
    stmts: &'a [Statement<'a>],
}

fn discover_pure_transition_fns<'a>(
    stmts: &'a [Statement<'a>],
    type_index: &TsTypeIndex<'a>,
) -> Vec<PureTransitionFn<'a>> {
    let mut out = Vec::new();
    for stmt in stmts {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id
                    && let Some(pt) = try_match_pure_fn(id.name.as_str(), f, type_index)
                {
                    out.push(pt);
                }
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id
                        && let Some(pt) = try_match_pure_fn(id.name.as_str(), f, type_index)
                    {
                        out.push(pt);
                    }
                }
                Declaration::VariableDeclaration(vd) => {
                    collect_pure_arrow_fns(vd, type_index, &mut out);
                }
                _ => {}
            },
            Statement::ExportDefaultDeclaration(exp) => {
                if let ExportDefaultDeclarationKind::FunctionDeclaration(f) = &exp.declaration {
                    let name = f
                        .id
                        .as_ref()
                        .map(|id| id.name.as_str())
                        .unwrap_or("defaultTransition");
                    if let Some(pt) = try_match_pure_fn(name, f, type_index) {
                        out.push(pt);
                    }
                }
            }
            Statement::VariableDeclaration(vd) => {
                collect_pure_arrow_fns(vd, type_index, &mut out);
            }
            _ => {}
        }
    }
    out
}

fn collect_pure_arrow_fns<'a>(
    vd: &'a VariableDeclaration<'a>,
    type_index: &TsTypeIndex<'a>,
    out: &mut Vec<PureTransitionFn<'a>>,
) {
    for decl in &vd.declarations {
        let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id else {
            continue;
        };
        let Some(init) = &decl.init else {
            continue;
        };
        if let Expression::ArrowFunctionExpression(af) = unwrap_ts_expr(init)
            && !af.r#async
            && let ArrowFunctionBody::FunctionBody(fb) = &af.body
            && let Some(ret) = &af.return_type
            && let Some((sp_name, state_u, ap_name, action_u)) =
                match_params_and_return(&af.params.items, &ret.type_annotation, type_index)
        {
            out.push(PureTransitionFn {
                name: id.name.as_str().to_string(),
                start_offset: decl.span.start,
                end_offset: decl.span.end,
                state_param_name: sp_name,
                state_union: state_u,
                action_param_name: ap_name,
                action_union: action_u,
                stmts: &fb.statements,
            });
        }
    }
}

fn try_match_pure_fn<'a>(
    name: &str,
    f: &'a Function<'a>,
    type_index: &TsTypeIndex<'a>,
) -> Option<PureTransitionFn<'a>> {
    if f.r#async {
        return None;
    }
    let body = f.body.as_ref()?;
    let ret = f.return_type.as_ref()?;
    let (sp_name, state_u, ap_name, action_u) =
        match_params_and_return(&f.params.items, &ret.type_annotation, type_index)?;
    Some(PureTransitionFn {
        name: name.to_string(),
        start_offset: f.span.start,
        end_offset: f.span.end,
        state_param_name: sp_name,
        state_union: state_u,
        action_param_name: ap_name,
        action_union: action_u,
        stmts: &body.statements,
    })
}

fn match_params_and_return<'a>(
    params: &'a oxc_allocator::Vec<'a, oxc_ast::ast::FormalParameter<'a>>,
    ret_ty: &'a TSType<'a>,
    type_index: &TsTypeIndex<'a>,
) -> Option<(
    String,
    DiscriminatedUnionDef,
    Option<String>,
    Option<DiscriminatedUnionDef>,
)> {
    if params.is_empty() {
        return None;
    }
    let mut state_match: Option<(usize, String, DiscriminatedUnionDef)> = None;
    for (idx, p) in params.iter().enumerate() {
        let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &p.pattern else {
            continue;
        };
        let Some(ann) = &p.type_annotation else {
            continue;
        };
        if let Some(tname) = extract_direct_type_ref(&ann.type_annotation)
            && let Some(u) = type_index.unions.get(tname)
            && type_index.return_type_carries_union(ret_ty, &u.name, 0)
        {
            state_match = Some((idx, id.name.as_str().to_string(), u.clone()));
            break;
        }
    }
    let (state_idx, sp_name, state_u) = state_match?;

    let mut action_param_name = None;
    let mut action_union = None;
    for (idx, p) in params.iter().enumerate() {
        if idx == state_idx {
            continue;
        }
        let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &p.pattern else {
            continue;
        };
        if let Some(ann) = &p.type_annotation
            && let Some(tname) = extract_direct_type_ref(&ann.type_annotation)
            && let Some(u) = type_index.unions.get(tname)
        {
            action_param_name = Some(id.name.as_str().to_string());
            action_union = Some(u.clone());
            break;
        }
        if action_param_name.is_none() {
            action_param_name = Some(id.name.as_str().to_string());
        }
    }

    Some((sp_name, state_u, action_param_name, action_union))
}

// ---------------------------------------------------------------------------
// 4. Tier 1 Scan: Structural Cross-Variant Spread Field Leak Detection
// ---------------------------------------------------------------------------

/// Scan a parsed TypeScript program for pure-function discriminated-union transition defects
/// (specifically `cross_variant_field_leak`: spreading `...state` into a target union variant
/// without stripping properties exclusive to other source variants).
pub(crate) fn scan_ts_pure_fsms(
    file: &str,
    src: &str,
    program_body: &[Statement<'_>],
    report: &mut AstScanReport,
) {
    let ctx = PureFileContext::build(program_body);
    let fns = discover_pure_transition_fns(program_body, &ctx.type_index);
    for pfn in &fns {
        if pfn.state_union.exclusive_keys.is_empty() {
            continue;
        }
        let mut spread_aliases: BTreeSet<String> = BTreeSet::new();
        spread_aliases.insert(pfn.state_param_name.clone());
        let mut deleted_keys: BTreeSet<String> = BTreeSet::new();
        let mut leaked_all: BTreeSet<String> = BTreeSet::new();
        let mut first_leak_line: Option<usize> = None;
        let mut sample_target: Option<String> = None;

        collect_spread_leaks_in_stmts(
            pfn.stmts,
            src,
            &pfn.state_union,
            &pfn.state_param_name,
            &mut spread_aliases,
            &mut deleted_keys,
            None,
            &mut leaked_all,
            &mut first_leak_line,
            &mut sample_target,
        );

        if !leaked_all.is_empty() {
            let line = first_leak_line
                .unwrap_or_else(|| byte_offset_to_line(src, pfn.start_offset as usize));
            let leaked_vec: Vec<String> = leaked_all.into_iter().collect();
            let target_desc = sample_target.unwrap_or_else(|| "target".to_string());
            report.findings.push(AstFinding {
                file: file.to_string(),
                line,
                language: Language::TypeScript,
                severity: Severity::High,
                kind: FindingKind::EarlyReturnStateTear,
                type_name: pfn.name.clone(),
                method_name: Some(pfn.state_union.name.clone()),
                caller_scope: Some("public".to_string()),
                fields: leaked_vec.clone(),
                patterns: vec!["cross_variant_field_leak".to_string()],
                summary: format!(
                    "pure transition `{}` spreads `{}` into variant `\"{}\"` of `{}` without stripping variant-exclusive key(s) [{}]",
                    pfn.name,
                    pfn.state_param_name,
                    target_desc,
                    pfn.state_union.name,
                    leaked_vec.join(", ")
                ),
                fix_hint: format!(
                    "Construct the next `{}` variant explicitly from shared base fields (or omit/delete variant-exclusive keys) instead of spreading `...{}` across union variants.",
                    pfn.state_union.name, pfn.state_param_name
                ),
            });
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_spread_leaks_in_stmts(
    stmts: &[Statement<'_>],
    src: &str,
    union: &DiscriminatedUnionDef,
    state_param: &str,
    spread_aliases: &mut BTreeSet<String>,
    deleted_keys: &mut BTreeSet<String>,
    known_source_variant: Option<&str>,
    leaked_all: &mut BTreeSet<String>,
    first_leak_line: &mut Option<usize>,
    sample_target: &mut Option<String>,
) {
    for stmt in stmts {
        match stmt {
            Statement::VariableDeclaration(vd) => {
                for decl in &vd.declarations {
                    if let oxc_ast::ast::BindingPattern::BindingIdentifier(id) = &decl.id
                        && let Some(init) = &decl.init
                    {
                        let u = unwrap_ts_expr(init);
                        if obj_spreads_any(u, spread_aliases) {
                            // If the object literal itself ALSO sets the discriminant tag, check it directly;
                            // otherwise it's a base copy alias like `const fields = { ...current, revision: ... }`.
                            if let Some(target_lit) =
                                extract_tag_literal_from_obj(u, &union.tag_key)
                            {
                                record_leak_for_target(
                                    union,
                                    &target_lit,
                                    known_source_variant,
                                    deleted_keys,
                                    byte_offset_to_line(src, decl.span.start as usize),
                                    leaked_all,
                                    first_leak_line,
                                    sample_target,
                                );
                            } else {
                                spread_aliases.insert(id.name.as_str().to_string());
                            }
                        } else {
                            check_expr_for_spread_leaks(
                                u,
                                src,
                                union,
                                spread_aliases,
                                deleted_keys,
                                known_source_variant,
                                leaked_all,
                                first_leak_line,
                                sample_target,
                            );
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                // Track `delete result.exclusiveKey`
                if let Expression::UnaryExpression(ue) = &es.expression
                    && ue.operator == UnaryOperator::Delete
                    && let Some(mem) = ue.argument.as_member_expression()
                    && let Some(prop) = mem.static_property_name()
                {
                    if let Some(s) = prop.as_str() {
                        deleted_keys.insert(s.to_string());
                    }
                    continue;
                }
                check_expr_for_spread_leaks(
                    &es.expression,
                    src,
                    union,
                    spread_aliases,
                    deleted_keys,
                    known_source_variant,
                    leaked_all,
                    first_leak_line,
                    sample_target,
                );
            }
            Statement::ReturnStatement(ret) => {
                if let Some(arg) = &ret.argument {
                    check_expr_for_spread_leaks(
                        arg,
                        src,
                        union,
                        spread_aliases,
                        deleted_keys,
                        known_source_variant,
                        leaked_all,
                        first_leak_line,
                        sample_target,
                    );
                }
            }
            Statement::BlockStatement(bs) => {
                collect_spread_leaks_in_stmts(
                    &bs.body,
                    src,
                    union,
                    state_param,
                    spread_aliases,
                    deleted_keys,
                    known_source_variant,
                    leaked_all,
                    first_leak_line,
                    sample_target,
                );
            }
            Statement::IfStatement(ifs) => {
                let narrowed = extract_state_eq_literal(&ifs.test, state_param, &union.tag_key)
                    .or_else(|| known_source_variant.map(ToString::to_string));
                collect_spread_leaks_in_stmts(
                    std::slice::from_ref(&ifs.consequent),
                    src,
                    union,
                    state_param,
                    spread_aliases,
                    deleted_keys,
                    narrowed.as_deref(),
                    leaked_all,
                    first_leak_line,
                    sample_target,
                );
                if let Some(alt) = &ifs.alternate {
                    collect_spread_leaks_in_stmts(
                        std::slice::from_ref(alt),
                        src,
                        union,
                        state_param,
                        spread_aliases,
                        deleted_keys,
                        known_source_variant,
                        leaked_all,
                        first_leak_line,
                        sample_target,
                    );
                }
            }
            Statement::SwitchStatement(sw) => {
                let is_state_tag_switch =
                    expr_is_prop_of(&sw.discriminant, state_param, &union.tag_key);
                for case in &sw.cases {
                    let case_lit = if is_state_tag_switch {
                        case.test.as_ref().and_then(extract_string_literal)
                    } else {
                        known_source_variant.map(ToString::to_string)
                    };
                    collect_spread_leaks_in_stmts(
                        &case.consequent,
                        src,
                        union,
                        state_param,
                        spread_aliases,
                        deleted_keys,
                        case_lit.as_deref(),
                        leaked_all,
                        first_leak_line,
                        sample_target,
                    );
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_expr_for_spread_leaks(
    expr: &Expression<'_>,
    src: &str,
    union: &DiscriminatedUnionDef,
    spread_aliases: &BTreeSet<String>,
    deleted_keys: &BTreeSet<String>,
    known_source_variant: Option<&str>,
    leaked_all: &mut BTreeSet<String>,
    first_leak_line: &mut Option<usize>,
    sample_target: &mut Option<String>,
) {
    let expr = unwrap_ts_expr(expr);
    match expr {
        Expression::ObjectExpression(oe) => {
            if obj_spreads_any(expr, spread_aliases) {
                for target_lit in extract_all_tag_literals_from_obj(oe, &union.tag_key) {
                    record_leak_for_target(
                        union,
                        &target_lit,
                        known_source_variant,
                        deleted_keys,
                        byte_offset_to_line(src, oe.span.start as usize),
                        leaked_all,
                        first_leak_line,
                        sample_target,
                    );
                }
            } else {
                for p in &oe.properties {
                    if let ObjectPropertyKind::ObjectProperty(op) = p {
                        check_expr_for_spread_leaks(
                            &op.value,
                            src,
                            union,
                            spread_aliases,
                            deleted_keys,
                            known_source_variant,
                            leaked_all,
                            first_leak_line,
                            sample_target,
                        );
                    }
                }
            }
        }
        Expression::AssignmentExpression(ae) => {
            check_expr_for_spread_leaks(
                &ae.right,
                src,
                union,
                spread_aliases,
                deleted_keys,
                known_source_variant,
                leaked_all,
                first_leak_line,
                sample_target,
            );
        }
        Expression::ConditionalExpression(ce) => {
            check_expr_for_spread_leaks(
                &ce.consequent,
                src,
                union,
                spread_aliases,
                deleted_keys,
                known_source_variant,
                leaked_all,
                first_leak_line,
                sample_target,
            );
            check_expr_for_spread_leaks(
                &ce.alternate,
                src,
                union,
                spread_aliases,
                deleted_keys,
                known_source_variant,
                leaked_all,
                first_leak_line,
                sample_target,
            );
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn record_leak_for_target(
    union: &DiscriminatedUnionDef,
    target_lit: &str,
    known_source_variant: Option<&str>,
    deleted_keys: &BTreeSet<String>,
    line: usize,
    leaked_all: &mut BTreeSet<String>,
    first_leak_line: &mut Option<usize>,
    sample_target: &mut Option<String>,
) {
    let Some(target_valid) = union.variant_keys.get(target_lit) else {
        return;
    };
    if let Some(src_var) = known_source_variant {
        if src_var == target_lit {
            return;
        }
        if let Some(src_keys) = union.variant_keys.get(src_var) {
            for k in src_keys {
                if k != &union.tag_key && !target_valid.contains(k) && !deleted_keys.contains(k) {
                    leaked_all.insert(k.clone());
                    if first_leak_line.is_none() {
                        *first_leak_line = Some(line);
                        *sample_target = Some(target_lit.to_string());
                    }
                }
            }
        }
    } else {
        for (k, owners) in &union.exclusive_keys {
            if !target_valid.contains(k)
                && !deleted_keys.contains(k)
                && owners.iter().any(|o| o != target_lit)
            {
                leaked_all.insert(k.clone());
                if first_leak_line.is_none() {
                    *first_leak_line = Some(line);
                    *sample_target = Some(target_lit.to_string());
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 5. Tier 2 Extraction: Pure TS Reducer / Transition-Table -> Valid `.ilvm`
// ---------------------------------------------------------------------------

/// Extract all pure-function discriminated-union FSMs from a single TypeScript file.
/// If `target_type` is `Some(name)`, matches either the transition function name or the
/// discriminated union state type name.
pub(crate) fn extract_ts_pure_fsms_from_file(
    file: &str,
    src: &str,
    target_type: Option<&str>,
) -> Vec<ExtractedFsm> {
    let allocator = Allocator::default();
    let source_type = SourceType::from_path(Path::new(file)).unwrap_or_else(|_| SourceType::ts());
    let ret = Parser::new(&allocator, src, source_type).parse();
    if !ret.diagnostics.is_empty() && ret.program.body.is_empty() {
        return Vec::new();
    }

    let ctx = PureFileContext::build(&ret.program.body);
    let fns = discover_pure_transition_fns(&ret.program.body, &ctx.type_index);
    let mut out = Vec::new();
    for pfn in &fns {
        if let Some(want) = target_type
            && pfn.name != want
            && pfn.state_union.name != want
        {
            continue;
        }
        if let Some(fsm) = build_pure_fsm(file, src, pfn, &ctx) {
            out.push(fsm);
        }
    }
    out
}

fn build_pure_fsm(
    file: &str,
    src: &str,
    pfn: &PureTransitionFn<'_>,
    ctx: &PureFileContext<'_>,
) -> Option<ExtractedFsm> {
    let state_enum_name = sanitize_ts_enum_variant(&pfn.state_union.name)
        .unwrap_or_else(|| "PureState".to_string());
    let tag_ilvm_field = sanitize_lower_ident(&pfn.state_union.tag_key, "phase");
    let variant_names: Vec<String> = pfn
        .state_union
        .variants
        .iter()
        .map(|(_, iv)| iv.clone())
        .collect();
    let raw_to_ilvm: BTreeMap<&str, &str> = pfn
        .state_union
        .variants
        .iter()
        .map(|(r, iv)| (r.as_str(), iv.as_str()))
        .collect();

    let init_raw = ctx
        .initial_variants
        .get(&pfn.state_union.name)
        .map(String::as_str)
        .unwrap_or_else(|| pfn.state_union.variants[0].0.as_str());
    let init_ilvm = raw_to_ilvm
        .get(init_raw)
        .copied()
        .unwrap_or(variant_names[0].as_str());

    let mut enums = BTreeMap::new();
    enums.insert(state_enum_name.clone(), variant_names.clone());

    let fields = vec![ExtractedField {
        source_name: pfn.state_union.tag_key.clone(),
        ilvm_name: tag_ilvm_field.clone(),
        domain: ExtractedFieldDomain::Enum {
            enum_name: state_enum_name.clone(),
            variants: variant_names.clone(),
        },
        init_expr: init_ilvm.to_string(),
        is_resource: false,
        is_atomic_bool: false,
        guarded_by: None,
    }];

    let line = byte_offset_to_line(src, pfn.start_offset as usize);
    let mut flows: Vec<ExtractedFlow> = Vec::new();

    // Strategy A: Table-driven dispatch `TABLE[action.tag][state.tag]`
    if let Some(table_name) = find_action_state_table_lookup(
        pfn.stmts,
        &pfn.state_param_name,
        &pfn.state_union.tag_key,
        pfn.action_param_name.as_deref(),
        pfn.action_union.as_ref().map(|u| u.tag_key.as_str()),
    ) && let Some(table) = ctx.nested_tables.get(&table_name)
    {
        let action_keys: Vec<String> = if let Some(au) = &pfn.action_union {
            au.variants.iter().map(|(r, _)| r.clone()).collect()
        } else {
            table.keys().cloned().collect()
        };
        let mut used_flow_names = BTreeSet::new();
        for act_key in action_keys {
            let Some(phase_map) = table.get(&act_key) else {
                continue;
            };
            let mut ext_idx = 0usize;
            let mut ext_params: Vec<(String, String)> = Vec::new();
            let mut body: Vec<AbsStmt> = Vec::new();
            for (raw_from, ilvm_from) in &pfn.state_union.variants {
                if let Some(rule_expr) = phase_map.get(raw_from) {
                    let target_outcome = resolve_rule_target(
                        rule_expr,
                        &pfn.state_union.tag_key,
                        &raw_to_ilvm,
                        &ctx.helper_exprs,
                        0,
                    );
                    match target_outcome {
                        RuleTarget::Always(target_ilvm) => {
                            let then_body = if target_ilvm == *ilvm_from {
                                vec![AbsStmt::ReturnOk]
                            } else {
                                vec![
                                    AbsStmt::Assign {
                                        ilvm_field: tag_ilvm_field.clone(),
                                        expr: target_ilvm,
                                    },
                                    AbsStmt::ReturnOk,
                                ]
                            };
                            body.push(AbsStmt::If {
                                cond: AbsCond::FieldEnumEq {
                                    ilvm_field: tag_ilvm_field.clone(),
                                    variant: ilvm_from.clone(),
                                },
                                then_body,
                                else_body: Vec::new(),
                            });
                        }
                        RuleTarget::Guarded(target_ilvm) => {
                            ext_idx += 1;
                            let cname = format!("cond_{ext_idx}");
                            ext_params.push((cname.clone(), "bool".to_string()));
                            body.push(AbsStmt::If {
                                cond: AbsCond::FieldEnumEq {
                                    ilvm_field: tag_ilvm_field.clone(),
                                    variant: ilvm_from.clone(),
                                },
                                then_body: vec![
                                    AbsStmt::If {
                                        cond: AbsCond::ExternalParam {
                                            param_name: cname,
                                            source_hint: "guard".to_string(),
                                        },
                                        then_body: vec![
                                            AbsStmt::Assign {
                                                ilvm_field: tag_ilvm_field.clone(),
                                                expr: target_ilvm,
                                            },
                                            AbsStmt::ReturnOk,
                                        ],
                                        else_body: Vec::new(),
                                    },
                                    AbsStmt::ReturnErr("guard_rejected".to_string()),
                                ],
                                else_body: Vec::new(),
                            });
                        }
                        RuleTarget::Identity => {
                            body.push(AbsStmt::If {
                                cond: AbsCond::FieldEnumEq {
                                    ilvm_field: tag_ilvm_field.clone(),
                                    variant: ilvm_from.clone(),
                                },
                                then_body: vec![AbsStmt::ReturnOk],
                                else_body: Vec::new(),
                            });
                        }
                    }
                }
            }
            body.push(AbsStmt::ReturnErr("illegal_transition".to_string()));

            let mut fname = sanitize_lower_ident(&act_key, "act");
            let mut suf = 2usize;
            while !used_flow_names.insert(fname.clone()) {
                fname = format!("{}_{suf}", sanitize_lower_ident(&act_key, "act"));
                suf += 1;
            }
            flows.push(ExtractedFlow {
                source_name: act_key,
                ilvm_name: fname,
                line,
                is_async: false,
                is_teardown: false,
                is_drop: false,
                is_mut_self: true,
                consumes_self: false,
                consumes_self_terminally: false,
                returns_result: true,
                params: Vec::new(),
                ext_params,
                body,
            });
        }
    }

    // Strategy B: Direct branching reducer (`if`/`else if`/`switch`/ternary, optionally gated by `action.tag in TABLE[state.tag]`)
    if flows.is_empty() {
        let gate_table = find_membership_gate_table(
            pfn.stmts,
            &pfn.state_param_name,
            &pfn.state_union.tag_key,
            pfn.action_param_name.as_deref(),
            pfn.action_union.as_ref().map(|u| u.tag_key.as_str()),
        )
        .and_then(|tname| ctx.nested_tables.get(&tname));

        let action_tag_key = pfn
            .action_union
            .as_ref()
            .map(|u| u.tag_key.clone())
            .or_else(|| {
                pfn.action_param_name
                    .as_deref()
                    .and_then(|ap| infer_action_tag_key(pfn.stmts, ap))
            });

        let action_keys: Vec<String> = if let Some(au) = &pfn.action_union {
            au.variants.iter().map(|(r, _)| r.clone()).collect()
        } else if let (Some(ap), Some(atk)) = (pfn.action_param_name.as_deref(), action_tag_key.as_deref()) {
            collect_compared_literals(pfn.stmts, ap, atk)
        } else {
            Vec::new()
        };

        let mut used_flow_names = BTreeSet::new();
        for act_key in action_keys {
            // Check allowed source phases from membership gate `!(signal.type in table[current.state])`
            let mut body: Vec<AbsStmt> = Vec::new();
            let mut ext_idx = 0usize;
            let mut ext_params: Vec<(String, String)> = Vec::new();

            if let Some(gt) = gate_table {
                let allowed_from: Vec<String> = pfn
                    .state_union
                    .variants
                    .iter()
                    .filter(|(raw_s, _)| {
                        gt.get(raw_s)
                            .is_some_and(|inner| inner.contains_key(&act_key))
                    })
                    .map(|(_, iv)| iv.clone())
                    .collect();
                if allowed_from.is_empty() {
                    body.push(AbsStmt::ReturnErr("illegal_transition".to_string()));
                } else {
                    let allowed_cond = build_enum_disjunction(&tag_ilvm_field, &allowed_from);
                    body.push(AbsStmt::If {
                        cond: AbsCond::Not(Box::new(allowed_cond)),
                        then_body: vec![AbsStmt::ReturnErr("illegal_transition".to_string())],
                        else_body: Vec::new(),
                    });
                }
            }

            let spec_ctx = BranchLowerCtx {
                state_param: &pfn.state_param_name,
                state_tag_key: &pfn.state_union.tag_key,
                tag_ilvm_field: &tag_ilvm_field,
                raw_to_ilvm: &raw_to_ilvm,
                action_param: pfn.action_param_name.as_deref(),
                action_tag_key: action_tag_key.as_deref(),
                fixed_action: &act_key,
            };
            lower_pure_branch_stmts(
                pfn.stmts,
                &spec_ctx,
                &mut ext_idx,
                &mut ext_params,
                &mut body,
            );

            if !body_contains_assign(&body) {
                continue;
            }

            let mut fname = sanitize_lower_ident(&act_key, "act");
            let mut suf = 2usize;
            while !used_flow_names.insert(fname.clone()) {
                fname = format!("{}_{suf}", sanitize_lower_ident(&act_key, "act"));
                suf += 1;
            }
            flows.push(ExtractedFlow {
                source_name: act_key,
                ilvm_name: fname,
                line,
                is_async: false,
                is_teardown: false,
                is_drop: false,
                is_mut_self: true,
                consumes_self: false,
                consumes_self_terminally: false,
                returns_result: true,
                params: Vec::new(),
                ext_params,
                body,
            });
        }
    }

    if flows.is_empty() {
        return None;
    }

    // Collect any explicit `@ilvm-invariant` / `@ilvm-eventually` annotations on the pure FSM
    let mut user_invariants = Vec::new();
    let mut user_liveness = Vec::new();
    let mut used_inv_ids = BTreeSet::new();
    let mut seen_inv_exprs = BTreeSet::new();
    let mut inv_seq = 1usize;
    let mut live_seq = 1usize;
    let u_start = byte_offset_to_line(src, pfn.start_offset as usize);
    let u_end = byte_offset_to_line(src, pfn.end_offset as usize).max(u_start);
    let _ = collect_annotation_invariants(
        src,
        &[(u_start, u_end)],
        &fields,
        &enums,
        false,
        false,
        &mut inv_seq,
        &mut live_seq,
        &mut used_inv_ids,
        &mut seen_inv_exprs,
        &mut user_invariants,
        &mut user_liveness,
    );

    let mut fsm = ExtractedFsm {
        file: file.to_string(),
        line,
        language: Language::TypeScript,
        type_name: pfn.name.clone(),
        module_name: to_snake_module(&pfn.name),
        enums,
        fields,
        has_teardown: false,
        ctor_name: Some("ts_pure_fsm".to_string()),
        ctor_params: Vec::new(),
        is_default_constructible: false,
        flows,
        user_invariants,
        user_liveness,
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
        ilvm_source: String::new(),
    };
    fsm.ilvm_source = render_extracted_ilvm(&fsm);
    Some(fsm)
}

// ---------------------------------------------------------------------------
// 6. AST Helpers for Pure Table & Branch Lowering
// ---------------------------------------------------------------------------

enum RuleTarget {
    Always(String),
    Guarded(String),
    Identity,
}

fn resolve_rule_target<'a>(
    expr: &'a Expression<'a>,
    tag_key: &str,
    raw_to_ilvm: &BTreeMap<&str, &str>,
    helpers: &BTreeMap<String, &'a Expression<'a>>,
    depth: usize,
) -> RuleTarget {
    if depth > 4 {
        return RuleTarget::Identity;
    }
    let expr = unwrap_ts_expr(expr);
    if let Some(s) = extract_string_literal(expr)
        && let Some(iv) = raw_to_ilvm.get(s.as_str())
    {
        return RuleTarget::Always((*iv).to_string());
    }
    if let Expression::Identifier(id) = expr
        && let Some(helper) = helpers.get(id.name.as_str()).copied()
    {
        return resolve_rule_target(helper, tag_key, raw_to_ilvm, helpers, depth + 1);
    }
    if let Expression::ArrowFunctionExpression(af) = expr {
        match &af.body {
            ArrowFunctionBody::FunctionBody(fb) => {
                for stmt in &fb.statements {
                    if let Statement::ReturnStatement(r) = stmt
                        && let Some(arg) = &r.argument
                    {
                        return resolve_rule_body_expr(arg, tag_key, raw_to_ilvm);
                    }
                }
            }
            other => {
                if let Some(e) = other.as_expression() {
                    return resolve_rule_body_expr(e, tag_key, raw_to_ilvm);
                }
            }
        }
    }
    if let Expression::FunctionExpression(fe) = expr
        && let Some(body) = &fe.body
    {
        for stmt in &body.statements {
            if let Statement::ReturnStatement(r) = stmt
                && let Some(arg) = &r.argument
            {
                return resolve_rule_body_expr(arg, tag_key, raw_to_ilvm);
            }
        }
    }
    RuleTarget::Identity
}

fn resolve_rule_body_expr(
    expr: &Expression<'_>,
    tag_key: &str,
    raw_to_ilvm: &BTreeMap<&str, &str>,
) -> RuleTarget {
    let expr = unwrap_ts_expr(expr);
    match expr {
        Expression::ObjectExpression(_) => {
            if let Some(lit) = extract_tag_literal_from_obj(expr, tag_key)
                && let Some(iv) = raw_to_ilvm.get(lit.as_str())
            {
                return RuleTarget::Always((*iv).to_string());
            }
            RuleTarget::Identity
        }
        Expression::ConditionalExpression(ce) => {
            let cons = unwrap_ts_expr(&ce.consequent);
            let alt = unwrap_ts_expr(&ce.alternate);
            if matches!(alt, Expression::NullLiteral(_))
                && let Some(lit) = extract_tag_literal_from_obj(cons, tag_key)
                && let Some(iv) = raw_to_ilvm.get(lit.as_str())
            {
                return RuleTarget::Guarded((*iv).to_string());
            }
            if matches!(cons, Expression::NullLiteral(_))
                && let Some(lit) = extract_tag_literal_from_obj(alt, tag_key)
                && let Some(iv) = raw_to_ilvm.get(lit.as_str())
            {
                return RuleTarget::Guarded((*iv).to_string());
            }
            if let Some(lit) = extract_tag_literal_from_obj(cons, tag_key)
                && let Some(iv) = raw_to_ilvm.get(lit.as_str())
            {
                return RuleTarget::Always((*iv).to_string());
            }
            RuleTarget::Identity
        }
        Expression::Identifier(_) => RuleTarget::Identity,
        _ => RuleTarget::Identity,
    }
}

fn find_action_state_table_lookup(
    stmts: &[Statement<'_>],
    state_param: &str,
    state_tag_key: &str,
    action_param: Option<&str>,
    action_tag_key: Option<&str>,
) -> Option<String> {
    let (ap, atk) = (action_param?, action_tag_key?);
    for stmt in stmts {
        if let Statement::VariableDeclaration(vd) = stmt {
            for decl in &vd.declarations {
                if let Some(init) = &decl.init
                    && let Some(t) = match_double_computed_table(
                        unwrap_ts_expr(init),
                        ap,
                        atk,
                        state_param,
                        state_tag_key,
                    )
                {
                    return Some(t);
                }
            }
        }
    }
    None
}

fn match_double_computed_table(
    expr: &Expression<'_>,
    outer_param: &str,
    outer_prop: &str,
    inner_param: &str,
    inner_prop: &str,
) -> Option<String> {
    let Expression::ComputedMemberExpression(outer) = unwrap_ts_expr(expr) else {
        return None;
    };
    if !expr_is_prop_of(&outer.expression, inner_param, inner_prop) {
        return None;
    }
    let Expression::ComputedMemberExpression(inner) = unwrap_ts_expr(&outer.object) else {
        return None;
    };
    if !expr_is_prop_of(&inner.expression, outer_param, outer_prop) {
        return None;
    }
    if let Expression::Identifier(id) = unwrap_ts_expr(&inner.object) {
        Some(id.name.as_str().to_string())
    } else {
        None
    }
}

fn find_membership_gate_table(
    stmts: &[Statement<'_>],
    state_param: &str,
    state_tag_key: &str,
    action_param: Option<&str>,
    action_tag_key: Option<&str>,
) -> Option<String> {
    let (ap, atk) = (action_param?, action_tag_key?);
    for stmt in stmts {
        if let Statement::IfStatement(ifs) = stmt
            && let Some(t) = extract_in_table_expr(&ifs.test, ap, atk, state_param, state_tag_key)
        {
            return Some(t);
        }
    }
    None
}

fn extract_in_table_expr(
    expr: &Expression<'_>,
    ap: &str,
    atk: &str,
    sp: &str,
    stk: &str,
) -> Option<String> {
    match unwrap_ts_expr(expr) {
        Expression::UnaryExpression(ue) if ue.operator == UnaryOperator::LogicalNot => {
            extract_in_table_expr(&ue.argument, ap, atk, sp, stk)
        }
        Expression::BinaryExpression(be) if be.operator == BinaryOperator::In => {
            if !expr_is_prop_of(&be.left, ap, atk) {
                return None;
            }
            let Expression::ComputedMemberExpression(cm) = unwrap_ts_expr(&be.right) else {
                return None;
            };
            if expr_is_prop_of(&cm.expression, sp, stk)
                && let Expression::Identifier(id) = unwrap_ts_expr(&cm.object)
            {
                return Some(id.name.as_str().to_string());
            }
            None
        }
        _ => None,
    }
}

struct BranchLowerCtx<'a> {
    state_param: &'a str,
    state_tag_key: &'a str,
    tag_ilvm_field: &'a str,
    raw_to_ilvm: &'a BTreeMap<&'a str, &'a str>,
    action_param: Option<&'a str>,
    action_tag_key: Option<&'a str>,
    fixed_action: &'a str,
}

enum EvalCond {
    AlwaysTrue,
    AlwaysFalse,
    Dynamic(AbsCond),
}

fn lower_pure_branch_stmts(
    stmts: &[Statement<'_>],
    ctx: &BranchLowerCtx<'_>,
    ext_idx: &mut usize,
    ext_params: &mut Vec<(String, String)>,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in stmts {
        match stmt {
            Statement::BlockStatement(bs) => {
                lower_pure_branch_stmts(&bs.body, ctx, ext_idx, ext_params, out);
            }
            Statement::IfStatement(ifs) => {
                let eval = eval_pure_cond(&ifs.test, ctx, ext_idx, ext_params);
                match eval {
                    EvalCond::AlwaysTrue => {
                        lower_pure_branch_stmts(
                            std::slice::from_ref(&ifs.consequent),
                            ctx,
                            ext_idx,
                            ext_params,
                            out,
                        );
                    }
                    EvalCond::AlwaysFalse => {
                        if let Some(alt) = &ifs.alternate {
                            lower_pure_branch_stmts(
                                std::slice::from_ref(alt),
                                ctx,
                                ext_idx,
                                ext_params,
                                out,
                            );
                        }
                    }
                    EvalCond::Dynamic(cond) => {
                        let mut then_body = Vec::new();
                        lower_pure_branch_stmts(
                            std::slice::from_ref(&ifs.consequent),
                            ctx,
                            ext_idx,
                            ext_params,
                            &mut then_body,
                        );
                        let mut else_body = Vec::new();
                        if let Some(alt) = &ifs.alternate {
                            lower_pure_branch_stmts(
                                std::slice::from_ref(alt),
                                ctx,
                                ext_idx,
                                ext_params,
                                &mut else_body,
                            );
                        }
                        if !then_body.is_empty() || !else_body.is_empty() {
                            out.push(AbsStmt::If {
                                cond,
                                then_body,
                                else_body,
                            });
                        }
                    }
                }
            }
            Statement::SwitchStatement(sw) => {
                if let (Some(ap), Some(atk)) = (ctx.action_param, ctx.action_tag_key)
                    && expr_is_prop_of(&sw.discriminant, ap, atk)
                {
                    let mut matched = false;
                    for case in &sw.cases {
                        if let Some(test) = &case.test
                            && extract_string_literal(test).as_deref() == Some(ctx.fixed_action)
                        {
                            lower_pure_branch_stmts(&case.consequent, ctx, ext_idx, ext_params, out);
                            matched = true;
                            break;
                        }
                    }
                    if !matched {
                        for case in &sw.cases {
                            if case.test.is_none() {
                                lower_pure_branch_stmts(
                                    &case.consequent,
                                    ctx,
                                    ext_idx,
                                    ext_params,
                                    out,
                                );
                            }
                        }
                    }
                } else if expr_is_prop_of(&sw.discriminant, ctx.state_param, ctx.state_tag_key) {
                    for case in &sw.cases {
                        if let Some(test) = &case.test
                            && let Some(lit) = extract_string_literal(test)
                            && let Some(iv) = ctx.raw_to_ilvm.get(lit.as_str())
                        {
                            let mut tbody = Vec::new();
                            lower_pure_branch_stmts(
                                &case.consequent,
                                ctx,
                                ext_idx,
                                ext_params,
                                &mut tbody,
                            );
                            if !tbody.is_empty() {
                                out.push(AbsStmt::If {
                                    cond: AbsCond::FieldEnumEq {
                                        ilvm_field: ctx.tag_ilvm_field.to_string(),
                                        variant: (*iv).to_string(),
                                    },
                                    then_body: tbody,
                                    else_body: Vec::new(),
                                });
                            }
                        }
                    }
                }
            }
            Statement::ExpressionStatement(es) => {
                if let Expression::AssignmentExpression(ae) = unwrap_ts_expr(&es.expression) {
                    lower_target_expr(&ae.right, ctx, ext_idx, ext_params, out, false);
                }
            }
            Statement::ReturnStatement(ret) => {
                let Some(arg) = &ret.argument else {
                    out.push(AbsStmt::ReturnErr("rejected".to_string()));
                    continue;
                };
                let arg = unwrap_ts_expr(arg);
                if matches!(arg, Expression::NullLiteral(_))
                    || matches!(arg, Expression::Identifier(id) if id.name == "undefined")
                {
                    out.push(AbsStmt::ReturnErr("rejected".to_string()));
                } else {
                    lower_target_expr(arg, ctx, ext_idx, ext_params, out, true);
                }
            }
            Statement::ThrowStatement(_) => {
                out.push(AbsStmt::ReturnErr("thrown".to_string()));
            }
            _ => {}
        }
    }
}

fn lower_target_expr(
    expr: &Expression<'_>,
    ctx: &BranchLowerCtx<'_>,
    ext_idx: &mut usize,
    ext_params: &mut Vec<(String, String)>,
    out: &mut Vec<AbsStmt>,
    emit_return_ok: bool,
) {
    let expr = unwrap_ts_expr(expr);
    match expr {
        Expression::ConditionalExpression(ce) => {
            let eval = eval_pure_cond(&ce.test, ctx, ext_idx, ext_params);
            match eval {
                EvalCond::AlwaysTrue => {
                    lower_target_expr(&ce.consequent, ctx, ext_idx, ext_params, out, emit_return_ok);
                }
                EvalCond::AlwaysFalse => {
                    lower_target_expr(&ce.alternate, ctx, ext_idx, ext_params, out, emit_return_ok);
                }
                EvalCond::Dynamic(cond) => {
                    let mut then_body = Vec::new();
                    lower_target_expr(
                        &ce.consequent,
                        ctx,
                        ext_idx,
                        ext_params,
                        &mut then_body,
                        emit_return_ok,
                    );
                    let mut else_body = Vec::new();
                    lower_target_expr(
                        &ce.alternate,
                        ctx,
                        ext_idx,
                        ext_params,
                        &mut else_body,
                        emit_return_ok,
                    );
                    out.push(AbsStmt::If {
                        cond,
                        then_body,
                        else_body,
                    });
                }
            }
        }
        Expression::ObjectExpression(oe) => {
            if let Some(prop_val) = find_obj_prop_expr(oe, ctx.state_tag_key) {
                lower_tag_value_expr(prop_val, ctx, ext_idx, ext_params, out, emit_return_ok);
            } else if emit_return_ok {
                out.push(AbsStmt::ReturnOk);
            }
        }
        _ => {
            if emit_return_ok {
                out.push(AbsStmt::ReturnOk);
            }
        }
    }
}

fn lower_tag_value_expr(
    val: &Expression<'_>,
    ctx: &BranchLowerCtx<'_>,
    ext_idx: &mut usize,
    ext_params: &mut Vec<(String, String)>,
    out: &mut Vec<AbsStmt>,
    emit_return_ok: bool,
) {
    let val = unwrap_ts_expr(val);
    if let Some(lit) = extract_string_literal(val)
        && let Some(iv) = ctx.raw_to_ilvm.get(lit.as_str())
    {
        out.push(AbsStmt::Assign {
            ilvm_field: ctx.tag_ilvm_field.to_string(),
            expr: (*iv).to_string(),
        });
        if emit_return_ok {
            out.push(AbsStmt::ReturnOk);
        }
        return;
    }
    if let Expression::ConditionalExpression(ce) = val {
        let eval = eval_pure_cond(&ce.test, ctx, ext_idx, ext_params);
        match eval {
            EvalCond::AlwaysTrue => {
                lower_tag_value_expr(&ce.consequent, ctx, ext_idx, ext_params, out, emit_return_ok);
            }
            EvalCond::AlwaysFalse => {
                lower_tag_value_expr(&ce.alternate, ctx, ext_idx, ext_params, out, emit_return_ok);
            }
            EvalCond::Dynamic(cond) => {
                let mut tb = Vec::new();
                lower_tag_value_expr(&ce.consequent, ctx, ext_idx, ext_params, &mut tb, emit_return_ok);
                let mut eb = Vec::new();
                lower_tag_value_expr(&ce.alternate, ctx, ext_idx, ext_params, &mut eb, emit_return_ok);
                out.push(AbsStmt::If {
                    cond,
                    then_body: tb,
                    else_body: eb,
                });
            }
        }
    }
}

fn eval_pure_cond(
    expr: &Expression<'_>,
    ctx: &BranchLowerCtx<'_>,
    ext_idx: &mut usize,
    ext_params: &mut Vec<(String, String)>,
) -> EvalCond {
    let expr = unwrap_ts_expr(expr);
    match expr {
        Expression::UnaryExpression(ue) if ue.operator == UnaryOperator::LogicalNot => {
            match eval_pure_cond(&ue.argument, ctx, ext_idx, ext_params) {
                EvalCond::AlwaysTrue => EvalCond::AlwaysFalse,
                EvalCond::AlwaysFalse => EvalCond::AlwaysTrue,
                EvalCond::Dynamic(c) => EvalCond::Dynamic(AbsCond::Not(Box::new(c))),
            }
        }
        Expression::LogicalExpression(le) => {
            let l = eval_pure_cond(&le.left, ctx, ext_idx, ext_params);
            let r = eval_pure_cond(&le.right, ctx, ext_idx, ext_params);
            match le.operator {
                LogicalOperator::And => match (l, r) {
                    (EvalCond::AlwaysFalse, _) | (_, EvalCond::AlwaysFalse) => {
                        EvalCond::AlwaysFalse
                    }
                    (EvalCond::AlwaysTrue, other) | (other, EvalCond::AlwaysTrue) => other,
                    (EvalCond::Dynamic(lc), EvalCond::Dynamic(rc)) => {
                        EvalCond::Dynamic(AbsCond::And(Box::new(lc), Box::new(rc)))
                    }
                },
                LogicalOperator::Or => match (l, r) {
                    (EvalCond::AlwaysTrue, _) | (_, EvalCond::AlwaysTrue) => EvalCond::AlwaysTrue,
                    (EvalCond::AlwaysFalse, other) | (other, EvalCond::AlwaysFalse) => other,
                    (EvalCond::Dynamic(lc), EvalCond::Dynamic(rc)) => {
                        EvalCond::Dynamic(AbsCond::Or(Box::new(lc), Box::new(rc)))
                    }
                },
                LogicalOperator::Coalesce => EvalCond::Dynamic(alloc_ext_cond(ext_idx, ext_params)),
            }
        }
        Expression::BinaryExpression(be) => {
            let is_eq = matches!(
                be.operator,
                BinaryOperator::StrictEquality | BinaryOperator::Equality
            );
            let is_ne = matches!(
                be.operator,
                BinaryOperator::StrictInequality | BinaryOperator::Inequality
            );
            if is_eq || is_ne {
                // Action tag constant folding: `action.type === "claim"`
                if let (Some(ap), Some(atk)) = (ctx.action_param, ctx.action_tag_key)
                    && let Some(lit) = match_prop_cmp_lit(&be.left, &be.right, ap, atk)
                {
                    let matches = lit == ctx.fixed_action;
                    return if (is_eq && matches) || (is_ne && !matches) {
                        EvalCond::AlwaysTrue
                    } else {
                        EvalCond::AlwaysFalse
                    };
                }
                // State tag comparison: `current.state === "running"`
                if let Some(lit) =
                    match_prop_cmp_lit(&be.left, &be.right, ctx.state_param, ctx.state_tag_key)
                    && let Some(iv) = ctx.raw_to_ilvm.get(lit.as_str())
                {
                    return if is_eq {
                        EvalCond::Dynamic(AbsCond::FieldEnumEq {
                            ilvm_field: ctx.tag_ilvm_field.to_string(),
                            variant: (*iv).to_string(),
                        })
                    } else {
                        EvalCond::Dynamic(AbsCond::FieldEnumNe {
                            ilvm_field: ctx.tag_ilvm_field.to_string(),
                            variant: (*iv).to_string(),
                        })
                    };
                }
            }
            // Skip membership gate `!(signal.type in table[current.state])` already handled structurally
            if be.operator == BinaryOperator::In {
                return EvalCond::AlwaysTrue;
            }
            EvalCond::Dynamic(alloc_ext_cond(ext_idx, ext_params))
        }
        _ => EvalCond::Dynamic(alloc_ext_cond(ext_idx, ext_params)),
    }
}

fn alloc_ext_cond(ext_idx: &mut usize, ext_params: &mut Vec<(String, String)>) -> AbsCond {
    *ext_idx += 1;
    let name = format!("cond_{}", *ext_idx);
    ext_params.push((name.clone(), "bool".to_string()));
    AbsCond::ExternalParam {
        param_name: name,
        source_hint: "guard".to_string(),
    }
}

fn build_enum_disjunction(ilvm_field: &str, variants: &[String]) -> AbsCond {
    let mut iter = variants.iter();
    let first = iter.next().expect("non-empty variants");
    let mut acc = AbsCond::FieldEnumEq {
        ilvm_field: ilvm_field.to_string(),
        variant: first.clone(),
    };
    for v in iter {
        acc = AbsCond::Or(
            Box::new(acc),
            Box::new(AbsCond::FieldEnumEq {
                ilvm_field: ilvm_field.to_string(),
                variant: v.clone(),
            }),
        );
    }
    acc
}

fn body_contains_assign(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::Assign { .. } => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => body_contains_assign(then_body) || body_contains_assign(else_body),
        _ => false,
    })
}

// ---------------------------------------------------------------------------
// 7. Generic Small AST Helpers
// ---------------------------------------------------------------------------

fn unwrap_ts_expr<'a>(mut expr: &'a Expression<'a>) -> &'a Expression<'a> {
    loop {
        match expr {
            Expression::ParenthesizedExpression(p) => expr = &p.expression,
            Expression::TSAsExpression(a) => expr = &a.expression,
            Expression::TSSatisfiesExpression(s) => expr = &s.expression,
            Expression::TSTypeAssertion(a) => expr = &a.expression,
            Expression::TSNonNullExpression(n) => expr = &n.expression,
            _ => return expr,
        }
    }
}

fn ts_type_name_ident<'a>(tn: &'a TSTypeName<'a>) -> Option<&'a str> {
    match tn {
        TSTypeName::IdentifierReference(id) => Some(id.name.as_str()),
        _ => None,
    }
}

fn extract_direct_type_ref<'a>(ty: &'a TSType<'a>) -> Option<&'a str> {
    match ty {
        TSType::TSParenthesizedType(p) => extract_direct_type_ref(&p.type_annotation),
        TSType::TSTypeReference(tr) => ts_type_name_ident(&tr.type_name),
        _ => None,
    }
}

fn prop_key_name(key: &PropertyKey<'_>) -> Option<String> {
    match key {
        PropertyKey::StaticIdentifier(id) => Some(id.name.as_str().to_string()),
        PropertyKey::StringLiteral(s) => s.value.as_str().map(ToString::to_string),
        _ => None,
    }
}

fn extract_string_literal(expr: &Expression<'_>) -> Option<String> {
    match unwrap_ts_expr(expr) {
        Expression::StringLiteral(s) => s.value.as_str().map(ToString::to_string),
        _ => None,
    }
}

fn expr_is_prop_of(expr: &Expression<'_>, param: &str, prop: &str) -> bool {
    let Expression::StaticMemberExpression(sm) = unwrap_ts_expr(expr) else {
        return false;
    };
    matches!(unwrap_ts_expr(&sm.object), Expression::Identifier(id) if id.name == param)
        && sm.property.name == prop
}

fn match_prop_cmp_lit(
    left: &Expression<'_>,
    right: &Expression<'_>,
    param: &str,
    prop: &str,
) -> Option<String> {
    if expr_is_prop_of(left, param, prop) {
        return extract_string_literal(right);
    }
    if expr_is_prop_of(right, param, prop) {
        return extract_string_literal(left);
    }
    None
}

fn extract_state_eq_literal(expr: &Expression<'_>, param: &str, tag_key: &str) -> Option<String> {
    match unwrap_ts_expr(expr) {
        Expression::BinaryExpression(be)
            if matches!(
                be.operator,
                BinaryOperator::StrictEquality | BinaryOperator::Equality
            ) =>
        {
            match_prop_cmp_lit(&be.left, &be.right, param, tag_key)
        }
        Expression::LogicalExpression(le) if le.operator == LogicalOperator::And => {
            extract_state_eq_literal(&le.left, param, tag_key)
                .or_else(|| extract_state_eq_literal(&le.right, param, tag_key))
        }
        _ => None,
    }
}

fn find_obj_prop_expr<'a>(
    oe: &'a oxc_ast::ast::ObjectExpression<'a>,
    key: &str,
) -> Option<&'a Expression<'a>> {
    for p in &oe.properties {
        if let ObjectPropertyKind::ObjectProperty(op) = p
            && prop_key_name(&op.key).as_deref() == Some(key)
        {
            return Some(&op.value);
        }
    }
    None
}

fn extract_tag_literal_from_obj(expr: &Expression<'_>, tag_key: &str) -> Option<String> {
    let Expression::ObjectExpression(oe) = unwrap_ts_expr(expr) else {
        return None;
    };
    find_obj_prop_expr(oe, tag_key).and_then(extract_string_literal)
}

fn extract_all_tag_literals_from_obj(
    oe: &oxc_ast::ast::ObjectExpression<'_>,
    tag_key: &str,
) -> Vec<String> {
    let Some(val) = find_obj_prop_expr(oe, tag_key) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    collect_expr_string_literals(val, &mut out);
    out
}

fn collect_expr_string_literals(expr: &Expression<'_>, out: &mut Vec<String>) {
    match unwrap_ts_expr(expr) {
        Expression::StringLiteral(s) => {
            if let Some(v) = s.value.as_str() {
                out.push(v.to_string());
            }
        }
        Expression::ConditionalExpression(ce) => {
            collect_expr_string_literals(&ce.consequent, out);
            collect_expr_string_literals(&ce.alternate, out);
        }
        _ => {}
    }
}

fn obj_spreads_any(expr: &Expression<'_>, aliases: &BTreeSet<String>) -> bool {
    let Expression::ObjectExpression(oe) = unwrap_ts_expr(expr) else {
        return false;
    };
    oe.properties.iter().any(|p| {
        matches!(
            p,
            ObjectPropertyKind::SpreadProperty(sp)
                if matches!(unwrap_ts_expr(&sp.argument), Expression::Identifier(id) if aliases.contains(id.name.as_str()))
        )
    })
}

fn infer_action_tag_key(stmts: &[Statement<'_>], action_param: &str) -> Option<String> {
    for stmt in stmts {
        if let Some(k) = find_prop_compared_to_str_in_stmt(stmt, action_param) {
            return Some(k);
        }
    }
    None
}

fn find_prop_compared_to_str_in_stmt(stmt: &Statement<'_>, param: &str) -> Option<String> {
    match stmt {
        Statement::IfStatement(ifs) => find_prop_compared_to_str_in_expr(&ifs.test, param)
            .or_else(|| find_prop_compared_to_str_in_stmt(&ifs.consequent, param))
            .or_else(|| {
                ifs.alternate
                    .as_ref()
                    .and_then(|a| find_prop_compared_to_str_in_stmt(a, param))
            }),
        Statement::SwitchStatement(sw) => {
            if let Expression::StaticMemberExpression(sm) = unwrap_ts_expr(&sw.discriminant)
                && matches!(unwrap_ts_expr(&sm.object), Expression::Identifier(id) if id.name == param)
            {
                return Some(sm.property.name.as_str().to_string());
            }
            None
        }
        Statement::BlockStatement(bs) => bs
            .body
            .iter()
            .find_map(|s| find_prop_compared_to_str_in_stmt(s, param)),
        _ => None,
    }
}

fn find_prop_compared_to_str_in_expr(expr: &Expression<'_>, param: &str) -> Option<String> {
    match unwrap_ts_expr(expr) {
        Expression::BinaryExpression(be)
            if matches!(
                be.operator,
                BinaryOperator::StrictEquality
                    | BinaryOperator::Equality
                    | BinaryOperator::StrictInequality
                    | BinaryOperator::Inequality
            ) =>
        {
            if let Expression::StaticMemberExpression(sm) = unwrap_ts_expr(&be.left)
                && matches!(unwrap_ts_expr(&sm.object), Expression::Identifier(id) if id.name == param)
                && extract_string_literal(&be.right).is_some()
            {
                return Some(sm.property.name.as_str().to_string());
            }
            None
        }
        Expression::LogicalExpression(le) => find_prop_compared_to_str_in_expr(&le.left, param)
            .or_else(|| find_prop_compared_to_str_in_expr(&le.right, param)),
        _ => None,
    }
}

fn collect_compared_literals(stmts: &[Statement<'_>], param: &str, prop: &str) -> Vec<String> {
    let mut set = BTreeSet::new();
    for s in stmts {
        collect_compared_literals_stmt(s, param, prop, &mut set);
    }
    set.into_iter().collect()
}

fn collect_compared_literals_stmt(
    stmt: &Statement<'_>,
    param: &str,
    prop: &str,
    out: &mut BTreeSet<String>,
) {
    match stmt {
        Statement::IfStatement(ifs) => {
            collect_compared_literals_expr(&ifs.test, param, prop, out);
            collect_compared_literals_stmt(&ifs.consequent, param, prop, out);
            if let Some(a) = &ifs.alternate {
                collect_compared_literals_stmt(a, param, prop, out);
            }
        }
        Statement::SwitchStatement(sw) => {
            if expr_is_prop_of(&sw.discriminant, param, prop) {
                for c in &sw.cases {
                    if let Some(t) = &c.test
                        && let Some(lit) = extract_string_literal(t)
                    {
                        out.insert(lit);
                    }
                }
            }
        }
        Statement::BlockStatement(bs) => {
            for s in &bs.body {
                collect_compared_literals_stmt(s, param, prop, out);
            }
        }
        _ => {}
    }
}

fn collect_compared_literals_expr(
    expr: &Expression<'_>,
    param: &str,
    prop: &str,
    out: &mut BTreeSet<String>,
) {
    match unwrap_ts_expr(expr) {
        Expression::BinaryExpression(be) => {
            if let Some(lit) = match_prop_cmp_lit(&be.left, &be.right, param, prop) {
                out.insert(lit);
            }
        }
        Expression::LogicalExpression(le) => {
            collect_compared_literals_expr(&le.left, param, prop, out);
            collect_compared_literals_expr(&le.right, param, prop, out);
        }
        _ => {}
    }
}
