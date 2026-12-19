//! Canonical AST-Based Formatter for `.ilvm` & `ledger.ilvm` Files (Issue `#16`).
//!
//! 100% pure, zero I/O, zero external dependencies, `#![forbid(unsafe_code)]`, deterministic.
//!
//! Guarantees:
//! - Strictly AST-driven: invalid `.ilvm` / `ledger.ilvm` inputs return `Err(Vec<Diagnostic>)`
//!   and are never corrupted;
//! - Handles full `.ilvm` modules, shared library `.ilvm` files (without `state { ... }`),
//!   and compiled `ledger.ilvm` formal obligation ledgers;
//! - Preserves standalone `//` file-header, declaration-leading, and interior block comments;
//! - Strictly idempotent: `format_ilvm_source(&format_ilvm_source(src)?)? == format_ilvm_source(src)?`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::ast::{
    BinOp, ClusterDecl, ClusterInvariantDecl, ClusterInvariantKind, ClusterLivenessDecl,
    ClusterQuantifier, ClusterRouteDecl, Diagnostic, EffectDecl, EffectKind, Expr, FairnessMode,
    FlowDecl, FnDecl, ImportDecl, InterruptDecl, InvariantDecl, LivenessDecl, MigrateDecl, Module,
    OpaqueDecl, OutcomeArm, OutcomePattern, Param, QuantifierDomain, QuantifierKind, QuorumArm,
    QuorumOutcomePattern, ReturnValue, RouteDelivery, StateDecl, StateField, Stmt, StructDecl,
    TypeDecl, UnaryOp,
};
use crate::ledger_ilvm::{
    CompiledLedger, FormalExemption, FormalLayer, FormalObligation, SubtypeCheckMode,
    is_ledger_ilvm_source, parse_ledger_ast,
};
use crate::parser::parse_module_with_options;

/// Format any valid `.ilvm` specification, shared `.ilvm` library, or `ledger.ilvm` file
/// into canonical, deterministic, 2-space-indented `.ilvm` source.
pub fn format_ilvm_source(src: &str) -> Result<String, Vec<Diagnostic>> {
    if is_ledger_ilvm_source(src) {
        let ledger = parse_ledger_ast(src)?;
        return Ok(format_ledger(&ledger, src));
    }
    let module = parse_module_with_options(src, false).map_err(|d| vec![d])?;
    Ok(format_module(&module, src))
}

struct CommentIndex<'a> {
    lines: Vec<&'a str>,
    standalone: BTreeMap<usize, String>,
    emitted: BTreeSet<usize>,
}

impl<'a> CommentIndex<'a> {
    fn new(src: &'a str) -> Self {
        let lines: Vec<&'a str> = src.lines().collect();
        let mut standalone = BTreeMap::new();
        for (idx, line) in lines.iter().enumerate() {
            let trimmed = line.trim();
            if trimmed.starts_with("//") {
                standalone.insert(idx + 1, trimmed.to_string());
            }
        }
        Self {
            lines,
            standalone,
            emitted: BTreeSet::new(),
        }
    }

    fn first_code_line(&self) -> usize {
        for (idx, line) in self.lines.iter().enumerate() {
            let trimmed = line.trim();
            if !trimmed.is_empty() && !trimmed.starts_with("//") {
                return idx + 1;
            }
        }
        self.lines.len() + 1
    }

    /// Emit all unemitted standalone `//` comments strictly before `before_line`.
    fn emit_before(&mut self, out: &mut String, before_line: usize, indent: usize) -> usize {
        let keys: Vec<usize> = self
            .standalone
            .range(..before_line)
            .map(|(&k, _)| k)
            .filter(|k| !self.emitted.contains(k))
            .collect();
        let pad = " ".repeat(indent);
        for k in &keys {
            if let Some(c) = self.standalone.get(k) {
                let _ = writeln!(out, "{pad}{c}");
                self.emitted.insert(*k);
            }
        }
        keys.len()
    }

    /// Emit standalone `//` comments attached immediately above `target_line` (walking upward
    /// until the first non-comment, non-blank code line or `min_line`).
    fn emit_leading_attached(
        &mut self,
        out: &mut String,
        target_line: usize,
        min_line: usize,
        indent: usize,
    ) -> usize {
        if target_line <= 1 {
            return 0;
        }
        let mut collected = Vec::new();
        let mut ln = target_line - 1;
        while ln >= min_line.max(1) {
            let text = self.lines.get(ln - 1).copied().unwrap_or("").trim();
            if text.starts_with("//") {
                if !self.emitted.contains(&ln) {
                    collected.push(ln);
                }
            } else if text.is_empty() {
                // Allow a blank line inside a comment block only if more comments exist before code
            } else {
                break;
            }
            if ln == 1 {
                break;
            }
            ln -= 1;
        }
        collected.reverse();
        let pad = " ".repeat(indent);
        for k in &collected {
            if let Some(c) = self.standalone.get(k) {
                let _ = writeln!(out, "{pad}{c}");
                self.emitted.insert(*k);
            }
        }
        collected.len()
    }

    /// Emit unemitted standalone comments strictly inside `(open_line, before_line)`.
    fn emit_in_range(
        &mut self,
        out: &mut String,
        open_line: usize,
        before_line: usize,
        indent: usize,
    ) -> usize {
        if before_line <= open_line + 1 {
            return 0;
        }
        let keys: Vec<usize> = self
            .standalone
            .range((open_line + 1)..before_line)
            .map(|(&k, _)| k)
            .filter(|k| !self.emitted.contains(k))
            .collect();
        let pad = " ".repeat(indent);
        for k in &keys {
            if let Some(c) = self.standalone.get(k) {
                let _ = writeln!(out, "{pad}{c}");
                self.emitted.insert(*k);
            }
        }
        keys.len()
    }

    /// Find the 1-based line of the `effects` keyword preceding `first_effect_line`.
    fn find_keyword_line_above(&self, kw: &str, before_line: usize) -> usize {
        let mut ln = before_line.min(self.lines.len());
        while ln >= 1 {
            let trimmed = self.lines[ln - 1].trim();
            if trimmed.starts_with(kw) {
                return ln;
            }
            ln -= 1;
        }
        before_line
    }

    /// Find the 1-based line containing the closing `}` of the first braced block starting at or
    /// after `start_line` (respecting string literals and `//` line comments).
    fn find_block_close_line(&self, start_line: usize) -> Option<usize> {
        let mut depth: usize = 0;
        let mut saw_open = false;
        for (idx, line) in self.lines.iter().enumerate().skip(start_line.saturating_sub(1)) {
            let bytes = line.as_bytes();
            let mut i = 0;
            let mut in_str = false;
            while i < bytes.len() {
                let b = bytes[i];
                if in_str {
                    if b == b'\\' {
                        i += 2;
                        continue;
                    }
                    if b == b'"' {
                        in_str = false;
                    }
                    i += 1;
                    continue;
                }
                if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                    break;
                }
                if b == b'"' {
                    in_str = true;
                } else if b == b'{' {
                    depth += 1;
                    saw_open = true;
                } else if b == b'}' && depth > 0 {
                    depth -= 1;
                    if saw_open && depth == 0 {
                        return Some(idx + 1);
                    }
                }
                i += 1;
            }
        }
        None
    }
}

fn escape_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out
}

enum TypeSectionItem<'a> {
    Enum(&'a TypeDecl),
    Struct(&'a StructDecl),
    Opaque(&'a OpaqueDecl),
}

impl<'a> TypeSectionItem<'a> {
    fn span_line(&self) -> usize {
        match self {
            Self::Enum(t) => t.span.line,
            Self::Struct(s) => s.span.line,
            Self::Opaque(o) => o.span.line,
        }
    }
}

fn format_module(m: &Module, src: &str) -> String {
    let mut out = String::new();
    let mut comments = CommentIndex::new(src);
    let header_line = comments.first_code_line();

    // 1. File header comments (before `module <name> version <v>`)
    if comments.emit_before(&mut out, header_line, 0) > 0 {
        out.push('\n');
    }

    let _ = writeln!(out, "module {} version {}", m.name, m.version);

    // 2. Imports
    if !m.imports.is_empty() {
        out.push('\n');
        for imp in &m.imports {
            comments.emit_leading_attached(&mut out, imp.span.line, header_line + 1, 0);
            format_import(&mut out, imp);
        }
    }

    // 3. Types (enum / struct / opaque), preserving relative order within the type section
    let mut type_items: Vec<TypeSectionItem<'_>> = Vec::new();
    for t in &m.types {
        type_items.push(TypeSectionItem::Enum(t));
    }
    for s in &m.structs {
        type_items.push(TypeSectionItem::Struct(s));
    }
    for o in &m.opaques {
        type_items.push(TypeSectionItem::Opaque(o));
    }
    type_items.sort_by_key(TypeSectionItem::span_line);

    if !type_items.is_empty() {
        out.push('\n');
        let mut prev_was_block = false;
        for (idx, item) in type_items.iter().enumerate() {
            let is_block = matches!(item, TypeSectionItem::Struct(_));
            if idx > 0 && (is_block || prev_was_block) {
                out.push('\n');
            }
            comments.emit_leading_attached(&mut out, item.span_line(), header_line + 1, 0);
            match item {
                TypeSectionItem::Enum(t) => {
                    let _ = writeln!(
                        out,
                        "type {} = enum {{ {} }}",
                        t.name,
                        t.variants.join(", ")
                    );
                }
                TypeSectionItem::Opaque(o) => {
                    let _ = writeln!(out, "type {} = opaque", o.name);
                }
                TypeSectionItem::Struct(s) => {
                    let _ = writeln!(out, "type {} = struct {{", s.name);
                    for f in &s.fields {
                        let _ = writeln!(out, "  {}: {},", f.name, f.ty);
                    }
                    out.push_str("}\n");
                }
            }
            prev_was_block = is_block;
        }
    }

    // 4. Pure functions
    for f in &m.functions {
        out.push('\n');
        comments.emit_leading_attached(&mut out, f.span.line, header_line + 1, 0);
        format_fn(&mut out, f);
    }

    // 5. State block (omitted for shared library `.ilvm` modules with no state)
    let has_state = !m.state.name.is_empty() || !m.state.fields.is_empty();
    if has_state {
        out.push('\n');
        comments.emit_leading_attached(&mut out, m.state.span.line, header_line + 1, 0);
        format_state(&mut out, &m.state, &mut comments);
    }

    // 6. Effects block
    if !m.effects.is_empty() {
        out.push('\n');
        let eff_kw_line = comments.find_keyword_line_above("effects", m.effects[0].span.line);
        comments.emit_leading_attached(&mut out, eff_kw_line, header_line + 1, 0);
        format_effects(&mut out, &m.effects, eff_kw_line, &mut comments);
    }

    // 7. Invariants
    for inv in &m.invariants {
        out.push('\n');
        comments.emit_leading_attached(&mut out, inv.span.line, header_line + 1, 0);
        format_invariant(&mut out, inv);
    }

    // 8. Liveness (`eventually`)
    for live in &m.liveness {
        out.push('\n');
        comments.emit_leading_attached(&mut out, live.span.line, header_line + 1, 0);
        format_liveness(&mut out, live);
    }

    // 9. Flows
    for flow in &m.flows {
        out.push('\n');
        comments.emit_leading_attached(&mut out, flow.span.line, header_line + 1, 0);
        format_flow(&mut out, flow, &mut comments);
    }

    // 10. Interrupt handlers (`on <sig> while @cp`)
    for intr in &m.interrupts {
        out.push('\n');
        comments.emit_leading_attached(&mut out, intr.span.line, header_line + 1, 0);
        format_interrupt(&mut out, intr, &mut comments);
    }

    // 11. Migrations (`migrate v1 -> v2`)
    for mig in &m.migrations {
        out.push('\n');
        comments.emit_leading_attached(&mut out, mig.span.line, header_line + 1, 0);
        format_migrate(&mut out, mig);
    }

    // 12. Cluster block
    if let Some(ref cl) = m.cluster {
        out.push('\n');
        comments.emit_leading_attached(&mut out, cl.span.line, header_line + 1, 0);
        format_cluster(&mut out, cl, &mut comments);
    }

    out
}

fn format_import(out: &mut String, imp: &ImportDecl) {
    let _ = writeln!(out, "import \"{}\"", escape_str(&imp.path));
}

fn format_params(params: &[Param]) -> String {
    params
        .iter()
        .map(|p| format!("{}: {}", p.name, p.ty))
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_fn(out: &mut String, f: &FnDecl) {
    let _ = writeln!(
        out,
        "fn {}({}) -> {} {{",
        f.name,
        format_params(&f.params),
        f.ret
    );
    let _ = writeln!(out, "  {}", format_expr(&f.body));
    out.push_str("}\n");
}

fn format_state(out: &mut String, st: &StateDecl, comments: &mut CommentIndex<'_>) {
    let _ = writeln!(out, "state {} {{", st.name);
    let mut cursor = st.span.line;
    for f in &st.fields {
        comments.emit_in_range(out, cursor, f.span.line, 2);
        format_state_field(out, f);
        cursor = f.span.line;
    }
    if let Some(close_line) = comments.find_block_close_line(st.span.line) {
        comments.emit_in_range(out, cursor, close_line, 2);
    }
    out.push_str("}\n");
}

fn format_state_field(out: &mut String, f: &StateField) {
    out.push_str("  ");
    if f.monotonic {
        out.push_str("monotonic ");
    }
    if f.ghost {
        out.push_str("ghost ");
    }
    if f.lease {
        out.push_str("lease ");
    }
    if f.hidden {
        out.push_str("hidden ");
    }
    if let Some(ref lock) = f.guarded_by {
        let _ = write!(out, "guarded_by({lock}) ");
    }
    let _ = writeln!(out, "{}: {} = {},", f.name, f.ty, format_expr(&f.init));
}

fn format_effects(
    out: &mut String,
    effects: &[EffectDecl],
    open_line: usize,
    comments: &mut CommentIndex<'_>,
) {
    out.push_str("effects {\n");
    let mut cursor = open_line;
    for eff in effects {
        comments.emit_in_range(out, cursor, eff.span.line, 2);
        format_effect(out, eff);
        cursor = eff.span.line;
    }
    if let Some(close_line) = comments.find_block_close_line(open_line) {
        comments.emit_in_range(out, cursor, close_line, 2);
    }
    out.push_str("}\n");
}

fn format_effect(out: &mut String, eff: &EffectDecl) {
    out.push_str("  ");
    match eff.kind {
        EffectKind::ReadOnly => {
            out.push_str("readonly ");
            if eff.stale_allowed {
                out.push_str("stale_allowed ");
            }
        }
        EffectKind::Mutating => {
            out.push_str("mutating ");
            if let Some(ref key) = eff.idempotent_key {
                let _ = write!(out, "idempotent({key}) ");
            }
        }
    }
    let _ = write!(
        out,
        "{}({}) -> {}",
        eff.name,
        format_params(&eff.params),
        eff.ret
    );
    let has_clauses = eff.rejects.is_some()
        || eff.requires_cap.is_some()
        || !eff.reveals.is_empty()
        || !eff.apply.is_empty();
    if let Some(ref rej) = eff.rejects {
        if has_clauses && (eff.requires_cap.is_some() || !eff.reveals.is_empty() || !eff.apply.is_empty()) {
            let _ = write!(out, "\n    rejects {rej}");
        } else {
            let _ = write!(out, " rejects {rej}");
        }
    }
    if let Some(ref cap) = eff.requires_cap {
        if eff.rejects.is_some() || !eff.reveals.is_empty() || !eff.apply.is_empty() {
            let _ = write!(out, "\n    requires_cap({cap})");
        } else {
            let _ = write!(out, " requires_cap({cap})");
        }
    }
    if !eff.reveals.is_empty() {
        if eff.rejects.is_some() || eff.requires_cap.is_some() || !eff.apply.is_empty() {
            let _ = write!(out, "\n    reveals({})", eff.reveals.join(", "));
        } else {
            let _ = write!(out, " reveals({})", eff.reveals.join(", "));
        }
    }
    if !eff.apply.is_empty() {
        let inline_stmts: Vec<String> = eff
            .apply
            .iter()
            .filter_map(format_single_line_stmt)
            .collect();
        if inline_stmts.len() == eff.apply.len() && inline_stmts.iter().map(String::len).sum::<usize>() <= 72 {
            if eff.rejects.is_some() || eff.requires_cap.is_some() || !eff.reveals.is_empty() {
                let _ = write!(out, "\n    apply {{ {} }}", inline_stmts.join(" "));
            } else {
                let _ = write!(out, " apply {{ {} }}", inline_stmts.join(" "));
            }
        } else {
            out.push_str(" apply {\n");
            let mut dummy = CommentIndex::new("");
            format_stmt_list(out, &eff.apply, 4, 0, None, &mut dummy);
            out.push_str("  }");
        }
    }
    out.push_str(";\n");
}

fn format_single_line_stmt(stmt: &Stmt) -> Option<String> {
    match stmt {
        Stmt::Let { name, expr, .. } => Some(format!("let {name} = {};", format_expr(expr))),
        Stmt::Assign { field, expr, .. } => Some(format!("{field} = {};", format_expr(expr))),
        Stmt::SetInsert { field, expr, .. } => {
            Some(format!("{field}.insert({});", format_expr(expr)))
        }
        Stmt::MapInsert {
            field, key, value, ..
        } => Some(format!(
            "{field}.insert({}, {});",
            format_expr(key),
            format_expr(value)
        )),
        Stmt::SetRemove { field, expr, .. } => {
            Some(format!("{field}.remove({});", format_expr(expr)))
        }
        Stmt::Return { value, .. } => Some(format_return(value)),
        _ => None,
    }
}

fn format_invariant(out: &mut String, inv: &InvariantDecl) {
    let _ = writeln!(
        out,
        "invariant {} \"{}\" {{",
        inv.id,
        escape_str(&inv.description)
    );
    let _ = writeln!(out, "  {}", format_expr(&inv.expr));
    out.push_str("}\n");
}

fn fairness_keyword(mode: FairnessMode) -> &'static str {
    match mode {
        FairnessMode::None => "unfair",
        FairnessMode::Weak => "weak_fair",
        FairnessMode::Strong => "strong_fair",
    }
}

fn format_liveness(out: &mut String, live: &LivenessDecl) {
    out.push_str("eventually ");
    if let Some(fair) = live.fairness {
        let _ = write!(out, "{} ", fairness_keyword(fair));
    }
    let _ = writeln!(
        out,
        "{} \"{}\" {{",
        live.id,
        escape_str(&live.description)
    );
    match &live.trigger {
        Some(trig) => {
            let _ = writeln!(out, "  {} ~> {}", format_expr(trig), format_expr(&live.goal));
        }
        None => {
            let _ = writeln!(out, "  {}", format_expr(&live.goal));
        }
    }
    out.push_str("}\n");
}

fn format_flow(out: &mut String, flow: &FlowDecl, comments: &mut CommentIndex<'_>) {
    let _ = write!(out, "flow {}({})", flow.name, format_params(&flow.params));
    if !flow.required_caps.is_empty() {
        let _ = write!(out, " requires_cap({})", flow.required_caps.join(", "));
    }
    if !flow.reveals.is_empty() {
        let _ = write!(out, " reveals({})", flow.reveals.join(", "));
    }
    if let Some(ref req) = flow.requires {
        let _ = write!(out, " requires {}", format_expr(req));
    }
    out.push_str(" {\n");
    let close_line = comments.find_block_close_line(flow.span.line);
    format_stmt_list(out, &flow.body, 2, flow.span.line, close_line, comments);
    out.push_str("}\n");
}

fn format_interrupt(out: &mut String, intr: &InterruptDecl, comments: &mut CommentIndex<'_>) {
    let _ = writeln!(out, "on {} while @{} {{", intr.name, intr.checkpoint);
    let close_line = comments.find_block_close_line(intr.span.line);
    format_stmt_list(out, &intr.body, 2, intr.span.line, close_line, comments);
    out.push_str("}\n");
}

fn format_migrate(out: &mut String, mig: &MigrateDecl) {
    let _ = writeln!(
        out,
        "migrate v{} -> v{} {{",
        mig.from_version, mig.to_version
    );
    for rule in &mig.rules {
        let _ = writeln!(out, "  @{} => @{},", rule.from_label, rule.to_label);
    }
    out.push_str("}\n");
}

fn format_cluster(out: &mut String, cl: &ClusterDecl, comments: &mut CommentIndex<'_>) {
    let _ = writeln!(out, "cluster {} {{", cl.node_count);
    let mut cursor = cl.span.line;
    for route in &cl.routes {
        comments.emit_in_range(out, cursor, route.span.line, 2);
        format_cluster_route(out, route);
        cursor = route.span.line;
    }
    if !cl.durable_fields.is_empty() {
        let _ = writeln!(out, "  durable {};", cl.durable_fields.join(", "));
    }
    for inv in &cl.invariants {
        out.push('\n');
        comments.emit_in_range(out, cursor, inv.span.line, 2);
        format_cluster_invariant(out, inv);
        cursor = inv.span.line;
    }
    for live in &cl.liveness {
        out.push('\n');
        comments.emit_in_range(out, cursor, live.span.line, 2);
        format_cluster_liveness(out, live);
        cursor = live.span.line;
    }
    if let Some(close_line) = comments.find_block_close_line(cl.span.line) {
        comments.emit_in_range(out, cursor, close_line, 2);
    }
    out.push_str("}\n");
}

fn format_cluster_route(out: &mut String, r: &ClusterRouteDecl) {
    let deliv = match r.delivery {
        RouteDelivery::Broadcast => "broadcast",
        RouteDelivery::Unicast => "unicast",
        RouteDelivery::Reply => "reply",
    };
    let _ = writeln!(out, "  route {deliv} {} -> {};", r.effect, r.target_flow);
}

fn format_cluster_invariant(out: &mut String, inv: &ClusterInvariantDecl) {
    let desc = escape_str(&inv.description);
    match &inv.kind {
        ClusterInvariantKind::AtMostOne { pred } => {
            let _ = writeln!(out, "  at_most_one {} \"{desc}\" {{", inv.id);
            let _ = writeln!(out, "    {}", format_expr(pred));
            out.push_str("  }\n");
        }
        ClusterInvariantKind::AllNodes { pred } => {
            let _ = writeln!(out, "  all_nodes {} \"{desc}\" {{", inv.id);
            let _ = writeln!(out, "    {}", format_expr(pred));
            out.push_str("  }\n");
        }
        ClusterInvariantKind::Agreement { guard, value } => {
            let _ = writeln!(out, "  agreement {} \"{desc}\" {{", inv.id);
            let _ = writeln!(out, "    {} => {}", format_expr(guard), format_expr(value));
            out.push_str("  }\n");
        }
        ClusterInvariantKind::QuorumSupport {
            guard,
            witness,
            min_nodes,
        } => {
            let _ = writeln!(out, "  quorum_support({min_nodes}) {} \"{desc}\" {{", inv.id);
            let _ = writeln!(out, "    {} => {}", format_expr(guard), format_expr(witness));
            out.push_str("  }\n");
        }
    }
}

fn format_cluster_quant_pred(q: ClusterQuantifier, expr: &Expr) -> String {
    match q {
        ClusterQuantifier::AllNodes => format!("all({})", format_expr(expr)),
        ClusterQuantifier::AnyNode => format!("any({})", format_expr(expr)),
    }
}

fn format_cluster_liveness(out: &mut String, live: &ClusterLivenessDecl) {
    out.push_str("  eventually ");
    if let Some(fair) = live.fairness {
        let _ = write!(out, "{} ", fairness_keyword(fair));
    }
    let _ = writeln!(
        out,
        "{} \"{}\" {{",
        live.id,
        escape_str(&live.description)
    );
    let goal_str = format_cluster_quant_pred(live.goal_quantifier, &live.goal);
    match &live.trigger {
        Some((tq, te)) => {
            let _ = writeln!(out, "    {} ~> {goal_str}", format_cluster_quant_pred(*tq, te));
        }
        None => {
            let _ = writeln!(out, "    {goal_str}");
        }
    }
    out.push_str("  }\n");
}

fn stmt_span_line(stmt: &Stmt) -> usize {
    match stmt {
        Stmt::Let { span, .. }
        | Stmt::Assign { span, .. }
        | Stmt::SetInsert { span, .. }
        | Stmt::MapInsert { span, .. }
        | Stmt::SetRemove { span, .. }
        | Stmt::If { span, .. }
        | Stmt::For { span, .. }
        | Stmt::Perform { span, .. }
        | Stmt::Quorum { span, .. }
        | Stmt::Return { span, .. } => span.line,
    }
}

fn format_stmt_list(
    out: &mut String,
    stmts: &[Stmt],
    indent: usize,
    open_line: usize,
    close_line: Option<usize>,
    comments: &mut CommentIndex<'_>,
) {
    let mut cursor = open_line;
    for stmt in stmts {
        let sline = stmt_span_line(stmt);
        if cursor > 0 && sline > cursor {
            comments.emit_in_range(out, cursor, sline, indent);
        }
        format_stmt(out, stmt, indent, comments);
        cursor = sline;
    }
    if let Some(cl) = close_line
        && cursor > 0
        && cl > cursor
    {
        comments.emit_in_range(out, cursor, cl, indent);
    }
}

fn format_stmt(out: &mut String, stmt: &Stmt, indent: usize, comments: &mut CommentIndex<'_>) {
    let pad = " ".repeat(indent);
    match stmt {
        Stmt::Let { name, expr, .. } => {
            let _ = writeln!(out, "{pad}let {name} = {};", format_expr(expr));
        }
        Stmt::Assign { field, expr, .. } => {
            let _ = writeln!(out, "{pad}{field} = {};", format_expr(expr));
        }
        Stmt::SetInsert { field, expr, .. } => {
            let _ = writeln!(out, "{pad}{field}.insert({});", format_expr(expr));
        }
        Stmt::MapInsert {
            field, key, value, ..
        } => {
            let _ = writeln!(
                out,
                "{pad}{field}.insert({}, {});",
                format_expr(key),
                format_expr(value)
            );
        }
        Stmt::SetRemove { field, expr, .. } => {
            let _ = writeln!(out, "{pad}{field}.remove({});", format_expr(expr));
        }
        Stmt::Return { value, .. } => {
            let _ = writeln!(out, "{pad}{}", format_return(value));
        }
        Stmt::If {
            cond,
            then_body,
            else_body,
            span,
        } => {
            let _ = writeln!(out, "{pad}if {} {{", format_expr(cond));
            let then_close = comments.find_block_close_line(span.line);
            format_stmt_list(out, then_body, indent + 2, span.line, then_close, comments);
            if else_body.is_empty() {
                let _ = writeln!(out, "{pad}}}");
            } else {
                let _ = writeln!(out, "{pad}}} else {{");
                let else_start = then_close.unwrap_or(span.line);
                let else_close = comments.find_block_close_line(else_start);
                format_stmt_list(out, else_body, indent + 2, else_start, else_close, comments);
                let _ = writeln!(out, "{pad}}}");
            }
        }
        Stmt::For {
            var,
            domain,
            body,
            span,
        } => {
            let dom_str = match domain {
                QuantifierDomain::EnumType(ename) => format!("in {ename}"),
                QuantifierDomain::Expr(e) => format!("in {}", format_expr(e)),
            };
            let _ = writeln!(out, "{pad}for {var} {dom_str} {{");
            let close_line = comments.find_block_close_line(span.line);
            format_stmt_list(out, body, indent + 2, span.line, close_line, comments);
            let _ = writeln!(out, "{pad}}}");
        }
        Stmt::Perform {
            label,
            bind,
            effect,
            args,
            handlers,
            ..
        } => {
            let _ = writeln!(out, "{pad}@{label}");
            let arg_list: Vec<String> = args.iter().map(format_expr).collect();
            let prefix = match bind {
                Some(b) => format!("let {b} = perform"),
                None => "perform".to_string(),
            };
            if handlers.is_empty() {
                let _ = writeln!(out, "{pad}{prefix} {effect}({});", arg_list.join(", "));
            } else {
                let _ = writeln!(out, "{pad}{prefix} {effect}({}) on {{", arg_list.join(", "));
                for arm in handlers {
                    format_outcome_arm(out, arm, indent + 2, comments);
                }
                let _ = writeln!(out, "{pad}}};");
            }
        }
        Stmt::Quorum {
            label,
            required,
            total,
            branches,
            handlers,
            ..
        } => {
            let _ = writeln!(out, "{pad}@{label}");
            let _ = writeln!(out, "{pad}quorum({required} of {total}) {{");
            for br in branches {
                let arg_list: Vec<String> = br.args.iter().map(format_expr).collect();
                let _ = writeln!(out, "{pad}  perform {}({});", br.effect, arg_list.join(", "));
            }
            if handlers.is_empty() {
                let _ = writeln!(out, "{pad}}};");
            } else {
                let _ = writeln!(out, "{pad}}} on {{");
                for arm in handlers {
                    format_quorum_arm(out, arm, indent + 2, comments);
                }
                let _ = writeln!(out, "{pad}}};");
            }
        }
    }
}

fn format_outcome_arm(
    out: &mut String,
    arm: &OutcomeArm,
    indent: usize,
    comments: &mut CommentIndex<'_>,
) {
    let pad = " ".repeat(indent);
    let pat = match &arm.pattern {
        OutcomePattern::Rejected => "Rejected".to_string(),
        OutcomePattern::RejectedBind(b) => format!("Rejected({b})"),
        OutcomePattern::Ambiguous => "Ambiguous".to_string(),
        OutcomePattern::Both => "Rejected | Ambiguous".to_string(),
        OutcomePattern::Wildcard => "_".to_string(),
    };
    let _ = writeln!(out, "{pad}{pat} => {{");
    let close_line = comments.find_block_close_line(arm.span.line);
    format_stmt_list(out, &arm.body, indent + 2, arm.span.line, close_line, comments);
    let _ = writeln!(out, "{pad}}}");
}

fn format_quorum_arm(
    out: &mut String,
    arm: &QuorumArm,
    indent: usize,
    comments: &mut CommentIndex<'_>,
) {
    let pad = " ".repeat(indent);
    let pat = match arm.pattern {
        QuorumOutcomePattern::QuorumMet => "QuorumMet",
        QuorumOutcomePattern::QuorumFailed => "QuorumFailed",
        QuorumOutcomePattern::Ambiguous => "Ambiguous",
        QuorumOutcomePattern::FailedOrAmbiguous => "QuorumFailed | Ambiguous",
        QuorumOutcomePattern::Wildcard => "_",
    };
    let _ = writeln!(out, "{pad}{pat} => {{");
    let close_line = comments.find_block_close_line(arm.span.line);
    format_stmt_list(out, &arm.body, indent + 2, arm.span.line, close_line, comments);
    let _ = writeln!(out, "{pad}}}");
}

fn format_return(val: &ReturnValue) -> String {
    match val {
        ReturnValue::OkUnit => "return Ok();".to_string(),
        ReturnValue::OkExpr(e) => format!("return Ok({});", format_expr(e)),
        ReturnValue::ErrMsg(msg) => format!("return Err(\"{}\");", escape_str(msg)),
    }
}

fn bin_op_prec(op: BinOp) -> u8 {
    match op {
        BinOp::Implies => 1,
        BinOp::Or => 2,
        BinOp::And => 3,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 4,
        BinOp::Add | BinOp::Sub => 5,
    }
}

fn bin_op_str(op: BinOp) -> &'static str {
    match op {
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::Implies => "=>",
    }
}

fn format_expr(expr: &Expr) -> String {
    format_expr_prec(expr, 0, false)
}

fn format_expr_prec(expr: &Expr, parent_prec: u8, is_rhs: bool) -> String {
    match expr {
        Expr::Bool(b) => b.to_string(),
        Expr::U64(n) => n.to_string(),
        Expr::Str(s) => format!("\"{}\"", escape_str(s)),
        Expr::Unit => "()".to_string(),
        Expr::None => "None".to_string(),
        Expr::Some(inner) => format!("Some({})", format_expr(inner)),
        Expr::Secret(inner) => format!("secret({})", format_expr(inner)),
        Expr::Opaque(None) => "opaque()".to_string(),
        Expr::Opaque(Some(t)) => format!("opaque({t})"),
        Expr::SetLit(elems) => {
            if elems.is_empty() {
                "{}".to_string()
            } else {
                let items: Vec<String> = elems.iter().map(format_expr).collect();
                format!("{{ {} }}", items.join(", "))
            }
        }
        Expr::MapLit(entries) => {
            if entries.is_empty() {
                "{}".to_string()
            } else {
                let items: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| format!("{}: {}", format_expr(k), format_expr(v)))
                    .collect();
                format!("{{ {} }}", items.join(", "))
            }
        }
        Expr::StructLit {
            struct_name,
            fields,
        } => {
            let items: Vec<String> = fields
                .iter()
                .map(|(k, v)| format!("{k}: {}", format_expr(v)))
                .collect();
            format!("{struct_name} {{ {} }}", items.join(", "))
        }
        Expr::Ident(name) => name.clone(),
        Expr::EnumVariant { enum_name, variant } => format!("{enum_name}::{variant}"),
        Expr::FieldAccess { receiver, field } => {
            let recv = format_receiver(receiver);
            format!("{recv}.{field}")
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let recv = format_receiver(receiver);
            let a: Vec<String> = args.iter().map(format_expr).collect();
            format!("{recv}.{method}({})", a.join(", "))
        }
        Expr::FnCall { name, args } => {
            let a: Vec<String> = args.iter().map(format_expr).collect();
            format!("{name}({})", a.join(", "))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let s = format!(
                "if {} {{ {} }} else {{ {} }}",
                format_expr(cond),
                format_expr(then_expr),
                format_expr(else_expr)
            );
            if parent_prec > 0 { format!("({s})") } else { s }
        }
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => {
            let kw = match kind {
                QuantifierKind::ForAll => "forall",
                QuantifierKind::Exists => "exists",
            };
            let dom = match domain {
                QuantifierDomain::Expr(e) => format!("in {}", format_receiver(e)),
                QuantifierDomain::EnumType(t) => format!(": {t}"),
            };
            let s = format!("{kw} {var} {dom} : {}", format_expr(body));
            // Quantifier body greedily consumes the rest of the expression, so parenthesize
            // whenever nested inside any parent operator.
            if parent_prec > 0 { format!("({s})") } else { s }
        }
        Expr::Unary { op, expr } => {
            let inner = match expr.as_ref() {
                Expr::Binary { .. } | Expr::Quantifier { .. } | Expr::IfExpr { .. } => {
                    format!("({})", format_expr(expr))
                }
                _ => format_expr_prec(expr, 6, false),
            };
            match op {
                UnaryOp::Not => format!("!{inner}"),
            }
        }
        Expr::Binary { op, left, right } => {
            let prec = bin_op_prec(*op);
            let lhs = format_expr_prec(left, prec, false);
            let rhs = format_expr_prec(right, prec, true);
            let rendered = format!("{lhs} {} {rhs}", bin_op_str(*op));
            // Parenthesize when child precedence is strictly weaker than parent, OR when
            // equal precedence on RHS of non-associative/left-assoc ops (`-`, `=>`, comparisons),
            // OR when nesting `&&`/`||` inside `=>` for visual clarity (also deterministic).
            let needs_parens = prec < parent_prec
                || (prec == parent_prec
                    && (is_rhs
                        || matches!(
                            op,
                            BinOp::Eq
                                | BinOp::Ne
                                | BinOp::Lt
                                | BinOp::Le
                                | BinOp::Gt
                                | BinOp::Ge
                        )))
                || (parent_prec == 1 && is_rhs && matches!(op, BinOp::And | BinOp::Or));
            if needs_parens {
                format!("({rendered})")
            } else {
                rendered
            }
        }
    }
}

fn format_receiver(expr: &Expr) -> String {
    match expr {
        Expr::Binary { .. }
        | Expr::Unary { .. }
        | Expr::Quantifier { .. }
        | Expr::IfExpr { .. } => format!("({})", format_expr(expr)),
        _ => format_expr(expr),
    }
}

// ---------------------------------------------------------------------------
// Compiled `ledger.ilvm` Canonical Formatter
// ---------------------------------------------------------------------------

fn format_ledger(ledger: &CompiledLedger, src: &str) -> String {
    let mut out = String::new();
    let mut comments = CommentIndex::new(src);
    let header_line = comments.first_code_line();

    if comments.emit_before(&mut out, header_line, 0) > 0 {
        out.push('\n');
    }

    let _ = writeln!(out, "ledger {} version {}", ledger.name, ledger.version);

    for ob in &ledger.obligations {
        out.push('\n');
        comments.emit_leading_attached(&mut out, ob.line, header_line + 1, 0);
        format_obligation(&mut out, ob);
    }

    for ex in &ledger.exemptions {
        out.push('\n');
        comments.emit_leading_attached(&mut out, ex.line, header_line + 1, 0);
        format_exemption(&mut out, ex);
    }

    for layer in &ledger.layers {
        out.push('\n');
        comments.emit_leading_attached(&mut out, layer.line, header_line + 1, 0);
        format_layer(&mut out, layer);
    }

    out
}

fn format_obligation(out: &mut String, ob: &FormalObligation) {
    let _ = writeln!(out, "obligation {} {{", ob.id);
    if !ob.category.is_empty()
        && ob
            .category
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
    {
        let _ = writeln!(out, "  category: {},", ob.category);
    } else {
        let _ = writeln!(out, "  category: \"{}\",", escape_str(&ob.category));
    }
    let _ = writeln!(out, "  description: \"{}\",", escape_str(&ob.description));
    if let Some(ref f) = ob.formal {
        let _ = writeln!(out, "  formal: \"{}\",", escape_str(f));
    }
    if ob.modules_declared || !ob.modules.is_empty() {
        let items: Vec<String> = ob
            .modules
            .iter()
            .map(|m| format!("\"{}\"", escape_str(m)))
            .collect();
        let _ = writeln!(out, "  modules: [{}],", items.join(", "));
    }
    if let Some(ref spec) = ob.spec {
        let _ = writeln!(out, "  spec: \"{}\",", escape_str(spec));
    }
    if let Some(min_m) = ob.min_mutation {
        let _ = writeln!(out, "  min_mutation: {min_m},");
    }
    if ob.specs_declared || !ob.extra_specs.is_empty() {
        let items: Vec<String> = ob
            .extra_specs
            .iter()
            .map(|sc| match sc.min_mutation {
                Some(m) => format!("\"{}\": {m}", escape_str(&sc.path)),
                None => format!("\"{}\"", escape_str(&sc.path)),
            })
            .collect();
        let _ = writeln!(out, "  specs: [{}],", items.join(", "));
    }
    if let Some(ref c) = ob.contract {
        let _ = writeln!(out, "  contract: \"{}\",", escape_str(c));
    }
    if let Some(ref b) = ob.bind {
        let _ = writeln!(out, "  bind: {},", b.describe());
    }
    if ob.mode != SubtypeCheckMode::Subtyping {
        let _ = writeln!(out, "  mode: {},", ob.mode.as_str());
    }
    if let Some(ref g) = ob.gate {
        let _ = writeln!(out, "  gate: \"{}\",", escape_str(g));
    }
    if !ob.anti_vacuity.is_empty() {
        let _ = writeln!(out, "  anti_vacuity: \"{}\",", escape_str(&ob.anti_vacuity));
    }
    out.push_str("}\n");
}

fn format_exemption(out: &mut String, ex: &FormalExemption) {
    let _ = writeln!(out, "exempt \"{}\" {{", escape_str(&ex.fingerprint));
    let _ = writeln!(out, "  owner: \"{}\",", escape_str(&ex.owner));
    let _ = writeln!(out, "  reason: \"{}\",", escape_str(&ex.reason));
    if let Some(ref t) = ex.tracking {
        let _ = writeln!(out, "  tracking: \"{}\",", escape_str(t));
    }
    out.push_str("}\n");
}

fn format_layer(out: &mut String, layer: &FormalLayer) {
    let _ = writeln!(out, "layer {} {{", layer.name);
    let paths: Vec<String> = layer
        .paths
        .iter()
        .map(|p| format!("\"{}\"", escape_str(p)))
        .collect();
    let _ = writeln!(out, "  paths: [{}],", paths.join(", "));
    if layer.depends_on_declared || !layer.depends_on.is_empty() {
        let deps: Vec<String> = layer
            .depends_on
            .iter()
            .map(|d| format!("\"{}\"", escape_str(d)))
            .collect();
        let _ = writeln!(out, "  depends_on: [{}],", deps.join(", "));
    }
    if layer.purity_declared {
        let _ = writeln!(out, "  purity: {},", layer.purity.as_str());
    }
    if !layer.forbids_imports.is_empty() {
        let imps: Vec<String> = layer
            .forbids_imports
            .iter()
            .map(|i| format!("\"{}\"", escape_str(i)))
            .collect();
        let _ = writeln!(out, "  forbids_imports: [{}],", imps.join(", "));
    }
    if !layer.forbids_types.is_empty() {
        let tys: Vec<String> = layer
            .forbids_types
            .iter()
            .map(|t| format!("\"{}\"", escape_str(t)))
            .collect();
        let _ = writeln!(out, "  forbids_types: [{}],", tys.join(", "));
    }
    if layer.forbids_implicit_fsm_declared {
        let _ = writeln!(out, "  forbids_implicit_fsm: {},", layer.forbids_implicit_fsm);
    }
    out.push_str("}\n");
}
