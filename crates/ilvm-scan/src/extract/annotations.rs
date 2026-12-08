use std::collections::{BTreeMap, BTreeSet};

use super::{ExtractedField, ExtractedInvariant, ExtractedLiveness, InvariantOrigin};

// ---------------------------------------------------------------------------
// Lightweight Target Invariants: `@ilvm-invariant`, `--invariant`, and sound
// relational `assert!` / `debug_assert!` / `assert` invariant extraction
// ---------------------------------------------------------------------------

pub(super) fn escape_ilvm_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' | '\r' => out.push(' '),
            other => out.push(other),
        }
    }
    out
}

pub(super) fn collect_ident_tokens(expr: &str, out: &mut BTreeSet<String>) {
    let bytes = expr.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.insert(expr[start..i].to_string());
        } else {
            i += 1;
        }
    }
}

pub(super) fn is_valid_inv_id(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Parse an invariant specification (`[INV_ID ["desc"]]: <expr>` or bare `<expr>`)
/// and resolve source/ILVM field identifiers against `fields` + `enums`.
#[allow(clippy::too_many_arguments)]
pub(super) fn parse_and_resolve_user_invariant(
    raw: &str,
    default_prefix: &str,
    seq: &mut usize,
    origin: InvariantOrigin,
    line: Option<usize>,
    fields: &[ExtractedField],
    enums: &BTreeMap<String, Vec<String>>,
    has_teardown: bool,
    has_rust_drop: bool,
    existing_ids: &mut BTreeSet<String>,
) -> Result<ExtractedInvariant, String> {
    let trimmed = raw.trim().trim_end_matches(';').trim();
    if trimmed.is_empty() {
        return Err("empty invariant expression".to_string());
    }

    let mut custom_id: Option<String> = None;
    let mut custom_desc: Option<String> = None;
    let mut expr_part = trimmed;

    // Strip optional leading `:` (`@ilvm-invariant: closed => !timer`)
    if let Some(rest) = expr_part.strip_prefix(':') {
        expr_part = rest.trim();
    } else if let Some(colon_pos) = find_header_colon(expr_part) {
        let header = expr_part[..colon_pos].trim();
        let rest = expr_part[colon_pos + 1..].trim();
        if !rest.is_empty() {
            if let Some(q1) = header.find('"') {
                let id_part = header[..q1].trim();
                let desc_part = header[q1 + 1..].trim();
                if let Some(desc) = desc_part.strip_suffix('"') {
                    if is_valid_inv_id(id_part) {
                        custom_id = Some(id_part.to_string());
                    }
                    custom_desc = Some(desc.to_string());
                    expr_part = rest;
                }
            } else if is_valid_inv_id(header) {
                custom_id = Some(header.to_string());
                expr_part = rest;
            }
        }
    }

    let normalized = normalize_and_validate_invariant_expr(
        expr_part,
        fields,
        enums,
        has_teardown,
        has_rust_drop,
    )?;

    let mut id = custom_id.unwrap_or_else(|| {
        let id = format!("{default_prefix}_{}", *seq);
        *seq += 1;
        id
    });
    let base_id = id.clone();
    let mut suffix = 2usize;
    while !existing_ids.insert(id.clone()) {
        id = format!("{base_id}_{suffix}");
        suffix += 1;
    }

    let description = custom_desc.unwrap_or_else(|| match (origin, line) {
        (InvariantOrigin::Annotation, Some(ln)) => {
            format!("User @ilvm-invariant (line {ln}): {expr_part}")
        }
        (InvariantOrigin::Annotation, None) => format!("User @ilvm-invariant: {expr_part}"),
        (InvariantOrigin::CodeAssertion, Some(ln)) => {
            format!("Auto-extracted assertion invariant (line {ln})")
        }
        (InvariantOrigin::CodeAssertion, None) => {
            "Auto-extracted assertion invariant".to_string()
        }
        (InvariantOrigin::CliFlag, _) => format!("CLI --invariant: {expr_part}"),
    });

    Ok(ExtractedInvariant {
        id,
        description,
        expr: normalized,
        origin,
        line,
    })
}

/// Find a header `:` separator (`ID:` or `ID "desc":`) without matching Rust `::` paths.
pub(super) fn find_header_colon(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut in_quote = false;
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            in_quote = !in_quote;
        } else if !in_quote && bytes[i] == b':' {
            let prev_colon = i > 0 && bytes[i - 1] == b':';
            let next_colon = i + 1 < bytes.len() && bytes[i + 1] == b':';
            if !prev_colon && !next_colon {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

pub(super) fn lookup_field_by_name<'a>(
    name: &str,
    fields: &'a [ExtractedField],
) -> Option<&'a ExtractedField> {
    let clean = name.trim_start_matches(['_', '#']);
    fields
        .iter()
        .find(|f| f.ilvm_name == name)
        .or_else(|| fields.iter().find(|f| f.source_name == name))
        .or_else(|| {
            fields
                .iter()
                .find(|f| f.source_name.trim_start_matches(['_', '#']) == clean)
        })
        .or_else(|| {
            let low = clean.to_ascii_lowercase();
            fields.iter().find(|f| {
                f.source_name
                    .trim_start_matches(['_', '#'])
                    .to_ascii_lowercase()
                    == low
            })
        })
}

pub(super) fn normalize_and_validate_invariant_expr(
    raw: &str,
    fields: &[ExtractedField],
    enums: &BTreeMap<String, Vec<String>>,
    has_teardown: bool,
    has_rust_drop: bool,
) -> Result<String, String> {
    if raw.trim().is_empty() {
        return Err("empty invariant expression".to_string());
    }

    // Build known enum variant set
    let mut known_variants: BTreeMap<String, String> = BTreeMap::new();
    for vars in enums.values() {
        for v in vars {
            known_variants.insert(v.clone(), v.clone());
            known_variants.insert(v.to_ascii_lowercase(), v.clone());
        }
    }

    // Tokenize expression cleanly
    #[derive(Debug, Clone, PartialEq, Eq)]
    enum Tok {
        Ident(String),
        Op(String),
        Punct(char),
        Number(String),
    }

    let mut toks: Vec<Tok> = Vec::new();
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' || c == '#' {
            let start = i;
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            toks.push(Tok::Ident(chars[start..i].iter().collect()));
            continue;
        }
        if c.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < chars.len() && chars[i].is_ascii_digit() {
                i += 1;
            }
            toks.push(Tok::Number(chars[start..i].iter().collect()));
            continue;
        }
        // Multi-char operators
        let rem: String = chars[i..chars.len().min(i + 3)].iter().collect();
        if rem.starts_with("===") {
            toks.push(Tok::Op("==".to_string()));
            i += 3;
            continue;
        }
        if rem.starts_with("!==") {
            toks.push(Tok::Op("!=".to_string()));
            i += 3;
            continue;
        }
        let two: String = chars[i..chars.len().min(i + 2)].iter().collect();
        if matches!(
            two.as_str(),
            "=>" | "->" | "&&" | "||" | "==" | "!=" | "<=" | ">=" | "::"
        ) {
            let mapped = if two == "->" { "=>".to_string() } else { two };
            toks.push(Tok::Op(mapped));
            i += 2;
            continue;
        }
        if matches!(c, '!' | '(' | ')' | '.' | '<' | '>' | '+' | '-' | ',') {
            toks.push(Tok::Punct(c));
            i += 1;
            continue;
        }
        return Err(format!("unexpected character `{c}` in invariant `{raw}`"));
    }

    // Rewrite cross-language idioms (`self.x`, `this.x`, `.is_none()`, `Enum::Var`, `is None`, `and`/`or`/`not`)
    let mut out_parts: Vec<String> = Vec::new();
    let mut idx = 0;
    while idx < toks.len() {
        // Skip `self.` or `this.`
        if matches!(&toks[idx], Tok::Ident(w) if w == "self" || w == "this")
            && matches!(toks.get(idx + 1), Some(Tok::Punct('.')))
        {
            idx += 2;
            continue;
        }

        // `Enum::Variant` or `Enum.Variant`
        if let Tok::Ident(lhs) = &toks[idx]
            && (matches!(toks.get(idx + 1), Some(Tok::Op(op)) if op == "::")
                || (matches!(toks.get(idx + 1), Some(Tok::Punct('.')))
                    && enums.contains_key(lhs)))
            && let Some(Tok::Ident(var)) = toks.get(idx + 2)
        {
            let resolved = known_variants
                .get(var)
                .or_else(|| known_variants.get(&var.to_ascii_lowercase()))
                .cloned()
                .ok_or_else(|| format!("unknown enum variant `{lhs}::{var}`"))?;
            out_parts.push(resolved);
            idx += 3;
            continue;
        }

        // `<field>.is_none()` / `<field>.is_some()` / `<field>.is_empty()`
        if let Tok::Ident(fname) = &toks[idx]
            && matches!(toks.get(idx + 1), Some(Tok::Punct('.')))
            && let Some(Tok::Ident(m)) = toks.get(idx + 2)
            && matches!(m.as_str(), "is_none" | "is_some" | "is_empty")
        {
            let fld = lookup_field_by_name(fname, fields).ok_or_else(|| {
                format!(
                    "unknown field `{fname}` in `.{m}()` (available fields: {})",
                    format_available_fields(fields, has_teardown, has_rust_drop)
                )
            })?;
            let expr_s = match m.as_str() {
                "is_none" | "is_empty" => format!("!{}", fld.ilvm_name),
                _ => fld.ilvm_name.clone(),
            };
            out_parts.push(expr_s);
            idx += 3;
            if matches!(toks.get(idx), Some(Tok::Punct('(')))
                && matches!(toks.get(idx + 1), Some(Tok::Punct(')')))
            {
                idx += 2;
            }
            continue;
        }

        // `<field> is not None` / `<field> is None` / `<field> == None|null|undefined` / `!= None|null|undefined`
        if let Tok::Ident(fname) = &toks[idx] {
            if matches!(toks.get(idx + 1), Some(Tok::Ident(w)) if w == "is")
                && matches!(toks.get(idx + 2), Some(Tok::Ident(w)) if w == "not")
                && matches!(toks.get(idx + 3), Some(Tok::Ident(w)) if w == "None")
                && let Some(fld) = lookup_field_by_name(fname, fields)
            {
                out_parts.push(fld.ilvm_name.clone());
                idx += 4;
                continue;
            }
            if matches!(toks.get(idx + 1), Some(Tok::Ident(w)) if w == "is")
                && matches!(toks.get(idx + 2), Some(Tok::Ident(w)) if w == "None")
                && let Some(fld) = lookup_field_by_name(fname, fields)
            {
                out_parts.push(format!("!{}", fld.ilvm_name));
                idx += 3;
                continue;
            }
            if let Some(Tok::Op(op)) = toks.get(idx + 1)
                && (op == "==" || op == "!=")
                && matches!(toks.get(idx + 2), Some(Tok::Ident(w)) if matches!(w.as_str(), "None" | "null" | "undefined"))
                && let Some(fld) = lookup_field_by_name(fname, fields)
            {
                if op == "==" {
                    out_parts.push(format!("!{}", fld.ilvm_name));
                } else {
                    out_parts.push(fld.ilvm_name.clone());
                }
                idx += 3;
                continue;
            }
        }

        match &toks[idx] {
            Tok::Ident(w) => match w.as_str() {
                "not" => out_parts.push("!".to_string()),
                "and" => out_parts.push("&&".to_string()),
                "or" => out_parts.push("||".to_string()),
                "True" | "true" => out_parts.push("true".to_string()),
                "False" | "false" => out_parts.push("false".to_string()),
                "torn_down" if has_teardown => out_parts.push("torn_down".to_string()),
                "dropped" if has_rust_drop => out_parts.push("dropped".to_string()),
                _ => {
                    if let Some(fld) = lookup_field_by_name(w, fields) {
                        out_parts.push(fld.ilvm_name.clone());
                    } else if let Some(var) = known_variants.get(w) {
                        out_parts.push(var.clone());
                    } else {
                        return Err(format!(
                            "unknown identifier `{w}` in invariant `{raw}` (available fields: {})",
                            format_available_fields(fields, has_teardown, has_rust_drop)
                        ));
                    }
                }
            },
            Tok::Op(op) => out_parts.push(op.clone()),
            Tok::Punct(ch) => out_parts.push(ch.to_string()),
            Tok::Number(n) => out_parts.push(n.clone()),
        }
        idx += 1;
    }

    let joined = out_parts.join(" ");
    if joined.trim().is_empty() {
        return Err("empty normalized invariant expression".to_string());
    }
    Ok(joined)
}

pub(super) fn format_available_fields(
    fields: &[ExtractedField],
    has_teardown: bool,
    has_rust_drop: bool,
) -> String {
    let mut names: Vec<String> = fields
        .iter()
        .map(|f| {
            if f.ilvm_name == f.source_name {
                f.ilvm_name.clone()
            } else {
                format!("{} (src: {})", f.ilvm_name, f.source_name)
            }
        })
        .collect();
    if has_teardown {
        names.push("torn_down".to_string());
    }
    if has_rust_drop {
        names.push("dropped".to_string());
    }
    names.join(", ")
}

/// Extract `@ilvm-invariant` and `@ilvm-eventually` comment directives attached to a type
/// definition's leading comment/decorator block or inside the type/impl spans.
#[allow(clippy::too_many_arguments)]
pub(crate) fn collect_annotation_invariants(
    src: &str,
    line_ranges: &[(usize, usize)],
    fields: &[ExtractedField],
    enums: &BTreeMap<String, Vec<String>>,
    has_teardown: bool,
    has_rust_drop: bool,
    seq: &mut usize,
    live_seq: &mut usize,
    used_ids: &mut BTreeSet<String>,
    seen_exprs: &mut BTreeSet<String>,
    out: &mut Vec<ExtractedInvariant>,
    out_liveness: &mut Vec<ExtractedLiveness>,
) -> Result<(), String> {
    let lines: Vec<&str> = src.lines().collect();
    if lines.is_empty() || line_ranges.is_empty() {
        return Ok(());
    }

    let mut scan_lines: BTreeSet<usize> = BTreeSet::new();
    for &(start, end) in line_ranges {
        let s = start.max(1).min(lines.len());
        let e = end.max(s).min(lines.len());
        for ln in s..=e {
            scan_lines.insert(ln);
        }
        // Walk backwards across contiguous leading comments, attributes, or decorators.
        let mut prev = s.saturating_sub(1);
        while prev >= 1 {
            let t = lines[prev - 1].trim();
            let is_leading_meta = t.starts_with("//")
                || t.starts_with("/*")
                || t.starts_with('*')
                || t.ends_with("*/")
                || t.starts_with('#')
                || t.starts_with('@');
            if is_leading_meta {
                scan_lines.insert(prev);
                prev = prev.saturating_sub(1);
            } else {
                break;
            }
        }
    }

    for ln in scan_lines {
        let line_text = lines[ln - 1];
        if let Some(directive_body) = extract_comment_directive(line_text, "@ilvm-invariant") {
            let inv = parse_and_resolve_user_invariant(
                directive_body,
                "INV_USER",
                seq,
                InvariantOrigin::Annotation,
                Some(ln),
                fields,
                enums,
                has_teardown,
                has_rust_drop,
                used_ids,
            )
            .map_err(|e| format!("invalid @ilvm-invariant at line {ln}: {e}"))?;
            if seen_exprs.insert(inv.expr.clone()) {
                out.push(inv);
            }
            continue;
        }
        if let Some(directive_body) = extract_comment_directive(line_text, "@ilvm-eventually") {
            let lv = parse_and_resolve_user_liveness(
                directive_body,
                live_seq,
                Some(ln),
                fields,
                enums,
                has_teardown,
                has_rust_drop,
                used_ids,
            )
            .map_err(|e| format!("invalid @ilvm-eventually at line {ln}: {e}"))?;
            out_liveness.push(lv);
        }
    }
    Ok(())
}

/// Parse an `@ilvm-eventually` temporal liveness directive:
/// - `[[strong_fair|weak_fair|unfair]] [LIVE_ID ["desc"]]: <trigger> ~> <goal>`
/// - `[[strong_fair|weak_fair|unfair]] [LIVE_ID ["desc"]]: <trigger> => <goal>`
/// - `[[strong_fair|weak_fair|unfair]] [LIVE_ID ["desc"]]: <goal>`
#[allow(clippy::too_many_arguments)]
pub(super) fn parse_and_resolve_user_liveness(
    raw: &str,
    seq: &mut usize,
    line: Option<usize>,
    fields: &[ExtractedField],
    enums: &BTreeMap<String, Vec<String>>,
    has_teardown: bool,
    has_rust_drop: bool,
    existing_ids: &mut BTreeSet<String>,
) -> Result<ExtractedLiveness, String> {
    let mut rest = raw.trim().trim_end_matches(';').trim();
    if rest.is_empty() {
        return Err("empty liveness expression".to_string());
    }

    let mut fairness = "strong_fair".to_string();
    if let Some(after_lb) = rest.strip_prefix('[')
        && let Some(rb) = after_lb.find(']')
    {
        let mode = after_lb[..rb].trim();
        if matches!(mode, "strong_fair" | "weak_fair" | "unfair") {
            fairness = mode.to_string();
            rest = after_lb[rb + 1..].trim();
        }
    } else {
        for kw in ["strong_fair", "weak_fair", "unfair"] {
            if let Some(after_kw) = rest.strip_prefix(kw)
                && after_kw
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_whitespace() || c == ':')
            {
                fairness = kw.to_string();
                rest = after_kw.trim();
                break;
            }
        }
    }

    let mut custom_id: Option<String> = None;
    let mut custom_desc: Option<String> = None;
    let mut expr_part = rest;

    if let Some(r) = expr_part.strip_prefix(':') {
        expr_part = r.trim();
    } else if let Some(colon_pos) = find_header_colon(expr_part) {
        let header = expr_part[..colon_pos].trim();
        let after = expr_part[colon_pos + 1..].trim();
        if !after.is_empty() {
            if let Some(q1) = header.find('"') {
                let id_part = header[..q1].trim();
                let desc_part = header[q1 + 1..].trim();
                if let Some(desc) = desc_part.strip_suffix('"') {
                    if is_valid_inv_id(id_part) {
                        custom_id = Some(id_part.to_string());
                    }
                    custom_desc = Some(desc.to_string());
                    expr_part = after;
                }
            } else if is_valid_inv_id(header) {
                custom_id = Some(header.to_string());
                expr_part = after;
            }
        }
    }

    let (trigger, goal) = if let Some((lhs, rhs)) = split_top_level_leads_to(expr_part) {
        let trig_norm = normalize_and_validate_invariant_expr(
            lhs,
            fields,
            enums,
            has_teardown,
            has_rust_drop,
        )?;
        let goal_norm = normalize_and_validate_invariant_expr(
            rhs,
            fields,
            enums,
            has_teardown,
            has_rust_drop,
        )?;
        (Some(trig_norm), goal_norm)
    } else {
        let goal_norm = normalize_and_validate_invariant_expr(
            expr_part,
            fields,
            enums,
            has_teardown,
            has_rust_drop,
        )?;
        (None, goal_norm)
    };

    let mut id = custom_id.unwrap_or_else(|| {
        let id = format!("LIVE_USER_{}", *seq);
        *seq += 1;
        id
    });
    let base_id = id.clone();
    let mut suffix = 2usize;
    while !existing_ids.insert(id.clone()) {
        id = format!("{base_id}_{suffix}");
        suffix += 1;
    }

    let description = custom_desc.unwrap_or_else(|| match line {
        Some(ln) => format!("User @ilvm-eventually (line {ln}): {expr_part}"),
        None => format!("User @ilvm-eventually: {expr_part}"),
    });

    Ok(ExtractedLiveness {
        id,
        description,
        fairness,
        trigger,
        goal,
        line,
    })
}

pub(super) fn split_top_level_leads_to(s: &str) -> Option<(&str, &str)> {
    let bytes = s.as_bytes();
    let mut depth = 0usize;
    let mut i = 0usize;
    while i + 1 < bytes.len() {
        match bytes[i] {
            b'(' => depth += 1,
            b')' => depth = depth.saturating_sub(1),
            b'~' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some((s[..i].trim(), s[i + 2..].trim()));
            }
            b'=' if depth == 0 && bytes[i + 1] == b'>' => {
                return Some((s[..i].trim(), s[i + 2..].trim()));
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Return the payload after `tag` if and only if `tag` appears inside a comment on `line`.
pub(super) fn extract_comment_directive<'a>(line: &'a str, tag: &str) -> Option<&'a str> {
    let trimmed = line.trim();
    let comment_body = if let Some(rest) = trimmed.strip_prefix("///") {
        rest
    } else if let Some(rest) = trimmed.strip_prefix("//!") {
        rest
    } else if let Some(rest) = trimmed.strip_prefix("//") {
        rest
    } else if let Some(rest) = trimmed.strip_prefix("/*") {
        rest.trim_end_matches("*/")
    } else if let Some(rest) = trimmed.strip_prefix('*') {
        rest.trim_end_matches("*/")
    } else if let Some(rest) = trimmed.strip_prefix('#') {
        rest
    } else if let Some(pos) = line.find("//") {
        &line[pos + 2..]
    } else {
        let pos = line.find('#')?;
        &line[pos + 1..]
    };
    let lower = comment_body.to_ascii_lowercase();
    let tag_pos = lower.find(tag)?;
    let after = comment_body[tag_pos + tag.len()..].trim();
    let after = after.trim_end_matches("*/").trim();
    if after.is_empty() {
        None
    } else {
        Some(after)
    }
}

