//! Compiler-Grade Rich Source-Span Diagnostics & Actionable Fix Hints (Issue `#16`).
//!
//! 100% pure, zero I/O, zero external dependencies, `#![forbid(unsafe_code)]`.
//!
//! Renders rustc-style underlined source snippets, secondary spans (including cross-file
//! references from multi-file imports), Levenshtein "did you mean?" fuzzy suggestions,
//! and actionable remediation hints for every static error code in `ilvm-core`.

use std::collections::BTreeMap;
use std::fmt::Write;

use crate::ast::{Diagnostic, Span};

/// Compute Levenshtein edit distance between two ASCII/UTF-8 identifiers (pure, zero deps).
pub fn levenshtein(a: &str, b: &str) -> usize {
    let av: Vec<char> = a.chars().collect();
    let bv: Vec<char> = b.chars().collect();
    if av.is_empty() {
        return bv.len();
    }
    if bv.is_empty() {
        return av.len();
    }
    let mut prev: Vec<usize> = (0..=bv.len()).collect();
    let mut curr = vec![0usize; bv.len() + 1];
    for (i, &ca) in av.iter().enumerate() {
        curr[0] = i + 1;
        for (j, &cb) in bv.iter().enumerate() {
            let cost = usize::from(ca != cb);
            curr[j + 1] = (prev[j + 1] + 1)
                .min(curr[j] + 1)
                .min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut curr);
    }
    prev[bv.len()]
}

/// Find the closest matching candidate identifier within edit distance `<= 2` (or `<= len/3`).
pub fn suggest_similar<'a>(
    needle: &str,
    candidates: impl IntoIterator<Item = &'a str>,
) -> Option<&'a str> {
    let max_dist = (needle.len() / 3).clamp(2, 3);
    let mut best: Option<(&'a str, usize)> = None;
    for cand in candidates {
        if cand == needle {
            continue;
        }
        let d = levenshtein(needle, cand);
        if d <= max_dist && best.is_none_or(|(_, bd)| d < bd) {
            best = Some((cand, d));
        }
    }
    best.map(|(c, _)| c)
}

/// Actionable default remediation hint mapped for every static error code across
/// `lexer`, `parser`, `validate`, `lower`, `imports`, and `ledger_ilvm`.
pub fn default_hint_for_code(code: &str) -> Option<&'static str> {
    let hint = match code {
        // Lexer
        "E_LEX_INT" => "use an unsigned 64-bit integer literal (e.g. `0`, `1`, `42`)",
        "E_LEX_STRING" | "E_LEX_STR" => {
            "close the string literal with a matching `\"` before end of line"
        }
        "E_LEX_LABEL" => "checkpoint labels must start with `@` followed by an identifier (e.g. `@commit`)",
        "E_LEX_OP" => "check operator syntax (`==`, `!=`, `<=`, `>=`, `&&`, `||`, `=>`, `~>`, `->`)",
        "E_LEX_CHAR" => "remove the unexpected character or wrap text inside `\"...\"`",
        // Parser
        "E_PARSE" => "check syntax around this token (run `ilvm inspect --grammar` for the compact `.ilvm` grammar card)",
        "E_PARSE_VERSION" => "specify an unsigned version number like `version 1` or `v1 -> v2`",
        "E_PARSE_DUP_CLUSTER" => "merge all cluster routes, invariants, and liveness properties into a single `cluster N { ... }` block",
        "E_PARSE_DUP_STATE" => "combine all state fields into a single `state Name { ... }` block",
        "E_PARSE_NO_STATE" => "add a `state Name { field: bool = false, }` block after the `module` header",
        "E_PARSE_BAD_FAIRNESS" => "use `unfair`, `weak_fair`, or `strong_fair` on `eventually` properties",
        "E_PARSE_BAD_QUORUM" => "use `quorum(k of n)` with `1 <= k <= n`",
        "E_PARSE_BAD_ROUTE" => "use `route [broadcast|unicast|reply] <effect> -> <flow>;` inside `cluster`",
        "E_PARSE_BAD_MIGRATE" => "use `migrate v1 -> v2 { @old => @new, }`",
        // Imports
        "E_IMPORT_NOT_FOUND" => "verify the relative `.ilvm` import path exists from the importing file's directory",
        "E_IMPORT_CYCLE" => "extract shared `type`/`fn`/`effects` definitions into a third leaf `.ilvm` file to break the cycle",
        "E_IMPORT_CONFLICT" => "rename the conflicting symbol in one imported file or deduplicate into a single shared file",
        "E_IMPORT_SHADOW" => "remove the duplicate local declaration or rename it so it does not shadow the imported symbol",
        // Validator & Typechecker
        "E_DUP_TYPE" | "E_DUP_STRUCT" | "E_DUP_OPAQUE" | "E_DUP_VARIANT" | "E_DUP_FIELD"
        | "E_DUP_EFFECT" | "E_DUP_FN" | "E_DUP_FLOW" | "E_DUP_INVARIANT" | "E_DUP_LIVENESS"
        | "E_DUP_CLUSTER_INV" | "E_DUP_CLUSTER_LIVENESS" | "E_DUP_LABEL" | "E_DUP_PARAM"
        | "E_DUP_INTERRUPT" | "E_DUP_MIGRATE" => {
            "each declaration name must be unique within its scope; rename or remove the duplicate"
        }
        "E_EMPTY_ENUM" => "declare at least one variant inside `type Name = enum { A, B }`",
        "E_EMPTY_STRUCT" => "declare at least one field inside `type Name = struct { field: Type, }`",
        "E_UNKNOWN_TYPE" => "declare the type with `type Name = enum { ... }` or `import \"shared.ilvm\"`",
        "E_UNKNOWN_OPAQUE" => "declare the opaque payload type with `type Name = opaque` or `import \"shared.ilvm\"`",
        "E_UNKNOWN_FIELD" => "declare the field inside `state { ... }` or check for a typo",
        "E_UNKNOWN_STRUCT_FIELD" | "E_STRUCT_UNKNOWN_FIELD" => {
            "use a field name declared on the target `struct` definition"
        }
        "E_STRUCT_MISSING_FIELD" => "initialize every field declared on the target `struct` literal",
        "E_FIELD_ACCESS" => "field access `.field` is only valid on `struct` values",
        "E_UNKNOWN_EFFECT" | "E_UNDECLARED_EFFECT" => {
            "declare the effect inside `effects { readonly|mutating name(...) -> T; }` or import it"
        }
        "E_UNKNOWN_FN" => "declare a pure helper with `fn name(x: T) -> R { ... }` or import it",
        "E_UNKNOWN_IDENT" => "ensure the variable, state field, or enum variant is declared in scope",
        "E_UNKNOWN_LABEL" | "E_UNKNOWN_CHECKPOINT" | "E_UNKNOWN_INTERRUPT_CHECKPOINT" => {
            "verify the `@label` matches a checkpoint declared inside a `flow`"
        }
        "E_UNKNOWN_FLOW" => "declare the target `flow name(...) { ... }` in this module",
        "E_UNKNOWN_VARIANT" => "use one of the variants declared on the enum type",
        "E_UNKNOWN_METHOD" => "supported methods are `.len()`, `.contains(x)`, `.contains_key(k)`, `.is_some()`, `.is_none()`, and `.get(k)`",
        "E_UNKNOWN_LOCK" | "E_GUARDED_BY_UNKNOWN_LOCK" => {
            "declare a `bool` lock field in `state { ... }` for `guarded_by(<lock>)`"
        }
        "E_BAD_LOCK_TYPE" | "E_GUARDED_BY_LOCK_TYPE" => {
            "the field referenced by `guarded_by(<lock>)` must have type `bool`"
        }
        "E_GUARDED_BY_SELF" => "a field cannot guard itself; point `guarded_by(<mu>)` to a distinct `bool` lock field",
        "E_FOR_DOMAIN" => "finite `for` loops require an enum type (`for x in MyEnum`), `set<Enum|bool>`, or `map<Enum|bool, V>` domain",
        "E_FOR_UNROLL_LIMIT" => "reduce nested finite `for` loop cardinality so static unrolling stays within the finite bound",
        "E_TYPE_MISMATCH" | "E_FN_RET_TYPE" | "E_INIT_TYPE" | "E_ASSIGN_TYPE"
        | "E_EFFECT_ARG_TYPE" | "E_FN_ARG_TYPE" | "E_STRUCT_FIELD_TYPE" | "E_SET_ELEM_TYPE"
        | "E_SET_LIT_MISMATCH" | "E_MAP_KEY_TYPE" | "E_MAP_VAL_TYPE" | "E_MAP_LIT_MISMATCH"
        | "E_METHOD_ARG_TYPE" | "E_IF_EXPR_MISMATCH" | "E_UNARY_TYPE" | "E_BINOP_TYPE" => {
            "ensure the expression type matches the declared `.ilvm` field, parameter, or operator type"
        }
        "E_COND_TYPE" | "E_INV_TYPE" | "E_LIVENESS_TYPE" | "E_REQ_TYPE" | "E_QUANT_BODY"
        | "E_CLUSTER_INV_TYPE" | "E_CLUSTER_LIVENESS_TYPE" => {
            "this predicate expression must evaluate to `bool`"
        }
        "E_TYPE_INFER" => "provide a concrete typed binding or non-empty literal so the expression type can be inferred",
        "E_NOT_A_SET" => "`.insert(x)` / `.remove(x)` requires a `set<T>` state field",
        "E_NOT_A_MAP" => "`.insert(k, v)` requires a `map<K, V>` state field",
        "E_QUANT_DOMAIN" => "quantify over a finite `enum` type (`forall x : Enum`) or a `set`/`map` expression (`forall x in S`)",
        "E_BAD_MONOTONIC" | "E_MONOTONIC_TYPE" => {
            "only `u64` fields can be marked `monotonic`"
        }
        "E_MONOTONIC_DECREASE" => "a `monotonic` field may never decrease; use `x = x + 1` or remove the `monotonic` modifier",
        "E_LEASE_TYPE" => "a `lease` field must have an `enum` type containing `Valid`, `Expired`, and `Uncertain`",
        "E_MISSING_AMBIGUOUS" | "E_MISSING_AMBIGUOUS_HANDLER" => {
            "Fail-Closed rule: every `mutating` effect must handle `Ambiguous => { ... }` (or `_ => { ... }`)"
        }
        "E_MISSING_REJECTED" | "E_MISSING_REJECTED_HANDLER" => {
            "every `perform` must handle `Rejected => { ... }` (or `Rejected(e) => { ... }` / `_ => { ... }`)"
        }
        "E_UNTYPED_REJECTED_BIND" => "add `rejects <ErrEnum>` to the effect declaration before binding `Rejected(code)`",
        "E_REJECTS_TYPE" => "the `rejects <Type>` clause on an effect must name an `enum` type",
        "E_MISSING_QUORUM_ARM" => "cover `QuorumFailed` and `Ambiguous` arms inside `quorum(...) on { ... }`",
        "E_QUORUM_BOUNDS" => "use `quorum(k of n)` with `1 <= k <= n`",
        "E_QUORUM_COUNT" => "the number of `perform` statements inside `quorum(k of n) { ... }` must equal `n`",
        "E_AMBIGUOUS_FALLTHROUGH" => "the `Ambiguous` handler on a non-idempotent `mutating` effect must fail-closed (`return Err(...)` or park in a reconcile state)",
        "E_PERFORM_IN_APPLY" => "`apply { ... }` blocks inside `effects` must be pure local state updates with no nested `perform`/`quorum`",
        "E_SECRET_LEAK" => "never compare, return, or pass a `secret<T>` value into non-secret fields or observable effects",
        "E_OPAQUE_KEY" => "`opaque` payloads cannot be used as `set`/`map` keys or `idempotent(...)` keys; use a discrete `enum`/`u64`/`string`",
        "E_OPAQUE_COMPARE" => "`opaque` payloads are data-independent and cannot be compared with `==`/`!=`",
        "E_MISSING_CAP" | "E_CAP_MISSING" | "E_MISSING_CAPABILITY" => {
            "add `requires_cap(<Cap>)` to the enclosing `flow` signature or remove the privileged effect call"
        }
        "E_BAD_IDEMPOTENT" | "E_UNKNOWN_IDEMPOTENT_KEY" => {
            "the key inside `idempotent(<param>)` must name one of the effect's parameters"
        }
        "E_IDEMPOTENT_ON_READONLY" => "`idempotent(...)` is only valid on `mutating` effects, not `readonly` effects",
        "E_STALE_MUTATING" | "E_STALE_ON_MUTATING" => {
            "`stale_allowed` is only valid on `readonly` effects, not `mutating` effects"
        }
        "E_HIDDEN_GHOST" => {
            "remove either `hidden` or `ghost`: `hidden` marks real epistemic state revealed by `reveals(...)`, while `ghost` is verification-only"
        }
        "E_REVEALS_UNKNOWN_FIELD" => {
            "declare the revealed field as `hidden <name>: <Type> = <init>` in `state { ... }`"
        }
        "E_REVEALS_NOT_HIDDEN" => {
            "add the `hidden` modifier to the target field in `state { ... }` before listing it in `reveals(...)`"
        }
        "E_ARITY" | "E_BAD_ARITY" | "E_EFFECT_ARITY" | "E_FN_ARITY" | "E_METHOD_ARITY" => {
            "pass the exact number of arguments declared by the effect, function, or method"
        }
        // Cluster
        "E_CLUSTER_NODES" => "declare `cluster N { ... }` with at least `N >= 2` nodes",
        "E_CLUSTER_UNKNOWN_EFFECT" => "route an effect declared in this module's `effects { ... }` block",
        "E_CLUSTER_UNKNOWN_FLOW" => "route to a `flow` declared in this module",
        "E_CLUSTER_ROUTE_ARITY" => "the routed effect and target `flow` must accept the same number of parameters",
        "E_CLUSTER_ROUTE_TYPE" => "each parameter type of the routed effect must match the corresponding parameter of the target `flow`",
        "E_CLUSTER_UNKNOWN_FIELD" => "list only state fields declared in `state { ... }` inside `durable ...;`",
        "E_CLUSTER_QUORUM_BOUND" => "set `quorum_support(k)` with `1 <= k <= cluster_node_count`",
        // Shadow safety & Lowering
        "E_SHADOW_UNKNOWN_FLOW" => "pass an existing flow name to `--shadow-flow <name>`",
        "E_SHADOW_SIDE_EFFECT" | "E_SHADOW_MUTATING_EFFECT" => {
            "shadowed flows may only invoke `readonly` or `idempotent(...)` effects with an allowed shadow capability"
        }
        "E_LOWER" | "E_LOWER_EFFECT" => {
            "simplify nested control flow around `@checkpoint` boundaries so CPS lowering is unambiguous"
        }
        // Compiled ledger (`ledger.ilvm`) & Behavioral Subtyping
        "E_LEDGER_LEX" | "E_LEDGER_PARSE" => "check `ledger.ilvm` block syntax: `ledger name version 1` followed by `obligation INV-1 { ... }`",
        "E_LEDGER_UNKNOWN_ATTR" => "supported obligation attributes are `category`, `description`, `formal`, `modules`, `gate`, `spec`, `specs`, `min_mutation`, `contract`, `bind`, `mode`, `anti_vacuity`",
        "E_LEDGER_DUP_ID" => "each `obligation <ID>` must have a globally unique invariant identifier",
        "E_LEDGER_EMPTY" => "declare at least one `obligation` inside the `ledger` file",
        "E_LEDGER_EMPTY_CATEGORY" => "set `category: Safety` (or `Liveness`, `Soundness`, `Security`, etc.) on the obligation",
        "E_LEDGER_EMPTY_DESC" => "add a non-empty `description: \"...\"` explaining the business invariant",
        "E_LEDGER_EMPTY_FORMAL" => "provide a concrete `formal: \"...\"` statement (not blank/TBD)",
        "E_LEDGER_EMPTY_GATE" => "provide a concrete `gate: \"...\"` CI check description (not blank/TBD)",
        "E_LEDGER_EMPTY_MODULE" => "provide valid workspace-relative source file paths inside `modules: [...]`",
        "E_LEDGER_EMPTY_SPEC" => "provide a valid workspace-relative `.ilvm` path in `spec:` / `specs:`",
        "E_LEDGER_MUTATION_WITHOUT_SPEC" => "add `spec: \"path/to/spec.ilvm\"` alongside `min_mutation:` (or use `specs: [\"path.ilvm\": 100]`)",
        "E_LEDGER_INVALID_MUTATION" => "set `min_mutation` to a percentage between `0` and `100`",
        "E_LEDGER_VACUOUS_NEGATIVE" => "add a real negative/anti-vacuity test or buggy spec name in `anti_vacuity: \"...\"`",
        "E_LEDGER_BIND_WITHOUT_CONTRACT" => "add `contract: \"path/to/contract.ilvm\"` whenever `bind:` is declared",
        "E_LEDGER_CONTRACT_WITHOUT_BIND" => "add `bind: implements Trait | extends Base | type Name | path \"prefix\"` whenever `contract:` is declared",
        "E_LEDGER_UNBOUND_OBLIGATION" => "bind every obligation to at least one of `spec:`/`specs:`, `contract:` + `bind:`, or `modules:`",
        "E_LEDGER_MISSING_PREFIX" => "add at least one obligation whose ID starts with the prefix passed to `--require-prefix`",
        "E_VACUOUS_CONTRACT_SCOPE" => "ensure every `bind` target and `modules`/`specs` list matches at least one real artifact under `--root`",
        "E_LEDGER_BROKEN_PATH" => "update the `modules`/`spec`/`contract` path in `ledger.ilvm` to match an existing repository file",
        "E_LEDGER_VIEW_DRIFT" => "regenerate the Markdown view via `ilvm build spec/ledger.ilvm --emit markdown --out spec/invariants.md`",
        "E_EXEMPT_DUP" => "deduplicate `exempt \"<fingerprint>\"` entries so each fingerprint appears once",
        "E_EXEMPT_UNAUDITED" => "every `exempt` entry requires non-empty `owner` and `reason` fields",
        "E_SUBTYPE_MISSING_FIELD" => "ensure the implementing class exposes every state field referenced by the bound behavioral contract",
        "E_SUBTYPE_SAFETY_VIOLATED" => "fix the implementing class transition so the behavioral contract's safety invariant holds on all reachable paths",
        "E_SUBTYPE_LIVENESS_VIOLATED" => "eliminate the livelock/starvation loop so the behavioral contract's `eventually` property converges",
        "E_SUBTYPE_REFINEMENT_VIOLATED" => "align the implementing class transitions with the behavioral contract's allowed abstract steps",
        "E_HISTORY_PARSE" => "each line must be a valid JSON object matching ILVM, Jepsen KV, or Elle JSONL format",
        _ => return None,
    };
    Some(hint)
}

/// Render a single `Diagnostic` with rustc-style underlined source snippets, secondary spans,
/// and actionable `help:` hints.
pub fn render_diagnostic(
    diag: &Diagnostic,
    primary_src: Option<&str>,
    primary_file: Option<&str>,
    extra_sources: &BTreeMap<String, String>,
) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "error[{}]: {}", diag.code, diag.message);

    let eff_file = diag.file().or(primary_file);
    let src_for_primary = diag
        .file()
        .and_then(|f| extra_sources.get(f).map(String::as_str))
        .or(primary_src);

    if let Some(span) = diag.span {
        render_snippet(
            &mut out,
            eff_file.unwrap_or("<input>"),
            span,
            diag.span_len(),
            src_for_primary,
            '^',
            None,
        );
    } else if let Some(file) = eff_file {
        let _ = writeln!(out, "  --> {file}");
    }

    for sec in diag.secondary_spans() {
        let sec_file = sec.file.as_deref().or(eff_file).unwrap_or("<input>");
        let sec_src = sec
            .file
            .as_deref()
            .and_then(|f| extra_sources.get(f).map(String::as_str))
            .or(primary_src);
        render_snippet(
            &mut out,
            sec_file,
            sec.span,
            None,
            sec_src,
            '-',
            Some(sec.label.as_str()),
        );
    }

    if let Some(hint) = diag.hint() {
        let _ = writeln!(out, "   = help: {hint}");
    }
    out
}

/// Render a slice of `Diagnostic`s cleanly separated by blank lines.
pub fn render_diagnostics(
    diags: &[Diagnostic],
    primary_src: Option<&str>,
    primary_file: Option<&str>,
    extra_sources: &BTreeMap<String, String>,
) -> String {
    let mut out = String::new();
    for (i, d) in diags.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        out.push_str(&render_diagnostic(d, primary_src, primary_file, extra_sources));
    }
    out
}

fn render_snippet(
    out: &mut String,
    file: &str,
    span: Span,
    explicit_len: Option<usize>,
    src: Option<&str>,
    marker: char,
    note: Option<&str>,
) {
    let line_num = span.line.max(1);
    let col_num = span.col.max(1);
    let num_str = line_num.to_string();
    let pad = " ".repeat(num_str.len());
    let arrow = if marker == '^' { "-->" } else { ":::" };
    let _ = writeln!(out, "{pad} {arrow} {file}:{line_num}:{col_num}");

    let Some(source) = src else {
        if let Some(lbl) = note {
            let _ = writeln!(out, "{pad}  = note: {lbl}");
        }
        return;
    };
    let Some(line_text) = source.lines().nth(line_num.saturating_sub(1)) else {
        return;
    };
    let _ = writeln!(out, "{pad} |");
    let _ = writeln!(out, "{num_str} | {line_text}");

    let col_idx = col_num.saturating_sub(1);
    let prefix_spaces: String = line_text
        .chars()
        .take(col_idx)
        .map(|c| if c == '\t' { '\t' } else { ' ' })
        .collect();
    let underline_len = explicit_len.unwrap_or_else(|| infer_token_len(line_text, col_idx));
    let carets: String = std::iter::repeat_n(marker, underline_len.max(1)).collect();
    match note {
        Some(lbl) => {
            let _ = writeln!(out, "{pad} | {prefix_spaces}{carets} {lbl}");
        }
        None => {
            let _ = writeln!(out, "{pad} | {prefix_spaces}{carets}");
        }
    }
}

fn infer_token_len(line: &str, col_idx: usize) -> usize {
    let tail: String = line.chars().skip(col_idx).collect();
    let mut chars = tail.chars().peekable();
    let Some(&first) = chars.peek() else {
        return 1;
    };
    if first == '"' {
        let mut len = 1;
        chars.next();
        for c in chars {
            len += 1;
            if c == '"' {
                break;
            }
        }
        return len;
    }
    if first == '@' || first.is_ascii_alphanumeric() || first == '_' {
        let mut len = 1;
        chars.next();
        for c in chars {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                len += 1;
            } else {
                break;
            }
        }
        return len;
    }
    // 2-char operators (`==`, `!=`, `<=`, `>=`, `&&`, `||`, `=>`, `~>`, `->`)
    let two: String = tail.chars().take(2).collect();
    if matches!(
        two.as_str(),
        "==" | "!=" | "<=" | ">=" | "&&" | "||" | "=>" | "~>" | "->"
    ) {
        2
    } else {
        1
    }
}
