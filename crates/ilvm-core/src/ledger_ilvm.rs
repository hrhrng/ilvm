//! Pure, zero-I/O Formalized `.ilvm` Obligation Ledger & Liskov-Wing Behavioral Subtyping
//! Verifier (`INV-ILVM-37`).
//!
//! Replaces uncompiled Markdown rule tables with a first-class compiled `.ilvm` ledger
//! (`ledger <name> version <u64>`) natively readable by humans and agents:
//! - `obligation <ID> { ... }`: binds a formal invariant/liveness/mutation requirement to
//!   either a `.ilvm` spec or a standard `.ilvm` behavioral contract applied across all
//!   implementing classes (`bind: implements <Trait> | extends <Base> | type <Name> | path "<p>"`).
//! - `exempt "<fp:...>" { owner: "...", reason: "...", tracking: "..." }`: typed, auditable
//!   exemptions consumed by `ilvm diff` and `ilvm trace diff`.
//! - Strict Fail-Closed validation: duplicate IDs, blank/TBD anti-vacuity references, missing
//!   contract fields on implementing types, or zero-target vacuous scope (`E_VACUOUS_CONTRACT_SCOPE`).
//! - Renders a read-only Markdown table (`render_ledger_markdown`) from the compiled ledger.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::ast::Diagnostic;
use crate::checker::{CheckConfig, check_module, json_esc};
use crate::contract_diff::collect_expr_idents;
use crate::hyper::{EquivLens, EquivalenceMode, HyperConfig, check_equivalence_with_lens};
use crate::ir::IrModule;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContractBindTarget {
    Implements(String),
    Extends(String),
    TypeName(String),
    PathPrefix(String),
}

impl ContractBindTarget {
    pub fn describe(&self) -> String {
        match self {
            Self::Implements(t) => format!("implements {t}"),
            Self::Extends(b) => format!("extends {b}"),
            Self::TypeName(n) => format!("type {n}"),
            Self::PathPrefix(p) => format!("path \"{p}\""),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SubtypeCheckMode {
    /// Verify `C |= Inv_I ∧ C |= Live_I` (behavioral subtyping safety + liveness).
    #[default]
    Subtyping,
    /// Verify `C |= Inv_I ∧ C |= Live_I` AND Abadi-Lamport refinement `C ⊑_L I`.
    Refine,
    /// Verify `C |= Inv_I ∧ C |= Live_I` AND stutter-invariant bisimulation `C ≈_L I`.
    Bisim,
}

impl SubtypeCheckMode {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "subtyping" | "subtype" => Some(Self::Subtyping),
            "refine" | "refinement" => Some(Self::Refine),
            "bisim" | "bisimulation" => Some(Self::Bisim),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Subtyping => "subtyping",
            Self::Refine => "refine",
            Self::Bisim => "bisim",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormalObligation {
    pub id: String,
    pub line: usize,
    pub category: String,
    pub description: String,
    pub spec: Option<String>,
    pub min_mutation: Option<usize>,
    pub contract: Option<String>,
    pub bind: Option<ContractBindTarget>,
    pub mode: SubtypeCheckMode,
    pub anti_vacuity: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormalExemption {
    pub fingerprint: String,
    pub line: usize,
    pub owner: String,
    pub reason: String,
    pub tracking: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledLedger {
    pub name: String,
    pub version: u64,
    pub obligations: Vec<FormalObligation>,
    pub exemptions: Vec<FormalExemption>,
}

impl CompiledLedger {
    /// Extract `fingerprint -> audit label` map for `ContractDiffConfig` / `ShadowDiffConfig`.
    pub fn exemption_map(&self) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        for ex in &self.exemptions {
            let label = match &ex.tracking {
                Some(t) => format!("{} ({t}: {})", ex.owner, ex.reason),
                None => format!("{} ({})", ex.owner, ex.reason),
            };
            out.insert(ex.fingerprint.clone(), label);
        }
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubtypeCheckResult {
    pub obligation_id: String,
    pub impl_type_name: String,
    pub contract_name: String,
    pub mode: SubtypeCheckMode,
    pub states_explored: usize,
    pub invariants_checked: usize,
    pub liveness_checked: usize,
    pub failure: Option<Diagnostic>,
}

impl SubtypeCheckResult {
    pub fn is_ok(&self) -> bool {
        self.failure.is_none()
    }
}

/// Detect whether an `.ilvm` source file starts with a `ledger <name> version <u64>` header.
pub fn is_ledger_ilvm_source(src: &str) -> bool {
    for line in src.lines() {
        let trimmed = strip_line_comment(line).trim();
        if trimmed.is_empty() {
            continue;
        }
        return trimmed.starts_with("ledger ");
    }
    false
}

/// Parse and statically validate a compiled `.ilvm` formal ledger.
pub fn parse_and_validate_ledger(
    src: &str,
    required_prefixes: &[String],
) -> Result<CompiledLedger, Vec<Diagnostic>> {
    let tokens = tokenize_ledger(src)?;
    let mut p = LedgerParser { tokens, pos: 0 };
    let ledger = p.parse_ledger()?;
    let errors = validate_ledger(&ledger, required_prefixes);
    if errors.is_empty() {
        Ok(ledger)
    } else {
        Err(errors)
    }
}

/// Check Liskov-Wing behavioral subtyping of concrete extracted `impl_ir` against standard
/// `.ilvm` behavioral contract `contract_ir`.
///
/// 1. Validates every field referenced by `contract_ir.invariants` / `contract_ir.liveness`
///    exists on `impl_ir` (Fail-Closed `E_SUBTYPE_MISSING_FIELD`).
/// 2. Verifies `impl_ir |= contract_ir.invariants ∧ impl_ir |= contract_ir.liveness` via BFS +
///    Emerson-Lei liveness.
/// 3. In `Refine` / `Bisim` modes (when `contract_ir` defines flows), also verifies
///    `impl_ir ⊑ contract_ir` (or `impl_ir ≈ contract_ir`) via `check_equivalence_with_lens`.
pub fn check_behavioral_subtyping(
    obligation_id: &str,
    impl_type_name: &str,
    contract_ir: &IrModule,
    impl_ir: &IrModule,
    mode: SubtypeCheckMode,
    check_cfg: &CheckConfig,
) -> SubtypeCheckResult {
    let impl_fields: BTreeSet<&str> = impl_ir.fields.iter().map(|f| f.name.as_str()).collect();
    let contract_fields: BTreeSet<&str> = contract_ir
        .fields
        .iter()
        .map(|f| f.name.as_str())
        .collect();

    // 1. Fail-Closed: every contract state field referenced by contract obligations must exist on `impl_ir`.
    let mut required_fields = BTreeSet::new();
    for inv in &contract_ir.invariants {
        collect_expr_idents(&inv.expr, &mut required_fields);
    }
    for lv in &contract_ir.liveness {
        if let Some(t) = &lv.trigger {
            collect_expr_idents(t, &mut required_fields);
        }
        collect_expr_idents(&lv.goal, &mut required_fields);
    }
    for rf in required_fields {
        if contract_fields.contains(rf.as_str()) && !impl_fields.contains(rf.as_str()) {
            return SubtypeCheckResult {
                obligation_id: obligation_id.to_string(),
                impl_type_name: impl_type_name.to_string(),
                contract_name: contract_ir.name.clone(),
                mode,
                states_explored: 0,
                invariants_checked: 0,
                liveness_checked: 0,
                failure: Some(Diagnostic::new(
                    None,
                    "E_SUBTYPE_MISSING_FIELD",
                    format!(
                        "[{obligation_id}] implementing type `{impl_type_name}` lacks state field `{rf}` required by behavioral contract `{}` (available: {})",
                        contract_ir.name,
                        impl_fields.into_iter().collect::<Vec<_>>().join(", ")
                    ),
                )),
            };
        }
    }

    // 2. Inject contract invariants & liveness obligations into a copy of `impl_ir` and verify.
    let mut augmented = impl_ir.clone();
    // Merge any enum / function definitions declared by the contract if not already present.
    for (en, vars) in &contract_ir.enums {
        augmented
            .enums
            .entry(en.clone())
            .or_insert_with(|| vars.clone());
    }
    for (fn_name, fn_decl) in &contract_ir.functions {
        augmented
            .functions
            .entry(fn_name.clone())
            .or_insert_with(|| fn_decl.clone());
    }
    let existing_inv_ids: BTreeSet<String> = augmented
        .invariants
        .iter()
        .map(|i| i.id.clone())
        .collect();
    for inv in &contract_ir.invariants {
        let mut ci = inv.clone();
        if existing_inv_ids.contains(&ci.id) {
            ci.id = format!("CONTRACT_{}", ci.id);
        }
        augmented.invariants.push(ci);
    }
    let existing_live_ids: BTreeSet<String> =
        augmented.liveness.iter().map(|l| l.id.clone()).collect();
    for lv in &contract_ir.liveness {
        let mut cl = lv.clone();
        if existing_live_ids.contains(&cl.id) {
            cl.id = format!("CONTRACT_{}", cl.id);
        }
        augmented.liveness.push(cl);
    }

    let report = match check_module(&augmented, check_cfg) {
        Ok(r) => r,
        Err(d) => {
            return SubtypeCheckResult {
                obligation_id: obligation_id.to_string(),
                impl_type_name: impl_type_name.to_string(),
                contract_name: contract_ir.name.clone(),
                mode,
                states_explored: 0,
                invariants_checked: contract_ir.invariants.len(),
                liveness_checked: contract_ir.liveness.len(),
                failure: Some(d),
            };
        }
    };

    if let Some(cex) = report.violation {
        return SubtypeCheckResult {
            obligation_id: obligation_id.to_string(),
            impl_type_name: impl_type_name.to_string(),
            contract_name: contract_ir.name.clone(),
            mode,
            states_explored: report.states_explored,
            invariants_checked: contract_ir.invariants.len(),
            liveness_checked: contract_ir.liveness.len(),
            failure: Some(Diagnostic::new(
                None,
                "E_SUBTYPE_SAFETY_VIOLATED",
                format!(
                    "[{obligation_id}] `{impl_type_name}` violated behavioral contract `{}` invariant `{}` ({}): {} (trace len {})",
                    contract_ir.name,
                    cex.invariant_id,
                    cex.business_description,
                    cex.violating_state.format_summary(),
                    cex.trace.len()
                ),
            )),
        };
    }

    if let Some(lcex) = report.liveness_violation {
        return SubtypeCheckResult {
            obligation_id: obligation_id.to_string(),
            impl_type_name: impl_type_name.to_string(),
            contract_name: contract_ir.name.clone(),
            mode,
            states_explored: report.states_explored,
            invariants_checked: contract_ir.invariants.len(),
            liveness_checked: contract_ir.liveness.len(),
            failure: Some(Diagnostic::new(
                None,
                "E_SUBTYPE_LIVENESS_VIOLATED",
                format!(
                    "[{obligation_id}] `{impl_type_name}` violated behavioral contract `{}` liveness `{}` ({}): {:?} (cycle len {})",
                    contract_ir.name,
                    lcex.property_id,
                    lcex.business_description,
                    lcex.kind,
                    lcex.cycle.len()
                ),
            )),
        };
    }

    // 3. Optional behavioral refinement / bisimulation proof against contract flows.
    if matches!(mode, SubtypeCheckMode::Refine | SubtypeCheckMode::Bisim)
        && !contract_ir.flows.is_empty()
    {
        let lens = EquivLens {
            mode: if mode == SubtypeCheckMode::Bisim {
                EquivalenceMode::Bisim
            } else {
                EquivalenceMode::Refine
            },
            stutter_invariant: true,
            ..EquivLens::default()
        };
        let hcfg = HyperConfig {
            max_states: check_cfg.max_states,
            max_u64_bound: check_cfg.max_u64_bound,
            max_concurrent_frames: check_cfg.max_concurrent_frames,
        };
        match check_equivalence_with_lens(contract_ir, impl_ir, &lens, &hcfg) {
            Ok(eq_rep) if !eq_rep.is_ok() => {
                let desc = eq_rep
                    .hyper
                    .violation
                    .map(|v| format!("{}: {}", v.kind, v.description))
                    .unwrap_or_else(|| "refinement failed".to_string());
                return SubtypeCheckResult {
                    obligation_id: obligation_id.to_string(),
                    impl_type_name: impl_type_name.to_string(),
                    contract_name: contract_ir.name.clone(),
                    mode,
                    states_explored: report.states_explored,
                    invariants_checked: contract_ir.invariants.len(),
                    liveness_checked: contract_ir.liveness.len(),
                    failure: Some(Diagnostic::new(
                        None,
                        "E_SUBTYPE_REFINEMENT_VIOLATED",
                        format!(
                            "[{obligation_id}] `{impl_type_name}` failed {} against behavioral contract `{}`: {desc}",
                            mode.as_str(),
                            contract_ir.name
                        ),
                    )),
                };
            }
            Err(d) => {
                return SubtypeCheckResult {
                    obligation_id: obligation_id.to_string(),
                    impl_type_name: impl_type_name.to_string(),
                    contract_name: contract_ir.name.clone(),
                    mode,
                    states_explored: report.states_explored,
                    invariants_checked: contract_ir.invariants.len(),
                    liveness_checked: contract_ir.liveness.len(),
                    failure: Some(d),
                };
            }
            Ok(_) => {}
        }
    }

    SubtypeCheckResult {
        obligation_id: obligation_id.to_string(),
        impl_type_name: impl_type_name.to_string(),
        contract_name: contract_ir.name.clone(),
        mode,
        states_explored: report.states_explored,
        invariants_checked: contract_ir.invariants.len(),
        liveness_checked: contract_ir.liveness.len(),
        failure: None,
    }
}

/// Render a compiled `.ilvm` formal ledger into a read-only Markdown table view
/// (Single Source of Truth: `.ilvm` -> Markdown).
pub fn render_ledger_markdown(ledger: &CompiledLedger) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "# Formal Verification Ledger: `{}` (v{})\n",
        ledger.name, ledger.version
    );
    let _ = writeln!(
        out,
        "> Auto-rendered read-only view from compiled `.ilvm` ledger. Edit the `.ilvm` source and verify with `ilvm check`.\n"
    );
    let _ = writeln!(
        out,
        "| ID | Category | Guarantee | Formal Target | Anti-Vacuity Proof |"
    );
    let _ = writeln!(out, "| :--- | :--- | :--- | :--- | :--- |");
    for ob in &ledger.obligations {
        let target = match (&ob.spec, &ob.contract, &ob.bind) {
            (Some(s), _, _) => {
                if let Some(m) = ob.min_mutation {
                    format!("`{s}` (mutate >= {m}%)")
                } else {
                    format!("`{s}`")
                }
            }
            (None, Some(c), Some(b)) => format!("`{c}` (`{}` / `{}`)", b.describe(), ob.mode.as_str()),
            (None, Some(c), None) => format!("`{c}`"),
            (None, None, _) => "—".to_string(),
        };
        let _ = writeln!(
            out,
            "| `{}` | {} | {} | {} | `{}` |",
            ob.id, ob.category, ob.description, target, ob.anti_vacuity
        );
    }
    if !ledger.exemptions.is_empty() {
        let _ = writeln!(out, "\n## Audited Exemptions\n");
        let _ = writeln!(out, "| Fingerprint | Owner | Tracking | Reason |");
        let _ = writeln!(out, "| :--- | :--- | :--- | :--- |");
        for ex in &ledger.exemptions {
            let _ = writeln!(
                out,
                "| `{}` | `{}` | `{}` | {} |",
                ex.fingerprint,
                ex.owner,
                ex.tracking.as_deref().unwrap_or("—"),
                ex.reason
            );
        }
    }
    out
}

pub fn format_ledger_json(ledger: &CompiledLedger) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"name\": \"{}\",", json_esc(&ledger.name));
    let _ = writeln!(out, "  \"version\": {},", ledger.version);
    let _ = writeln!(out, "  \"obligations\": {},", ledger.obligations.len());
    let _ = writeln!(out, "  \"exemptions\": {}", ledger.exemptions.len());
    out.push_str("}\n");
    out
}

fn validate_ledger(ledger: &CompiledLedger, required_prefixes: &[String]) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    if ledger.obligations.is_empty() {
        errors.push(Diagnostic::new(
            None,
            "E_LEDGER_EMPTY",
            format!("compiled ledger '{}' declares 0 obligations", ledger.name),
        ));
    }

    let mut seen_ids: BTreeMap<&str, usize> = BTreeMap::new();
    let mut seen_prefixes: BTreeSet<String> = BTreeSet::new();

    for ob in &ledger.obligations {
        if let Some(prev) = seen_ids.insert(ob.id.as_str(), ob.line) {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_DUP_ID",
                format!(
                    "line {}: duplicate obligation ID '{}' (first defined on line {prev})",
                    ob.line, ob.id
                ),
            ));
        }
        let pref = inv_prefix(&ob.id);
        seen_prefixes.insert(pref);

        if ob.description.trim().is_empty() {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_EMPTY_DESC",
                format!("line {}: obligation '{}' requires non-empty description", ob.line, ob.id),
            ));
        }
        if is_placeholder_cell(&ob.anti_vacuity) {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_VACUOUS_NEGATIVE",
                format!(
                    "line {}: obligation '{}' has blank/placeholder anti_vacuity ('{}')",
                    ob.line, ob.id, ob.anti_vacuity
                ),
            ));
        }
        if ob.bind.is_some() && ob.contract.is_none() {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_BIND_WITHOUT_CONTRACT",
                format!(
                    "line {}: obligation '{}' declares `bind:` without a `contract:` .ilvm file",
                    ob.line, ob.id
                ),
            ));
        }
        if ob.contract.is_some() && ob.bind.is_none() {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_CONTRACT_WITHOUT_BIND",
                format!(
                    "line {}: obligation '{}' declares `contract:` without a `bind:` scope target",
                    ob.line, ob.id
                ),
            ));
        }
        if ob.spec.is_none() && ob.contract.is_none() {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_UNBOUND_OBLIGATION",
                format!(
                    "line {}: obligation '{}' must specify either `spec:` or `contract:` + `bind:`",
                    ob.line, ob.id
                ),
            ));
        }
    }

    for req in required_prefixes {
        if !seen_prefixes.contains(req) {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_MISSING_PREFIX",
                format!("required obligation prefix '{req}' not found in ledger '{}'", ledger.name),
            ));
        }
    }

    let mut seen_exempts: BTreeMap<&str, usize> = BTreeMap::new();
    for ex in &ledger.exemptions {
        if let Some(prev) = seen_exempts.insert(ex.fingerprint.as_str(), ex.line) {
            errors.push(Diagnostic::new(
                None,
                "E_EXEMPT_DUP",
                format!(
                    "line {}: duplicate exemption for '{}' (first on line {prev})",
                    ex.line, ex.fingerprint
                ),
            ));
        }
        if is_placeholder_cell(&ex.owner) || is_placeholder_cell(&ex.reason) {
            errors.push(Diagnostic::new(
                None,
                "E_EXEMPT_UNAUDITED",
                format!(
                    "line {}: exemption '{}' requires non-empty `owner` and `reason`",
                    ex.line, ex.fingerprint
                ),
            ));
        }
    }

    errors
}

fn inv_prefix(id: &str) -> String {
    let parts: Vec<&str> = id.split('-').collect();
    if parts.len() >= 2 {
        format!("{}-{}", parts[0], parts[1])
    } else {
        id.to_string()
    }
}

fn is_placeholder_cell(s: &str) -> bool {
    let t = s.trim();
    t.is_empty()
        || t.eq_ignore_ascii_case("tbd")
        || t.eq_ignore_ascii_case("todo")
        || t.eq_ignore_ascii_case("n/a")
        || t == "-"
        || t == "none"
}

fn strip_line_comment(line: &str) -> &str {
    match line.find("//") {
        Some(idx) => &line[..idx],
        None => line,
    }
}

// ---------------------------------------------------------------------------
// Minimal deterministic lexer + recursive-descent parser for `ledger.ilvm`
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum LTokKind {
    Ident(String),
    Str(String),
    U64(u64),
    LBrace,
    RBrace,
    Colon,
    Comma,
}

#[derive(Debug, Clone)]
struct LTok {
    kind: LTokKind,
    line: usize,
}

fn tokenize_ledger(src: &str) -> Result<Vec<LTok>, Vec<Diagnostic>> {
    let mut out = Vec::new();
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0usize;
    let mut line = 1usize;

    while i < chars.len() {
        let ch = chars[i];
        if ch == '\n' {
            line += 1;
            i += 1;
            continue;
        }
        if ch.is_whitespace() {
            i += 1;
            continue;
        }
        if ch == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        match ch {
            '{' => {
                out.push(LTok {
                    kind: LTokKind::LBrace,
                    line,
                });
                i += 1;
            }
            '}' => {
                out.push(LTok {
                    kind: LTokKind::RBrace,
                    line,
                });
                i += 1;
            }
            ':' => {
                out.push(LTok {
                    kind: LTokKind::Colon,
                    line,
                });
                i += 1;
            }
            ',' => {
                out.push(LTok {
                    kind: LTokKind::Comma,
                    line,
                });
                i += 1;
            }
            '"' => {
                let start_line = line;
                i += 1;
                let mut s = String::new();
                let mut closed = false;
                while i < chars.len() {
                    let c = chars[i];
                    i += 1;
                    if c == '"' {
                        closed = true;
                        break;
                    }
                    if c == '\\' && i < chars.len() {
                        let esc = chars[i];
                        i += 1;
                        match esc {
                            '"' => s.push('"'),
                            '\\' => s.push('\\'),
                            'n' => s.push('\n'),
                            't' => s.push('\t'),
                            other => s.push(other),
                        }
                    } else {
                        if c == '\n' {
                            line += 1;
                        }
                        s.push(c);
                    }
                }
                if !closed {
                    return Err(vec![Diagnostic::new(
                        None,
                        "E_LEDGER_LEX",
                        format!("line {start_line}: unterminated string literal"),
                    )]);
                }
                out.push(LTok {
                    kind: LTokKind::Str(s),
                    line: start_line,
                });
            }
            c if c.is_ascii_digit() => {
                let start = i;
                while i < chars.len() && chars[i].is_ascii_digit() {
                    i += 1;
                }
                let raw: String = chars[start..i].iter().collect();
                let n = raw.parse::<u64>().map_err(|_| {
                    vec![Diagnostic::new(
                        None,
                        "E_LEDGER_LEX",
                        format!("line {line}: invalid u64 literal '{raw}'"),
                    )]
                })?;
                out.push(LTok {
                    kind: LTokKind::U64(n),
                    line,
                });
            }
            c if c.is_ascii_alphabetic() || c == '_' => {
                let start = i;
                while i < chars.len()
                    && (chars[i].is_ascii_alphanumeric() || matches!(chars[i], '_' | '-'))
                {
                    i += 1;
                }
                let ident: String = chars[start..i].iter().collect();
                out.push(LTok {
                    kind: LTokKind::Ident(ident),
                    line,
                });
            }
            other => {
                return Err(vec![Diagnostic::new(
                    None,
                    "E_LEDGER_LEX",
                    format!("line {line}: unexpected character '{other}' in ledger.ilvm"),
                )]);
            }
        }
    }

    Ok(out)
}

struct LedgerParser {
    tokens: Vec<LTok>,
    pos: usize,
}

impl LedgerParser {
    fn peek(&self) -> Option<&LTok> {
        self.tokens.get(self.pos)
    }

    fn next(&mut self) -> Option<LTok> {
        if self.pos < self.tokens.len() {
            let t = self.tokens[self.pos].clone();
            self.pos += 1;
            Some(t)
        } else {
            None
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<usize, Vec<Diagnostic>> {
        match self.next() {
            Some(LTok {
                kind: LTokKind::Ident(s),
                line,
            }) if s == kw => Ok(line),
            Some(tok) => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("line {}: expected keyword '{kw}', found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("unexpected EOF while expecting keyword '{kw}'"),
            )]),
        }
    }

    fn expect_ident(&mut self, what: &str) -> Result<(String, usize), Vec<Diagnostic>> {
        match self.next() {
            Some(LTok {
                kind: LTokKind::Ident(s),
                line,
            }) => Ok((s, line)),
            Some(tok) => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("line {}: expected {what}, found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("unexpected EOF while expecting {what}"),
            )]),
        }
    }

    fn expect_str(&mut self, what: &str) -> Result<(String, usize), Vec<Diagnostic>> {
        match self.next() {
            Some(LTok {
                kind: LTokKind::Str(s),
                line,
            }) => Ok((s, line)),
            Some(tok) => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("line {}: expected string {what}, found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("unexpected EOF while expecting string {what}"),
            )]),
        }
    }

    fn expect_u64(&mut self, what: &str) -> Result<u64, Vec<Diagnostic>> {
        match self.next() {
            Some(LTok {
                kind: LTokKind::U64(n),
                ..
            }) => Ok(n),
            Some(tok) => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("line {}: expected u64 {what}, found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("unexpected EOF while expecting u64 {what}"),
            )]),
        }
    }

    fn expect_punct(&mut self, expected: LTokKind, sym: &str) -> Result<(), Vec<Diagnostic>> {
        match self.next() {
            Some(tok) if tok.kind == expected => Ok(()),
            Some(tok) => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("line {}: expected '{sym}', found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                None,
                "E_LEDGER_PARSE",
                format!("unexpected EOF while expecting '{sym}'"),
            )]),
        }
    }

    fn consume_optional_comma(&mut self) {
        if matches!(self.peek().map(|t| &t.kind), Some(LTokKind::Comma)) {
            self.pos += 1;
        }
    }

    fn parse_ledger(&mut self) -> Result<CompiledLedger, Vec<Diagnostic>> {
        self.expect_kw("ledger")?;
        let (name, _) = self.expect_ident("ledger name")?;
        self.expect_kw("version")?;
        let version = self.expect_u64("ledger version")?;

        let mut obligations = Vec::new();
        let mut exemptions = Vec::new();

        while let Some(tok) = self.peek() {
            match &tok.kind {
                LTokKind::Ident(s) if s == "obligation" => {
                    obligations.push(self.parse_obligation()?);
                }
                LTokKind::Ident(s) if s == "exempt" => {
                    exemptions.push(self.parse_exemption()?);
                }
                other => {
                    return Err(vec![Diagnostic::new(
                        None,
                        "E_LEDGER_PARSE",
                        format!(
                            "line {}: expected `obligation` or `exempt`, found {:?}",
                            tok.line, other
                        ),
                    )]);
                }
            }
        }

        Ok(CompiledLedger {
            name,
            version,
            obligations,
            exemptions,
        })
    }

    fn parse_obligation(&mut self) -> Result<FormalObligation, Vec<Diagnostic>> {
        let line = self.expect_kw("obligation")?;
        let (id, _) = self.expect_ident("obligation ID")?;
        self.expect_punct(LTokKind::LBrace, "{")?;

        let mut category = "Safety".to_string();
        let mut description = String::new();
        let mut spec = None;
        let mut min_mutation = None;
        let mut contract = None;
        let mut bind = None;
        let mut mode = SubtypeCheckMode::Subtyping;
        let mut anti_vacuity = String::new();

        while let Some(tok) = self.peek() {
            if tok.kind == LTokKind::RBrace {
                self.pos += 1;
                break;
            }
            let (attr, attr_line) = self.expect_ident("obligation field")?;
            self.expect_punct(LTokKind::Colon, ":")?;
            match attr.as_str() {
                "category" => {
                    let (v, _) = self.expect_ident("category")?;
                    category = v;
                }
                "description" => {
                    let (v, _) = self.expect_str("description")?;
                    description = v;
                }
                "spec" => {
                    let (v, _) = self.expect_str("spec path")?;
                    spec = Some(v);
                }
                "min_mutation" => {
                    let n = self.expect_u64("min_mutation percentage")?;
                    min_mutation = Some(n as usize);
                }
                "contract" => {
                    let (v, _) = self.expect_str("contract path")?;
                    contract = Some(v);
                }
                "bind" => {
                    let (kind_kw, kline) = self.expect_ident("bind kind")?;
                    bind = Some(match kind_kw.as_str() {
                        "implements" => {
                            let (t, _) = self.expect_ident("trait/interface name")?;
                            ContractBindTarget::Implements(t)
                        }
                        "extends" => {
                            let (b, _) = self.expect_ident("base class name")?;
                            ContractBindTarget::Extends(b)
                        }
                        "type" => {
                            let (n, _) = self.expect_ident("type name")?;
                            ContractBindTarget::TypeName(n)
                        }
                        "path" => {
                            let (p, _) = self.expect_str("path prefix")?;
                            ContractBindTarget::PathPrefix(p)
                        }
                        other => {
                            return Err(vec![Diagnostic::new(
                                None,
                                "E_LEDGER_PARSE",
                                format!(
                                    "line {kline}: unknown bind target '{other}' (expected implements | extends | type | path)"
                                ),
                            )]);
                        }
                    });
                }
                "mode" => {
                    let (m_str, mline) = self.expect_ident("mode")?;
                    mode = SubtypeCheckMode::parse(&m_str).ok_or_else(|| {
                        vec![Diagnostic::new(
                            None,
                            "E_LEDGER_PARSE",
                            format!(
                                "line {mline}: unknown mode '{m_str}' (expected subtyping | refine | bisim)"
                            ),
                        )]
                    })?;
                }
                "anti_vacuity" => {
                    let (v, _) = self.expect_str("anti_vacuity test/spec")?;
                    anti_vacuity = v;
                }
                other => {
                    return Err(vec![Diagnostic::new(
                        None,
                        "E_LEDGER_UNKNOWN_ATTR",
                        format!("line {attr_line}: unknown obligation attribute '{other}'"),
                    )]);
                }
            }
            self.consume_optional_comma();
        }

        Ok(FormalObligation {
            id,
            line,
            category,
            description,
            spec,
            min_mutation,
            contract,
            bind,
            mode,
            anti_vacuity,
        })
    }

    fn parse_exemption(&mut self) -> Result<FormalExemption, Vec<Diagnostic>> {
        let line = self.expect_kw("exempt")?;
        let (fingerprint, _) = self.expect_str("exemption fingerprint")?;
        self.expect_punct(LTokKind::LBrace, "{")?;

        let mut owner = String::new();
        let mut reason = String::new();
        let mut tracking = None;

        while let Some(tok) = self.peek() {
            if tok.kind == LTokKind::RBrace {
                self.pos += 1;
                break;
            }
            let (attr, attr_line) = self.expect_ident("exempt field")?;
            self.expect_punct(LTokKind::Colon, ":")?;
            match attr.as_str() {
                "owner" => {
                    let (v, _) = self.expect_str("owner")?;
                    owner = v;
                }
                "reason" => {
                    let (v, _) = self.expect_str("reason")?;
                    reason = v;
                }
                "tracking" => {
                    let (v, _) = self.expect_str("tracking ID")?;
                    tracking = Some(v);
                }
                other => {
                    return Err(vec![Diagnostic::new(
                        None,
                        "E_LEDGER_UNKNOWN_ATTR",
                        format!("line {attr_line}: unknown exempt attribute '{other}'"),
                    )]);
                }
            }
            self.consume_optional_comma();
        }

        Ok(FormalExemption {
            fingerprint,
            line,
            owner,
            reason,
            tracking,
        })
    }
}
