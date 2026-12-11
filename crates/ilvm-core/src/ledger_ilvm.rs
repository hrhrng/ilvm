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

use crate::ast::{Diagnostic, Span};
use crate::checker::{CheckConfig, check_module, json_esc};
use crate::contract_diff::collect_expr_idents;
use crate::diagnostics::suggest_similar;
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
pub struct SpecCheckTarget {
    pub path: String,
    pub min_mutation: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormalObligation {
    pub id: String,
    pub line: usize,
    pub span: Span,
    pub category: String,
    pub description: String,
    pub formal: Option<String>,
    pub modules: Vec<String>,
    pub modules_declared: bool,
    pub gate: Option<String>,
    pub spec: Option<String>,
    pub min_mutation: Option<usize>,
    pub extra_specs: Vec<SpecCheckTarget>,
    pub specs_declared: bool,
    pub contract: Option<String>,
    pub bind: Option<ContractBindTarget>,
    pub mode: SubtypeCheckMode,
    pub anti_vacuity: String,
}

impl FormalObligation {
    /// Return every `.ilvm` spec bound to this obligation (`spec:` + `specs: [...]`).
    pub fn all_spec_checks(&self) -> Vec<SpecCheckTarget> {
        let mut out = Vec::new();
        if let Some(s) = &self.spec {
            out.push(SpecCheckTarget {
                path: s.clone(),
                min_mutation: self.min_mutation,
            });
        }
        out.extend(self.extra_specs.iter().cloned());
        out
    }

    /// Return all unique workspace file paths referenced by this obligation (`modules`, `spec`/`specs`, `contract`).
    pub fn referenced_paths(&self) -> Vec<String> {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut out = Vec::new();
        for sc in self.all_spec_checks() {
            if seen.insert(sc.path.clone()) {
                out.push(sc.path);
            }
        }
        if let Some(c) = &self.contract
            && seen.insert(c.clone())
        {
            out.push(c.clone());
        }
        for m in &self.modules {
            if seen.insert(m.clone()) {
                out.push(m.clone());
            }
        }
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormalExemption {
    pub fingerprint: String,
    pub line: usize,
    pub span: Span,
    pub owner: String,
    pub reason: String,
    pub tracking: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LayerPurity {
    #[default]
    Unrestricted,
    Strict,
}

impl LayerPurity {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "strict" | "pure" => Some(Self::Strict),
            "unrestricted" | "impure" | "none" => Some(Self::Unrestricted),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Strict => "strict",
            Self::Unrestricted => "unrestricted",
        }
    }
}

/// Formal architectural layer constraint compiled directly from `ledger.ilvm`.
///
/// Enforces:
/// 1. Acyclic layer dependency DAG (`depends_on`),
/// 2. Effect / purity budget (`purity: strict`),
/// 3. Forbidden imports & type construction authority (`forbids_imports`, `forbids_types`),
/// 4. Implicit state-machine placement (`forbids_implicit_fsm`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormalLayer {
    pub name: String,
    pub line: usize,
    pub span: Span,
    pub paths: Vec<String>,
    pub depends_on: Vec<String>,
    pub depends_on_declared: bool,
    pub purity: LayerPurity,
    pub purity_declared: bool,
    pub forbids_imports: Vec<String>,
    pub forbids_types: Vec<String>,
    pub forbids_implicit_fsm: bool,
    pub forbids_implicit_fsm_declared: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledLedger {
    pub name: String,
    pub version: u64,
    pub obligations: Vec<FormalObligation>,
    pub exemptions: Vec<FormalExemption>,
    pub layers: Vec<FormalLayer>,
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

/// Parse a compiled `.ilvm` formal ledger into its AST without semantic validation (used by `ilvm fmt`).
pub fn parse_ledger_ast(src: &str) -> Result<CompiledLedger, Vec<Diagnostic>> {
    let tokens = tokenize_ledger(src)?;
    let last_span = tokens
        .last()
        .map(|t| t.span())
        .unwrap_or(Span { line: 1, col: 1 });
    let mut p = LedgerParser {
        tokens,
        pos: 0,
        last_span,
    };
    p.parse_ledger()
}

/// Parse and statically validate a compiled `.ilvm` formal ledger.
pub fn parse_and_validate_ledger(
    src: &str,
    required_prefixes: &[String],
) -> Result<CompiledLedger, Vec<Diagnostic>> {
    let ledger = parse_ledger_ast(src)?;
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
            let field_span = contract_ir
                .fields
                .iter()
                .find(|f| f.name == rf)
                .map(|f| f.span)
                .unwrap_or(Span { line: 1, col: 1 });
            return SubtypeCheckResult {
                obligation_id: obligation_id.to_string(),
                impl_type_name: impl_type_name.to_string(),
                contract_name: contract_ir.name.clone(),
                mode,
                states_explored: 0,
                invariants_checked: 0,
                liveness_checked: 0,
                failure: Some(Diagnostic::new(
                    Some(field_span),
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
        let inv_span = contract_ir
            .invariants
            .iter()
            .find(|i| i.id == cex.invariant_id || format!("CONTRACT_{}", i.id) == cex.invariant_id)
            .map(|i| i.span)
            .unwrap_or(Span { line: 1, col: 1 });
        return SubtypeCheckResult {
            obligation_id: obligation_id.to_string(),
            impl_type_name: impl_type_name.to_string(),
            contract_name: contract_ir.name.clone(),
            mode,
            states_explored: report.states_explored,
            invariants_checked: contract_ir.invariants.len(),
            liveness_checked: contract_ir.liveness.len(),
            failure: Some(Diagnostic::new(
                Some(inv_span),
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
        let live_span = contract_ir
            .liveness
            .iter()
            .find(|l| l.id == lcex.property_id || format!("CONTRACT_{}", l.id) == lcex.property_id)
            .map(|l| l.span)
            .unwrap_or(Span { line: 1, col: 1 });
        return SubtypeCheckResult {
            obligation_id: obligation_id.to_string(),
            impl_type_name: impl_type_name.to_string(),
            contract_name: contract_ir.name.clone(),
            mode,
            states_explored: report.states_explored,
            invariants_checked: contract_ir.invariants.len(),
            liveness_checked: contract_ir.liveness.len(),
            failure: Some(Diagnostic::new(
                Some(live_span),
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
                        Some(Span { line: 1, col: 1 }),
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

/// Pure helper to verify every module, spec, and contract path referenced in a compiled `.ilvm`
/// ledger resolves under the caller's workspace root (keeps `ilvm-core` 100% pure / zero-I/O).
pub fn verify_compiled_ledger_paths<F>(ledger: &CompiledLedger, mut exists: F) -> Vec<Diagnostic>
where
    F: FnMut(&str) -> bool,
{
    let mut errors = Vec::new();
    for ob in &ledger.obligations {
        for path in ob.referenced_paths() {
            if !exists(&path) {
                errors.push(Diagnostic::new(
                    Some(ob.span),
                    "E_LEDGER_BROKEN_PATH",
                    format!(
                        "line {}: obligation '{}' references missing path '{}'",
                        ob.line, ob.id, path
                    ),
                ));
            }
        }
    }
    for layer in &ledger.layers {
        for path in &layer.paths {
            if !exists(path) {
                errors.push(Diagnostic::new(
                    Some(layer.span),
                    "E_LEDGER_BROKEN_PATH",
                    format!(
                        "line {}: layer '{}' references missing path '{}'",
                        layer.line, layer.name, path
                    ),
                ));
            }
        }
    }
    errors
}

/// Pure, zero-I/O formal architectural layer verifier (`INV-ILVM-49`).
///
/// Assigns each workspace source file to its most specific matching `layer` (longest path prefix)
/// and checks:
/// - Non-vacuity (`E_LAYER_EMPTY_SCOPE`): every declared layer matches >= 1 file;
/// - `purity: strict` (`E_LAYER_PURITY_VIOLATION`): Rust files pass `fsm_scan::scan_rust_files`;
/// - `depends_on` (`E_LAYER_DEP_VIOLATION`): no undeclared cross-layer crate/package imports;
/// - `forbids_imports` (`E_LAYER_FORBIDDEN_IMPORT`): no forbidden crate/module imports in prod code;
/// - `forbids_types` (`E_LAYER_FORBIDDEN_TYPE`): no references/constructions of forbidden types in prod code.
pub fn verify_architecture_layers(
    ledger: &CompiledLedger,
    files: &[(&str, &str)],
) -> Vec<Diagnostic> {
    if ledger.layers.is_empty() {
        return Vec::new();
    }
    let mut errors = Vec::new();
    let mut layer_files: BTreeMap<&str, Vec<(&str, &str)>> = BTreeMap::new();
    for l in &ledger.layers {
        layer_files.insert(l.name.as_str(), Vec::new());
    }

    // Map each file to the layer with the longest matching path prefix
    for &(raw_path, src) in files {
        let norm = normalize_layer_rel_path(raw_path);
        let mut best: Option<(&FormalLayer, usize)> = None;
        for layer in &ledger.layers {
            for p in &layer.paths {
                let np = normalize_layer_rel_path(p);
                let matched = norm == np
                    || (norm.len() > np.len()
                        && norm.starts_with(np.as_str())
                        && norm.as_bytes()[np.len()] == b'/');
                if matched && best.is_none_or(|(_, blen)| np.len() > blen) {
                    best = Some((layer, np.len()));
                }
            }
        }
        if let Some((layer, _)) = best {
            layer_files
                .entry(layer.name.as_str())
                .or_default()
                .push((raw_path, src));
        }
    }

    // Derive canonical crate/package identifiers owned by each layer (e.g. `crates/ilvm-core/src` -> `ilvm_core`)
    let mut crate_owner: BTreeMap<String, &str> = BTreeMap::new();
    for layer in &ledger.layers {
        for p in &layer.paths {
            if let Some(cname) = infer_crate_name_from_path(p) {
                crate_owner.entry(cname).or_insert(layer.name.as_str());
            }
        }
    }

    for layer in &ledger.layers {
        let assigned = layer_files
            .get(layer.name.as_str())
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        if assigned.is_empty() {
            errors.push(Diagnostic::new(
                Some(layer.span),
                "E_LAYER_EMPTY_SCOPE",
                format!(
                    "line {}: layer '{}' matched 0 source files across {:?}",
                    layer.line, layer.name, layer.paths
                ),
            ));
            continue;
        }

        // 1. Strict purity gate (Rust pure-core scanner inside `ilvm-core`)
        if layer.purity == LayerPurity::Strict {
            let rust_assigned: Vec<(&str, &str, bool)> = assigned
                .iter()
                .copied()
                .filter(|(p, _)| p.ends_with(".rs"))
                .map(|(p, s)| (p, s, true))
                .collect();
            if !rust_assigned.is_empty() {
                let rep = crate::fsm_scan::scan_rust_files(rust_assigned, true);
                for pv in &rep.purity_violations {
                    errors.push(Diagnostic::new(
                        Some(layer.span),
                        "E_LAYER_PURITY_VIOLATION",
                        format!(
                            "layer '{}' (purity: strict) violated at {}:{}: [{}] `{}`",
                            layer.name, pv.file, pv.line, pv.rule, pv.token
                        ),
                    ));
                }
            }
        }

        let allowed_deps: BTreeSet<&str> =
            layer.depends_on.iter().map(String::as_str).collect();

        // 2. Per-file dependency DAG, forbidden imports, and forbidden type authority checks
        for &(rel_path, src) in assigned {
            let prod_src = strip_layer_comments_and_tests(rel_path, src);
            let imports = extract_prod_imports(rel_path, &prod_src);

            // 2a. Explicit `forbids_imports`
            for forb in &layer.forbids_imports {
                if let Some(imp_line) = imports
                    .iter()
                    .find(|l| import_line_mentions_module(l, forb))
                {
                    errors.push(Diagnostic::new(
                        Some(layer.span),
                        "E_LAYER_FORBIDDEN_IMPORT",
                        format!(
                            "layer '{}' forbids import `{forb}`, found in `{rel_path}`: {}",
                            layer.name,
                            imp_line.trim()
                        ),
                    ));
                }
            }

            // 2b. Cross-layer crate DAG enforcement via `depends_on`
            for (cname, owner_layer) in &crate_owner {
                if *owner_layer == layer.name.as_str() || allowed_deps.contains(*owner_layer) {
                    continue;
                }
                if let Some(imp_line) = imports
                    .iter()
                    .find(|l| import_line_mentions_module(l, cname))
                {
                    errors.push(Diagnostic::new(
                        Some(layer.span),
                        "E_LAYER_DEP_VIOLATION",
                        format!(
                            "layer '{}' does not declare `depends_on: [\"{}\"]`, but `{rel_path}` imports `{cname}`: {}",
                            layer.name,
                            owner_layer,
                            imp_line.trim()
                        ),
                    ));
                }
            }

            // 2c. Type construction / reference authority (`forbids_types`)
            if !layer.forbids_types.is_empty() {
                let code_only = strip_string_literals(&prod_src);
                for ty in &layer.forbids_types {
                    if contains_whole_identifier(&code_only, ty) {
                        errors.push(Diagnostic::new(
                            Some(layer.span),
                            "E_LAYER_FORBIDDEN_TYPE",
                            format!(
                                "layer '{}' forbids type `{ty}` (no type authority), but `{rel_path}` references `{ty}`",
                                layer.name
                            ),
                        ));
                    }
                }
            }
        }
    }

    errors
}

fn normalize_layer_rel_path(p: &str) -> String {
    let mut s = p.trim().replace('\\', "/");
    while let Some(rest) = s.strip_prefix("./") {
        s = rest.to_string();
    }
    while s.ends_with('/') && s.len() > 1 {
        s.pop();
    }
    s
}

fn infer_crate_name_from_path(p: &str) -> Option<String> {
    let norm = normalize_layer_rel_path(p);
    let parts: Vec<&str> = norm.split('/').collect();
    // Only treat directory-level crate roots (e.g., `crates/ilvm-core/src`, not individual subfiles)
    if parts.len() == 3 && parts[0] == "crates" && parts[2] == "src" {
        return Some(parts[1].replace('-', "_"));
    }
    if parts.len() == 2 && parts[0] == "crates" {
        return Some(parts[1].replace('-', "_"));
    }
    None
}

fn strip_layer_comments_and_tests(path: &str, src: &str) -> String {
    let is_rust = path.ends_with(".rs");
    let is_py = path.ends_with(".py");
    let mut out = String::with_capacity(src.len());
    let mut in_block_comment = false;
    let mut skipping_cfg_test = false;
    let mut pending_cfg_test = false;
    let mut brace_depth: i32 = 0;

    for raw_line in src.lines() {
        let trimmed = raw_line.trim();
        if is_rust && trimmed.starts_with("#[cfg(test)]") {
            pending_cfg_test = true;
            continue;
        }
        if pending_cfg_test {
            let opens = raw_line.matches('{').count() as i32;
            let closes = raw_line.matches('}').count() as i32;
            if opens > 0 {
                pending_cfg_test = false;
                skipping_cfg_test = true;
                brace_depth = opens - closes;
                if brace_depth <= 0 {
                    skipping_cfg_test = false;
                }
            } else if trimmed.ends_with(';') {
                pending_cfg_test = false;
            }
            continue;
        }
        if skipping_cfg_test {
            let opens = raw_line.matches('{').count() as i32;
            let closes = raw_line.matches('}').count() as i32;
            brace_depth += opens - closes;
            if brace_depth <= 0 {
                skipping_cfg_test = false;
            }
            continue;
        }

        let mut clean_line = String::new();
        let chars: Vec<char> = raw_line.chars().collect();
        let mut i = 0;
        let mut in_str = false;
        let mut quote = '"';
        let mut esc = false;
        while i < chars.len() {
            let ch = chars[i];
            if in_block_comment {
                if ch == '*' && i + 1 < chars.len() && chars[i + 1] == '/' {
                    in_block_comment = false;
                    i += 2;
                } else {
                    i += 1;
                }
                continue;
            }
            if in_str {
                clean_line.push(ch);
                if esc {
                    esc = false;
                } else if ch == '\\' {
                    esc = true;
                } else if ch == quote {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if is_py && ch == '#' {
                break;
            }
            if !is_py && ch == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
                break;
            }
            if !is_py && ch == '/' && i + 1 < chars.len() && chars[i + 1] == '*' {
                in_block_comment = true;
                i += 2;
                continue;
            }
            if ch == '"' || (ch == '\'' && !is_rust) {
                in_str = true;
                quote = ch;
            }
            clean_line.push(ch);
            i += 1;
        }
        out.push_str(&clean_line);
        out.push('\n');
    }
    out
}

fn extract_prod_imports(path: &str, prod_src: &str) -> Vec<String> {
    let mut imports = Vec::new();
    for line in prod_src.lines() {
        let t = line.trim();
        let is_imp = if path.ends_with(".rs") {
            t.starts_with("use ")
                || t.starts_with("pub use ")
                || t.starts_with("pub(crate) use ")
                || t.starts_with("extern crate ")
        } else if path.ends_with(".py") {
            t.starts_with("import ") || t.starts_with("from ")
        } else if path.ends_with(".java") {
            t.starts_with("import ")
        } else if path.ends_with(".go") {
            t.starts_with("import ") || (t.starts_with('"') && t.ends_with('"'))
        } else {
            t.starts_with("import ")
                || t.starts_with("import{")
                || t.contains("require(")
        };
        if is_imp {
            imports.push(t.to_string());
        }
    }
    imports
}

fn import_line_mentions_module(line: &str, module: &str) -> bool {
    contains_whole_identifier(line, module)
}

fn strip_string_literals(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut in_str = false;
    let mut esc = false;
    for ch in src.chars() {
        if in_str {
            if esc {
                esc = false;
            } else if ch == '\\' {
                esc = true;
            } else if ch == '"' {
                in_str = false;
                out.push(' ');
            }
        } else if ch == '"' {
            in_str = true;
            out.push(' ');
        } else {
            out.push(ch);
        }
    }
    out
}

fn contains_whole_identifier(haystack: &str, needle: &str) -> bool {
    if needle.is_empty() {
        return false;
    }
    let bytes = haystack.as_bytes();
    let nlen = needle.len();
    let mut start = 0;
    while let Some(rel) = haystack[start..].find(needle) {
        let pos = start + rel;
        let before_ok = pos == 0 || !is_ident_byte(bytes[pos - 1]);
        let after_pos = pos + nlen;
        let after_ok = after_pos >= bytes.len() || !is_ident_byte(bytes[after_pos]);
        if before_ok && after_ok {
            return true;
        }
        start = pos + 1;
    }
    false
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Pure helper to verify an on-disk read-only Markdown view (e.g., `spec/invariants.md`)
/// matches `render_ledger_markdown(ledger)` byte-for-byte after LF line-ending normalization.
pub fn check_ledger_markdown_drift(
    ledger: &CompiledLedger,
    existing_markdown: &str,
) -> Option<Diagnostic> {
    let expected = render_ledger_markdown(ledger);
    let normalized = existing_markdown.replace("\r\n", "\n");
    if normalized == expected {
        return None;
    }
    let exp_lines: Vec<&str> = expected.lines().collect();
    let act_lines: Vec<&str> = normalized.lines().collect();
    let first_diff = exp_lines
        .iter()
        .zip(act_lines.iter())
        .position(|(a, b)| a != b)
        .unwrap_or_else(|| exp_lines.len().min(act_lines.len()));
    Some(Diagnostic::new(
        Some(Span {
            line: first_diff + 1,
            col: 1,
        }),
        "E_LEDGER_VIEW_DRIFT",
        format!(
            "Markdown view drifted from compiled ledger '{}' v{} at line {} (expected {} lines, found {} lines); regenerate with `ilvm build spec/ledger.ilvm --emit markdown --out spec/invariants.md`",
            ledger.name,
            ledger.version,
            first_diff + 1,
            exp_lines.len(),
            act_lines.len()
        ),
    ))
}

fn escape_md_cell(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut in_code = false;
    let chars: Vec<char> = raw.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let ch = chars[i];
        if ch == '`' {
            in_code = !in_code;
            out.push(ch);
            i += 1;
            continue;
        }
        if ch == '|' && !in_code {
            out.push_str("\\|");
            i += 1;
            continue;
        }
        if ch == '\n' || ch == '\r' {
            out.push(' ');
            i += 1;
            continue;
        }
        out.push(ch);
        i += 1;
    }
    out
}

fn format_obligation_targets(ob: &FormalObligation) -> String {
    let mut parts: Vec<String> = Vec::new();
    let mut covered: BTreeSet<String> = BTreeSet::new();

    for sc in ob.all_spec_checks() {
        covered.insert(sc.path.clone());
        if let Some(m) = sc.min_mutation {
            parts.push(format!("`{}` (mutate >= {m}%)", sc.path));
        } else {
            parts.push(format!("`{}`", sc.path));
        }
    }
    if let Some(c) = &ob.contract {
        covered.insert(c.clone());
        if let Some(b) = &ob.bind {
            parts.push(format!("`{c}` (`{}` / `{}`)", b.describe(), ob.mode.as_str()));
        } else {
            parts.push(format!("`{c}`"));
        }
    }
    for m in &ob.modules {
        if covered.insert(m.clone()) {
            parts.push(format!("`{m}`"));
        }
    }
    if parts.is_empty() {
        "—".to_string()
    } else {
        parts.join(", ")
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
        "> Auto-rendered read-only view from compiled `.ilvm` ledger. Edit the `.ilvm` source, verify with `ilvm check`, and regenerate with `ilvm build --emit markdown`.\n"
    );

    let rich_view = ledger
        .obligations
        .iter()
        .any(|ob| ob.formal.is_some() || ob.gate.is_some());

    if rich_view {
        let _ = writeln!(
            out,
            "| ID | Category | Plain-Language Guarantee | Formal Statement | Core Module / Formal Target | Verification Gate | Negative Anti-Vacuity Test |"
        );
        let _ = writeln!(
            out,
            "| :--- | :--- | :--- | :--- | :--- | :--- | :--- |"
        );
        for ob in &ledger.obligations {
            let target = format_obligation_targets(ob);
            let formal = ob.formal.as_deref().unwrap_or(&ob.description);
            let gate = ob.gate.as_deref().unwrap_or("Compiled ledger check");
            let _ = writeln!(
                out,
                "| `{}` | {} | {} | {} | {} | {} | `{}` |",
                ob.id,
                escape_md_cell(&ob.category),
                escape_md_cell(&ob.description),
                escape_md_cell(formal),
                target,
                escape_md_cell(gate),
                ob.anti_vacuity
            );
        }
    } else {
        let _ = writeln!(
            out,
            "| ID | Category | Guarantee | Formal Target | Anti-Vacuity Proof |"
        );
        let _ = writeln!(out, "| :--- | :--- | :--- | :--- | :--- |");
        for ob in &ledger.obligations {
            let target = format_obligation_targets(ob);
            let _ = writeln!(
                out,
                "| `{}` | {} | {} | {} | `{}` |",
                ob.id,
                escape_md_cell(&ob.category),
                escape_md_cell(&ob.description),
                target,
                ob.anti_vacuity
            );
        }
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
                escape_md_cell(&ex.reason)
            );
        }
    }
    out
}

pub fn format_ledger_json(ledger: &CompiledLedger) -> String {
    let spec_checks: usize = ledger
        .obligations
        .iter()
        .map(|o| o.all_spec_checks().len())
        .sum();
    let path_refs: usize = ledger
        .obligations
        .iter()
        .map(|o| o.referenced_paths().len())
        .sum();
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"name\": \"{}\",", json_esc(&ledger.name));
    let _ = writeln!(out, "  \"version\": {},", ledger.version);
    let _ = writeln!(out, "  \"obligations\": {},", ledger.obligations.len());
    let _ = writeln!(out, "  \"spec_checks\": {},", spec_checks);
    let _ = writeln!(out, "  \"path_refs\": {},", path_refs);
    let _ = writeln!(out, "  \"exemptions\": {}", ledger.exemptions.len());
    out.push_str("}\n");
    out
}

fn validate_ledger(ledger: &CompiledLedger, required_prefixes: &[String]) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    if ledger.obligations.is_empty() {
        errors.push(Diagnostic::new(
            Some(Span { line: 1, col: 1 }),
            "E_LEDGER_EMPTY",
            format!("compiled ledger '{}' declares 0 obligations", ledger.name),
        ));
    }

    let mut seen_ids: BTreeMap<&str, Span> = BTreeMap::new();
    let mut seen_prefixes: BTreeSet<String> = BTreeSet::new();

    for ob in &ledger.obligations {
        if let Some(prev) = seen_ids.insert(ob.id.as_str(), ob.span) {
            errors.push(
                Diagnostic::new(
                    Some(ob.span),
                    "E_LEDGER_DUP_ID",
                    format!(
                        "line {}: duplicate obligation ID '{}' (first defined on line {})",
                        ob.line, ob.id, prev.line
                    ),
                )
                .with_secondary(None, prev, format!("first declared `{}` here", ob.id)),
            );
        }
        let pref = inv_prefix(&ob.id);
        seen_prefixes.insert(pref);

        if is_placeholder_cell(&ob.category) {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_LEDGER_EMPTY_CATEGORY",
                format!(
                    "line {}: obligation '{}' requires non-empty category",
                    ob.line, ob.id
                ),
            ));
        }
        if is_placeholder_cell(&ob.description) {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_LEDGER_EMPTY_DESC",
                format!(
                    "line {}: obligation '{}' requires non-empty description",
                    ob.line, ob.id
                ),
            ));
        }
        if let Some(formal) = &ob.formal
            && is_placeholder_cell(formal)
        {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_LEDGER_EMPTY_FORMAL",
                format!(
                    "line {}: obligation '{}' has blank/placeholder formal statement",
                    ob.line, ob.id
                ),
            ));
        }
        if let Some(gate) = &ob.gate
            && is_placeholder_cell(gate)
        {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_LEDGER_EMPTY_GATE",
                format!(
                    "line {}: obligation '{}' has blank/placeholder verification gate",
                    ob.line, ob.id
                ),
            ));
        }
        if ob.modules_declared && ob.modules.is_empty() {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_VACUOUS_CONTRACT_SCOPE",
                format!(
                    "line {}: obligation '{}' declares empty `modules: []` scope",
                    ob.line, ob.id
                ),
            ));
        }
        for m in &ob.modules {
            if is_placeholder_cell(m) {
                errors.push(Diagnostic::new(
                    Some(ob.span),
                    "E_LEDGER_EMPTY_MODULE",
                    format!(
                        "line {}: obligation '{}' has blank/placeholder module path '{}'",
                        ob.line, ob.id, m
                    ),
                ));
            }
        }
        if ob.specs_declared && ob.extra_specs.is_empty() {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_VACUOUS_CONTRACT_SCOPE",
                format!(
                    "line {}: obligation '{}' declares empty `specs: []` scope",
                    ob.line, ob.id
                ),
            ));
        }
        if ob.min_mutation.is_some() && ob.spec.is_none() {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_LEDGER_MUTATION_WITHOUT_SPEC",
                format!(
                    "line {}: obligation '{}' declares `min_mutation:` without a `spec:` .ilvm file",
                    ob.line, ob.id
                ),
            ));
        }
        for sc in ob.all_spec_checks() {
            if is_placeholder_cell(&sc.path) {
                errors.push(Diagnostic::new(
                    Some(ob.span),
                    "E_LEDGER_EMPTY_SPEC",
                    format!(
                        "line {}: obligation '{}' has blank/placeholder spec path '{}'",
                        ob.line, ob.id, sc.path
                    ),
                ));
            }
            if let Some(m) = sc.min_mutation
                && m > 100
            {
                errors.push(Diagnostic::new(
                    Some(ob.span),
                    "E_LEDGER_INVALID_MUTATION",
                    format!(
                        "line {}: obligation '{}' spec '{}' has invalid min_mutation {} (must be 0..=100)",
                        ob.line, ob.id, sc.path, m
                    ),
                ));
            }
        }
        if is_placeholder_cell(&ob.anti_vacuity) {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_LEDGER_VACUOUS_NEGATIVE",
                format!(
                    "line {}: obligation '{}' has blank/placeholder anti_vacuity ('{}')",
                    ob.line, ob.id, ob.anti_vacuity
                ),
            ));
        }
        if ob.bind.is_some() && ob.contract.is_none() {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_LEDGER_BIND_WITHOUT_CONTRACT",
                format!(
                    "line {}: obligation '{}' declares `bind:` without a `contract:` .ilvm file",
                    ob.line, ob.id
                ),
            ));
        }
        if ob.contract.is_some() && ob.bind.is_none() {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_LEDGER_CONTRACT_WITHOUT_BIND",
                format!(
                    "line {}: obligation '{}' declares `contract:` without a `bind:` scope target",
                    ob.line, ob.id
                ),
            ));
        }
        if ob.spec.is_none()
            && ob.extra_specs.is_empty()
            && ob.contract.is_none()
            && ob.modules.is_empty()
        {
            errors.push(Diagnostic::new(
                Some(ob.span),
                "E_LEDGER_UNBOUND_OBLIGATION",
                format!(
                    "line {}: obligation '{}' must specify at least one of `spec:`/`specs:`, `contract:` + `bind:`, or `modules:`",
                    ob.line, ob.id
                ),
            ));
        }
    }

    for req in required_prefixes {
        if !seen_prefixes.contains(req) {
            errors.push(Diagnostic::new(
                Some(Span { line: 1, col: 1 }),
                "E_LEDGER_MISSING_PREFIX",
                format!(
                    "required obligation prefix '{req}' not found in ledger '{}'",
                    ledger.name
                ),
            ));
        }
    }

    let mut seen_exempts: BTreeMap<&str, Span> = BTreeMap::new();
    for ex in &ledger.exemptions {
        if let Some(prev) = seen_exempts.insert(ex.fingerprint.as_str(), ex.span) {
            errors.push(
                Diagnostic::new(
                    Some(ex.span),
                    "E_EXEMPT_DUP",
                    format!(
                        "line {}: duplicate exemption for '{}' (first on line {})",
                        ex.line, ex.fingerprint, prev.line
                    ),
                )
                .with_secondary(
                    None,
                    prev,
                    format!("first exemption for `{}` here", ex.fingerprint),
                ),
            );
        }
        if is_placeholder_cell(&ex.owner) || is_placeholder_cell(&ex.reason) {
            errors.push(Diagnostic::new(
                Some(ex.span),
                "E_EXEMPT_UNAUDITED",
                format!(
                    "line {}: exemption '{}' requires non-empty `owner` and `reason`",
                    ex.line, ex.fingerprint
                ),
            ));
        }
    }

    // Validate formal architecture `layer` declarations & acyclic DAG invariant
    let mut seen_layers: BTreeMap<&str, Span> = BTreeMap::new();
    for layer in &ledger.layers {
        if let Some(prev) = seen_layers.insert(layer.name.as_str(), layer.span) {
            errors.push(
                Diagnostic::new(
                    Some(layer.span),
                    "E_LAYER_DUPLICATE",
                    format!(
                        "line {}: duplicate layer '{}' (first on line {})",
                        layer.line, layer.name, prev.line
                    ),
                )
                .with_secondary(
                    None,
                    prev,
                    format!("first declaration of layer `{}` here", layer.name),
                ),
            );
        }
        if layer.paths.is_empty() {
            errors.push(Diagnostic::new(
                Some(layer.span),
                "E_LAYER_EMPTY_PATHS",
                format!(
                    "line {}: layer '{}' must declare at least one path in `paths: [...]`",
                    layer.line, layer.name
                ),
            ));
        }
    }
    let layer_deps: BTreeMap<&str, Vec<&str>> = ledger
        .layers
        .iter()
        .map(|l| {
            (
                l.name.as_str(),
                l.depends_on.iter().map(String::as_str).collect(),
            )
        })
        .collect();
    for layer in &ledger.layers {
        for dep in &layer.depends_on {
            if !seen_layers.contains_key(dep.as_str()) {
                errors.push(Diagnostic::new(
                    Some(layer.span),
                    "E_LAYER_UNKNOWN_DEP",
                    format!(
                        "line {}: layer '{}' depends_on unknown layer '{dep}'",
                        layer.line, layer.name
                    ),
                ));
            }
        }
    }
    // 3-color DFS cycle check on layer dependency DAG
    let mut color: BTreeMap<&str, u8> = BTreeMap::new();
    fn detect_layer_cycle<'a>(
        node: &'a str,
        deps: &BTreeMap<&'a str, Vec<&'a str>>,
        color: &mut BTreeMap<&'a str, u8>,
        stack: &mut Vec<&'a str>,
    ) -> Option<Vec<String>> {
        color.insert(node, 1);
        stack.push(node);
        if let Some(children) = deps.get(node) {
            for &ch in children {
                match color.get(ch).copied().unwrap_or(0) {
                    1 => {
                        let start = stack.iter().position(|&s| s == ch).unwrap_or(0);
                        let mut cyc: Vec<String> =
                            stack[start..].iter().map(|s| (*s).to_string()).collect();
                        cyc.push(ch.to_string());
                        return Some(cyc);
                    }
                    0 if deps.contains_key(ch) => {
                        if let Some(cyc) = detect_layer_cycle(ch, deps, color, stack) {
                            return Some(cyc);
                        }
                    }
                    _ => {}
                }
            }
        }
        stack.pop();
        color.insert(node, 2);
        None
    }
    for layer in &ledger.layers {
        if color.get(layer.name.as_str()).copied().unwrap_or(0) == 0 {
            let mut stack = Vec::new();
            if let Some(cyc) = detect_layer_cycle(layer.name.as_str(), &layer_deps, &mut color, &mut stack) {
                errors.push(Diagnostic::new(
                    Some(layer.span),
                    "E_LAYER_CYCLE",
                    format!(
                        "line {}: cyclic architecture layer dependency detected: {}",
                        layer.line,
                        cyc.join(" -> ")
                    ),
                ));
            }
        }
    }

    errors
}

fn inv_prefix(id: &str) -> String {
    if let Some(rest) = id.strip_prefix("INV-") {
        if let Some((head, tail)) = rest.rsplit_once('-')
            && tail.chars().all(|c| c.is_ascii_digit())
        {
            return format!("INV-{head}");
        }
        let alpha: String = rest
            .chars()
            .take_while(|c| c.is_ascii_alphabetic())
            .collect();
        if !alpha.is_empty() {
            return format!("INV-{alpha}");
        }
    }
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
    LBracket,
    RBracket,
    Colon,
    Comma,
}

#[derive(Debug, Clone)]
struct LTok {
    kind: LTokKind,
    line: usize,
    col: usize,
}

impl LTok {
    fn span(&self) -> Span {
        Span {
            line: self.line,
            col: self.col,
        }
    }
}

fn tokenize_ledger(src: &str) -> Result<Vec<LTok>, Vec<Diagnostic>> {
    let mut out = Vec::new();
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;

    while i < chars.len() {
        let ch = chars[i];
        if ch == '\n' {
            line += 1;
            col = 1;
            i += 1;
            continue;
        }
        if ch.is_whitespace() {
            col += 1;
            i += 1;
            continue;
        }
        if ch == '/' && i + 1 < chars.len() && chars[i + 1] == '/' {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
                col += 1;
            }
            continue;
        }
        let start_col = col;
        match ch {
            '{' => {
                out.push(LTok {
                    kind: LTokKind::LBrace,
                    line,
                    col: start_col,
                });
                i += 1;
                col += 1;
            }
            '}' => {
                out.push(LTok {
                    kind: LTokKind::RBrace,
                    line,
                    col: start_col,
                });
                i += 1;
                col += 1;
            }
            '[' => {
                out.push(LTok {
                    kind: LTokKind::LBracket,
                    line,
                    col: start_col,
                });
                i += 1;
                col += 1;
            }
            ']' => {
                out.push(LTok {
                    kind: LTokKind::RBracket,
                    line,
                    col: start_col,
                });
                i += 1;
                col += 1;
            }
            ':' => {
                out.push(LTok {
                    kind: LTokKind::Colon,
                    line,
                    col: start_col,
                });
                i += 1;
                col += 1;
            }
            ',' => {
                out.push(LTok {
                    kind: LTokKind::Comma,
                    line,
                    col: start_col,
                });
                i += 1;
                col += 1;
            }
            '"' => {
                let start_line = line;
                i += 1;
                col += 1;
                let mut s = String::new();
                let mut closed = false;
                while i < chars.len() {
                    let c = chars[i];
                    i += 1;
                    col += 1;
                    if c == '"' {
                        closed = true;
                        break;
                    }
                    if c == '\\' && i < chars.len() {
                        let esc = chars[i];
                        i += 1;
                        col += 1;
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
                            col = 1;
                        }
                        s.push(c);
                    }
                }
                if !closed {
                    return Err(vec![Diagnostic::new(
                        Some(Span {
                            line: start_line,
                            col: start_col,
                        }),
                        "E_LEDGER_LEX",
                        format!("line {start_line}: unterminated string literal"),
                    )]);
                }
                out.push(LTok {
                    kind: LTokKind::Str(s),
                    line: start_line,
                    col: start_col,
                });
            }
            c if c.is_ascii_digit() => {
                let start = i;
                while i < chars.len() && chars[i].is_ascii_digit() {
                    i += 1;
                    col += 1;
                }
                let raw: String = chars[start..i].iter().collect();
                let n = raw.parse::<u64>().map_err(|_| {
                    vec![Diagnostic::new(
                        Some(Span {
                            line,
                            col: start_col,
                        }),
                        "E_LEDGER_LEX",
                        format!("line {line}: invalid u64 literal '{raw}'"),
                    )]
                })?;
                out.push(LTok {
                    kind: LTokKind::U64(n),
                    line,
                    col: start_col,
                });
            }
            c if c.is_ascii_alphabetic() || c == '_' => {
                let start = i;
                while i < chars.len()
                    && (chars[i].is_ascii_alphanumeric() || matches!(chars[i], '_' | '-'))
                {
                    i += 1;
                    col += 1;
                }
                let ident: String = chars[start..i].iter().collect();
                out.push(LTok {
                    kind: LTokKind::Ident(ident),
                    line,
                    col: start_col,
                });
            }
            other => {
                return Err(vec![Diagnostic::new(
                    Some(Span {
                        line,
                        col: start_col,
                    }),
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
    last_span: Span,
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

    fn expect_kw(&mut self, kw: &str) -> Result<Span, Vec<Diagnostic>> {
        match self.next() {
            Some(tok) if matches!(&tok.kind, LTokKind::Ident(s) if s == kw) => Ok(tok.span()),
            Some(tok) => Err(vec![Diagnostic::new(
                Some(tok.span()),
                "E_LEDGER_PARSE",
                format!("line {}: expected keyword '{kw}', found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                Some(self.last_span),
                "E_LEDGER_PARSE",
                format!("unexpected EOF while expecting keyword '{kw}'"),
            )]),
        }
    }

    fn expect_ident(&mut self, what: &str) -> Result<(String, Span), Vec<Diagnostic>> {
        match self.next() {
            Some(LTok {
                kind: LTokKind::Ident(s),
                line,
                col,
            }) => Ok((s, Span { line, col })),
            Some(tok) => Err(vec![Diagnostic::new(
                Some(tok.span()),
                "E_LEDGER_PARSE",
                format!("line {}: expected {what}, found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                Some(self.last_span),
                "E_LEDGER_PARSE",
                format!("unexpected EOF while expecting {what}"),
            )]),
        }
    }

    fn expect_str(&mut self, what: &str) -> Result<(String, Span), Vec<Diagnostic>> {
        match self.next() {
            Some(LTok {
                kind: LTokKind::Str(s),
                line,
                col,
            }) => Ok((s, Span { line, col })),
            Some(tok) => Err(vec![Diagnostic::new(
                Some(tok.span()),
                "E_LEDGER_PARSE",
                format!("line {}: expected string {what}, found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                Some(self.last_span),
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
                Some(tok.span()),
                "E_LEDGER_PARSE",
                format!("line {}: expected u64 {what}, found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                Some(self.last_span),
                "E_LEDGER_PARSE",
                format!("unexpected EOF while expecting u64 {what}"),
            )]),
        }
    }

    fn expect_punct(&mut self, expected: LTokKind, sym: &str) -> Result<(), Vec<Diagnostic>> {
        match self.next() {
            Some(tok) if tok.kind == expected => Ok(()),
            Some(tok) => Err(vec![Diagnostic::new(
                Some(tok.span()),
                "E_LEDGER_PARSE",
                format!("line {}: expected '{sym}', found {:?}", tok.line, tok.kind),
            )]),
            None => Err(vec![Diagnostic::new(
                Some(self.last_span),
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
        let mut layers = Vec::new();

        while let Some(tok) = self.peek() {
            match &tok.kind {
                LTokKind::Ident(s) if s == "obligation" => {
                    obligations.push(self.parse_obligation()?);
                }
                LTokKind::Ident(s) if s == "exempt" => {
                    exemptions.push(self.parse_exemption()?);
                }
                LTokKind::Ident(s) if s == "layer" => {
                    layers.push(self.parse_layer()?);
                }
                other => {
                    return Err(vec![Diagnostic::new(
                        Some(tok.span()),
                        "E_LEDGER_PARSE",
                        format!(
                            "line {}: expected `obligation`, `exempt`, or `layer`, found {:?}",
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
            layers,
        })
    }

    fn expect_ident_or_str(&mut self, what: &str) -> Result<(String, Span), Vec<Diagnostic>> {
        match self.next() {
            Some(LTok {
                kind: LTokKind::Ident(s) | LTokKind::Str(s),
                line,
                col,
            }) => Ok((s, Span { line, col })),
            Some(tok) => Err(vec![Diagnostic::new(
                Some(tok.span()),
                "E_LEDGER_PARSE",
                format!(
                    "line {}: expected {what} (ident or string), found {:?}",
                    tok.line, tok.kind
                ),
            )]),
            None => Err(vec![Diagnostic::new(
                Some(self.last_span),
                "E_LEDGER_PARSE",
                format!("unexpected EOF while expecting {what}"),
            )]),
        }
    }

    fn parse_string_list(&mut self, what: &str) -> Result<Vec<String>, Vec<Diagnostic>> {
        if matches!(self.peek().map(|t| &t.kind), Some(LTokKind::Str(_))) {
            let (single, _) = self.expect_str(what)?;
            return Ok(vec![single]);
        }
        self.expect_punct(LTokKind::LBracket, "[")?;
        let mut items = Vec::new();
        while let Some(tok) = self.peek() {
            if tok.kind == LTokKind::RBracket {
                self.pos += 1;
                return Ok(items);
            }
            let (s, _) = self.expect_str(what)?;
            items.push(s);
            self.consume_optional_comma();
        }
        Err(vec![Diagnostic::new(
            Some(self.last_span),
            "E_LEDGER_PARSE",
            format!("unexpected EOF while parsing list of {what}"),
        )])
    }

    fn parse_spec_list(&mut self) -> Result<Vec<SpecCheckTarget>, Vec<Diagnostic>> {
        self.expect_punct(LTokKind::LBracket, "[")?;
        let mut items = Vec::new();
        while let Some(tok) = self.peek() {
            if tok.kind == LTokKind::RBracket {
                self.pos += 1;
                return Ok(items);
            }
            let (path, _) = self.expect_str("spec path")?;
            let min_mutation = if matches!(self.peek().map(|t| &t.kind), Some(LTokKind::Colon)) {
                self.pos += 1;
                Some(self.expect_u64("min_mutation percentage")? as usize)
            } else {
                None
            };
            items.push(SpecCheckTarget { path, min_mutation });
            self.consume_optional_comma();
        }
        Err(vec![Diagnostic::new(
            Some(self.last_span),
            "E_LEDGER_PARSE",
            "unexpected EOF while parsing `specs: [...]` list",
        )])
    }

    fn parse_obligation(&mut self) -> Result<FormalObligation, Vec<Diagnostic>> {
        let span = self.expect_kw("obligation")?;
        let line = span.line;
        let (id, _) = self.expect_ident("obligation ID")?;
        self.expect_punct(LTokKind::LBrace, "{")?;

        let mut category = "Safety".to_string();
        let mut description = String::new();
        let mut formal = None;
        let mut modules = Vec::new();
        let mut modules_declared = false;
        let mut gate = None;
        let mut spec = None;
        let mut min_mutation = None;
        let mut extra_specs = Vec::new();
        let mut specs_declared = false;
        let mut contract = None;
        let mut bind = None;
        let mut mode = SubtypeCheckMode::Subtyping;
        let mut anti_vacuity = String::new();

        const OB_ATTRS: &[&str] = &[
            "category",
            "description",
            "formal",
            "modules",
            "gate",
            "spec",
            "specs",
            "min_mutation",
            "contract",
            "bind",
            "mode",
            "anti_vacuity",
        ];

        while let Some(tok) = self.peek() {
            if tok.kind == LTokKind::RBrace {
                self.pos += 1;
                break;
            }
            let (attr, attr_span) = self.expect_ident("obligation field")?;
            self.expect_punct(LTokKind::Colon, ":")?;
            match attr.as_str() {
                "category" => {
                    let (v, _) = self.expect_ident_or_str("category")?;
                    category = v;
                }
                "description" => {
                    let (v, _) = self.expect_str("description")?;
                    description = v;
                }
                "formal" => {
                    let (v, _) = self.expect_str("formal statement")?;
                    formal = Some(v);
                }
                "modules" => {
                    modules_declared = true;
                    modules = self.parse_string_list("module path")?;
                }
                "gate" => {
                    let (v, _) = self.expect_str("verification gate")?;
                    gate = Some(v);
                }
                "spec" => {
                    let (v, _) = self.expect_str("spec path")?;
                    spec = Some(v);
                }
                "specs" => {
                    specs_declared = true;
                    extra_specs = self.parse_spec_list()?;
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
                    let (kind_kw, kspan) = self.expect_ident("bind kind")?;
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
                                Some(kspan),
                                "E_LEDGER_PARSE",
                                format!(
                                    "line {}: unknown bind target '{other}' (expected implements | extends | type | path)",
                                    kspan.line
                                ),
                            )]);
                        }
                    });
                }
                "mode" => {
                    let (m_str, mspan) = self.expect_ident("mode")?;
                    mode = SubtypeCheckMode::parse(&m_str).ok_or_else(|| {
                        vec![Diagnostic::new(
                            Some(mspan),
                            "E_LEDGER_PARSE",
                            format!(
                                "line {}: unknown mode '{m_str}' (expected subtyping | refine | bisim)",
                                mspan.line
                            ),
                        )]
                    })?;
                }
                "anti_vacuity" => {
                    let (v, _) = self.expect_str("anti_vacuity test/spec")?;
                    anti_vacuity = v;
                }
                other => {
                    let mut d = Diagnostic::new(
                        Some(attr_span),
                        "E_LEDGER_UNKNOWN_ATTR",
                        format!("line {}: unknown obligation attribute '{other}'", attr_span.line),
                    );
                    if let Some(cand) = suggest_similar(other, OB_ATTRS.iter().copied()) {
                        d = d.with_hint(format!("did you mean `{cand}:`?"));
                    }
                    return Err(vec![d]);
                }
            }
            self.consume_optional_comma();
        }

        Ok(FormalObligation {
            id,
            line,
            span,
            category,
            description,
            formal,
            modules,
            modules_declared,
            gate,
            spec,
            min_mutation,
            extra_specs,
            specs_declared,
            contract,
            bind,
            mode,
            anti_vacuity,
        })
    }

    fn parse_exemption(&mut self) -> Result<FormalExemption, Vec<Diagnostic>> {
        let span = self.expect_kw("exempt")?;
        let line = span.line;
        let (fingerprint, _) = self.expect_str("exemption fingerprint")?;
        self.expect_punct(LTokKind::LBrace, "{")?;

        let mut owner = String::new();
        let mut reason = String::new();
        let mut tracking = None;
        const EX_ATTRS: &[&str] = &["owner", "reason", "tracking"];

        while let Some(tok) = self.peek() {
            if tok.kind == LTokKind::RBrace {
                self.pos += 1;
                break;
            }
            let (attr, attr_span) = self.expect_ident("exempt field")?;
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
                    let mut d = Diagnostic::new(
                        Some(attr_span),
                        "E_LEDGER_UNKNOWN_ATTR",
                        format!("line {}: unknown exempt attribute '{other}'", attr_span.line),
                    );
                    if let Some(cand) = suggest_similar(other, EX_ATTRS.iter().copied()) {
                        d = d.with_hint(format!("did you mean `{cand}:`?"));
                    }
                    return Err(vec![d]);
                }
            }
            self.consume_optional_comma();
        }

        Ok(FormalExemption {
            fingerprint,
            line,
            span,
            owner,
            reason,
            tracking,
        })
    }

    fn parse_layer(&mut self) -> Result<FormalLayer, Vec<Diagnostic>> {
        let span = self.expect_kw("layer")?;
        let line = span.line;
        let (name, _) = self.expect_ident("layer name")?;
        self.expect_punct(LTokKind::LBrace, "{")?;

        let mut paths = Vec::new();
        let mut depends_on = Vec::new();
        let mut depends_on_declared = false;
        let mut purity = LayerPurity::Unrestricted;
        let mut purity_declared = false;
        let mut forbids_imports = Vec::new();
        let mut forbids_types = Vec::new();
        let mut forbids_implicit_fsm = false;
        let mut forbids_implicit_fsm_declared = false;

        const LAYER_ATTRS: &[&str] = &[
            "paths",
            "depends_on",
            "purity",
            "forbids_imports",
            "forbids_types",
            "forbids_implicit_fsm",
        ];

        while let Some(tok) = self.peek() {
            if tok.kind == LTokKind::RBrace {
                self.pos += 1;
                break;
            }
            let (attr, attr_span) = self.expect_ident("layer attribute")?;
            self.expect_punct(LTokKind::Colon, ":")?;
            match attr.as_str() {
                "paths" => {
                    paths = self.parse_string_list("layer path")?;
                }
                "depends_on" => {
                    depends_on_declared = true;
                    depends_on = self.parse_string_list("layer dependency")?;
                }
                "purity" => {
                    let (v, vspan) = self.expect_ident_or_str("layer purity")?;
                    purity = LayerPurity::parse(&v).ok_or_else(|| {
                        vec![Diagnostic::new(
                            Some(vspan),
                            "E_LAYER_INVALID_PURITY",
                            format!(
                                "line {}: invalid layer purity '{v}' (expected strict|unrestricted)",
                                vspan.line
                            ),
                        )]
                    })?;
                    purity_declared = true;
                }
                "forbids_imports" => {
                    forbids_imports = self.parse_string_list("forbidden import")?;
                }
                "forbids_types" => {
                    forbids_types = self.parse_string_list("forbidden type")?;
                }
                "forbids_implicit_fsm" => {
                    let (v, vspan) = self.expect_ident("bool literal")?;
                    forbids_implicit_fsm = match v.as_str() {
                        "true" => true,
                        "false" => false,
                        other => {
                            return Err(vec![Diagnostic::new(
                                Some(vspan),
                                "E_LEDGER_PARSE",
                                format!(
                                    "line {}: expected `true` or `false` for forbids_implicit_fsm, found '{other}'",
                                    vspan.line
                                ),
                            )]);
                        }
                    };
                    forbids_implicit_fsm_declared = true;
                }
                other => {
                    let mut d = Diagnostic::new(
                        Some(attr_span),
                        "E_LEDGER_UNKNOWN_ATTR",
                        format!("line {}: unknown layer attribute '{other}'", attr_span.line),
                    );
                    if let Some(cand) = suggest_similar(other, LAYER_ATTRS.iter().copied()) {
                        d = d.with_hint(format!("did you mean `{cand}:`?"));
                    }
                    return Err(vec![d]);
                }
            }
            self.consume_optional_comma();
        }

        Ok(FormalLayer {
            name,
            line,
            span,
            paths,
            depends_on,
            depends_on_declared,
            purity,
            purity_declared,
            forbids_imports,
            forbids_types,
            forbids_implicit_fsm,
            forbids_implicit_fsm_declared,
        })
    }
}
