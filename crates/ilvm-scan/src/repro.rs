//! Zero-Production-Intrusion Concrete Verification Layer (Tier 2.8):
//!
//! 1. **Counterexample Concretization (`emit_repro_harness`)**:
//!    Translates abstract BFS violation traces from `ilvm-core::graph_lint` into directly
//!    runnable host-language tests (Rust, TypeScript/JS, Python) that instantiate the real
//!    unmodified target class/struct, invoke its real methods (including real async cancellation
//!    via `std::task::Wake` drop / `asyncio.Task.cancel()` / JS `AbortError`), project the real
//!    control fields without requiring `Clone + Hash + Eq`, and report explicit **CEGAR verdicts**:
//!    - `CONFIRMED_REAL_BUG` (0 abstraction loss — real code broke the invariant)
//!    - `SPURIOUS_ABSTRACT_PATH` (concrete data-plane guard refuted the `SYMBOLIC` trace)
//!
//! 2. **Abstract-Guided Stateless Replay & Seeded DST (`emit_replay_harness`)**:
//!    Emits a zero-`Clone`, zero-`Hash`, zero-`impl Model` concrete explorer across Rust,
//!    TypeScript/JS, and Python. Replays action prefixes from a fresh real constructor call,
//!    steers exploration using projected control-plane coverage fingerprints + deterministic
//!    seeded DST, catches pure data-plane/arithmetic bugs invisible to boolean abstraction,
//!    and prints ILVM-compatible JSONL counterexample traces.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::extract::{ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm, ExtractedParam};
use crate::model::Language;
use crate::repro_inv::{
    RustCtorWrap, compile_expected_state_match_expr, compile_inv_expr, detect_go_return_info,
    detect_rust_ctor_wrap, detect_rust_fallback_ctor, detect_ts_abstract_methods,
    is_user_or_fault_invariant_case, resolve_cancel_safe_field, resolve_violation_invariant_specs,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConcreteIoOutcome {
    Ok,
    Rejected,
    Ambiguous,
    Cancel,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReproTraceInputStep {
    pub event: String,
    pub state_summary: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReproViolationPlan {
    pub kind: String,
    pub id: String,
    pub confidence: String,
    pub message: String,
    pub trace: Vec<ReproTraceInputStep>,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum ReproRunnerKind {
    #[default]
    Auto,
    Standalone,
    Vitest,
    Pytest,
    CargoTest,
    GoTest,
    Junit,
}

impl ReproRunnerKind {
    pub fn parse(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "auto" => Some(Self::Auto),
            "standalone" => Some(Self::Standalone),
            "vitest" => Some(Self::Vitest),
            "pytest" => Some(Self::Pytest),
            "cargo" | "cargo-test" | "cargo_test" => Some(Self::CargoTest),
            "go" | "go-test" | "go_test" => Some(Self::GoTest),
            "junit" | "maven" | "gradle" => Some(Self::Junit),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Standalone => "standalone",
            Self::Vitest => "vitest",
            Self::Pytest => "pytest",
            Self::CargoTest => "cargo-test",
            Self::GoTest => "go-test",
            Self::Junit => "junit",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReproEmitOptions {
    /// Absolute or workspace-relative path to the target source file (for `include!()` / dynamic import).
    pub source_path: String,
    /// Raw source text of the target file (used to detect standalone Rust files safely).
    pub source_text: String,
    /// Target test runner format (`auto`, `standalone`, `vitest`, `pytest`, `cargo-test`, `go-test`, `junit`).
    pub runner: ReproRunnerKind,
    /// Optional resolved repo-native import specifier (e.g. `./worktree-stat-queries` for Vitest,
    /// `my_crate` / `my_crate::mod` for Cargo test, or dotted Python module `pkg.submod` for pytest).
    pub import_specifier: Option<String>,
    /// Optional detected repository root hint (for documentation comments in emitted test files).
    pub repo_root_hint: Option<String>,
    /// Deterministic PRNG seed for Stateless Replay / DST.
    pub replay_seed: u64,
    /// Maximum prefix depth for Phase A bounded coverage-guided replay.
    pub replay_max_depth: usize,
    /// Maximum total prefix replays in Phase A.
    pub replay_max_runs: usize,
    /// Number of seeded DST trajectories in Phase B.
    pub replay_dst_trials: usize,
    /// Steps per seeded DST trajectory in Phase B.
    pub replay_dst_steps: usize,
    /// Ablation switch (`--no-cegar-v06` / `ILVM_CEGAR_V06=0`): disable Issue #6 predicate-lifting
    /// telemetry, concrete `@ilvm-invariant`/`FAULT_BROKEN` assertions, and v0.6 concretization.
    pub disable_v06_cegar: bool,
}

impl Default for ReproEmitOptions {
    fn default() -> Self {
        Self {
            source_path: String::new(),
            source_text: String::new(),
            runner: ReproRunnerKind::Auto,
            import_specifier: None,
            repo_root_hint: None,
            replay_seed: 0x517c_c1b7_2722_0a95,
            replay_max_depth: 4,
            replay_max_runs: 256,
            replay_dst_trials: 128,
            replay_dst_steps: 12,
            disable_v06_cegar: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmittedHarness {
    pub file_name: String,
    pub content: String,
}

#[derive(Debug, Clone)]
struct ParsedCallStep<'a> {
    flow: &'a ExtractedFlow,
    ext_arg_hint: String,
    outcomes: Vec<(String, ConcreteIoOutcome)>,
    expected_state_summary: String,
}

impl<'a> ParsedCallStep<'a> {
    fn wants_cancel(&self) -> bool {
        self.outcomes
            .iter()
            .any(|(_, o)| matches!(o, ConcreteIoOutcome::Cancel | ConcreteIoOutcome::Ambiguous))
    }

    fn wants_error(&self) -> bool {
        self.outcomes
            .iter()
            .any(|(_, o)| matches!(o, ConcreteIoOutcome::Rejected))
    }
}

/// Emit a runnable concrete Counterexample Concretization (CEGAR Verdict) harness
/// for `fsm` and its abstract BFS `violations`, targeting either a standalone script
/// or a repo-native test framework (`vitest`, `pytest`, `cargo-test`, `go-test`, `junit`).
pub fn emit_repro_harness(
    fsm: &ExtractedFsm,
    violations: &[ReproViolationPlan],
    opts: &ReproEmitOptions,
) -> EmittedHarness {
    match fsm.language {
        Language::Rust => {
            if opts.runner == ReproRunnerKind::CargoTest {
                EmittedHarness {
                    file_name: format!("ilvm_repro_{}.rs", fsm.module_name),
                    content: emit_rust_repro(fsm, violations, opts),
                }
            } else {
                EmittedHarness {
                    file_name: format!("repro_{}.rs", fsm.module_name),
                    content: emit_rust_repro(fsm, violations, opts),
                }
            }
        }
        Language::TypeScript => {
            if opts.runner == ReproRunnerKind::Vitest {
                EmittedHarness {
                    file_name: format!("{}.ilvm_repro.test.ts", fsm.module_name),
                    content: emit_ts_vitest_repro(fsm, violations, opts),
                }
            } else {
                EmittedHarness {
                    file_name: format!("repro_{}.mjs", fsm.module_name),
                    content: emit_js_repro(fsm, violations, opts),
                }
            }
        }
        Language::Python => {
            if opts.runner == ReproRunnerKind::Pytest {
                EmittedHarness {
                    file_name: format!("test_ilvm_repro_{}.py", fsm.module_name),
                    content: emit_py_repro(fsm, violations, opts),
                }
            } else {
                EmittedHarness {
                    file_name: format!("repro_{}.py", fsm.module_name),
                    content: emit_py_repro(fsm, violations, opts),
                }
            }
        }
        Language::Go => EmittedHarness {
            file_name: format!("repro_{}_test.go", fsm.module_name),
            content: emit_go_repro(fsm, violations, opts),
        },
        Language::Java => {
            if opts.runner == ReproRunnerKind::Junit {
                EmittedHarness {
                    file_name: format!("IlvmRepro{}Test.java", fsm.type_name),
                    content: emit_java_junit_repro(fsm, violations, opts),
                }
            } else {
                EmittedHarness {
                    file_name: format!("Repro{}.java", fsm.type_name),
                    content: emit_java_repro(fsm, violations, opts),
                }
            }
        }
    }
}

/// Emit a runnable zero-`Clone` Coverage-Guided Stateless Replay + Seeded DST harness
/// for `fsm` in its native host language (Rust, TypeScript/JS, Python, Go, or Java).
pub fn emit_replay_harness(fsm: &ExtractedFsm, opts: &ReproEmitOptions) -> EmittedHarness {
    match fsm.language {
        Language::Rust => EmittedHarness {
            file_name: format!("replay_{}.rs", fsm.module_name),
            content: emit_rust_replay(fsm, opts),
        },
        Language::TypeScript => EmittedHarness {
            file_name: format!("replay_{}.mjs", fsm.module_name),
            content: emit_js_replay(fsm, opts),
        },
        Language::Python => EmittedHarness {
            file_name: format!("replay_{}.py", fsm.module_name),
            content: emit_py_replay(fsm, opts),
        },
        Language::Go => EmittedHarness {
            file_name: format!("replay_{}_test.go", fsm.module_name),
            content: emit_go_replay(fsm, opts),
        },
        Language::Java => EmittedHarness {
            file_name: format!("Replay{}.java", fsm.type_name),
            content: emit_java_replay(fsm, opts),
        },
    }
}

// ---------------------------------------------------------------------------
// Shared trace parsing & structural helpers
// ---------------------------------------------------------------------------

fn parse_violation_calls<'a>(
    fsm: &'a ExtractedFsm,
    trace: &[ReproTraceInputStep],
) -> Vec<ParsedCallStep<'a>> {
    let flow_by_ilvm: BTreeMap<&str, &ExtractedFlow> = fsm
        .flows
        .iter()
        .map(|f| (f.ilvm_name.as_str(), f))
        .collect();

    let mut steps: Vec<ParsedCallStep<'a>> = Vec::new();
    for raw in trace {
        let ev = raw.event.trim();
        if ev == "Init" {
            continue;
        }
        if let Some(rest) = ev
            .strip_prefix("call ")
            .or_else(|| ev.strip_prefix("concurrent call "))
        {
            let (fname, args) = match rest.split_once('(') {
                Some((n, a)) => (n.trim(), a.trim_end_matches(')').trim()),
                None => (rest.trim(), ""),
            };
            if let Some(&flow) = flow_by_ilvm.get(fname) {
                steps.push(ParsedCallStep {
                    flow,
                    ext_arg_hint: args.to_string(),
                    outcomes: Vec::new(),
                    expected_state_summary: raw.state_summary.clone(),
                });
            }
        } else if let Some(rest) = ev.strip_prefix('@')
            && let Some(last) = steps.last_mut()
        {
            let cp = rest.split_whitespace().next().unwrap_or("io").to_string();
            let outcome = if rest.contains("-> Cancel") {
                ConcreteIoOutcome::Cancel
            } else if rest.contains("-> Ambiguous") {
                ConcreteIoOutcome::Ambiguous
            } else if rest.contains("-> Rejected") {
                ConcreteIoOutcome::Rejected
            } else {
                ConcreteIoOutcome::Ok
            };
            last.outcomes.push((cp, outcome));
            last.expected_state_summary = raw.state_summary.clone();
        }
    }
    steps
}

fn sanitize_ident(raw: &str) -> String {
    let mut out = String::new();
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    while out.contains("__") {
        out = out.replace("__", "_");
    }
    let out = out.trim_matches('_').to_string();
    if out.is_empty() {
        "case".to_string()
    } else if out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("c_{out}")
    } else {
        out
    }
}

fn target_builtin_prefix(v_id: &str) -> Option<&'static str> {
    let base = v_id.strip_prefix("CONCURRENT_").unwrap_or(v_id);
    if base == "INV_TEARDOWN_CLEAN" {
        Some("INV_TEARDOWN_CLEAN")
    } else if base == "TERMINAL_RESURRECTION" {
        Some("TERMINAL_RESURRECTION")
    } else if base.starts_with("INV_CANCEL_SAFE_") {
        Some("INV_CANCEL_SAFE")
    } else {
        None
    }
}

fn returned_closure_base(source_name: &str) -> Option<&str> {
    if let Some(base) = source_name.strip_suffix("::<closure>")
        && !base.is_empty()
    {
        return Some(base);
    }
    if let Some(base) = source_name.strip_suffix("_ret")
        && !base.is_empty()
    {
        return Some(base);
    }
    if let Some((head, tail)) = source_name.rsplit_once("_ret_")
        && !head.is_empty()
        && tail.chars().all(|c| c.is_ascii_digit())
    {
        return Some(head);
    }
    None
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
            c => out.push(c),
        }
    }
    out
}

pub fn is_standalone_rust_source(src: &str) -> bool {
    if src.trim().is_empty() {
        return false;
    }
    for line in src.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("//") || trimmed.starts_with("/*") || trimmed.starts_with('*') {
            continue;
        }
        if trimmed.starts_with("extern crate ") {
            return false;
        }
        if let Some(rest) = trimmed.strip_prefix("use ") {
            let root = rest
                .trim_start_matches("::")
                .split("::")
                .next()
                .unwrap_or("")
                .trim_end_matches(';');
            if !matches!(root, "std" | "core" | "alloc" | "self") {
                return false;
            }
        }
        if trimmed.contains("crate::") || trimmed.contains("super::") {
            return false;
        }
    }
    true
}

fn rust_arg_candidates(
    param: &ExtractedParam,
    enums: &BTreeMap<String, Vec<String>>,
    disable_v06: bool,
) -> Vec<String> {
    let ty = param.ty.trim();
    let base = ty
        .split('<')
        .next()
        .unwrap_or(ty)
        .rsplit("::")
        .next()
        .unwrap_or(ty)
        .trim();

    if let Some(vars) = enums.get(base) {
        return vars.iter().map(|v| format!("{base}::{v}")).collect();
    }

    match ty {
        "bool" => vec!["false".to_string(), "true".to_string()],
        "u8" | "u16" | "u32" | "u64" | "u128" | "usize" => {
            vec!["0".to_string(), "1".to_string(), "2".to_string()]
        }
        "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => {
            vec!["0".to_string(), "1".to_string(), "-1".to_string()]
        }
        "f32" | "f64" => vec!["0.0".to_string(), "1.0".to_string()],
        "&str" | "&'static str" => vec!["\"\"".to_string(), "\"ilvm\"".to_string()],
        "String" => vec!["String::new()".to_string(), "String::from(\"ilvm\")".to_string()],
        "&[u8]" => vec!["b\"\"".to_string(), "b\"ilvm\"".to_string()],
        _ if !disable_v06 && base == "Duration" => {
            vec![
                "std::time::Duration::from_millis(1)".to_string(),
                "std::time::Duration::ZERO".to_string(),
            ]
        }
        _ if !disable_v06 && base == "PathBuf" => {
            vec!["std::path::PathBuf::new()".to_string()]
        }
        _ if !disable_v06 && (ty == "&Path" || ty == "&std::path::Path") => {
            vec!["std::path::Path::new(\"\")".to_string()]
        }
        _ if base == "Option" => {
            if disable_v06 {
                vec!["None".to_string()]
            } else {
                vec!["None".to_string(), "Some(Default::default())".to_string()]
            }
        }
        _ if base == "Vec" => vec!["Vec::new()".to_string()],
        _ if !disable_v06 && base == "Arc" => {
            vec!["std::sync::Arc::new(Default::default())".to_string()]
        }
        _ if !disable_v06 && base == "Box" => {
            vec!["Box::new(Default::default())".to_string()]
        }
        _ if base == "HashMap" || base == "BTreeMap" || base == "HashSet" || base == "BTreeSet" => {
            vec!["Default::default()".to_string()]
        }
        _ => vec!["Default::default()".to_string()],
    }
}

fn rust_ctor_expr(fsm: &ExtractedFsm, opts: &ReproEmitOptions) -> String {
    match fsm.ctor_name.as_deref() {
        Some("default") => format!("<{} as Default>::default()", fsm.type_name),
        Some(cname) => {
            let args: Vec<String> = fsm
                .ctor_params
                .iter()
                .map(|p| {
                    rust_arg_candidates(p, &fsm.enums, opts.disable_v06_cegar)
                        .into_iter()
                        .next()
                        .unwrap_or_else(|| "Default::default()".to_string())
                })
                .collect();
            let raw = format!("{}::{}({})", fsm.type_name, cname, args.join(", "));
            if opts.disable_v06_cegar {
                raw
            } else {
                match detect_rust_ctor_wrap(&opts.source_text, &fsm.type_name, cname) {
                    RustCtorWrap::Direct => raw,
                    RustCtorWrap::Result | RustCtorWrap::Option => {
                        format!("{raw}.expect(\"ilvm ctor\")")
                    }
                }
            }
        }
        None => {
            if !opts.disable_v06_cegar
                && !fsm.is_default_constructible
                && let Some(fb) = detect_rust_fallback_ctor(&opts.source_text, &fsm.type_name)
            {
                let args: Vec<String> = fb
                    .param_tys
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| {
                        let p = ExtractedParam {
                            name: format!("p{i}"),
                            ty: ty.clone(),
                            has_default: false,
                        };
                        rust_arg_candidates(&p, &fsm.enums, opts.disable_v06_cegar)
                            .into_iter()
                            .next()
                            .unwrap_or_else(|| "Default::default()".to_string())
                    })
                    .collect();
                let raw = format!("{}::{}({})", fsm.type_name, fb.name, args.join(", "));
                match fb.wrap {
                    RustCtorWrap::Direct => raw,
                    RustCtorWrap::Result | RustCtorWrap::Option => {
                        format!("{raw}.expect(\"ilvm ctor\")")
                    }
                }
            } else {
                format!("<{} as Default>::default()", fsm.type_name)
            }
        }
    }
}

fn rust_field_bool_expr(fld: &ExtractedField) -> Option<String> {
    let fname = &fld.source_name;
    match &fld.domain {
        ExtractedFieldDomain::Bool if fld.is_atomic_bool => {
            Some(format!("sut.{fname}.load(std::sync::atomic::Ordering::Relaxed)"))
        }
        ExtractedFieldDomain::Bool => Some(format!("sut.{fname}")),
        ExtractedFieldDomain::Presence => Some(format!("sut.{fname}.is_some()")),
        ExtractedFieldDomain::Occupancy => Some(format!("!sut.{fname}.is_empty()")),
        ExtractedFieldDomain::Enum { .. } => None,
    }
}

fn rust_field_enum_expr(fld: &ExtractedField) -> Option<String> {
    let fname = &fld.source_name;
    if let ExtractedFieldDomain::Enum {
        enum_name,
        variants,
    } = &fld.domain
    {
        let mut arms = String::new();
        for v in variants {
            let _ = write!(arms, "{enum_name}::{v} => \"{v}\", ");
        }
        Some(format!(
            "(match &sut.{fname} {{ {arms}#[allow(unreachable_patterns)] _ => \"?\" }})"
        ))
    } else {
        None
    }
}

fn rust_field_projection_expr(fld: &ExtractedField) -> String {
    let fname = &fld.source_name;
    match &fld.domain {
        ExtractedFieldDomain::Bool if fld.is_atomic_bool => {
            format!("format!(\"{{}}\", sut.{fname}.load(std::sync::atomic::Ordering::Relaxed))")
        }
        ExtractedFieldDomain::Bool => format!("format!(\"{{}}\", sut.{fname})"),
        ExtractedFieldDomain::Presence => format!("format!(\"{{}}\", sut.{fname}.is_some())"),
        ExtractedFieldDomain::Occupancy => format!("format!(\"{{}}\", !sut.{fname}.is_empty())"),
        ExtractedFieldDomain::Enum { enum_name, variants } => {
            let mut arms = String::new();
            for v in variants {
                let _ = write!(arms, "{enum_name}::{v} => \"{v}\", ");
            }
            format!("(match &sut.{fname} {{ {arms}#[allow(unreachable_patterns)] _ => \"?\" }}).to_string()")
        }
    }
}

fn rust_field_is_active_resource_expr(fld: &ExtractedField) -> Option<String> {
    if !fld.is_resource {
        return None;
    }
    let fname = &fld.source_name;
    match &fld.domain {
        ExtractedFieldDomain::Presence => Some(format!("sut.{fname}.is_some()")),
        ExtractedFieldDomain::Occupancy => Some(format!("!sut.{fname}.is_empty()")),
        ExtractedFieldDomain::Bool if fld.is_atomic_bool => {
            Some(format!("sut.{fname}.load(std::sync::atomic::Ordering::Relaxed)"))
        }
        ExtractedFieldDomain::Bool => Some(format!("sut.{fname}")),
        ExtractedFieldDomain::Enum { .. } => None,
    }
}

fn rust_emit_common_runtime(out: &mut String, fsm: &ExtractedFsm) {
    let _ = writeln!(out, "    #[derive(Debug, Clone, PartialEq, Eq)]");
    let _ = writeln!(out, "    pub struct __IlvmControlSnapshot {{");
    let _ = writeln!(out, "        pub summary: String,");
    let _ = writeln!(out, "        pub active_resources: Vec<&'static str>,");
    let _ = writeln!(out, "        pub bools: Vec<(&'static str, bool)>,");
    let _ = writeln!(out, "        pub enums: Vec<(&'static str, &'static str)>,");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    impl __IlvmControlSnapshot {{");
    let _ = writeln!(out, "        #[allow(dead_code)]");
    let _ = writeln!(out, "        pub fn get_bool(&self, k: &str) -> bool {{");
    let _ = writeln!(out, "            self.bools.iter().find(|(n, _)| *n == k).map(|(_, v)| *v).unwrap_or(false)");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        #[allow(dead_code)]");
    let _ = writeln!(out, "        pub fn get_enum(&self, k: &str) -> &'static str {{");
    let _ = writeln!(out, "            self.enums.iter().find(|(n, _)| *n == k).map(|(_, v)| *v).unwrap_or(\"\")");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "    pub fn __ilvm_project_state(sut: &{}) -> __IlvmControlSnapshot {{",
        fsm.type_name
    );
    let _ = writeln!(out, "        let mut parts: Vec<String> = Vec::new();");
    let _ = writeln!(out, "        let mut bools: Vec<(&'static str, bool)> = Vec::new();");
    let _ = writeln!(out, "        let mut enums: Vec<(&'static str, &'static str)> = Vec::new();");
    for fld in &fsm.fields {
        let proj = rust_field_projection_expr(fld);
        let _ = writeln!(
            out,
            "        parts.push(format!(\"{}={{}}\", {}));",
            fld.ilvm_name, proj
        );
        if let Some(bexpr) = rust_field_bool_expr(fld) {
            let _ = writeln!(out, "        bools.push(({:?}, {bexpr}));", fld.ilvm_name);
        } else if let Some(eexpr) = rust_field_enum_expr(fld) {
            let _ = writeln!(out, "        enums.push(({:?}, {eexpr}));", fld.ilvm_name);
        }
    }
    let _ = writeln!(out, "        let mut active_resources: Vec<&'static str> = Vec::new();");
    for fld in &fsm.fields {
        if let Some(check) = rust_field_is_active_resource_expr(fld) {
            let _ = writeln!(
                out,
                "        if {check} {{ active_resources.push(\"{}\"); }}",
                fld.source_name
            );
        }
    }
    let _ = writeln!(out, "        __IlvmControlSnapshot {{");
    let _ = writeln!(out, "            summary: parts.join(\",\"),");
    let _ = writeln!(out, "            active_resources,");
    let _ = writeln!(out, "            bools,");
    let _ = writeln!(out, "            enums,");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let has_async = fsm.flows.iter().any(|f| f.is_async);
    if has_async {
        let _ = writeln!(out, "    struct __IlvmNoopWaker;");
        let _ = writeln!(out, "    impl std::task::Wake for __IlvmNoopWaker {{");
        let _ = writeln!(out, "        fn wake(self: std::sync::Arc<Self>) {{}}");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(
            out,
            "    #[allow(dead_code)]\n    fn __ilvm_block_on<F: std::future::Future>(fut: F) -> F::Output {{"
        );
        let _ = writeln!(
            out,
            "        let waker = std::task::Waker::from(std::sync::Arc::new(__IlvmNoopWaker));"
        );
        let _ = writeln!(out, "        let mut cx = std::task::Context::from_waker(&waker);");
        let _ = writeln!(out, "        let mut fut = std::pin::pin!(fut);");
        let _ = writeln!(out, "        for _ in 0..128 {{");
        let _ = writeln!(
            out,
            "            if let std::task::Poll::Ready(v) = fut.as_mut().poll(&mut cx) {{"
        );
        let _ = writeln!(out, "                return v;");
        let _ = writeln!(out, "            }}");
        let _ = writeln!(out, "        }}");
        let _ = writeln!(
            out,
            "        panic!(\"__ilvm_block_on: future did not resolve within 128 polls\");"
        );
        let _ = writeln!(out, "    }}");
        let _ = writeln!(
            out,
            "    #[allow(dead_code)]\n    fn __ilvm_poll_once_and_cancel<F: std::future::Future>(fut: F) -> bool {{"
        );
        let _ = writeln!(
            out,
            "        let waker = std::task::Waker::from(std::sync::Arc::new(__IlvmNoopWaker));"
        );
        let _ = writeln!(out, "        let mut cx = std::task::Context::from_waker(&waker);");
        let _ = writeln!(out, "        let mut fut = std::pin::pin!(fut);");
        let _ = writeln!(
            out,
            "        matches!(fut.as_mut().poll(&mut cx), std::task::Poll::Pending)"
        );
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out);
    }

    // Concrete invariant checker mirroring `ilvm-core::graph_lint` without requiring Clone/Hash.
    let _ = writeln!(
        out,
        "    pub fn __ilvm_check_step_invariants(prev: &__IlvmControlSnapshot, curr: &__IlvmControlSnapshot, prev_torn_down: bool, is_teardown: bool, cancelled_or_err: bool) -> Option<String> {{"
    );
    let _ = writeln!(
        out,
        "        if is_teardown && !prev_torn_down && !curr.active_resources.is_empty() {{"
    );
    let _ = writeln!(
        out,
        "            return Some(format!(\"INV_TEARDOWN_CLEAN violated: teardown left resources active: {{:?}} (state: {{}})\", curr.active_resources, curr.summary));"
    );
    let _ = writeln!(out, "        }}");
    let _ = writeln!(
        out,
        "        if prev_torn_down && !is_teardown && (curr.summary != prev.summary || !curr.active_resources.is_empty()) {{"
    );
    let _ = writeln!(
        out,
        "            return Some(format!(\"TERMINAL_RESURRECTION violated: post-teardown call mutated state {{}} -> {{}} (resources: {{:?}})\", prev.summary, curr.summary, curr.active_resources));"
    );
    let _ = writeln!(out, "        }}");
    let _ = writeln!(
        out,
        "        if cancelled_or_err && !is_teardown && curr.active_resources.len() > prev.active_resources.len() {{"
    );
    let _ = writeln!(
        out,
        "            return Some(format!(\"INV_CANCEL_SAFE violated: cancelled/failed call leaked new resources {{:?}} -> {{:?}} (state: {{}})\", prev.active_resources, curr.active_resources, curr.summary));"
    );
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        None");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
}

fn rust_call_invocation(
    flow: &ExtractedFlow,
    arg_exprs: &[String],
    cancel: bool,
    disable_v06: bool,
) -> (String, bool) {
    let args = arg_exprs.join(", ");
    if flow.is_drop {
        return ("drop(sut);".to_string(), true);
    }
    if !disable_v06 && flow.source_name.contains("::") {
        // Delegated outer-wrapper method (e.g. `Outer::method` operating via Mutex<Inner>):
        // cannot be invoked directly as `sut.Outer::method(...)`; mark unobserved cleanly.
        return ("let __step_fault = true; /* wrapper-delegated method */".to_string(), false);
    }
    let call = format!("sut.{}({args})", flow.source_name);
    if flow.is_async {
        if cancel {
            (
                format!("let __step_fault = __ilvm_poll_once_and_cancel({call});"),
                flow.consumes_self,
            )
        } else if flow.returns_result {
            (
                format!("let __step_fault = __ilvm_block_on({call}).is_err();"),
                flow.consumes_self,
            )
        } else {
            (
                format!("let _ = __ilvm_block_on({call}); let __step_fault = false;"),
                flow.consumes_self,
            )
        }
    } else if flow.returns_result {
        (
            format!("let __step_fault = ({call}).is_err();"),
            flow.consumes_self,
        )
    } else {
        (
            format!("let _ = {call}; let __step_fault = false;"),
            flow.consumes_self,
        )
    }
}

fn emit_rust_repro(
    fsm: &ExtractedFsm,
    violations: &[ReproViolationPlan],
    opts: &ReproEmitOptions,
) -> String {
    let cargo_crate_import = if opts.runner == ReproRunnerKind::CargoTest {
        opts.import_specifier.as_deref().filter(|s| !s.is_empty())
    } else {
        None
    };
    let standalone = cargo_crate_import.is_none()
        && is_standalone_rust_source(&opts.source_text)
        && !opts.source_path.is_empty();
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-repro` (Tier 2.8 Zero-Intrusion Concrete CEGAR Harness)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO production edits, ZERO Clone/Hash/Eq required.",
        fsm.type_name, fsm.file, fsm.line
    );
    if let Some(crate_spec) = cargo_crate_import {
        let _ = writeln!(
            out,
            "// Cargo integration test runner: `cargo test --test ilvm_repro_{} -- --nocapture` (import: `{crate_spec}`)",
            fsm.module_name
        );
    } else if standalone {
        let _ = writeln!(
            out,
            "// Run directly: `rustc --test repro_{}.rs -o repro_bin && ./repro_bin --nocapture`",
            fsm.module_name
        );
    } else {
        let _ = writeln!(
            out,
            "// Integrate into crate tests: `#[cfg(test)] mod ilvm_repro {{ include!(\"repro_{}.rs\"); }}`",
            fsm.module_name
        );
    }
    let _ = writeln!(out, "#![allow(dead_code, unused_imports, unused_variables, unused_mut)]");
    let _ = writeln!(out);

    if let Some(crate_spec) = cargo_crate_import {
        let _ = writeln!(out, "pub mod ilvm_repro_{} {{", fsm.module_name);
        for spec_part in crate_spec.split(';') {
            let trimmed = spec_part.trim();
            if !trimmed.is_empty() {
                let _ = writeln!(out, "    use {trimmed}::*;");
            }
        }
    } else if standalone {
        let _ = writeln!(out, "mod __ilvm_sut {{");
        let _ = writeln!(out, "    include!(\"{}\");", escape_str(&opts.source_path));
        let _ = writeln!(out);
        let _ = writeln!(out, "    pub mod __ilvm_repro {{");
        let _ = writeln!(out, "        use super::*;");
    } else {
        let _ = writeln!(out, "#[cfg(test)]");
        let _ = writeln!(out, "pub mod ilvm_repro_{} {{", fsm.module_name);
        let _ = writeln!(out, "    use super::*;");
    }

    let mut body = String::new();
    rust_emit_common_runtime(&mut body, fsm);

    let trace_violations: Vec<&ReproViolationPlan> = violations
        .iter()
        .filter(|v| !v.trace.is_empty())
        .collect();

    let mut runner_calls = Vec::new();
    if trace_violations.is_empty() {
        let _ = writeln!(body, "    pub fn repro_smoke_initial_invariants_run() {{");
        let _ = writeln!(body, "        let sut = {};", rust_ctor_expr(fsm, opts));
        let _ = writeln!(body, "        let snap = __ilvm_project_state(&sut);");
        let _ = writeln!(
            body,
            "        println!(\"ILVM_CEGAR_VERDICT case=smoke verdict=OK_NO_ABSTRACT_VIOLATIONS state={{}}\", snap.summary);"
        );
        let _ = writeln!(body, "    }}");
        let _ = writeln!(body, "    #[test]");
        let _ = writeln!(body, "    pub fn repro_smoke_initial_invariants() {{ repro_smoke_initial_invariants_run(); }}");
        runner_calls.push("repro_smoke_initial_invariants_run".to_string());
    } else {
        for (idx, v) in trace_violations.iter().enumerate() {
            let calls = parse_violation_calls(fsm, &v.trace);
            let fn_name = format!("repro_{}_{}", idx + 1, sanitize_ident(&v.id));
            runner_calls.push(format!("{fn_name}_run"));
            let has_uninvocable_wrapper = !opts.disable_v06_cegar
                && calls.iter().any(|s| s.flow.source_name.contains("::"));
            let target_invs: Vec<(String, String, String)> = if opts.disable_v06_cegar {
                Vec::new()
            } else {
                resolve_violation_invariant_specs(fsm, &v.id, &v.kind)
                    .into_iter()
                    .filter_map(|(id, expr)| {
                        compile_inv_expr(&expr, fsm, Language::Rust)
                            .map(|compiled| (id, expr, compiled))
                    })
                    .collect()
            };
            let is_user_inv_case = !opts.disable_v06_cegar
                && is_user_or_fault_invariant_case(fsm, &v.id, &v.kind);
            let cancel_safe_fld = if opts.disable_v06_cegar {
                None
            } else {
                resolve_cancel_safe_field(fsm, &v.id)
            };

            let _ = writeln!(
                body,
                "    /// Abstract violation: [{} | {}] {} — {}",
                v.kind, v.confidence, v.id, v.message
            );
            let _ = writeln!(body, "    pub fn {fn_name}_verdict() -> (&'static str, String) {{");
            if has_uninvocable_wrapper {
                let _ = writeln!(
                    body,
                    "        return (\"UNOBSERVED\", \"trace invokes wrapper-delegated method requiring outer owner\".to_string());"
                );
                let _ = writeln!(body, "    }}");
                let _ = writeln!(body);
                let _ = writeln!(body, "    pub fn {fn_name}_run() {{");
                let _ = writeln!(body, "        let (verdict, detail) = {fn_name}_verdict();");
                let _ = writeln!(
                    body,
                    "        println!(\"ILVM_CEGAR_VERDICT case={} kind={} confidence={} verdict={{verdict}} detail={{detail}}\");",
                    escape_str(&v.id),
                    escape_str(&v.kind),
                    escape_str(&v.confidence)
                );
                let _ = writeln!(body, "    }}");
                let _ = writeln!(body);
                let _ = writeln!(body, "    #[test]");
                let _ = writeln!(body, "    pub fn {fn_name}() {{ {fn_name}_run(); }}");
                let _ = writeln!(body);
                continue;
            }
            if !opts.disable_v06_cegar && !calls.is_empty() {
                let _ = writeln!(
                    body,
                    "        let mut __matched_step = [false; {}];",
                    calls.len()
                );
            }
            // Try up to 4 argument-variant combinations so SYMBOLIC external guards are exercised concretely.
            let _ = writeln!(body, "        for __variant in 0usize..4usize {{");
            let _ = writeln!(body, "            let mut sut = {};", rust_ctor_expr(fsm, opts));
            let _ = writeln!(body, "            let mut __prev = __ilvm_project_state(&sut);");
            let _ = writeln!(body, "            let mut __torn_down = false;");
            if !target_invs.is_empty() {
                let _ = writeln!(body, "            {{");
                let _ = writeln!(body, "                let curr = &__prev;");
                let _ = writeln!(body, "                let __torn_down_now = false;");
                for (inv_id, inv_expr, compiled) in &target_invs {
                    let _ = writeln!(body, "                if !({compiled}) {{");
                    let _ = writeln!(
                        body,
                        "                    return (\"CONFIRMED_REAL_BUG\", format!(\"init violates {}: {} (state: {{}})\", curr.summary));",
                        escape_str(inv_id),
                        escape_str(inv_expr)
                    );
                    let _ = writeln!(body, "                }}");
                }
                let _ = writeln!(body, "            }}");
            }
            let mut moved = false;
            for (sidx, step) in calls.iter().enumerate() {
                if moved {
                    break;
                }
                let arg_exprs: Vec<String> = step
                    .flow
                    .params
                    .iter()
                    .map(|p| {
                        let cands = rust_arg_candidates(p, &fsm.enums, opts.disable_v06_cegar);
                        if cands.len() <= 1 {
                            cands
                                .into_iter()
                                .next()
                                .unwrap_or_else(|| "Default::default()".to_string())
                        } else {
                            let mut arms = String::new();
                            for (ci, expr) in cands.iter().enumerate() {
                                let _ = write!(arms, "{ci} => {expr}, ");
                            }
                            format!(
                                "(match __variant % {} {{ {arms}_ => unreachable!() }})",
                                cands.len()
                            )
                        }
                    })
                    .collect();
                let (invoc, consumes) = rust_call_invocation(
                    step.flow,
                    &arg_exprs,
                    step.wants_cancel(),
                    opts.disable_v06_cegar,
                );
                let _ = writeln!(
                    body,
                    "            // Step {}: `{}` (abstract hint: `{}` | want_cancel={} want_err={})",
                    sidx + 1,
                    step.flow.source_name,
                    escape_str(&step.ext_arg_hint),
                    step.wants_cancel(),
                    step.wants_error()
                );
                let _ = writeln!(body, "            let __panic_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {{");
                let _ = writeln!(body, "                {invoc}");
                if consumes {
                    let _ = writeln!(body, "                false");
                } else {
                    let _ = writeln!(body, "                __step_fault");
                }
                let _ = writeln!(body, "            }}));");
                let _ = writeln!(body, "            let __step_fault = match __panic_res {{");
                let _ = writeln!(body, "                Ok(f) => f,");
                let _ = writeln!(body, "                Err(_) => return (\"CONFIRMED_REAL_BUG\", format!(\"step {} `{}` panicked in real execution\")),", sidx + 1, step.flow.source_name);
                let _ = writeln!(body, "            }};");
                if consumes {
                    moved = true;
                } else {
                    let _ = writeln!(body, "            let __curr = __ilvm_project_state(&sut);");
                    if !opts.disable_v06_cegar
                        && let Some(match_expr) = compile_expected_state_match_expr(
                            &step.expected_state_summary,
                            fsm,
                            Language::Rust,
                        )
                    {
                        let _ = writeln!(
                            body,
                            "            if {match_expr} {{ __matched_step[{sidx}] = true; }}"
                        );
                    }
                    if is_user_inv_case {
                        let _ = writeln!(body, "            {{");
                        let _ = writeln!(body, "                let curr = &__curr;");
                        let _ = writeln!(
                            body,
                            "                let __torn_down_now = __torn_down || {};",
                            step.flow.is_teardown
                        );
                        for (inv_id, inv_expr, compiled) in &target_invs {
                            let _ = writeln!(body, "                if !({compiled}) {{");
                            let _ = writeln!(
                                body,
                                "                    return (\"CONFIRMED_REAL_BUG\", format!(\"step {} `{}`: {} violated: {} (state: {{}})\", curr.summary));",
                                sidx + 1,
                                escape_str(&step.flow.source_name),
                                escape_str(inv_id),
                                escape_str(inv_expr)
                            );
                            let _ = writeln!(body, "                }}");
                        }
                        let _ = writeln!(body, "            }}");
                    } else {
                        let _ = writeln!(
                            body,
                            "            if let Some(__err) = __ilvm_check_step_invariants(&__prev, &__curr, __torn_down, {}, __step_fault) {{",
                            step.flow.is_teardown
                        );
                        if !opts.disable_v06_cegar
                            && let Some(req) = target_builtin_prefix(&v.id)
                        {
                            let _ = writeln!(body, "                if __err.starts_with({req:?}) {{");
                            let _ = writeln!(
                                body,
                                "                    return (\"CONFIRMED_REAL_BUG\", format!(\"step {} `{}`: {{__err}}\"));",
                                sidx + 1,
                                step.flow.source_name
                            );
                            let _ = writeln!(body, "                }}");
                        } else {
                            let _ = writeln!(
                                body,
                                "                return (\"CONFIRMED_REAL_BUG\", format!(\"step {} `{}`: {{__err}}\"));",
                                sidx + 1,
                                step.flow.source_name
                            );
                        }
                        let _ = writeln!(body, "            }}");
                        if let Some(cf) = cancel_safe_fld {
                            let _ = writeln!(
                                body,
                                "            if __step_fault && !{} && !__prev.get_bool({:?}) && __curr.get_bool({:?}) {{",
                                step.flow.is_teardown, cf.ilvm_name, cf.ilvm_name
                            );
                            let _ = writeln!(
                                body,
                                "                return (\"CONFIRMED_REAL_BUG\", format!(\"step {} `{}`: {} violated: field `{}` remained set after fault/cancel (state: {{}})\", __curr.summary));",
                                sidx + 1,
                                escape_str(&step.flow.source_name),
                                escape_str(&v.id),
                                escape_str(&cf.ilvm_name)
                            );
                            let _ = writeln!(body, "            }}");
                        }
                    }
                    if step.flow.is_teardown {
                        let _ = writeln!(body, "            __torn_down = true;");
                    }
                    let _ = writeln!(body, "            __prev = __curr;");
                }
            }
            let _ = writeln!(body, "        }}");
            if !opts.disable_v06_cegar && !calls.is_empty() {
                let mut sym_checks = String::new();
                for (sidx, step) in calls.iter().enumerate() {
                    if !step.flow.ext_params.is_empty() {
                        let _ = writeln!(
                            sym_checks,
                            "        if !__matched_step[{sidx}] {{ return (\"SPURIOUS_ABSTRACT_PATH\", \"All concrete variants satisfied invariants (refuted_step={} flow={})\".to_string()); }}",
                            sidx + 1,
                            escape_str(&step.flow.ilvm_name)
                        );
                    }
                }
                body.push_str(&sym_checks);
            }
            let _ = writeln!(
                body,
                "        (\"SPURIOUS_ABSTRACT_PATH\", \"All concrete variants satisfied invariants (data-plane guard blocked abstract path)\".to_string())"
            );
            let _ = writeln!(body, "    }}");
            let _ = writeln!(body);
            let _ = writeln!(body, "    pub fn {fn_name}_run() {{");
            let _ = writeln!(body, "        let (verdict, detail) = {fn_name}_verdict();");
            let _ = writeln!(
                body,
                "        println!(\"ILVM_CEGAR_VERDICT case={} kind={} confidence={} verdict={{verdict}} detail={{detail}}\");",
                escape_str(&v.id),
                escape_str(&v.kind),
                escape_str(&v.confidence)
            );
            let _ = writeln!(body, "    }}");
            let _ = writeln!(body);
            let _ = writeln!(body, "    #[test]");
            let _ = writeln!(body, "    pub fn {fn_name}() {{ {fn_name}_run(); }}");
            let _ = writeln!(body);
        }
    }

    if standalone {
        for line in body.lines() {
            if line.is_empty() {
                out.push('\n');
            } else {
                let _ = writeln!(out, "    {line}");
            }
        }
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "}}");
        let _ = writeln!(out);
        let _ = writeln!(out, "#[cfg(not(test))]");
        let _ = writeln!(out, "fn main() {{");
        for call in &runner_calls {
            let _ = writeln!(out, "    __ilvm_sut::__ilvm_repro::{call}();");
        }
        let _ = writeln!(out, "}}");
    } else {
        out.push_str(&body);
        let _ = writeln!(out, "}}");
    }

    out
}

fn emit_rust_replay(fsm: &ExtractedFsm, opts: &ReproEmitOptions) -> String {
    let standalone = is_standalone_rust_source(&opts.source_text) && !opts.source_path.is_empty();
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-replay` (Tier 2.8 Zero-Clone Stateless Replay + Seeded DST)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO Clone/Hash/Eq, ZERO impl Model, ZERO production edits.",
        fsm.type_name, fsm.file, fsm.line
    );
    if standalone {
        let _ = writeln!(
            out,
            "// Run directly: `rustc replay_{}.rs -o replay_bin && ./replay_bin`",
            fsm.module_name
        );
    }
    let _ = writeln!(out, "#![allow(dead_code, unused_imports, unused_variables, unused_mut)]");
    let _ = writeln!(out);

    if standalone {
        let _ = writeln!(out, "mod __ilvm_sut {{");
        let _ = writeln!(out, "    include!(\"{}\");", escape_str(&opts.source_path));
        let _ = writeln!(out);
        let _ = writeln!(out, "    pub mod __ilvm_replay {{");
        let _ = writeln!(out, "        use super::*;");
    } else {
        let _ = writeln!(out, "#[cfg(test)]");
        let _ = writeln!(out, "pub mod ilvm_replay_{} {{", fsm.module_name);
        let _ = writeln!(out, "    use super::*;");
    }

    let mut body = String::new();
    let _ = writeln!(body, "    use std::collections::{{BTreeMap, BTreeSet, VecDeque}};");
    let _ = writeln!(body);
    rust_emit_common_runtime(&mut body, fsm);

    // Build concrete action catalog (excluding consuming/drop flows from intermediate steps,
    // keeping drop/consuming flows as terminal actions).
    struct RustActionSpec {
        label: String,
        is_teardown: bool,
        consumes: bool,
        code: String,
    }
    let mut actions: Vec<RustActionSpec> = Vec::new();
    for fl in &fsm.flows {
        if fl.is_drop {
            continue;
        }
        // Build up to 3 concrete parameter tuples per method to keep branching compact yet data-rich.
        let max_variants = fl
            .params
            .iter()
            .map(|p| rust_arg_candidates(p, &fsm.enums, opts.disable_v06_cegar).len())
            .max()
            .unwrap_or(1)
            .min(3);
        for vidx in 0..max_variants {
            let arg_exprs: Vec<String> = fl
                .params
                .iter()
                .map(|p| {
                    let cands = rust_arg_candidates(p, &fsm.enums, opts.disable_v06_cegar);
                    cands[vidx % cands.len()].clone()
                })
                .collect();
            let (code, consumes) =
                rust_call_invocation(fl, &arg_exprs, false, opts.disable_v06_cegar);
            let label = if arg_exprs.is_empty() {
                format!("{}()", fl.source_name)
            } else {
                format!("{}({})", fl.source_name, arg_exprs.join(", "))
            };
            actions.push(RustActionSpec {
                label,
                is_teardown: fl.is_teardown,
                consumes,
                code,
            });
            if fl.is_async && vidx == 0 {
                let (cancel_code, c_consumes) =
                    rust_call_invocation(fl, &arg_exprs, true, opts.disable_v06_cegar);
                actions.push(RustActionSpec {
                    label: format!("{}({}) [CANCEL@await]", fl.source_name, arg_exprs.join(", ")),
                    is_teardown: fl.is_teardown,
                    consumes: c_consumes,
                    code: cancel_code,
                });
            }
        }
    }

    let action_count = actions.len();
    let _ = writeln!(body, "    const ACTION_COUNT: usize = {action_count};");
    let _ = writeln!(body, "    fn action_label(id: usize) -> &'static str {{");
    let _ = writeln!(body, "        match id {{");
    for (idx, a) in actions.iter().enumerate() {
        let _ = writeln!(body, "            {idx} => \"{}\",", escape_str(&a.label));
    }
    let _ = writeln!(body, "            _ => \"?\",");
    let _ = writeln!(body, "        }}");
    let _ = writeln!(body, "    }}");
    let _ = writeln!(body);
    let _ = writeln!(body, "    #[derive(Debug)]");
    let _ = writeln!(body, "    pub struct ReplayReport {{");
    let _ = writeln!(body, "        pub runs: usize,");
    let _ = writeln!(body, "        pub steps_executed: usize,");
    let _ = writeln!(body, "        pub discovered_states: BTreeSet<String>,");
    let _ = writeln!(body, "        pub violation: Option<(Vec<String>, String)>,");
    let _ = writeln!(body, "    }}");
    let _ = writeln!(body);

    // Stateless prefix executor: creates a fresh real instance and runs the sequence!
    let _ = writeln!(
        body,
        "    fn execute_prefix(seq: &[usize]) -> Result<(String, usize), (Vec<String>, String)> {{"
    );
    let _ = writeln!(body, "        let mut sut = {};", rust_ctor_expr(fsm, opts));
    let _ = writeln!(body, "        let mut prev = __ilvm_project_state(&sut);");
    let _ = writeln!(body, "        let mut torn_down = false;");
    let _ = writeln!(body, "        let mut trace: Vec<String> = vec![format!(\"Init => {{}}\", prev.summary)];");
    let _ = writeln!(body, "        let mut steps = 0usize;");
    let _ = writeln!(body, "        for &act in seq {{");
    let _ = writeln!(body, "            steps += 1;");
    let _ = writeln!(body, "            let label = action_label(act);");
    let _ = writeln!(
        body,
        "            let step_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| match act {{"
    );
    for (idx, a) in actions.iter().enumerate() {
        let _ = writeln!(body, "                {idx} => {{");
        if a.consumes {
            let _ = writeln!(body, "                    ({}, true, false)", a.is_teardown);
        } else {
            let _ = writeln!(body, "                    {}", a.code);
            let _ = writeln!(body, "                    ({}, false, __step_fault)", a.is_teardown);
        }
        let _ = writeln!(body, "                }}");
    }
    let _ = writeln!(body, "                _ => (false, false, false),");
    let _ = writeln!(body, "            }}));");
    let _ = writeln!(body, "            let (is_teardown, consumed, step_fault) = match step_res {{");
    let _ = writeln!(body, "                Ok(tuple) => tuple,");
    let _ = writeln!(body, "                Err(_) => {{");
    let _ = writeln!(body, "                    trace.push(format!(\"{{label}} => PANIC\"));");
    let _ = writeln!(body, "                    return Err((trace, format!(\"CONCRETE_PANIC during `{{label}}`\")));");
    let _ = writeln!(body, "                }}");
    let _ = writeln!(body, "            }};");
    let _ = writeln!(body, "            if consumed {{ break; }}");
    let _ = writeln!(body, "            let curr = __ilvm_project_state(&sut);");
    let _ = writeln!(body, "            trace.push(format!(\"{{label}} => {{}}\", curr.summary));");
    let _ = writeln!(
        body,
        "            if let Some(err) = __ilvm_check_step_invariants(&prev, &curr, torn_down, is_teardown, step_fault) {{"
    );
    let _ = writeln!(body, "                return Err((trace, err));");
    let _ = writeln!(body, "            }}");
    let _ = writeln!(body, "            if is_teardown {{ torn_down = true; }}");
    let _ = writeln!(body, "            prev = curr;");
    let _ = writeln!(body, "        }}");
    let _ = writeln!(body, "        Ok((prev.summary, steps))");
    let _ = writeln!(body, "    }}");
    let _ = writeln!(body);

    // Deterministic SplitMix64 PRNG + Phase A (coverage-guided BFS) + Phase B (seeded DST)
    let _ = writeln!(body, "    fn next_u64(state: &mut u64) -> u64 {{");
    let _ = writeln!(body, "        *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);");
    let _ = writeln!(body, "        let mut z = *state;");
    let _ = writeln!(body, "        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);");
    let _ = writeln!(body, "        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);");
    let _ = writeln!(body, "        z ^ (z >> 31)");
    let _ = writeln!(body, "    }}");
    let _ = writeln!(body);

    let _ = writeln!(body, "    pub fn run_stateless_replay() -> ReplayReport {{");
    let _ = writeln!(body, "        let mut runs = 0usize;");
    let _ = writeln!(body, "        let mut steps_executed = 0usize;");
    let _ = writeln!(body, "        let mut discovered: BTreeSet<String> = BTreeSet::new();");
    let _ = writeln!(body, "        let mut state_visits: BTreeMap<String, usize> = BTreeMap::new();");
    let _ = writeln!(body, "        if ACTION_COUNT == 0 {{");
    let _ = writeln!(
        body,
        "            return ReplayReport {{ runs: 0, steps_executed: 0, discovered_states: discovered, violation: None }};"
    );
    let _ = writeln!(body, "        }}");
    let _ = writeln!(body, "        // Phase A: Coverage-Guided Stateless Prefix BFS (no Clone/Hash on SUT)");
    let _ = writeln!(body, "        let mut queue: VecDeque<Vec<usize>> = VecDeque::new();");
    let _ = writeln!(body, "        queue.push_back(Vec::new());");
    let _ = writeln!(body, "        while let Some(prefix) = queue.pop_front() {{");
    let _ = writeln!(body, "            if runs >= {} {{ break; }}", opts.replay_max_runs);
    let _ = writeln!(body, "            runs += 1;");
    let _ = writeln!(body, "            match execute_prefix(&prefix) {{");
    let _ = writeln!(body, "                Err((trace, msg)) => {{");
    let _ = writeln!(
        body,
        "                    return ReplayReport {{ runs, steps_executed, discovered_states: discovered, violation: Some((trace, msg)) }};"
    );
    let _ = writeln!(body, "                }}");
    let _ = writeln!(body, "                Ok((fp, st)) => {{");
    let _ = writeln!(body, "                    steps_executed += st;");
    let _ = writeln!(body, "                    discovered.insert(fp.clone());");
    let _ = writeln!(body, "                    let visits = state_visits.entry(fp).or_insert(0);");
    let _ = writeln!(body, "                    *visits += 1;");
    let _ = writeln!(
        body,
        "                    // Allow up to 6 same-control-state extensions so data-plane counters/thresholds are explored."
    );
    let _ = writeln!(
        body,
        "                    if prefix.len() < {} && *visits <= 6 {{",
        opts.replay_max_depth
    );
    let _ = writeln!(body, "                        for act in 0..ACTION_COUNT {{");
    let _ = writeln!(body, "                            let mut next = prefix.clone();");
    let _ = writeln!(body, "                            next.push(act);");
    let _ = writeln!(body, "                            queue.push_back(next);");
    let _ = writeln!(body, "                        }}");
    let _ = writeln!(body, "                    }}");
    let _ = writeln!(body, "                }}");
    let _ = writeln!(body, "            }}");
    let _ = writeln!(body, "        }}");
    let _ = writeln!(body, "        // Phase B: Seeded Deterministic Simulation Testing (DST)");
    let _ = writeln!(body, "        let mut rng: u64 = {};", opts.replay_seed);
    let _ = writeln!(body, "        for _ in 0..{} {{", opts.replay_dst_trials);
    let _ = writeln!(body, "            let mut seq = Vec::with_capacity({});", opts.replay_dst_steps);
    let _ = writeln!(body, "            for _ in 0..{} {{", opts.replay_dst_steps);
    let _ = writeln!(body, "                seq.push((next_u64(&mut rng) as usize) % ACTION_COUNT);");
    let _ = writeln!(body, "            }}");
    let _ = writeln!(body, "            runs += 1;");
    let _ = writeln!(body, "            match execute_prefix(&seq) {{");
    let _ = writeln!(body, "                Err((trace, msg)) => {{");
    let _ = writeln!(
        body,
        "                    return ReplayReport {{ runs, steps_executed, discovered_states: discovered, violation: Some((trace, msg)) }};"
    );
    let _ = writeln!(body, "                }}");
    let _ = writeln!(body, "                Ok((fp, st)) => {{");
    let _ = writeln!(body, "                    steps_executed += st;");
    let _ = writeln!(body, "                    discovered.insert(fp);");
    let _ = writeln!(body, "                }}");
    let _ = writeln!(body, "            }}");
    let _ = writeln!(body, "        }}");
    let _ = writeln!(
        body,
        "        ReplayReport {{ runs, steps_executed, discovered_states: discovered, violation: None }}"
    );
    let _ = writeln!(body, "    }}");
    let _ = writeln!(body);
    let _ = writeln!(body, "    pub fn replay_guided_dst_run() {{");
    let _ = writeln!(body, "        let rep = run_stateless_replay();");
    let _ = writeln!(body, "        if let Some((trace, msg)) = rep.violation {{");
    let _ = writeln!(
        body,
        "            println!(\"ILVM_REPLAY_VERDICT status=VIOLATION runs={{}} states={{}} msg={{msg}}\", rep.runs, rep.discovered_states.len());"
    );
    let _ = writeln!(body, "            for (i, t) in trace.iter().enumerate() {{");
    let _ = writeln!(body, "                println!(\"  {{i}}. {{t}}\");");
    let _ = writeln!(body, "            }}");
    let _ = writeln!(body, "            println!(\"ILVM_REPLAY_JSONL {{{{\\\"event\\\":\\\"start\\\",\\\"module\\\":\\\"{}\\\",\\\"steps\\\":{{}}}}}}\", trace.len());", escape_str(&fsm.module_name));
    let _ = writeln!(body, "        }} else {{");
    let _ = writeln!(
        body,
        "            println!(\"ILVM_REPLAY_VERDICT status=OK runs={{}} steps={{}} states={{}}\", rep.runs, rep.steps_executed, rep.discovered_states.len());"
    );
    let _ = writeln!(body, "        }}");
    let _ = writeln!(body, "    }}");
    let _ = writeln!(body);
    let _ = writeln!(body, "    #[test]");
    let _ = writeln!(body, "    pub fn replay_guided_dst_check() {{ replay_guided_dst_run(); }}");

    if standalone {
        for line in body.lines() {
            if line.is_empty() {
                out.push('\n');
            } else {
                let _ = writeln!(out, "    {line}");
            }
        }
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out, "}}");
        let _ = writeln!(out);
        let _ = writeln!(out, "#[cfg(not(test))]");
        let _ = writeln!(out, "fn main() {{");
        let _ = writeln!(out, "    __ilvm_sut::__ilvm_replay::replay_guided_dst_run();");
        let _ = writeln!(out, "}}");
    } else {
        out.push_str(&body);
        let _ = writeln!(out, "}}");
    }

    out
}

// ---------------------------------------------------------------------------
// TypeScript / JavaScript (.mjs) Concrete Repro & Stateless Replay Emitters
// ---------------------------------------------------------------------------

fn split_top_level_ts_fields(inner: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth_brace = 0usize;
    let mut depth_paren = 0usize;
    let mut depth_angle = 0usize;
    let mut depth_bracket = 0usize;
    let mut start = 0usize;
    for (idx, ch) in inner.char_indices() {
        match ch {
            '{' => depth_brace += 1,
            '}' => depth_brace = depth_brace.saturating_sub(1),
            '(' => depth_paren += 1,
            ')' => depth_paren = depth_paren.saturating_sub(1),
            '<' => depth_angle += 1,
            '>' => depth_angle = depth_angle.saturating_sub(1),
            '[' => depth_bracket += 1,
            ']' => depth_bracket = depth_bracket.saturating_sub(1),
            ';' | ','
                if depth_brace == 0
                    && depth_paren == 0
                    && depth_angle == 0
                    && depth_bracket == 0 =>
            {
                let seg = inner[start..idx].trim();
                if !seg.is_empty() {
                    parts.push(seg);
                }
                start = idx + ch.len_utf8();
            }
            _ => {}
        }
    }
    let tail = inner[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn synthesize_js_value_for_type(raw_ty: &str, depth: usize) -> String {
    let trimmed = raw_ty.trim();
    let lower = trimmed.to_ascii_lowercase();
    if lower.contains("=>") {
        if lower.contains("promise") {
            return "async () => ({})".to_string();
        }
        return "() => ({})".to_string();
    }
    if trimmed.starts_with('{') && trimmed.ends_with('}') && depth < 2 {
        return synthesize_js_object_literal(trimmed, depth + 1);
    }
    // String-literal union: pick the first literal
    if let Some(first_union) = trimmed.split('|').next().map(str::trim)
        && ((first_union.starts_with('"') && first_union.ends_with('"'))
            || (first_union.starts_with('\'') && first_union.ends_with('\'')))
    {
        return first_union.to_string();
    }
    if lower == "boolean" || lower.starts_with("boolean |") {
        "false".to_string()
    } else if lower == "number" || lower.starts_with("number |") {
        "1".to_string()
    } else if lower == "string" || lower.starts_with("string |") {
        "\"ilvm\"".to_string()
    } else if lower.contains("uint8array") || lower.contains("buffer") {
        "new Uint8Array(0)".to_string()
    } else if lower.ends_with("[]")
        || lower.starts_with("array<")
        || lower.starts_with("readonlyarray<")
        || lower.starts_with("readonly ")
            && lower.ends_with("[]")
    {
        "[]".to_string()
    } else if lower.starts_with("map<") || lower == "map" {
        "new Map()".to_string()
    } else if lower.starts_with("set<") || lower == "set" {
        "new Set()".to_string()
    } else if lower.starts_with("promise<") {
        "Promise.resolve({})".to_string()
    } else {
        "{}".to_string()
    }
}

fn synthesize_js_object_literal(schema: &str, depth: usize) -> String {
    let inner = schema
        .trim()
        .strip_prefix('{')
        .and_then(|s| s.strip_suffix('}'))
        .unwrap_or("")
        .trim();
    if inner.is_empty() {
        return "{}".to_string();
    }
    let mut entries = Vec::new();
    for field in split_top_level_ts_fields(inner) {
        let Some((raw_key, raw_ty)) = field.split_once(':') else {
            continue;
        };
        let key = raw_key
            .trim()
            .trim_start_matches("readonly ")
            .trim();
        if key.is_empty() || key.starts_with('[') || key.ends_with('?') {
            continue;
        }
        let val = synthesize_js_value_for_type(raw_ty, depth);
        entries.push(format!("{key}: {val}"));
        if entries.len() >= 12 {
            break;
        }
    }
    if entries.is_empty() {
        "{}".to_string()
    } else {
        format!("{{ {} }}", entries.join(", "))
    }
}

fn js_arg_candidates(param: &ExtractedParam) -> Vec<String> {
    if param.has_default {
        return vec!["undefined".to_string()];
    }
    let raw_ty = param.ty.trim();
    if raw_ty.starts_with('{') && raw_ty.ends_with('}') {
        let lit = synthesize_js_object_literal(raw_ty, 0);
        if lit == "{}" {
            return vec!["{}".to_string()];
        }
        return vec![lit, "{}".to_string()];
    }
    let ty = raw_ty.to_ascii_lowercase();
    if ty == "boolean" {
        vec!["false".to_string(), "true".to_string()]
    } else if ty == "number" {
        vec!["0".to_string(), "1".to_string(), "-1".to_string()]
    } else if ty == "string" {
        vec!["\"\"".to_string(), "\"ilvm\"".to_string()]
    } else if ty.contains("=>") {
        if ty.contains("promise") {
            vec!["async () => ({})".to_string()]
        } else {
            vec!["() => ({})".to_string()]
        }
    } else if ty.contains("uint8array") || ty.contains("buffer") {
        vec!["new Uint8Array(0)".to_string(), "new Uint8Array([1])".to_string()]
    } else if ty.ends_with("[]") || ty.starts_with("array") {
        vec!["[]".to_string()]
    } else if ty.starts_with("map") {
        vec!["new Map()".to_string()]
    } else if ty.starts_with("set") {
        vec!["new Set()".to_string()]
    } else if !matches!(ty.as_str(), "" | "any" | "unknown" | "undefined" | "void" | "null") {
        vec!["{}".to_string(), "undefined".to_string()]
    } else {
        vec!["undefined".to_string(), "{}".to_string()]
    }
}

fn js_prop_read_expr(source_name: &str) -> String {
    if source_name.starts_with('#') {
        "undefined /* ES private field */".to_string()
    } else {
        format!("sut[\"{}\"]", escape_str(source_name))
    }
}

fn js_emit_common_runtime(out: &mut String, fsm: &ExtractedFsm, opts: &ReproEmitOptions) {
    let _ = writeln!(out, "import {{ pathToFileURL }} from 'node:url';");
    let _ = writeln!(out, "import path from 'node:path';");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "const TARGET_PATH = \"{}\";",
        escape_str(&opts.source_path)
    );
    let _ = writeln!(out, "const mod = await import(pathToFileURL(path.resolve(TARGET_PATH)).href);");
    let _ = writeln!(
        out,
        "const TargetClass = mod[\"{}\"] ?? mod.default;",
        escape_str(&fsm.type_name)
    );
    let _ = writeln!(out, "if (!TargetClass) {{");
    let _ = writeln!(
        out,
        "  throw new Error('ilvm concrete harness: could not load exported class `{}` from ' + TARGET_PATH);",
        escape_str(&fsm.type_name)
    );
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let is_factory = fsm.ctor_name.as_deref() == Some("ts_factory");
    let abs_methods = if opts.disable_v06_cegar || is_factory {
        None
    } else {
        detect_ts_abstract_methods(&opts.source_text, &fsm.type_name)
    };
    let ctor_ident = if let Some(ref methods) = abs_methods {
        let _ = writeln!(out, "class __IlvmConcreteTarget extends TargetClass {{");
        for m in methods {
            let _ = writeln!(out, "  {m}() {{ return undefined; }}");
        }
        let _ = writeln!(out, "}}");
        "__IlvmConcreteTarget"
    } else {
        "TargetClass"
    };
    if !opts.disable_v06_cegar {
        let _ = writeln!(out, "function __ilvmDiStub() {{");
        let _ = writeln!(out, "  const fn = function() {{ return __ilvmDiStub(); }};");
        let _ = writeln!(out, "  return new Proxy(fn, {{");
        let _ = writeln!(out, "    get(_t, prop) {{");
        let _ = writeln!(out, "      if (prop === 'then' || prop === 'catch' || prop === 'finally' || typeof prop === 'symbol') return undefined;");
        let _ = writeln!(out, "      if (prop === 'length' || prop === 'size') return 0;");
        let _ = writeln!(out, "      if (prop === 'toString') return () => '[ilvm-di-stub]';");
        let _ = writeln!(out, "      if (prop === 'valueOf') return () => 0;");
        let _ = writeln!(out, "      return __ilvmDiStub();");
        let _ = writeln!(out, "    }},");
        let _ = writeln!(out, "  }});");
        let _ = writeln!(out, "}}");
        let _ = writeln!(out, "async function __ilvmAwaitBounded(val, ms = 250) {{");
        let _ = writeln!(out, "  if (!val || typeof val.then !== 'function') return val;");
        let _ = writeln!(out, "  let tid;");
        let _ = writeln!(out, "  const timer = new Promise((_, rej) => {{");
        let _ = writeln!(out, "    tid = setTimeout(() => rej(new Error('ILVM_STEP_TIMEOUT')), ms);");
        let _ = writeln!(out, "    if (tid && typeof tid.unref === 'function') tid.unref();");
        let _ = writeln!(out, "  }});");
        let _ = writeln!(out, "  try {{ return await Promise.race([val, timer]); }} finally {{ clearTimeout(tid); }}");
        let _ = writeln!(out, "}}");
    }
    let _ = writeln!(out);

    let ctor_args: Vec<String> = fsm
        .ctor_params
        .iter()
        .map(|p| {
            js_arg_candidates(p)
                .into_iter()
                .next()
                .unwrap_or_else(|| "undefined".to_string())
        })
        .collect();
    let ctor_di_args: Vec<String> = fsm
        .ctor_params
        .iter()
        .map(|p| {
            let first = js_arg_candidates(p)
                .into_iter()
                .next()
                .unwrap_or_else(|| "undefined".to_string());
            if first == "{}" || first == "undefined" {
                "__ilvmDiStub()".to_string()
            } else {
                first
            }
        })
        .collect();
    let _ = writeln!(out, "function makeSut() {{");
    if is_factory {
        if opts.disable_v06_cegar {
            let _ = writeln!(out, "  return {ctor_ident}({});", ctor_args.join(", "));
        } else {
            let _ = writeln!(out, "  try {{ return {ctor_ident}({}); }} catch (_e) {{", ctor_args.join(", "));
            let _ = writeln!(out, "    if (_e instanceof TypeError) return {ctor_ident}({});", ctor_di_args.join(", "));
            let _ = writeln!(out, "    throw _e;");
            let _ = writeln!(out, "  }}");
        }
    } else if opts.disable_v06_cegar {
        let _ = writeln!(out, "  return new {ctor_ident}({});", ctor_args.join(", "));
    } else {
        let _ = writeln!(out, "  try {{ return new {ctor_ident}({}); }} catch (_e) {{", ctor_args.join(", "));
        let _ = writeln!(out, "    if (_e instanceof TypeError) return new {ctor_ident}({});", ctor_di_args.join(", "));
        let _ = writeln!(out, "    throw _e;");
        let _ = writeln!(out, "  }}");
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "function projectState(sut) {{");
    let _ = writeln!(out, "  const parts = [];");
    let _ = writeln!(out, "  const activeResources = [];");
    let _ = writeln!(out, "  const fields = {{}};");
    for fld in &fsm.fields {
        let read = js_prop_read_expr(&fld.source_name);
        match &fld.domain {
            ExtractedFieldDomain::Bool => {
                let _ = writeln!(
                    out,
                    "  {{ const v = Boolean({read}); fields[{:?}] = v; parts.push(\"{}=\" + v); }}",
                    fld.ilvm_name, fld.ilvm_name
                );
            }
            ExtractedFieldDomain::Presence => {
                let _ = writeln!(
                    out,
                    "  {{ const __raw = {read}; const v = __raw != null; fields[{:?}] = v; parts.push(\"{}=\" + v);",
                    fld.ilvm_name, fld.ilvm_name
                );
                if fld.is_resource {
                    if opts.disable_v06_cegar {
                        let _ = writeln!(out, "     if (v) activeResources.push(\"{}\");", escape_str(&fld.source_name));
                    } else {
                        let _ = writeln!(
                            out,
                            "     const __act = v && (__raw instanceof Map || __raw instanceof Set ? __raw.size > 0 : (Array.isArray(__raw) ? __raw.length > 0 : true)); if (__act) activeResources.push(\"{}\");",
                            escape_str(&fld.source_name)
                        );
                    }
                }
                let _ = writeln!(out, "  }}");
            }
            ExtractedFieldDomain::Occupancy => {
                let _ = writeln!(
                    out,
                    "  {{ const raw = {read}; const v = raw != null && ((typeof raw.size === 'number' ? raw.size : (typeof raw.length === 'number' ? raw.length : Object.keys(raw).length)) > 0); fields[{:?}] = v; parts.push(\"{}=\" + v);",
                    fld.ilvm_name, fld.ilvm_name
                );
                if fld.is_resource {
                    let _ = writeln!(out, "     if (v) activeResources.push(\"{}\");", escape_str(&fld.source_name));
                }
                let _ = writeln!(out, "  }}");
            }
            ExtractedFieldDomain::Enum { variants, .. } => {
                let vlist: Vec<String> = variants.iter().map(|v| format!("{v:?}")).collect();
                let _ = writeln!(
                    out,
                    "  {{ const raw = {read}; const __vars = [{}]; const v = (typeof raw === 'number' && raw >= 0 && raw < __vars.length) ? __vars[raw] : String(raw); fields[{:?}] = v; parts.push(\"{}=\" + v); }}",
                    vlist.join(", "),
                    fld.ilvm_name,
                    fld.ilvm_name
                );
            }
        }
    }
    let _ = writeln!(out, "  return {{ summary: parts.join(','), activeResources, fields }};");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "function checkStepInvariants(prev, curr, prevTornDown, isTeardown, stepFault) {{"
    );
    let _ = writeln!(
        out,
        "  if (isTeardown && !prevTornDown && curr.activeResources.length > 0) {{"
    );
    let _ = writeln!(
        out,
        "    return `INV_TEARDOWN_CLEAN violated: teardown left resources active: [${{curr.activeResources.join(', ')}}] (state: ${{curr.summary}})`;"
    );
    let _ = writeln!(out, "  }}");
    let _ = writeln!(
        out,
        "  if (prevTornDown && !isTeardown && (curr.summary !== prev.summary || curr.activeResources.length > 0)) {{"
    );
    let _ = writeln!(
        out,
        "    return `TERMINAL_RESURRECTION violated: post-teardown call mutated state ${{prev.summary}} -> ${{curr.summary}}`;"
    );
    let _ = writeln!(out, "  }}");
    let _ = writeln!(
        out,
        "  if (stepFault && !isTeardown && curr.activeResources.length > prev.activeResources.length) {{"
    );
    let _ = writeln!(
        out,
        "    return `INV_CANCEL_SAFE violated: failed/aborted call leaked new resources [${{prev.activeResources}}] -> [${{curr.activeResources}}] (state: ${{curr.summary}})`;"
    );
    let _ = writeln!(out, "  }}");
    let _ = writeln!(out, "  return null;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
}

fn emit_js_repro(
    fsm: &ExtractedFsm,
    violations: &[ReproViolationPlan],
    opts: &ReproEmitOptions,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-repro` (Tier 2.8 Zero-Intrusion Concrete CEGAR Harness)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO production edits. Run: `node repro_{}.mjs`",
        fsm.type_name, fsm.file, fsm.line, fsm.module_name
    );
    js_emit_common_runtime(&mut out, fsm, opts);

    let trace_violations: Vec<&ReproViolationPlan> = violations
        .iter()
        .filter(|v| !v.trace.is_empty())
        .collect();

    if trace_violations.is_empty() {
        let _ = writeln!(out, "const sut = makeSut();");
        let _ = writeln!(out, "const snap = projectState(sut);");
        let _ = writeln!(
            out,
            "console.log(`ILVM_CEGAR_VERDICT case=smoke verdict=OK_NO_ABSTRACT_VIOLATIONS state=${{snap.summary}}`);"
        );
        return out;
    }

    for (idx, v) in trace_violations.iter().enumerate() {
        let calls = parse_violation_calls(fsm, &v.trace);
        let fn_name = format!("repro_{}_{}", idx + 1, sanitize_ident(&v.id));
        let target_invs: Vec<(String, String, String)> = if opts.disable_v06_cegar {
            Vec::new()
        } else {
            resolve_violation_invariant_specs(fsm, &v.id, &v.kind)
                .into_iter()
                .filter_map(|(id, expr)| {
                    compile_inv_expr(&expr, fsm, Language::TypeScript)
                        .map(|compiled| (id, expr, compiled))
                })
                .collect()
        };
        let is_user_inv_case =
            !opts.disable_v06_cegar && is_user_or_fault_invariant_case(fsm, &v.id, &v.kind);
        let cancel_safe_fld = if opts.disable_v06_cegar {
            None
        } else {
            resolve_cancel_safe_field(fsm, &v.id)
        };
        let _ = writeln!(out, "async function {fn_name}() {{");
        if !opts.disable_v06_cegar && !calls.is_empty() {
            let _ = writeln!(out, "  const matchedStep = new Array({}).fill(false);", calls.len());
        }
        let _ = writeln!(out, "  for (let variant = 0; variant < 4; variant++) {{");
        if opts.disable_v06_cegar {
            let _ = writeln!(out, "    const sut = makeSut();");
        } else {
            let _ = writeln!(out, "    let sut;");
            let _ = writeln!(out, "    try {{ sut = makeSut(); }} catch (_ce) {{");
            let _ = writeln!(out, "      return {{ verdict: 'UNOBSERVED', detail: `constructor failed: ${{_ce && _ce.message ? _ce.message : _ce}}` }};");
            let _ = writeln!(out, "    }}");
        }
        let _ = writeln!(out, "    let prev = projectState(sut);");
        let _ = writeln!(out, "    let tornDown = false;");
        if !opts.disable_v06_cegar {
            let _ = writeln!(out, "    const returnedClosures = Object.create(null);");
        }
        if !target_invs.is_empty() {
            let _ = writeln!(out, "    {{ const curr = prev; const currTornDown = false;");
            for (inv_id, inv_expr, compiled) in &target_invs {
                let _ = writeln!(out, "      if (!({compiled})) {{");
                let _ = writeln!(
                    out,
                    "        return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `init violates {}: {} (state: ${{curr.summary}})` }};",
                    escape_str(inv_id),
                    escape_str(inv_expr)
                );
                let _ = writeln!(out, "      }}");
            }
            let _ = writeln!(out, "    }}");
        }
        for (sidx, step) in calls.iter().enumerate() {
            let arg_exprs: Vec<String> = step
                .flow
                .params
                .iter()
                .map(|p| {
                    let cands = js_arg_candidates(p);
                    if cands.len() <= 1 {
                        cands[0].clone()
                    } else {
                        format!("[{}][variant % {}]", cands.join(", "), cands.len())
                    }
                })
                .collect();
            let args = arg_exprs.join(", ");
            let _ = writeln!(
                out,
                "    {{ // Step {}: `{}` (want_cancel={} want_err={})",
                sidx + 1,
                step.flow.source_name,
                step.wants_cancel(),
                step.wants_error()
            );
            let _ = writeln!(out, "      let stepFault = false;");
            let _ = writeln!(out, "      try {{");
            if opts.disable_v06_cegar {
                if step.flow.is_async {
                    let _ = writeln!(
                        out,
                        "        await sut[\"{}\"]({args});",
                        escape_str(&step.flow.source_name)
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "        sut[\"{}\"]({args});",
                        escape_str(&step.flow.source_name)
                    );
                }
            } else {
                let sname = escape_str(&step.flow.source_name);
                let call_expr = if step.flow.is_async {
                    format!("await __ilvmAwaitBounded(sut[\"{sname}\"]({args}))")
                } else {
                    format!("sut[\"{sname}\"]({args})")
                };
                if let Some(base) = returned_closure_base(&step.flow.source_name) {
                    let base_esc = escape_str(base);
                    let _ = writeln!(out, "        if (typeof sut[\"{sname}\"] === 'function') {{");
                    let _ = writeln!(out, "          const __r = {call_expr}; if (typeof __r === 'function') returnedClosures[\"{sname}\"] = __r;");
                    let _ = writeln!(out, "        }} else if (typeof returnedClosures[\"{base_esc}\"] === 'function') {{");
                    let _ = writeln!(out, "          await __ilvmAwaitBounded(returnedClosures[\"{base_esc}\"]({args}));");
                    let _ = writeln!(out, "        }} else {{");
                    let _ = writeln!(out, "          return {{ verdict: 'UNOBSERVED', detail: \"returned closure '{sname}' unavailable on target instance\" }};");
                    let _ = writeln!(out, "        }}");
                } else {
                    let _ = writeln!(out, "        if (typeof sut[\"{sname}\"] !== 'function') {{");
                    let _ = writeln!(out, "          return {{ verdict: 'UNOBSERVED', detail: \"method '{sname}' not callable on target instance\" }};");
                    let _ = writeln!(out, "        }}");
                    let _ = writeln!(out, "        const __r = {call_expr};");
                    let _ = writeln!(out, "        if (typeof __r === 'function') returnedClosures[\"{sname}\"] = __r;");
                }
            }
            let _ = writeln!(out, "      }} catch (_err) {{");
            let _ = writeln!(out, "        if (_err && (_err.name === 'AssertionError' || _err.code === 'ERR_ASSERTION')) {{");
            let _ = writeln!(out, "          return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `step {} '{}' assertion failed: ${{_err.message}}` }};", sidx + 1, escape_str(&step.flow.source_name));
            let _ = writeln!(out, "        }}");
            let _ = writeln!(out, "        stepFault = true;");
            let _ = writeln!(out, "      }}");
            let _ = writeln!(out, "      const curr = projectState(sut);");
            if !opts.disable_v06_cegar
                && let Some(match_expr) = compile_expected_state_match_expr(
                    &step.expected_state_summary,
                    fsm,
                    Language::TypeScript,
                )
            {
                let _ = writeln!(out, "      if ({match_expr}) matchedStep[{sidx}] = true;");
            }
            if is_user_inv_case {
                let _ = writeln!(
                    out,
                    "      const currTornDown = tornDown || {};",
                    step.flow.is_teardown
                );
                for (inv_id, inv_expr, compiled) in &target_invs {
                    let _ = writeln!(out, "      if (!({compiled})) {{");
                    let _ = writeln!(
                        out,
                        "        return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `step {} '{}': {} violated: {} (state: ${{curr.summary}})` }};",
                        sidx + 1,
                        escape_str(&step.flow.source_name),
                        escape_str(inv_id),
                        escape_str(inv_expr)
                    );
                    let _ = writeln!(out, "      }}");
                }
            } else {
                let _ = writeln!(
                    out,
                    "      const err = checkStepInvariants(prev, curr, tornDown, {}, stepFault);",
                    step.flow.is_teardown
                );
                if !opts.disable_v06_cegar
                    && let Some(req) = target_builtin_prefix(&v.id)
                {
                    let _ = writeln!(out, "      if (err && err.startsWith({req:?})) {{");
                } else {
                    let _ = writeln!(out, "      if (err) {{");
                }
                let _ = writeln!(
                    out,
                    "        return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `step {} '{}': ${{err}}` }};",
                    sidx + 1,
                    escape_str(&step.flow.source_name)
                );
                let _ = writeln!(out, "      }}");
                if let Some(cf) = cancel_safe_fld {
                    let _ = writeln!(
                        out,
                        "      if (stepFault && !{} && !prev.fields[{:?}] && curr.fields[{:?}]) {{",
                        step.flow.is_teardown, cf.ilvm_name, cf.ilvm_name
                    );
                    let _ = writeln!(
                        out,
                        "        return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `step {} '{}': {} violated: field '{}' remained set after fault/cancel (state: ${{curr.summary}})` }};",
                        sidx + 1,
                        escape_str(&step.flow.source_name),
                        escape_str(&v.id),
                        escape_str(&cf.ilvm_name)
                    );
                    let _ = writeln!(out, "      }}");
                }
            }
            if step.flow.is_teardown {
                let _ = writeln!(out, "      tornDown = true;");
            }
            let _ = writeln!(out, "      prev = curr;");
            let _ = writeln!(out, "    }}");
        }
        let _ = writeln!(out, "  }}");
        if !opts.disable_v06_cegar && !calls.is_empty() {
            for (sidx, step) in calls.iter().enumerate() {
                if !step.flow.ext_params.is_empty() {
                    let _ = writeln!(
                        out,
                        "  if (!matchedStep[{sidx}]) return {{ verdict: 'SPURIOUS_ABSTRACT_PATH', detail: 'All concrete variants satisfied invariants (refuted_step={} flow={})' }};",
                        sidx + 1,
                        escape_str(&step.flow.ilvm_name)
                    );
                }
            }
        }
        let _ = writeln!(
            out,
            "  return {{ verdict: 'SPURIOUS_ABSTRACT_PATH', detail: 'All concrete variants satisfied invariants' }};"
        );
        let _ = writeln!(out, "}}");
        let _ = writeln!(out);
        let _ = writeln!(out, "{{");
        let _ = writeln!(out, "  const res = await {fn_name}();");
        let _ = writeln!(
            out,
            "  console.log(`ILVM_CEGAR_VERDICT case={} kind={} confidence={} verdict=${{res.verdict}} detail=${{res.detail}}`);",
            escape_str(&v.id),
            escape_str(&v.kind),
            escape_str(&v.confidence)
        );
        let _ = writeln!(out, "}}");
        let _ = writeln!(out);
    }
    if !opts.disable_v06_cegar {
        let _ = writeln!(out, "process.exit(0);");
    }
    out
}

/// Emit a repo-native Vitest TypeScript test harness (`*.ilvm_repro.test.ts`) that uses static ESM
/// imports so Vitest/Vite resolves workspace aliases (`@pkg/*`), TS parameter properties, and fake timers.
fn emit_ts_vitest_repro(
    fsm: &ExtractedFsm,
    violations: &[ReproViolationPlan],
    opts: &ReproEmitOptions,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-repro --runner vitest` (Tier 2.8 Repo-Native CEGAR Harness)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO production edits.",
        fsm.type_name, fsm.file, fsm.line
    );
    if let Some(ref root) = opts.repo_root_hint {
        let _ = writeln!(out, "// Repo root: {root}");
    }
    let _ = writeln!(
        out,
        "// Run with Vitest: `pnpm exec vitest run {}.ilvm_repro.test.ts`",
        fsm.module_name
    );
    let _ = writeln!(out, "/* eslint-disable @typescript-eslint/no-explicit-any */");
    let _ = writeln!(out, "import {{ afterEach, describe, it, vi }} from 'vitest';");

    let import_spec = opts
        .import_specifier
        .as_deref()
        .filter(|s| !s.is_empty())
        .map(|s| s.to_string())
        .unwrap_or_else(|| opts.source_path.clone());
    let _ = writeln!(
        out,
        "import * as _ilvmTargetMod from \"{}\";",
        escape_str(&import_spec)
    );
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "const TargetClass: any = (_ilvmTargetMod as Record<string, any>)[\"{}\"] ?? (_ilvmTargetMod as Record<string, any>).default;",
        escape_str(&fsm.type_name)
    );
    let _ = writeln!(out, "if (!TargetClass) {{");
    let _ = writeln!(
        out,
        "  throw new Error('ilvm vitest harness: could not load exported class `{}` from {}');",
        escape_str(&fsm.type_name),
        escape_str(&import_spec)
    );
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let is_factory = fsm.ctor_name.as_deref() == Some("ts_factory");
    let abs_methods = if opts.disable_v06_cegar || is_factory {
        None
    } else {
        detect_ts_abstract_methods(&opts.source_text, &fsm.type_name)
    };
    let ctor_ident = if let Some(ref methods) = abs_methods {
        let _ = writeln!(out, "class __IlvmConcreteTarget extends TargetClass {{");
        for m in methods {
            let _ = writeln!(out, "  {m}(): any {{ return undefined; }}");
        }
        let _ = writeln!(out, "}}");
        "__IlvmConcreteTarget"
    } else {
        "TargetClass"
    };
    if !opts.disable_v06_cegar {
        let _ = writeln!(out, "function __ilvmDiStub(): any {{");
        let _ = writeln!(out, "  const fn = function() {{ return __ilvmDiStub(); }};");
        let _ = writeln!(out, "  return new Proxy(fn, {{");
        let _ = writeln!(out, "    get(_t, prop) {{");
        let _ = writeln!(out, "      if (prop === 'then' || prop === 'catch' || prop === 'finally' || typeof prop === 'symbol') return undefined;");
        let _ = writeln!(out, "      if (prop === 'length' || prop === 'size') return 0;");
        let _ = writeln!(out, "      if (prop === 'toString') return () => '[ilvm-di-stub]';");
        let _ = writeln!(out, "      if (prop === 'valueOf') return () => 0;");
        let _ = writeln!(out, "      return __ilvmDiStub();");
        let _ = writeln!(out, "    }},");
        let _ = writeln!(out, "  }});");
        let _ = writeln!(out, "}}");
    }

    let ctor_args: Vec<String> = fsm
        .ctor_params
        .iter()
        .map(|p| {
            js_arg_candidates(p)
                .into_iter()
                .next()
                .unwrap_or_else(|| "undefined".to_string())
        })
        .collect();
    let ctor_di_args: Vec<String> = fsm
        .ctor_params
        .iter()
        .map(|p| {
            let first = js_arg_candidates(p)
                .into_iter()
                .next()
                .unwrap_or_else(|| "undefined".to_string());
            if first == "{}" || first == "undefined" {
                "__ilvmDiStub()".to_string()
            } else {
                first
            }
        })
        .collect();
    let _ = writeln!(out, "function makeSut(): any {{");
    if is_factory {
        if opts.disable_v06_cegar {
            let _ = writeln!(out, "  return {ctor_ident}({});", ctor_args.join(", "));
        } else {
            let _ = writeln!(out, "  try {{ return {ctor_ident}({}); }} catch (_e) {{", ctor_args.join(", "));
            let _ = writeln!(out, "    if (_e instanceof TypeError) return {ctor_ident}({});", ctor_di_args.join(", "));
            let _ = writeln!(out, "    throw _e;");
            let _ = writeln!(out, "  }}");
        }
    } else if opts.disable_v06_cegar {
        let _ = writeln!(out, "  return new {ctor_ident}({});", ctor_args.join(", "));
    } else {
        let _ = writeln!(out, "  try {{ return new {ctor_ident}({}); }} catch (_e) {{", ctor_args.join(", "));
        let _ = writeln!(out, "    if (_e instanceof TypeError) return new {ctor_ident}({});", ctor_di_args.join(", "));
        let _ = writeln!(out, "    throw _e;");
        let _ = writeln!(out, "  }}");
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "interface ProjectedState {{ summary: string; activeResources: string[]; fields: Record<string, any>; }}"
    );
    let _ = writeln!(out, "function projectState(sut: any): ProjectedState {{");
    let _ = writeln!(out, "  const parts: string[] = [];");
    let _ = writeln!(out, "  const activeResources: string[] = [];");
    let _ = writeln!(out, "  const fields: Record<string, any> = {{}};");
    for fld in &fsm.fields {
        let read = js_prop_read_expr(&fld.source_name);
        match &fld.domain {
            ExtractedFieldDomain::Bool => {
                let _ = writeln!(
                    out,
                    "  {{ const v = Boolean({read}); fields[{:?}] = v; parts.push(\"{}=\" + v); }}",
                    fld.ilvm_name, fld.ilvm_name
                );
            }
            ExtractedFieldDomain::Presence => {
                let _ = writeln!(
                    out,
                    "  {{ const __raw = {read}; const v = __raw != null; fields[{:?}] = v; parts.push(\"{}=\" + v);",
                    fld.ilvm_name, fld.ilvm_name
                );
                if fld.is_resource {
                    if opts.disable_v06_cegar {
                        let _ = writeln!(
                            out,
                            "     if (v) activeResources.push(\"{}\");",
                            escape_str(&fld.source_name)
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "     const __act = v && (__raw instanceof Map || __raw instanceof Set ? __raw.size > 0 : (Array.isArray(__raw) ? __raw.length > 0 : true)); if (__act) activeResources.push(\"{}\");",
                            escape_str(&fld.source_name)
                        );
                    }
                }
                let _ = writeln!(out, "  }}");
            }
            ExtractedFieldDomain::Occupancy => {
                let _ = writeln!(
                    out,
                    "  {{ const raw = {read}; const v = raw != null && ((typeof raw.size === 'number' ? raw.size : (typeof raw.length === 'number' ? raw.length : Object.keys(raw).length)) > 0); fields[{:?}] = v; parts.push(\"{}=\" + v);",
                    fld.ilvm_name, fld.ilvm_name
                );
                if fld.is_resource {
                    let _ = writeln!(
                        out,
                        "     if (v) activeResources.push(\"{}\");",
                        escape_str(&fld.source_name)
                    );
                }
                let _ = writeln!(out, "  }}");
            }
            ExtractedFieldDomain::Enum { variants, .. } => {
                let vlist: Vec<String> = variants.iter().map(|v| format!("{v:?}")).collect();
                let _ = writeln!(
                    out,
                    "  {{ const raw = {read}; const __vars = [{}]; const v = (typeof raw === 'number' && raw >= 0 && raw < __vars.length) ? __vars[raw] : String(raw); fields[{:?}] = v; parts.push(\"{}=\" + v); }}",
                    vlist.join(", "),
                    fld.ilvm_name,
                    fld.ilvm_name
                );
            }
        }
    }
    let _ = writeln!(out, "  return {{ summary: parts.join(','), activeResources, fields }};");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "function checkStepInvariants(prev: ProjectedState, curr: ProjectedState, prevTornDown: boolean, isTeardown: boolean, stepFault: boolean): string | null {{"
    );
    let _ = writeln!(
        out,
        "  if (isTeardown && !prevTornDown && curr.activeResources.length > 0) {{"
    );
    let _ = writeln!(
        out,
        "    return `INV_TEARDOWN_CLEAN violated: teardown left resources active: [${{curr.activeResources.join(', ')}}] (state: ${{curr.summary}})`;"
    );
    let _ = writeln!(out, "  }}");
    let _ = writeln!(
        out,
        "  if (prevTornDown && !isTeardown && (curr.summary !== prev.summary || curr.activeResources.length > 0)) {{"
    );
    let _ = writeln!(
        out,
        "    return `TERMINAL_RESURRECTION violated: post-teardown call mutated state ${{prev.summary}} -> ${{curr.summary}}`;"
    );
    let _ = writeln!(out, "  }}");
    let _ = writeln!(
        out,
        "  if (stepFault && !isTeardown && curr.activeResources.length > prev.activeResources.length) {{"
    );
    let _ = writeln!(
        out,
        "    return `INV_CANCEL_SAFE violated: failed/aborted call leaked new resources [${{prev.activeResources}}] -> [${{curr.activeResources}}] (state: ${{curr.summary}})`;"
    );
    let _ = writeln!(out, "  }}");
    let _ = writeln!(out, "  return null;");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let trace_violations: Vec<&ReproViolationPlan> = violations
        .iter()
        .filter(|v| !v.trace.is_empty())
        .collect();

    let _ = writeln!(
        out,
        "describe('ILVM CEGAR Repro: {}', () => {{",
        escape_str(&fsm.type_name)
    );
    let _ = writeln!(out, "  afterEach(() => {{");
    let _ = writeln!(out, "    vi.useRealTimers();");
    let _ = writeln!(out, "  }});");
    let _ = writeln!(out);

    if trace_violations.is_empty() {
        let _ = writeln!(out, "  it('smoke_initial_invariants', () => {{");
        let _ = writeln!(out, "    const sut = makeSut();");
        let _ = writeln!(out, "    const snap = projectState(sut);");
        let _ = writeln!(
            out,
            "    console.log(`ILVM_CEGAR_VERDICT case=smoke verdict=OK_NO_ABSTRACT_VIOLATIONS detail=state=${{snap.summary}}`);"
        );
        let _ = writeln!(out, "  }});");
    } else {
        for (idx, v) in trace_violations.iter().enumerate() {
            let calls = parse_violation_calls(fsm, &v.trace);
            let fn_name = format!("repro_{}_{}", idx + 1, sanitize_ident(&v.id));
            let target_invs: Vec<(String, String, String)> = if opts.disable_v06_cegar {
                Vec::new()
            } else {
                resolve_violation_invariant_specs(fsm, &v.id, &v.kind)
                    .into_iter()
                    .filter_map(|(id, expr)| {
                        compile_inv_expr(&expr, fsm, Language::TypeScript)
                            .map(|compiled| (id, expr, compiled))
                    })
                    .collect()
            };
            let is_user_inv_case = !opts.disable_v06_cegar
                && is_user_or_fault_invariant_case(fsm, &v.id, &v.kind);
            let cancel_safe_fld = if opts.disable_v06_cegar {
                None
            } else {
                resolve_cancel_safe_field(fsm, &v.id)
            };
            let _ = writeln!(
                out,
                "  async function {fn_name}(): Promise<{{ verdict: string; detail: string }}> {{"
            );
            if !opts.disable_v06_cegar && !calls.is_empty() {
                let _ = writeln!(
                    out,
                    "    const matchedStep: boolean[] = new Array({}).fill(false);",
                    calls.len()
                );
            }
            let _ = writeln!(out, "    for (let variant = 0; variant < 4; variant++) {{");
            if opts.disable_v06_cegar {
                let _ = writeln!(out, "      const sut = makeSut();");
            } else {
                let _ = writeln!(out, "      let sut: any;");
                let _ = writeln!(out, "      try {{ sut = makeSut(); }} catch (_ce: any) {{");
                let _ = writeln!(out, "        return {{ verdict: 'UNOBSERVED', detail: `constructor failed: ${{_ce && _ce.message ? _ce.message : _ce}}` }};");
                let _ = writeln!(out, "      }}");
            }
            let _ = writeln!(out, "      let prev = projectState(sut);");
            let _ = writeln!(out, "      let tornDown = false;");
            if !opts.disable_v06_cegar {
                let _ = writeln!(out, "      const returnedClosures: Record<string, any> = Object.create(null);");
            }
            if !target_invs.is_empty() {
                let _ = writeln!(out, "      {{ const curr = prev; const currTornDown = false;");
                for (inv_id, inv_expr, compiled) in &target_invs {
                    let _ = writeln!(out, "        if (!({compiled})) {{");
                    let _ = writeln!(
                        out,
                        "          return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `init violates {}: {} (state: ${{curr.summary}})` }};",
                        escape_str(inv_id),
                        escape_str(inv_expr)
                    );
                    let _ = writeln!(out, "        }}");
                }
                let _ = writeln!(out, "      }}");
            }
            for (sidx, step) in calls.iter().enumerate() {
                let arg_exprs: Vec<String> = step
                    .flow
                    .params
                    .iter()
                    .map(|p| {
                        let cands = js_arg_candidates(p);
                        if cands.len() <= 1 {
                            cands[0].clone()
                        } else {
                            format!("[{}][variant % {}]", cands.join(", "), cands.len())
                        }
                    })
                    .collect();
                let args = arg_exprs.join(", ");
                let await_kw = if step.flow.is_async { "await " } else { "" };
                let _ = writeln!(
                    out,
                    "      {{ // Step {}: `{}` (want_cancel={} want_err={})",
                    sidx + 1,
                    step.flow.source_name,
                    step.wants_cancel(),
                    step.wants_error()
                );
                let _ = writeln!(out, "        let stepFault = false;");
                let _ = writeln!(out, "        try {{");
                if opts.disable_v06_cegar {
                    let _ = writeln!(
                        out,
                        "          {await_kw}sut[\"{}\"]({args});",
                        escape_str(&step.flow.source_name)
                    );
                } else {
                    let sname = escape_str(&step.flow.source_name);
                    if let Some(base) = returned_closure_base(&step.flow.source_name) {
                        let base_esc = escape_str(base);
                        let _ = writeln!(out, "          if (typeof sut[\"{sname}\"] === 'function') {{");
                        let _ = writeln!(out, "            const __r = {await_kw}sut[\"{sname}\"]({args}); if (typeof __r === 'function') returnedClosures[\"{sname}\"] = __r;");
                        let _ = writeln!(out, "          }} else if (typeof returnedClosures[\"{base_esc}\"] === 'function') {{");
                        let _ = writeln!(out, "            await returnedClosures[\"{base_esc}\"]({args});");
                        let _ = writeln!(out, "          }} else {{");
                        let _ = writeln!(out, "            return {{ verdict: 'UNOBSERVED', detail: \"returned closure '{sname}' unavailable on target instance\" }};");
                        let _ = writeln!(out, "          }}");
                    } else {
                        let _ = writeln!(out, "          if (typeof sut[\"{sname}\"] !== 'function') {{");
                        let _ = writeln!(out, "            return {{ verdict: 'UNOBSERVED', detail: \"method '{sname}' not callable on target instance\" }};");
                        let _ = writeln!(out, "          }}");
                        let _ = writeln!(out, "          const __r = {await_kw}sut[\"{sname}\"]({args});");
                        let _ = writeln!(out, "          if (typeof __r === 'function') returnedClosures[\"{sname}\"] = __r;");
                    }
                }
                let _ = writeln!(out, "        }} catch (_err: any) {{");
                let _ = writeln!(out, "          if (_err && (_err.name === 'AssertionError' || _err.code === 'ERR_ASSERTION')) {{");
                let _ = writeln!(
                    out,
                    "            return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `step {} '{}' assertion failed: ${{_err.message}}` }};",
                    sidx + 1,
                    escape_str(&step.flow.source_name)
                );
                let _ = writeln!(out, "          }}");
                let _ = writeln!(out, "          stepFault = true;");
                let _ = writeln!(out, "        }}");
                let _ = writeln!(out, "        const curr = projectState(sut);");
                if !opts.disable_v06_cegar
                    && let Some(match_expr) = compile_expected_state_match_expr(
                        &step.expected_state_summary,
                        fsm,
                        Language::TypeScript,
                    )
                {
                    let _ = writeln!(out, "        if ({match_expr}) matchedStep[{sidx}] = true;");
                }
                if is_user_inv_case {
                    let _ = writeln!(
                        out,
                        "        const currTornDown = tornDown || {};",
                        step.flow.is_teardown
                    );
                    for (inv_id, inv_expr, compiled) in &target_invs {
                        let _ = writeln!(out, "        if (!({compiled})) {{");
                        let _ = writeln!(
                            out,
                            "          return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `step {} '{}': {} violated: {} (state: ${{curr.summary}})` }};",
                            sidx + 1,
                            escape_str(&step.flow.source_name),
                            escape_str(inv_id),
                            escape_str(inv_expr)
                        );
                        let _ = writeln!(out, "        }}");
                    }
                } else {
                    let _ = writeln!(
                        out,
                        "        const err = checkStepInvariants(prev, curr, tornDown, {}, stepFault);",
                        step.flow.is_teardown
                    );
                    if !opts.disable_v06_cegar
                        && let Some(req) = target_builtin_prefix(&v.id)
                    {
                        let _ = writeln!(out, "        if (err && err.startsWith({req:?})) {{");
                    } else {
                        let _ = writeln!(out, "        if (err) {{");
                    }
                    let _ = writeln!(
                        out,
                        "          return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `step {} '{}': ${{err}}` }};",
                        sidx + 1,
                        escape_str(&step.flow.source_name)
                    );
                    let _ = writeln!(out, "        }}");
                    if let Some(cf) = cancel_safe_fld {
                        let _ = writeln!(
                            out,
                            "        if (stepFault && !{} && !prev.fields[{:?}] && curr.fields[{:?}]) {{",
                            step.flow.is_teardown, cf.ilvm_name, cf.ilvm_name
                        );
                        let _ = writeln!(
                            out,
                            "          return {{ verdict: 'CONFIRMED_REAL_BUG', detail: `step {} '{}': {} violated: field '{}' remained set after fault/cancel (state: ${{curr.summary}})` }};",
                            sidx + 1,
                            escape_str(&step.flow.source_name),
                            escape_str(&v.id),
                            escape_str(&cf.ilvm_name)
                        );
                        let _ = writeln!(out, "        }}");
                    }
                }
                if step.flow.is_teardown {
                    let _ = writeln!(out, "        tornDown = true;");
                }
                let _ = writeln!(out, "        prev = curr;");
                let _ = writeln!(out, "      }}");
            }
            let _ = writeln!(out, "    }}");
            if !opts.disable_v06_cegar && !calls.is_empty() {
                for (sidx, step) in calls.iter().enumerate() {
                    if !step.flow.ext_params.is_empty() {
                        let _ = writeln!(
                            out,
                            "    if (!matchedStep[{sidx}]) return {{ verdict: 'SPURIOUS_ABSTRACT_PATH', detail: 'All concrete variants satisfied invariants (refuted_step={} flow={})' }};",
                            sidx + 1,
                            escape_str(&step.flow.ilvm_name)
                        );
                    }
                }
            }
            let _ = writeln!(
                out,
                "    return {{ verdict: 'SPURIOUS_ABSTRACT_PATH', detail: 'All concrete variants satisfied invariants' }};"
            );
            let _ = writeln!(out, "  }}");
            let _ = writeln!(out);
            let _ = writeln!(
                out,
                "  it('{}', async () => {{",
                escape_str(&v.id)
            );
            let _ = writeln!(out, "    const res = await {fn_name}();");
            let _ = writeln!(
                out,
                "    console.log(`ILVM_CEGAR_VERDICT case={} kind={} confidence={} verdict=${{res.verdict}} detail=${{res.detail}}`);",
                escape_str(&v.id),
                escape_str(&v.kind),
                escape_str(&v.confidence)
            );
            let _ = writeln!(out, "  }});");
            let _ = writeln!(out);
        }
    }
    let _ = writeln!(out, "}});");
    out
}

fn emit_js_replay(fsm: &ExtractedFsm, opts: &ReproEmitOptions) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-replay` (Tier 2.8 Zero-Clone Stateless Replay + Seeded DST)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO production edits. Run: `node replay_{}.mjs`",
        fsm.type_name, fsm.file, fsm.line, fsm.module_name
    );
    js_emit_common_runtime(&mut out, fsm, opts);

    let _ = writeln!(out, "const ACTIONS = [");
    for fl in &fsm.flows {
        let max_v = fl
            .params
            .iter()
            .map(|p| js_arg_candidates(p).len())
            .max()
            .unwrap_or(1)
            .min(3);
        for vidx in 0..max_v {
            let args: Vec<String> = fl
                .params
                .iter()
                .map(|p| {
                    let c = js_arg_candidates(p);
                    c[vidx % c.length_or_one()].clone()
                })
                .collect();
            let args_s = args.join(", ");
            let await_kw = if fl.is_async { "await " } else { "" };
            let _ = writeln!(
                out,
                "  {{ label: \"{name}({args_esc})\", isTeardown: {td}, run: async (sut) => {{ {await_kw}sut[\"{name}\"]({args_s}); }} }},",
                name = escape_str(&fl.source_name),
                args_esc = escape_str(&args_s),
                td = fl.is_teardown,
            );
        }
    }
    let _ = writeln!(out, "];");
    let _ = writeln!(out);

    let _ = writeln!(out, "async function executePrefix(seq) {{");
    let _ = writeln!(out, "  const sut = makeSut();");
    let _ = writeln!(out, "  let prev = projectState(sut);");
    let _ = writeln!(out, "  let tornDown = false;");
    let _ = writeln!(out, "  const trace = [`Init => ${{prev.summary}}`];");
    let _ = writeln!(out, "  for (const actIdx of seq) {{");
    let _ = writeln!(out, "    const act = ACTIONS[actIdx];");
    let _ = writeln!(out, "    let stepFault = false;");
    let _ = writeln!(out, "    try {{ await act.run(sut); }} catch (_e) {{");
    let _ = writeln!(out, "      if (_e && (_e.name === 'AssertionError' || _e.code === 'ERR_ASSERTION')) {{");
    let _ = writeln!(out, "        trace.push(`${{act.label}} => ASSERTION_ERROR`);");
    let _ = writeln!(out, "        return {{ ok: false, trace, error: `CONCRETE_ASSERTION_ERROR: ${{_e.message}}`, steps: trace.length - 1 }};");
    let _ = writeln!(out, "      }}");
    let _ = writeln!(out, "      stepFault = true;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    const curr = projectState(sut);");
    let _ = writeln!(out, "    trace.push(`${{act.label}} => ${{curr.summary}}`);");
    let _ = writeln!(
        out,
        "    const err = checkStepInvariants(prev, curr, tornDown, act.isTeardown, stepFault);"
    );
    let _ = writeln!(out, "    if (err) return {{ ok: false, trace, error: err, steps: trace.length - 1 }};");
    let _ = writeln!(out, "    if (act.isTeardown) tornDown = true;");
    let _ = writeln!(out, "    prev = curr;");
    let _ = writeln!(out, "  }}");
    let _ = writeln!(out, "  return {{ ok: true, fingerprint: prev.summary, steps: seq.length }};");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "let rng = BigInt(\"{}\");", opts.replay_seed);
    let _ = writeln!(out, "const MASK64 = (1n << 64n) - 1n;");
    let _ = writeln!(out, "function nextU64() {{");
    let _ = writeln!(out, "  rng = (rng + 0x9e3779b97f4a7c15n) & MASK64;");
    let _ = writeln!(out, "  let z = rng;");
    let _ = writeln!(out, "  z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & MASK64;");
    let _ = writeln!(out, "  z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & MASK64;");
    let _ = writeln!(out, "  return z ^ (z >> 31n);");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "let runs = 0, stepsExecuted = 0;");
    let _ = writeln!(out, "const discovered = new Set();");
    let _ = writeln!(out, "const stateVisits = new Map();");
    let _ = writeln!(out, "let violation = null;");
    let _ = writeln!(out, "if (ACTIONS.length > 0) {{");
    let _ = writeln!(out, "  const queue = [[]];");
    let _ = writeln!(out, "  while (queue.length > 0 && runs < {}) {{", opts.replay_max_runs);
    let _ = writeln!(out, "    const prefix = queue.shift();");
    let _ = writeln!(out, "    runs++;");
    let _ = writeln!(out, "    const res = await executePrefix(prefix);");
    let _ = writeln!(out, "    stepsExecuted += res.steps;");
    let _ = writeln!(out, "    if (!res.ok) {{ violation = res; break; }}");
    let _ = writeln!(out, "    discovered.add(res.fingerprint);");
    let _ = writeln!(out, "    const visits = (stateVisits.get(res.fingerprint) ?? 0) + 1;");
    let _ = writeln!(out, "    stateVisits.set(res.fingerprint, visits);");
    let _ = writeln!(out, "    if (prefix.length < {} && visits <= 6) {{", opts.replay_max_depth);
    let _ = writeln!(out, "      for (let a = 0; a < ACTIONS.length; a++) queue.push([...prefix, a]);");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "  }}");
    let _ = writeln!(out, "  if (!violation) {{");
    let _ = writeln!(out, "    for (let t = 0; t < {}; t++) {{", opts.replay_dst_trials);
    let _ = writeln!(out, "      const seq = [];");
    let _ = writeln!(out, "      for (let s = 0; s < {}; s++) seq.push(Number(nextU64() % BigInt(ACTIONS.length)));", opts.replay_dst_steps);
    let _ = writeln!(out, "      runs++;");
    let _ = writeln!(out, "      const res = await executePrefix(seq);");
    let _ = writeln!(out, "      stepsExecuted += res.steps;");
    let _ = writeln!(out, "      if (!res.ok) {{ violation = res; break; }}");
    let _ = writeln!(out, "      discovered.add(res.fingerprint);");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "  }}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out, "if (violation) {{");
    let _ = writeln!(
        out,
        "  console.log(`ILVM_REPLAY_VERDICT status=VIOLATION runs=${{runs}} states=${{discovered.size}} msg=${{violation.error}}`);"
    );
    let _ = writeln!(out, "  violation.trace.forEach((line, i) => console.log(`  ${{i}}. ${{line}}`));");
    let _ = writeln!(
        out,
        "  console.log(`ILVM_REPLAY_JSONL {{\"event\":\"start\",\"module\":\"{}\",\"steps\":${{violation.trace.length}}}}`);",
        escape_str(&fsm.module_name)
    );
    let _ = writeln!(out, "}} else {{");
    let _ = writeln!(
        out,
        "  console.log(`ILVM_REPLAY_VERDICT status=OK runs=${{runs}} steps=${{stepsExecuted}} states=${{discovered.size}}`);"
    );
    let _ = writeln!(out, "}}");
    out
}

trait VecLenHelper {
    fn length_or_one(&self) -> usize;
}
impl<T> VecLenHelper for Vec<T> {
    fn length_or_one(&self) -> usize {
        self.len().max(1)
    }
}

// ---------------------------------------------------------------------------
// Python 3.9+ Concrete Repro & Stateless Replay Emitters
// ---------------------------------------------------------------------------

fn py_arg_candidates(param: &ExtractedParam) -> Vec<String> {
    if param.has_default {
        return vec![];
    }
    let ty = param.ty.trim().to_ascii_lowercase();
    if ty == "bool" {
        vec!["False".to_string(), "True".to_string()]
    } else if ty == "int" {
        vec!["0".to_string(), "1".to_string(), "-1".to_string()]
    } else if ty == "float" {
        vec!["0.0".to_string(), "1.0".to_string()]
    } else if ty == "str" {
        vec!["\"\"".to_string(), "\"ilvm\"".to_string()]
    } else if ty == "bytes" || ty == "bytearray" {
        vec!["b\"\"".to_string(), "b\"ilvm\"".to_string()]
    } else if ty.starts_with("list") {
        vec!["[]".to_string()]
    } else if ty.starts_with("dict") {
        vec!["{}".to_string()]
    } else if ty.starts_with("set") {
        vec!["set()".to_string()]
    } else {
        vec!["None".to_string()]
    }
}

fn py_emit_common_runtime(out: &mut String, fsm: &ExtractedFsm, opts: &ReproEmitOptions) {
    let _ = writeln!(out, "from __future__ import annotations");
    let _ = writeln!(out, "import asyncio");
    let _ = writeln!(out, "import importlib");
    let _ = writeln!(out, "import importlib.util");
    let _ = writeln!(out, "import os");
    let _ = writeln!(out, "import sys");
    let _ = writeln!(out, "from collections import deque");
    let _ = writeln!(out);
    let _ = writeln!(out, "TARGET_PATH = os.path.abspath(\"{}\")", escape_str(&opts.source_path));
    let _ = writeln!(out, "_cur_dir = os.path.dirname(TARGET_PATH)");
    let _ = writeln!(out, "_pkg_parts = []");
    let _ = writeln!(out, "while _cur_dir and os.path.isfile(os.path.join(_cur_dir, \"__init__.py\")):");
    let _ = writeln!(out, "    _pkg_parts.append(os.path.basename(_cur_dir))");
    let _ = writeln!(out, "    _next_dir = os.path.dirname(_cur_dir)");
    let _ = writeln!(out, "    if _next_dir == _cur_dir:");
    let _ = writeln!(out, "        break");
    let _ = writeln!(out, "    _cur_dir = _next_dir");
    let _ = writeln!(out, "if _pkg_parts:");
    let _ = writeln!(out, "    _pkg_parts.reverse()");
    let _ = writeln!(out, "    _stem = os.path.splitext(os.path.basename(TARGET_PATH))[0]");
    let _ = writeln!(out, "    _qual_name = \".\".join(_pkg_parts) if _stem == \"__init__\" else \".\".join(_pkg_parts + [_stem])");
    let _ = writeln!(out, "    if _cur_dir and _cur_dir not in sys.path:");
    let _ = writeln!(out, "        sys.path.insert(0, _cur_dir)");
    let _ = writeln!(out, "    _mod = importlib.import_module(_qual_name)");
    let _ = writeln!(out, "else:");
    let _ = writeln!(out, "    _parent_dir = os.path.dirname(TARGET_PATH)");
    let _ = writeln!(out, "    if _parent_dir and _parent_dir not in sys.path:");
    let _ = writeln!(out, "        sys.path.insert(0, _parent_dir)");
    let _ = writeln!(out, "    _spec = importlib.util.spec_from_file_location(\"_ilvm_sut_mod\", TARGET_PATH)");
    let _ = writeln!(out, "    assert _spec is not None and _spec.loader is not None");
    let _ = writeln!(out, "    _mod = importlib.util.module_from_spec(_spec)");
    let _ = writeln!(out, "    _spec.loader.exec_module(_mod)");
    let _ = writeln!(out, "TargetClass = getattr(_mod, \"{}\")", escape_str(&fsm.type_name));
    let _ = writeln!(out);

    let ctor_args: Vec<String> = fsm
        .ctor_params
        .iter()
        .filter(|p| !p.has_default)
        .map(|p| {
            py_arg_candidates(p)
                .into_iter()
                .next()
                .unwrap_or_else(|| "None".to_string())
        })
        .collect();
    let ctor_di_args: Vec<String> = fsm
        .ctor_params
        .iter()
        .filter(|p| !p.has_default)
        .map(|p| {
            let first = py_arg_candidates(p)
                .into_iter()
                .next()
                .unwrap_or_else(|| "None".to_string());
            if first == "None" {
                "_IlvmDiStub()".to_string()
            } else {
                first
            }
        })
        .collect();
    if !opts.disable_v06_cegar {
        let _ = writeln!(out, "class _IlvmDiStub:");
        let _ = writeln!(out, "    def __getattr__(self, _name): return _IlvmDiStub()");
        let _ = writeln!(out, "    def __call__(self, *a, **kw): return _IlvmDiStub()");
        let _ = writeln!(out, "    def __bool__(self): return False");
        let _ = writeln!(out, "    def __len__(self): return 0");
        let _ = writeln!(out, "    def __iter__(self): return iter(())");
        let _ = writeln!(out, "    def __enter__(self): return self");
        let _ = writeln!(out, "    def __exit__(self, *a): return False");
        let _ = writeln!(out, "    async def __aenter__(self): return self");
        let _ = writeln!(out, "    async def __aexit__(self, *a): return False");
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "def make_sut():");
    if opts.disable_v06_cegar || ctor_di_args == ctor_args {
        let _ = writeln!(out, "    return TargetClass({})", ctor_args.join(", "));
    } else {
        let _ = writeln!(out, "    try:");
        let _ = writeln!(out, "        return TargetClass({})", ctor_args.join(", "));
        let _ = writeln!(out, "    except (TypeError, AttributeError, ValueError):");
        let _ = writeln!(out, "        return TargetClass({})", ctor_di_args.join(", "));
    }
    let _ = writeln!(out);

    let _ = writeln!(out, "async def _run_and_cancel(coro):");
    let _ = writeln!(out, "    \"\"\"Trigger genuine Python 3.8+ asyncio.CancelledError (BaseException) mid-await.\"\"\"");
    let _ = writeln!(out, "    task = asyncio.create_task(coro)");
    let _ = writeln!(out, "    await asyncio.sleep(0)");
    let _ = writeln!(out, "    if not task.done():");
    let _ = writeln!(out, "        task.cancel()");
    let _ = writeln!(out, "        try:");
    let _ = writeln!(out, "            await task");
    let _ = writeln!(out, "        except asyncio.CancelledError:");
    let _ = writeln!(out, "            return True");
    let _ = writeln!(out, "        except Exception:");
    let _ = writeln!(out, "            return True");
    let _ = writeln!(out, "    else:");
    let _ = writeln!(out, "        try:");
    let _ = writeln!(out, "            task.result()");
    let _ = writeln!(out, "        except BaseException:");
    let _ = writeln!(out, "            return True");
    let _ = writeln!(out, "    return False");
    let _ = writeln!(out);

    let _ = writeln!(out, "def project_state(sut):");
    let _ = writeln!(out, "    parts = []");
    let _ = writeln!(out, "    active_resources = []");
    for fld in &fsm.fields {
        let sname = escape_str(&fld.source_name);
        match &fld.domain {
            ExtractedFieldDomain::Bool => {
                let _ = writeln!(
                    out,
                    "    parts.append(f\"{ilvm}={{bool(getattr(sut, '{sname}', False))}}\")",
                    ilvm = fld.ilvm_name
                );
            }
            ExtractedFieldDomain::Presence => {
                let _ = writeln!(
                    out,
                    "    _raw = getattr(sut, '{sname}', None); _v = _raw is not None"
                );
                let _ = writeln!(out, "    parts.append(f\"{ilvm}={{_v}}\")", ilvm = fld.ilvm_name);
                if fld.is_resource {
                    if opts.disable_v06_cegar {
                        let _ = writeln!(out, "    if _v: active_resources.append('{sname}')");
                    } else {
                        let _ = writeln!(
                            out,
                            "    if _v and (len(_raw) > 0 if isinstance(_raw, (dict, list, set, tuple, deque)) else True): active_resources.append('{sname}')"
                        );
                    }
                }
            }
            ExtractedFieldDomain::Occupancy => {
                let _ = writeln!(
                    out,
                    "    _raw = getattr(sut, '{sname}', None); _v = bool(_raw)"
                );
                let _ = writeln!(out, "    parts.append(f\"{ilvm}={{_v}}\")", ilvm = fld.ilvm_name);
                if fld.is_resource {
                    let _ = writeln!(out, "    if _v: active_resources.append('{sname}')");
                }
            }
            ExtractedFieldDomain::Enum { .. } => {
                let _ = writeln!(
                    out,
                    "    parts.append(f\"{ilvm}={{getattr(sut, '{sname}', None)}}\")",
                    ilvm = fld.ilvm_name
                );
            }
        }
    }
    let _ = writeln!(out, "    return ','.join(parts), active_resources");
    let _ = writeln!(out);
    let _ = writeln!(out, "def project_fields(sut):");
    let _ = writeln!(out, "    out = {{}}");
    for fld in &fsm.fields {
        let sname = escape_str(&fld.source_name);
        match &fld.domain {
            ExtractedFieldDomain::Bool => {
                let _ = writeln!(
                    out,
                    "    out[{:?}] = bool(getattr(sut, '{sname}', False))",
                    fld.ilvm_name
                );
            }
            ExtractedFieldDomain::Presence => {
                let _ = writeln!(
                    out,
                    "    out[{:?}] = getattr(sut, '{sname}', None) is not None",
                    fld.ilvm_name
                );
            }
            ExtractedFieldDomain::Occupancy => {
                let _ = writeln!(
                    out,
                    "    out[{:?}] = bool(getattr(sut, '{sname}', None))",
                    fld.ilvm_name
                );
            }
            ExtractedFieldDomain::Enum { .. } => {
                let _ = writeln!(
                    out,
                    "    _ev = getattr(sut, '{sname}', None); out[{:?}] = getattr(_ev, 'name', str(_ev))",
                    fld.ilvm_name
                );
            }
        }
    }
    let _ = writeln!(out, "    return out");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "def check_step_invariants(prev_fp, prev_res, curr_fp, curr_res, prev_torn_down, is_teardown, step_fault):"
    );
    let _ = writeln!(out, "    if is_teardown and not prev_torn_down and curr_res:");
    let _ = writeln!(
        out,
        "        return f'INV_TEARDOWN_CLEAN violated: teardown left resources active: {{curr_res}} (state: {{curr_fp}})'"
    );
    let _ = writeln!(
        out,
        "    if prev_torn_down and not is_teardown and (curr_fp != prev_fp or curr_res):"
    );
    let _ = writeln!(
        out,
        "        return f'TERMINAL_RESURRECTION violated: post-teardown call mutated state {{prev_fp}} -> {{curr_fp}}'"
    );
    let _ = writeln!(
        out,
        "    if step_fault and not is_teardown and len(curr_res) > len(prev_res):"
    );
    let _ = writeln!(
        out,
        "        return f'INV_CANCEL_SAFE violated: cancelled/failed call leaked resources {{prev_res}} -> {{curr_res}} (state: {{curr_fp}})'"
    );
    let _ = writeln!(out, "    return None");
    let _ = writeln!(out);
}

fn emit_py_repro(
    fsm: &ExtractedFsm,
    violations: &[ReproViolationPlan],
    opts: &ReproEmitOptions,
) -> String {
    let mut out = String::new();
    let is_pytest = opts.runner == ReproRunnerKind::Pytest;
    let _ = writeln!(
        out,
        "# Auto-generated by `ilvm fsm-check --emit-repro{}` (Tier 2.8 Zero-Intrusion Concrete CEGAR Harness)",
        if is_pytest { " --runner pytest" } else { "" }
    );
    if is_pytest {
        let _ = writeln!(
            out,
            "# Target: `{}` ({}:{}) — ZERO production edits. Run: `pytest -q -s test_ilvm_repro_{}.py`",
            fsm.type_name, fsm.file, fsm.line, fsm.module_name
        );
    } else {
        let _ = writeln!(
            out,
            "# Target: `{}` ({}:{}) — ZERO production edits. Run: `python3 repro_{}.py`",
            fsm.type_name, fsm.file, fsm.line, fsm.module_name
        );
    }
    if let Some(ref root) = opts.repo_root_hint {
        let _ = writeln!(out, "# Repo root: {root}");
    }
    py_emit_common_runtime(&mut out, fsm, opts);

    let trace_violations: Vec<&ReproViolationPlan> = violations
        .iter()
        .filter(|v| !v.trace.is_empty())
        .collect();

    let mut test_fns = Vec::new();
    if trace_violations.is_empty() {
        let _ = writeln!(out, "def test_repro_smoke():");
        let _ = writeln!(out, "    sut = make_sut()");
        let _ = writeln!(out, "    fp, _ = project_state(sut)");
        let _ = writeln!(
            out,
            "    print(f'ILVM_CEGAR_VERDICT case=smoke verdict=OK_NO_ABSTRACT_VIOLATIONS state={{fp}}')"
        );
        test_fns.push("test_repro_smoke".to_string());
    } else {
        for (idx, v) in trace_violations.iter().enumerate() {
            let calls = parse_violation_calls(fsm, &v.trace);
            let fn_name = format!("test_repro_{}_{}", idx + 1, sanitize_ident(&v.id));
            test_fns.push(fn_name.clone());
            let target_invs: Vec<(String, String, String)> = if opts.disable_v06_cegar {
                Vec::new()
            } else {
                resolve_violation_invariant_specs(fsm, &v.id, &v.kind)
                    .into_iter()
                    .filter_map(|(id, expr)| {
                        compile_inv_expr(&expr, fsm, Language::Python)
                            .map(|compiled| (id, expr, compiled))
                    })
                    .collect()
            };
            let is_user_inv_case = !opts.disable_v06_cegar
                && is_user_or_fault_invariant_case(fsm, &v.id, &v.kind);
            let cancel_safe_fld = if opts.disable_v06_cegar {
                None
            } else {
                resolve_cancel_safe_field(fsm, &v.id)
            };

            let _ = writeln!(out, "async def _{fn_name}_async():");
            if !opts.disable_v06_cegar && !calls.is_empty() {
                let _ = writeln!(out, "    matched_step = [False] * {}", calls.len());
            }
            let _ = writeln!(out, "    for variant in range(4):");
            if opts.disable_v06_cegar {
                let _ = writeln!(out, "        sut = make_sut()");
            } else {
                let _ = writeln!(out, "        try:");
                let _ = writeln!(out, "            sut = make_sut()");
                let _ = writeln!(out, "        except BaseException as _ce:");
                let _ = writeln!(out, "            return 'UNOBSERVED', f'constructor failed: {{_ce}}'");
            }
            let _ = writeln!(out, "        prev_fp, prev_res = project_state(sut)");
            if !opts.disable_v06_cegar {
                let _ = writeln!(out, "        prev_fields = project_fields(sut)");
            }
            let _ = writeln!(out, "        torn_down = False");
            if !opts.disable_v06_cegar {
                let _ = writeln!(out, "        returned_closures = {{}}");
            }
            if !target_invs.is_empty() {
                let _ = writeln!(out, "        curr_fields = prev_fields");
                let _ = writeln!(out, "        curr_torn_down = False");
                for (inv_id, inv_expr, compiled) in &target_invs {
                    let _ = writeln!(out, "        if not ({compiled}):");
                    let _ = writeln!(
                        out,
                        "            return 'CONFIRMED_REAL_BUG', f'init violates {}: {} (state: {{prev_fp}})'",
                        escape_str(inv_id),
                        escape_str(inv_expr)
                    );
                }
            }
            for (sidx, step) in calls.iter().enumerate() {
                let arg_exprs: Vec<String> = step
                    .flow
                    .params
                    .iter()
                    .filter(|p| !p.has_default)
                    .map(|p| {
                        let cands = py_arg_candidates(p);
                        if cands.is_empty() {
                            "None".to_string()
                        } else if cands.len() == 1 {
                            cands[0].clone()
                        } else {
                            format!("[{}][variant % {}]", cands.join(", "), cands.len())
                        }
                    })
                    .collect();
                let args = arg_exprs.join(", ");
                let _ = writeln!(
                    out,
                    "        # Step {}: `{}` (want_cancel={} want_err={})",
                    sidx + 1,
                    step.flow.source_name,
                    step.wants_cancel(),
                    step.wants_error()
                );
                let _ = writeln!(out, "        step_fault = False");
                if step.flow.is_async && step.wants_cancel() {
                    let _ = writeln!(
                        out,
                        "        step_fault = await _run_and_cancel(getattr(sut, '{}')({args}))",
                        escape_str(&step.flow.source_name)
                    );
                } else if step.flow.is_async {
                    let _ = writeln!(out, "        try:");
                    if opts.disable_v06_cegar {
                        let _ = writeln!(
                            out,
                            "            await getattr(sut, '{}')({args})",
                            escape_str(&step.flow.source_name)
                        );
                    } else {
                        let sname = escape_str(&step.flow.source_name);
                        let _ = writeln!(out, "            _fn = getattr(sut, '{sname}', None)");
                        let _ = writeln!(out, "            if not callable(_fn): return 'UNOBSERVED', \"method '{sname}' not callable on target instance\"");
                        let _ = writeln!(
                            out,
                            "            _r = await asyncio.wait_for(_fn({args}), timeout=0.25)"
                        );
                        let _ = writeln!(
                            out,
                            "            if callable(_r): returned_closures['{sname}'] = _r"
                        );
                    }
                    let _ = writeln!(out, "        except AssertionError as _ae:");
                    let _ = writeln!(
                        out,
                        "            return 'CONFIRMED_REAL_BUG', f'step {} `{}` assertion failed: {{_ae}}'",
                        sidx + 1,
                        escape_str(&step.flow.source_name)
                    );
                    let _ = writeln!(out, "        except BaseException:");
                    let _ = writeln!(out, "            step_fault = True");
                } else {
                    let _ = writeln!(out, "        try:");
                    if opts.disable_v06_cegar {
                        let _ = writeln!(
                            out,
                            "            getattr(sut, '{}')({args})",
                            escape_str(&step.flow.source_name)
                        );
                    } else {
                        let sname = escape_str(&step.flow.source_name);
                        if let Some(base) = returned_closure_base(&step.flow.source_name) {
                            let base_esc = escape_str(base);
                            let _ = writeln!(out, "            _fn = getattr(sut, '{sname}', None)");
                            let _ = writeln!(out, "            if callable(_fn):");
                            let _ = writeln!(out, "                _r = _fn({args})");
                            let _ = writeln!(out, "                if callable(_r): returned_closures['{sname}'] = _r");
                            let _ = writeln!(out, "            elif callable(returned_closures.get('{base_esc}')):");
                            let _ = writeln!(out, "                returned_closures['{base_esc}']({args})");
                            let _ = writeln!(out, "            else:");
                            let _ = writeln!(out, "                return 'UNOBSERVED', \"returned closure '{sname}' unavailable on target instance\"");
                        } else {
                            let _ = writeln!(out, "            _fn = getattr(sut, '{sname}', None)");
                            let _ = writeln!(out, "            if not callable(_fn): return 'UNOBSERVED', \"method '{sname}' not callable on target instance\"");
                            let _ = writeln!(out, "            _r = _fn({args})");
                            let _ = writeln!(out, "            if callable(_r): returned_closures['{sname}'] = _r");
                        }
                    }
                    let _ = writeln!(out, "        except AssertionError as _ae:");
                    let _ = writeln!(
                        out,
                        "            return 'CONFIRMED_REAL_BUG', f'step {} `{}` assertion failed: {{_ae}}'",
                        sidx + 1,
                        escape_str(&step.flow.source_name)
                    );
                    let _ = writeln!(out, "        except BaseException:");
                    let _ = writeln!(out, "            step_fault = True");
                }
                let _ = writeln!(out, "        curr_fp, curr_res = project_state(sut)");
                if !opts.disable_v06_cegar {
                    let _ = writeln!(out, "        curr_fields = project_fields(sut)");
                    if let Some(match_expr) = compile_expected_state_match_expr(
                        &step.expected_state_summary,
                        fsm,
                        Language::Python,
                    ) {
                        let _ = writeln!(out, "        if {match_expr}: matched_step[{sidx}] = True");
                    }
                }
                if is_user_inv_case {
                    let _ = writeln!(
                        out,
                        "        curr_torn_down = torn_down or {}",
                        if step.flow.is_teardown { "True" } else { "False" }
                    );
                    for (inv_id, inv_expr, compiled) in &target_invs {
                        let _ = writeln!(out, "        if not ({compiled}):");
                        let _ = writeln!(
                            out,
                            "            return 'CONFIRMED_REAL_BUG', f'step {} `{}`: {} violated: {} (state: {{curr_fp}})'",
                            sidx + 1,
                            escape_str(&step.flow.source_name),
                            escape_str(inv_id),
                            escape_str(inv_expr)
                        );
                    }
                } else {
                    let _ = writeln!(
                        out,
                        "        err = check_step_invariants(prev_fp, prev_res, curr_fp, curr_res, torn_down, {}, step_fault)",
                        if step.flow.is_teardown { "True" } else { "False" }
                    );
                    if !opts.disable_v06_cegar
                        && let Some(req) = target_builtin_prefix(&v.id)
                    {
                        let _ = writeln!(out, "        if err and err.startswith({req:?}):");
                    } else {
                        let _ = writeln!(out, "        if err:");
                    }
                    let _ = writeln!(
                        out,
                        "            return 'CONFIRMED_REAL_BUG', f'step {} `{}`: {{err}}'",
                        sidx + 1,
                        escape_str(&step.flow.source_name)
                    );
                    if let Some(cf) = cancel_safe_fld {
                        let _ = writeln!(
                            out,
                            "        if step_fault and not {} and not prev_fields.get({:?}, False) and curr_fields.get({:?}, False):",
                            if step.flow.is_teardown { "True" } else { "False" },
                            cf.ilvm_name,
                            cf.ilvm_name
                        );
                        let _ = writeln!(
                            out,
                            "            return 'CONFIRMED_REAL_BUG', f'step {} `{}`: {} violated: field `{}` remained set after fault/cancel (state: {{curr_fp}})'",
                            sidx + 1,
                            escape_str(&step.flow.source_name),
                            escape_str(&v.id),
                            escape_str(&cf.ilvm_name)
                        );
                    }
                }
                if step.flow.is_teardown {
                    let _ = writeln!(out, "        torn_down = True");
                }
                let _ = writeln!(out, "        prev_fp, prev_res = curr_fp, curr_res");
                if !opts.disable_v06_cegar {
                    let _ = writeln!(out, "        prev_fields = curr_fields");
                }
            }
            if !opts.disable_v06_cegar && !calls.is_empty() {
                for (sidx, step) in calls.iter().enumerate() {
                    if !step.flow.ext_params.is_empty() {
                        let _ = writeln!(
                            out,
                            "    if not matched_step[{sidx}]: return 'SPURIOUS_ABSTRACT_PATH', 'All concrete variants satisfied invariants (refuted_step={} flow={})'",
                            sidx + 1,
                            escape_str(&step.flow.ilvm_name)
                        );
                    }
                }
            }
            let _ = writeln!(
                out,
                "    return 'SPURIOUS_ABSTRACT_PATH', 'All concrete variants satisfied invariants'"
            );
            let _ = writeln!(out);
            let _ = writeln!(out, "def {fn_name}():");
            let _ = writeln!(out, "    verdict, detail = asyncio.run(_{fn_name}_async())");
            let _ = writeln!(
                out,
                "    print(f'ILVM_CEGAR_VERDICT case={} kind={} confidence={} verdict={{verdict}} detail={{detail}}')",
                escape_str(&v.id),
                escape_str(&v.kind),
                escape_str(&v.confidence)
            );
            let _ = writeln!(out);
        }
    }

    let _ = writeln!(out, "if __name__ == '__main__':");
    for f in &test_fns {
        let _ = writeln!(out, "    {f}()");
    }
    out
}

fn emit_py_replay(fsm: &ExtractedFsm, opts: &ReproEmitOptions) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "# Auto-generated by `ilvm fsm-check --emit-replay` (Tier 2.8 Zero-Clone Stateless Replay + Seeded DST)"
    );
    let _ = writeln!(
        out,
        "# Target: `{}` ({}:{}) — ZERO production edits. Run: `python3 replay_{}.py`",
        fsm.type_name, fsm.file, fsm.line, fsm.module_name
    );
    py_emit_common_runtime(&mut out, fsm, opts);

    // Emit concrete action descriptors
    let _ = writeln!(out, "ACTIONS = [");
    for fl in &fsm.flows {
        let req_params: Vec<&ExtractedParam> = fl.params.iter().filter(|p| !p.has_default).collect();
        let max_v = req_params
            .iter()
            .map(|p| py_arg_candidates(p).len().max(1))
            .max()
            .unwrap_or(1)
            .min(3);
        for vidx in 0..max_v {
            let args: Vec<String> = req_params
                .iter()
                .map(|p| {
                    let c = py_arg_candidates(p);
                    if c.is_empty() {
                        "None".to_string()
                    } else {
                        c[vidx % c.len()].clone()
                    }
                })
                .collect();
            let args_s = args.join(", ");
            let td = if fl.is_teardown { "True" } else { "False" };
            let is_async = if fl.is_async { "True" } else { "False" };
            let _ = writeln!(
                out,
                "    ('{name}({args_esc})', '{name}', ({args_tuple}), {is_async}, {td}, False),",
                name = escape_str(&fl.source_name),
                args_esc = escape_str(&args_s),
                args_tuple = if args.len() == 1 {
                    format!("{args_s},")
                } else {
                    args_s.clone()
                },
            );
            if fl.is_async && vidx == 0 {
                let _ = writeln!(
                    out,
                    "    ('{name}({args_esc}) [CANCEL@await]', '{name}', ({args_tuple}), True, {td}, True),",
                    name = escape_str(&fl.source_name),
                    args_esc = escape_str(&args_s),
                    args_tuple = if args.len() == 1 {
                        format!("{args_s},")
                    } else {
                        args_s
                    },
                );
            }
        }
    }
    let _ = writeln!(out, "]");
    let _ = writeln!(out);

    let _ = writeln!(out, "async def execute_prefix(seq):");
    let _ = writeln!(out, "    sut = make_sut()");
    let _ = writeln!(out, "    prev_fp, prev_res = project_state(sut)");
    let _ = writeln!(out, "    torn_down = False");
    let _ = writeln!(out, "    trace = [f'Init => {{prev_fp}}']");
    let _ = writeln!(out, "    for act_idx in seq:");
    let _ = writeln!(out, "        label, mname, margs, is_async, is_td, do_cancel = ACTIONS[act_idx]");
    let _ = writeln!(out, "        step_fault = False");
    let _ = writeln!(out, "        if is_async and do_cancel:");
    let _ = writeln!(out, "            step_fault = await _run_and_cancel(getattr(sut, mname)(*margs))");
    let _ = writeln!(out, "        elif is_async:");
    let _ = writeln!(out, "            try:");
    let _ = writeln!(out, "                await getattr(sut, mname)(*margs)");
    let _ = writeln!(out, "            except AssertionError as _ae:");
    let _ = writeln!(out, "                trace.append(f'{{label}} => ASSERTION_ERROR')");
    let _ = writeln!(out, "                return False, trace, f'CONCRETE_ASSERTION_ERROR: {{_ae}}', len(trace) - 1");
    let _ = writeln!(out, "            except BaseException:");
    let _ = writeln!(out, "                step_fault = True");
    let _ = writeln!(out, "        else:");
    let _ = writeln!(out, "            try:");
    let _ = writeln!(out, "                getattr(sut, mname)(*margs)");
    let _ = writeln!(out, "            except AssertionError as _ae:");
    let _ = writeln!(out, "                trace.append(f'{{label}} => ASSERTION_ERROR')");
    let _ = writeln!(out, "                return False, trace, f'CONCRETE_ASSERTION_ERROR: {{_ae}}', len(trace) - 1");
    let _ = writeln!(out, "            except BaseException:");
    let _ = writeln!(out, "                step_fault = True");
    let _ = writeln!(out, "        curr_fp, curr_res = project_state(sut)");
    let _ = writeln!(out, "        trace.append(f'{{label}} => {{curr_fp}}')");
    let _ = writeln!(
        out,
        "        err = check_step_invariants(prev_fp, prev_res, curr_fp, curr_res, torn_down, is_td, step_fault)"
    );
    let _ = writeln!(out, "        if err:");
    let _ = writeln!(out, "            return False, trace, err, len(trace) - 1");
    let _ = writeln!(out, "        if is_td:");
    let _ = writeln!(out, "            torn_down = True");
    let _ = writeln!(out, "        prev_fp, prev_res = curr_fp, curr_res");
    let _ = writeln!(out, "    return True, prev_fp, None, len(seq)");
    let _ = writeln!(out);

    let _ = writeln!(out, "MASK64 = (1 << 64) - 1");
    let _ = writeln!(out, "def next_u64(st):");
    let _ = writeln!(out, "    st = (st + 0x9e3779b97f4a7c15) & MASK64");
    let _ = writeln!(out, "    z = st");
    let _ = writeln!(out, "    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK64");
    let _ = writeln!(out, "    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK64");
    let _ = writeln!(out, "    return st, (z ^ (z >> 31)) & MASK64");
    let _ = writeln!(out);

    let _ = writeln!(out, "async def run_stateless_replay():");
    let _ = writeln!(out, "    runs = 0");
    let _ = writeln!(out, "    steps_executed = 0");
    let _ = writeln!(out, "    discovered = set()");
    let _ = writeln!(out, "    state_visits = {{}}");
    let _ = writeln!(out, "    violation = None");
    let _ = writeln!(out, "    if ACTIONS:");
    let _ = writeln!(out, "        queue = deque([[]])");
    let _ = writeln!(out, "        while queue and runs < {}:", opts.replay_max_runs);
    let _ = writeln!(out, "            prefix = queue.popleft()");
    let _ = writeln!(out, "            runs += 1");
    let _ = writeln!(out, "            ok, payload, err, st = await execute_prefix(prefix)");
    let _ = writeln!(out, "            steps_executed += st");
    let _ = writeln!(out, "            if not ok:");
    let _ = writeln!(out, "                violation = (payload, err)");
    let _ = writeln!(out, "                break");
    let _ = writeln!(out, "            discovered.add(payload)");
    let _ = writeln!(out, "            visits = state_visits.get(payload, 0) + 1");
    let _ = writeln!(out, "            state_visits[payload] = visits");
    let _ = writeln!(out, "            if len(prefix) < {} and visits <= 6:", opts.replay_max_depth);
    let _ = writeln!(out, "                for a in range(len(ACTIONS)):");
    let _ = writeln!(out, "                    queue.append(prefix + [a])");
    let _ = writeln!(out, "        if violation is None:");
    let _ = writeln!(out, "            rng = {}", opts.replay_seed);
    let _ = writeln!(out, "            for _ in range({}):", opts.replay_dst_trials);
    let _ = writeln!(out, "                seq = []");
    let _ = writeln!(out, "                for _ in range({}):", opts.replay_dst_steps);
    let _ = writeln!(out, "                    rng, r = next_u64(rng)");
    let _ = writeln!(out, "                    seq.append(r % len(ACTIONS))");
    let _ = writeln!(out, "                runs += 1");
    let _ = writeln!(out, "                ok, payload, err, st = await execute_prefix(seq)");
    let _ = writeln!(out, "                steps_executed += st");
    let _ = writeln!(out, "                if not ok:");
    let _ = writeln!(out, "                    violation = (payload, err)");
    let _ = writeln!(out, "                    break");
    let _ = writeln!(out, "                discovered.add(payload)");
    let _ = writeln!(out, "    if violation is not None:");
    let _ = writeln!(out, "        trace, msg = violation");
    let _ = writeln!(
        out,
        "        print(f'ILVM_REPLAY_VERDICT status=VIOLATION runs={{runs}} states={{len(discovered)}} msg={{msg}}')"
    );
    let _ = writeln!(out, "        for i, line in enumerate(trace):");
    let _ = writeln!(out, "            print(f'  {{i}}. {{line}}')");
    let _ = writeln!(
        out,
        "        print(f'ILVM_REPLAY_JSONL {{{{\"event\":\"start\",\"module\":\"{}\",\"steps\":{{len(trace)}}}}}}')",
        escape_str(&fsm.module_name)
    );
    let _ = writeln!(out, "    else:");
    let _ = writeln!(
        out,
        "        print(f'ILVM_REPLAY_VERDICT status=OK runs={{runs}} steps={{steps_executed}} states={{len(discovered)}}')"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "def test_stateless_replay():");
    let _ = writeln!(out, "    asyncio.run(run_stateless_replay())");
    let _ = writeln!(out);
    let _ = writeln!(out, "if __name__ == '__main__':");
    let _ = writeln!(out, "    test_stateless_replay()");
    out
}


// ---------------------------------------------------------------------------
// Go Concrete CEGAR Repro & Zero-Clone Stateless Replay / DST Emitters
// ---------------------------------------------------------------------------

fn detect_go_package(src: &str) -> String {
    for line in src.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("package ")
            && let Some(pkg) = rest.split_whitespace().next()
            && !pkg.is_empty()
        {
            return pkg.to_string();
        }
    }
    "main".to_string()
}

fn go_arg_candidates(param: &ExtractedParam, want_cancel: bool) -> Vec<String> {
    let ty = param.ty.trim();
    if ty == "context.Context" || ty.ends_with(".Context") {
        if want_cancel {
            return vec!["ilvmCancelledCtx()".to_string()];
        }
        return vec!["context.Background()".to_string()];
    }
    match ty {
        "bool" => vec!["false".to_string(), "true".to_string()],
        "int" | "int32" | "int64" | "uint" | "uint32" | "uint64" => {
            vec!["0".to_string(), "1".to_string(), "2".to_string()]
        }
        "float32" | "float64" => vec!["0.0".to_string(), "1.0".to_string()],
        "string" => vec!["\"\"".to_string(), "\"ilvm\"".to_string()],
        "[]byte" => vec!["nil".to_string(), "[]byte(\"ilvm\")".to_string()],
        _ if ty.starts_with('*') || ty.starts_with("[]") || ty.starts_with("map[") || ty.starts_with("chan ") => {
            vec!["nil".to_string()]
        }
        _ => vec![format!("*new({ty})")],
    }
}

fn go_variant_arg_expr(param: &ExtractedParam, want_cancel: bool, disable_v06: bool) -> String {
    let cands = go_arg_candidates(param, want_cancel);
    if disable_v06 || cands.len() <= 1 {
        return cands
            .into_iter()
            .next()
            .unwrap_or_else(|| "nil".to_string());
    }
    let ty = param.ty.trim();
    format!("[]{ty}{{{}}}[variant%{}]", cands.join(", "), cands.len())
}

fn go_ctor_body(fsm: &ExtractedFsm, opts: &ReproEmitOptions) -> String {
    let mut s = String::new();
    if let Some(ref cname) = fsm.ctor_name {
        let args: Vec<String> = fsm
            .ctor_params
            .iter()
            .map(|p| {
                go_arg_candidates(p, false)
                    .into_iter()
                    .next()
                    .unwrap_or_else(|| "nil".to_string())
            })
            .collect();
        let call = format!("{cname}({})", args.join(", "));
        if opts.disable_v06_cegar {
            let _ = writeln!(s, "\treturn {call}");
            return s;
        }
        let info = detect_go_return_info(&opts.source_text, &fsm.type_name, cname, false);
        let _ = writeln!(s, "\tvar res *{}", fsm.type_name);
        let _ = writeln!(s, "\tdefer func() {{");
        let _ = writeln!(s, "\t\tif r := recover(); r != nil || res == nil {{");
        let _ = writeln!(s, "\t\t\tres = &{}{{}}", fsm.type_name);
        let _ = writeln!(s, "\t\t}}");
        let _ = writeln!(s, "\t}}()");
        match info {
            Some(ri) if ri.num_returns >= 2 => {
                let blanks = vec!["_"; ri.num_returns - 1].join(", ");
                if ri.first_is_ptr {
                    let _ = writeln!(s, "\tv, {blanks} := {call}");
                    let _ = writeln!(s, "\tres = v");
                } else {
                    let _ = writeln!(s, "\tv, {blanks} := {call}");
                    let _ = writeln!(s, "\tres = &v");
                }
            }
            Some(ri) if ri.num_returns == 1 && !ri.first_is_ptr => {
                let _ = writeln!(s, "\tv := {call}");
                let _ = writeln!(s, "\tres = &v");
            }
            _ => {
                let _ = writeln!(s, "\tres = {call}");
            }
        }
        let _ = writeln!(s, "\treturn res");
    } else {
        let _ = writeln!(s, "\treturn &{}{{}}", fsm.type_name);
    }
    s
}

fn go_field_projection_expr(fld: &ExtractedField) -> String {
    let src = &fld.source_name;
    match &fld.domain {
        ExtractedFieldDomain::Bool => {
            if fld.is_atomic_bool {
                format!("fmt.Sprintf(\"%v\", sut.{src}.Load())")
            } else {
                format!("fmt.Sprintf(\"%v\", sut.{src})")
            }
        }
        ExtractedFieldDomain::Enum { .. } => format!("fmt.Sprintf(\"%v\", sut.{src})"),
        ExtractedFieldDomain::Presence => format!("fmt.Sprintf(\"%v\", sut.{src} != nil)"),
        ExtractedFieldDomain::Occupancy => format!("fmt.Sprintf(\"%v\", len(sut.{src}) > 0)"),
    }
}

fn go_field_active_res_expr(fld: &ExtractedField) -> Option<String> {
    if !fld.is_resource {
        return None;
    }
    let src = &fld.source_name;
    match &fld.domain {
        ExtractedFieldDomain::Presence => Some(format!("sut.{src} != nil")),
        ExtractedFieldDomain::Occupancy => Some(format!("len(sut.{src}) > 0")),
        _ => None,
    }
}

fn go_needs_context_import(fsm: &ExtractedFsm) -> bool {
    fsm.ctor_params
        .iter()
        .chain(fsm.flows.iter().flat_map(|f| f.params.iter()))
        .any(|p| p.ty.trim() == "context.Context" || p.ty.trim().ends_with(".Context"))
}

fn go_emit_common_runtime(out: &mut String, fsm: &ExtractedFsm, opts: &ReproEmitOptions) {
    let pkg = detect_go_package(&opts.source_text);
    let needs_ctx = go_needs_context_import(fsm);
    let _ = writeln!(out, "package {pkg}");
    let _ = writeln!(out);
    let _ = writeln!(out, "import (");
    if needs_ctx {
        let _ = writeln!(out, "\t\"context\"");
    }
    let _ = writeln!(out, "\t\"fmt\"");
    let _ = writeln!(out, "\t\"strings\"");
    let _ = writeln!(out, "\t\"testing\"");
    let _ = writeln!(out, ")");
    let _ = writeln!(out);
    if needs_ctx {
        let _ = writeln!(out, "func ilvmCancelledCtx() context.Context {{");
        let _ = writeln!(out, "\tctx, cancel := context.WithCancel(context.Background())");
        let _ = writeln!(out, "\tcancel()");
        let _ = writeln!(out, "\treturn ctx");
        let _ = writeln!(out, "}}");
        let _ = writeln!(out, "var _ = ilvmCancelledCtx");
        let _ = writeln!(out);
    }

    let _ = writeln!(out, "func ilvmMakeSut_{}() *{} {{", fsm.module_name, fsm.type_name);
    out.push_str(&go_ctor_body(fsm, opts));
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "func ilvmProjectState_{}(sut *{}) (string, int) {{",
        fsm.module_name, fsm.type_name
    );
    let _ = writeln!(out, "\tparts := []string{{");
    for fld in &fsm.fields {
        let _ = writeln!(
            out,
            "\t\t\"{}=\" + {},",
            fld.ilvm_name,
            go_field_projection_expr(fld)
        );
    }
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tactiveRes := 0");
    for fld in &fsm.fields {
        if let Some(cond) = go_field_active_res_expr(fld) {
            let _ = writeln!(out, "\tif {cond} {{ activeRes++ }}");
        }
    }
    let _ = writeln!(out, "\treturn strings.Join(parts, \",\"), activeRes");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "func ilvmProjectFields_{}(sut *{}) map[string]string {{",
        fsm.module_name, fsm.type_name
    );
    let _ = writeln!(out, "\tout := map[string]string{{}}");
    for fld in &fsm.fields {
        let _ = writeln!(
            out,
            "\tout[{:?}] = {}",
            fld.ilvm_name,
            go_field_projection_expr(fld)
        );
    }
    let _ = writeln!(out, "\treturn out");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out, "var _ = ilvmProjectFields_{}", fsm.module_name);
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "func ilvmCheckStepInvariants_{}(prevFp string, prevRes int, currFp string, currRes int, tornDown bool, isTeardown bool, stepFault bool) string {{",
        fsm.module_name
    );
    let _ = writeln!(out, "\t_ = prevFp");
    let _ = writeln!(out, "\tif isTeardown && currRes > 0 {{");
    let _ = writeln!(
        out,
        "\t\treturn fmt.Sprintf(\"INV_TEARDOWN_CLEAN violated: %d active resource(s) remained after teardown (%s)\", currRes, currFp)"
    );
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tif tornDown && currRes > 0 {{");
    let _ = writeln!(
        out,
        "\t\treturn fmt.Sprintf(\"TERMINAL_RESURRECTION violated: resource re-acquired after teardown (%s)\", currFp)"
    );
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tif stepFault && currRes > prevRes {{");
    let _ = writeln!(
        out,
        "\t\treturn fmt.Sprintf(\"INV_CANCEL_SAFE violated: failed/cancelled call leaked resources %d -> %d (%s)\", prevRes, currRes, currFp)"
    );
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn \"\"");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
}

fn emit_go_repro(
    fsm: &ExtractedFsm,
    violations: &[ReproViolationPlan],
    opts: &ReproEmitOptions,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-repro` (Tier 2.8 Zero-Intrusion Concrete CEGAR Harness)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO production edits. Run: `go test -v -run TestIlvmCegar`",
        fsm.type_name, fsm.file, fsm.line
    );
    go_emit_common_runtime(&mut out, fsm, opts);

    let trace_violations: Vec<&ReproViolationPlan> = violations
        .iter()
        .filter(|v| !v.trace.is_empty())
        .collect();

    let _ = writeln!(out, "func TestIlvmCegar_{}(t *testing.T) {{", fsm.type_name);
    let _ = writeln!(out, "\t_ = t");
    if trace_violations.is_empty() {
        let _ = writeln!(out, "\tsut := ilvmMakeSut_{}()", fsm.module_name);
        let _ = writeln!(out, "\tfp, _ := ilvmProjectState_{}(sut)", fsm.module_name);
        let _ = writeln!(
            out,
            "\tfmt.Printf(\"ILVM_CEGAR_VERDICT case=smoke verdict=OK_NO_ABSTRACT_VIOLATIONS detail=state=%s\\n\", fp)"
        );
    } else {
        for (idx, v) in trace_violations.iter().enumerate() {
            let calls = parse_violation_calls(fsm, &v.trace);
            let target_invs: Vec<(String, String, String)> = if opts.disable_v06_cegar {
                Vec::new()
            } else {
                resolve_violation_invariant_specs(fsm, &v.id, &v.kind)
                    .into_iter()
                    .filter_map(|(id, expr)| {
                        compile_inv_expr(&expr, fsm, Language::Go)
                            .map(|compiled| (id, expr, compiled))
                    })
                    .collect()
            };
            let is_user_inv_case = !opts.disable_v06_cegar
                && is_user_or_fault_invariant_case(fsm, &v.id, &v.kind);
            let cancel_safe_fld = if opts.disable_v06_cegar {
                None
            } else {
                resolve_cancel_safe_field(fsm, &v.id)
            };
            let _ = writeln!(out, "\t// Case {}: [{}] {}", idx + 1, v.id, v.message);
            let _ = writeln!(out, "\tfunc() {{");
            let _ = writeln!(out, "\t\tverdict := \"SPURIOUS_ABSTRACT_PATH\"");
            let _ = writeln!(
                out,
                "\t\tdetail := \"All concrete variants satisfied invariants\""
            );
            if !opts.disable_v06_cegar && !calls.is_empty() {
                let _ = writeln!(out, "\t\tmatchedStep := make([]bool, {})", calls.len());
                let _ = writeln!(out, "\t\t_ = matchedStep");
            }
            let _ = writeln!(out, "\t\tfor variant := 0; variant < 4; variant++ {{");
            let _ = writeln!(out, "\t\t\t_ = variant");
            let _ = writeln!(out, "\t\t\tsut := ilvmMakeSut_{}()", fsm.module_name);
            let _ = writeln!(out, "\t\t\tprevFp, prevRes := ilvmProjectState_{}(sut)", fsm.module_name);
            if !opts.disable_v06_cegar {
                let _ = writeln!(out, "\t\t\tprevFields := ilvmProjectFields_{}(sut)", fsm.module_name);
                let _ = writeln!(out, "\t\t\t_ = prevFields");
            }
            let _ = writeln!(out, "\t\t\ttornDown := false");
            let _ = writeln!(out, "\t\t\tconfirmed := false");
            if !target_invs.is_empty() {
                let _ = writeln!(out, "\t\t\t{{");
                let _ = writeln!(out, "\t\t\t\tcurrFields := prevFields");
                let _ = writeln!(out, "\t\t\t\tcurrTornDown := false");
                let _ = writeln!(out, "\t\t\t\t_ = currFields; _ = currTornDown");
                for (inv_id, inv_expr, compiled) in &target_invs {
                    let _ = writeln!(out, "\t\t\t\tif !confirmed && !({compiled}) {{");
                    let _ = writeln!(out, "\t\t\t\t\tverdict = \"CONFIRMED_REAL_BUG\"");
                    let _ = writeln!(
                        out,
                        "\t\t\t\t\tdetail = fmt.Sprintf(\"init violates {}: {} (state: %s)\", prevFp)",
                        escape_str(inv_id),
                        escape_str(inv_expr)
                    );
                    let _ = writeln!(out, "\t\t\t\t\tconfirmed = true");
                    let _ = writeln!(out, "\t\t\t\t}}");
                }
                let _ = writeln!(out, "\t\t\t}}");
            }
            for (sidx, step) in calls.iter().enumerate() {
                let args: Vec<String> = step
                    .flow
                    .params
                    .iter()
                    .map(|p| go_variant_arg_expr(p, step.wants_cancel(), opts.disable_v06_cegar))
                    .collect();
                let _ = writeln!(out, "\t\t\tif !confirmed {{");
                let _ = writeln!(out, "\t\t\t\tstepFault := false");
                let _ = writeln!(out, "\t\t\t\tpanicked := false");
                let _ = writeln!(out, "\t\t\t\tvar panicVal any");
                let _ = writeln!(out, "\t\t\t\tfunc() {{");
                let _ = writeln!(out, "\t\t\t\t\tdefer func() {{");
                let _ = writeln!(out, "\t\t\t\t\t\tif r := recover(); r != nil {{ panicked = true; panicVal = r }}");
                let _ = writeln!(out, "\t\t\t\t\t}}()");
                let ret_info = if opts.disable_v06_cegar {
                    None
                } else {
                    detect_go_return_info(&opts.source_text, &fsm.type_name, &step.flow.source_name, true)
                };
                match ret_info {
                    Some(ri) if ri.num_returns == 0 => {
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\tsut.{}({})",
                            step.flow.source_name,
                            args.join(", ")
                        );
                    }
                    Some(ri) if ri.num_returns == 1 && ri.last_is_error => {
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\tif err := sut.{}({}); err != nil {{ stepFault = true }}",
                            step.flow.source_name,
                            args.join(", ")
                        );
                    }
                    Some(ri) if ri.num_returns == 1 => {
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\t_ = sut.{}({})",
                            step.flow.source_name,
                            args.join(", ")
                        );
                    }
                    Some(ri) if ri.num_returns >= 2 && ri.last_is_error => {
                        let blanks = vec!["_"; ri.num_returns - 1].join(", ");
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\tif {blanks}, err := sut.{}({}); err != nil {{ stepFault = true }}",
                            step.flow.source_name,
                            args.join(", ")
                        );
                    }
                    Some(ri) if ri.num_returns >= 2 => {
                        let blanks = vec!["_"; ri.num_returns].join(", ");
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\t{blanks} = sut.{}({})",
                            step.flow.source_name,
                            args.join(", ")
                        );
                    }
                    _ => {
                        if step.flow.returns_result {
                            let _ = writeln!(
                                out,
                                "\t\t\t\t\tif err := sut.{}({}); err != nil {{ stepFault = true }}",
                                step.flow.source_name,
                                args.join(", ")
                            );
                        } else {
                            let _ = writeln!(
                                out,
                                "\t\t\t\t\tsut.{}({})",
                                step.flow.source_name,
                                args.join(", ")
                            );
                        }
                    }
                }
                let _ = writeln!(out, "\t\t\t\t}}()");
                let _ = writeln!(out, "\t\t\t\tif panicked {{");
                let _ = writeln!(out, "\t\t\t\t\tverdict = \"CONFIRMED_REAL_BUG\"");
                let _ = writeln!(
                    out,
                    "\t\t\t\t\tdetail = fmt.Sprintf(\"step {} `{}` panicked: %v\", panicVal)",
                    sidx + 1,
                    escape_str(&step.flow.source_name)
                );
                let _ = writeln!(out, "\t\t\t\t\tconfirmed = true");
                let _ = writeln!(out, "\t\t\t\t}} else {{");
                let _ = writeln!(
                    out,
                    "\t\t\t\t\tcurrFp, currRes := ilvmProjectState_{}(sut)",
                    fsm.module_name
                );
                if !opts.disable_v06_cegar {
                    let _ = writeln!(
                        out,
                        "\t\t\t\t\tcurrFields := ilvmProjectFields_{}(sut)",
                        fsm.module_name
                    );
                    let _ = writeln!(out, "\t\t\t\t\t_ = currFields");
                    if let Some(match_expr) = compile_expected_state_match_expr(
                        &step.expected_state_summary,
                        fsm,
                        Language::Go,
                    ) {
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\tif {match_expr} {{ matchedStep[{sidx}] = true }}"
                        );
                    }
                }
                if is_user_inv_case {
                    let _ = writeln!(
                        out,
                        "\t\t\t\t\tcurrTornDown := tornDown || {}",
                        if step.flow.is_teardown { "true" } else { "false" }
                    );
                    let _ = writeln!(out, "\t\t\t\t\t_ = currTornDown; _ = prevFp; _ = prevRes; _ = currRes; _ = stepFault");
                    for (inv_id, inv_expr, compiled) in &target_invs {
                        let _ = writeln!(out, "\t\t\t\t\tif !confirmed && !({compiled}) {{");
                        let _ = writeln!(out, "\t\t\t\t\t\tverdict = \"CONFIRMED_REAL_BUG\"");
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\t\tdetail = fmt.Sprintf(\"step {} `{}`: {} violated: {} (state: %s)\", currFp)",
                            sidx + 1,
                            escape_str(&step.flow.source_name),
                            escape_str(inv_id),
                            escape_str(inv_expr)
                        );
                        let _ = writeln!(out, "\t\t\t\t\t\tconfirmed = true");
                        let _ = writeln!(out, "\t\t\t\t\t}}");
                    }
                } else {
                    let _ = writeln!(
                        out,
                        "\t\t\t\t\tif invErr := ilvmCheckStepInvariants_{}(prevFp, prevRes, currFp, currRes, tornDown, {}, stepFault); invErr != \"\" {{",
                        fsm.module_name,
                        if step.flow.is_teardown { "true" } else { "false" }
                    );
                    if !opts.disable_v06_cegar
                        && let Some(req) = target_builtin_prefix(&v.id)
                    {
                        let _ = writeln!(out, "\t\t\t\t\t\tif strings.HasPrefix(invErr, {req:?}) {{");
                        let _ = writeln!(out, "\t\t\t\t\t\t\tverdict = \"CONFIRMED_REAL_BUG\"");
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\t\t\tdetail = fmt.Sprintf(\"step {} `{}`: %s\", invErr)",
                            sidx + 1,
                            escape_str(&step.flow.source_name)
                        );
                        let _ = writeln!(out, "\t\t\t\t\t\t\tconfirmed = true");
                        let _ = writeln!(out, "\t\t\t\t\t\t}}");
                    } else {
                        let _ = writeln!(out, "\t\t\t\t\t\tverdict = \"CONFIRMED_REAL_BUG\"");
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\t\tdetail = fmt.Sprintf(\"step {} `{}`: %s\", invErr)",
                            sidx + 1,
                            escape_str(&step.flow.source_name)
                        );
                        let _ = writeln!(out, "\t\t\t\t\t\tconfirmed = true");
                    }
                    let _ = writeln!(out, "\t\t\t\t\t}}");
                    if let Some(cf) = cancel_safe_fld {
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\tif !confirmed && stepFault && !{} && prevFields[{:?}] != \"true\" && currFields[{:?}] == \"true\" {{",
                            if step.flow.is_teardown { "true" } else { "false" },
                            cf.ilvm_name,
                            cf.ilvm_name
                        );
                        let _ = writeln!(out, "\t\t\t\t\t\tverdict = \"CONFIRMED_REAL_BUG\"");
                        let _ = writeln!(
                            out,
                            "\t\t\t\t\t\tdetail = fmt.Sprintf(\"step {} `{}`: {} violated: field `{}` remained set after fault/cancel (state: %s)\", currFp)",
                            sidx + 1,
                            escape_str(&step.flow.source_name),
                            escape_str(&v.id),
                            escape_str(&cf.ilvm_name)
                        );
                        let _ = writeln!(out, "\t\t\t\t\t\tconfirmed = true");
                        let _ = writeln!(out, "\t\t\t\t\t}}");
                    }
                }
                if step.flow.is_teardown {
                    let _ = writeln!(out, "\t\t\t\t\ttornDown = true");
                }
                let _ = writeln!(out, "\t\t\t\t\tprevFp, prevRes = currFp, currRes");
                if !opts.disable_v06_cegar {
                    let _ = writeln!(out, "\t\t\t\t\tprevFields = currFields");
                }
                let _ = writeln!(out, "\t\t\t\t}}");
                let _ = writeln!(out, "\t\t\t}}");
            }
            let _ = writeln!(out, "\t\t\tif confirmed {{ break }}");
            let _ = writeln!(out, "\t\t}}");
            if !opts.disable_v06_cegar && !calls.is_empty() {
                let _ = writeln!(out, "\t\tif verdict == \"SPURIOUS_ABSTRACT_PATH\" {{");
                let mut first = true;
                for (sidx, step) in calls.iter().enumerate() {
                    if !step.flow.ext_params.is_empty() {
                        let kw = if first { "if" } else { "} else if" };
                        first = false;
                        let _ = writeln!(out, "\t\t\t{kw} !matchedStep[{sidx}] {{");
                        let _ = writeln!(
                            out,
                            "\t\t\t\tdetail = \"All concrete variants satisfied invariants (refuted_step={} flow={})\"",
                            sidx + 1,
                            escape_str(&step.flow.ilvm_name)
                        );
                    }
                }
                if !first {
                    let _ = writeln!(out, "\t\t\t}}");
                }
                let _ = writeln!(out, "\t\t}}");
            }
            let _ = writeln!(
                out,
                "\t\tfmt.Printf(\"ILVM_CEGAR_VERDICT case={} kind={} confidence={} verdict=%s detail=%s\\n\", verdict, detail)",
                escape_str(&v.id),
                escape_str(&v.kind),
                escape_str(&v.confidence)
            );
            let _ = writeln!(out, "\t}}()");
        }
    }
    let _ = writeln!(out, "}}");
    out
}

fn emit_go_replay(fsm: &ExtractedFsm, opts: &ReproEmitOptions) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-replay` (Tier 2.8 Zero-Clone Stateless Replay + Seeded DST)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO Clone/Hash/Eq intrusion. Run: `go test -v -run TestIlvmReplay`",
        fsm.type_name, fsm.file, fsm.line
    );
    go_emit_common_runtime(&mut out, fsm, opts);

    let n_actions = fsm.flows.len();
    let _ = writeln!(out, "type ilvmSplitMix64 struct {{ state uint64 }}");
    let _ = writeln!(out, "func (r *ilvmSplitMix64) next() uint64 {{");
    let _ = writeln!(out, "\tr.state += 0x9e3779b97f4a7c15");
    let _ = writeln!(out, "\tz := r.state");
    let _ = writeln!(out, "\tz = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9");
    let _ = writeln!(out, "\tz = (z ^ (z >> 27)) * 0x94d049bb133111eb");
    let _ = writeln!(out, "\treturn z ^ (z >> 31)");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "func ilvmExecAction_{}(sut *{}, action int) (string, bool, bool, string) {{",
        fsm.module_name, fsm.type_name
    );
    let _ = writeln!(out, "\tstepFault := false");
    let _ = writeln!(out, "\tpanicMsg := \"\"");
    let _ = writeln!(out, "\tlabel := \"noop\"");
    let _ = writeln!(out, "\tisTeardown := false");
    let _ = writeln!(out, "\tfunc() {{");
    let _ = writeln!(out, "\t\tdefer func() {{ if r := recover(); r != nil {{ panicMsg = fmt.Sprintf(\"%v\", r) }} }}()");
    let _ = writeln!(out, "\t\tswitch action {{");
    for (idx, fl) in fsm.flows.iter().enumerate() {
        let args: Vec<String> = fl
            .params
            .iter()
            .map(|p| {
                go_arg_candidates(p, false)
                    .into_iter()
                    .next()
                    .unwrap_or_else(|| "nil".to_string())
            })
            .collect();
        let _ = writeln!(out, "\t\tcase {idx}:");
        let _ = writeln!(out, "\t\t\tlabel = {:?}", fl.source_name);
        let _ = writeln!(out, "\t\t\tisTeardown = {}", fl.is_teardown);
        if fl.returns_result {
            let _ = writeln!(
                out,
                "\t\t\tif err := sut.{}({}); err != nil {{ stepFault = true }}",
                fl.source_name,
                args.join(", ")
            );
        } else {
            let _ = writeln!(out, "\t\t\tsut.{}({})", fl.source_name, args.join(", "));
        }
    }
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(out, "\t}}()");
    let _ = writeln!(out, "\treturn label, isTeardown, stepFault, panicMsg");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "func TestIlvmReplay_{}(t *testing.T) {{", fsm.type_name);
    let _ = writeln!(out, "\tconst nActions = {n_actions}");
    let _ = writeln!(out, "\tif nActions == 0 {{ return }}");
    let _ = writeln!(out, "\tseen := map[string]bool{{}}");
    let _ = writeln!(out, "\tqueue := [][]int{{{{}}}}");
    let _ = writeln!(out, "\treplays := 0");
    let _ = writeln!(out, "\t// Phase A: Coverage-Guided Stateless Prefix Replay (zero Clone/Hash)");
    let _ = writeln!(
        out,
        "\tfor len(queue) > 0 && replays < {} {{",
        opts.replay_max_runs
    );
    let _ = writeln!(out, "\t\tprefix := queue[0]");
    let _ = writeln!(out, "\t\tqueue = queue[1:]");
    let _ = writeln!(out, "\t\treplays++");
    let _ = writeln!(out, "\t\tsut := ilvmMakeSut_{}()", fsm.module_name);
    let _ = writeln!(out, "\t\tprevFp, prevRes := ilvmProjectState_{}(sut)", fsm.module_name);
    let _ = writeln!(out, "\t\ttornDown := false");
    let _ = writeln!(out, "\t\tfor _, act := range prefix {{");
    let _ = writeln!(
        out,
        "\t\t\tlabel, isTd, fault, pmsg := ilvmExecAction_{}(sut, act)",
        fsm.module_name
    );
    let _ = writeln!(out, "\t\t\tif pmsg != \"\" {{");
    let _ = writeln!(
        out,
        "\t\t\t\tt.Fatalf(\"ILVM_REPLAY_BUG action=%s panic=%s prefix=%v\", label, pmsg, prefix)"
    );
    let _ = writeln!(out, "\t\t\t}}");
    let _ = writeln!(out, "\t\t\tcurrFp, currRes := ilvmProjectState_{}(sut)", fsm.module_name);
    let _ = writeln!(
        out,
        "\t\t\tif err := ilvmCheckStepInvariants_{}(prevFp, prevRes, currFp, currRes, tornDown, isTd, fault); err != \"\" {{",
        fsm.module_name
    );
    let _ = writeln!(
        out,
        "\t\t\t\tt.Fatalf(\"ILVM_REPLAY_BUG action=%s err=%s prefix=%v\", label, err, prefix)"
    );
    let _ = writeln!(out, "\t\t\t}}");
    let _ = writeln!(out, "\t\t\tif isTd {{ tornDown = true }}");
    let _ = writeln!(out, "\t\t\tprevFp, prevRes = currFp, currRes");
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(
        out,
        "\t\tif !seen[prevFp] && len(prefix) < {} {{",
        opts.replay_max_depth
    );
    let _ = writeln!(out, "\t\t\tseen[prevFp] = true");
    let _ = writeln!(out, "\t\t\tfor a := 0; a < nActions; a++ {{");
    let _ = writeln!(out, "\t\t\t\tnext := append(append([]int{{}}, prefix...), a)");
    let _ = writeln!(out, "\t\t\t\tqueue = append(queue, next)");
    let _ = writeln!(out, "\t\t\t}}");
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\t// Phase B: Deterministic SplitMix64 Seeded DST");
    let _ = writeln!(out, "\trng := ilvmSplitMix64{{state: {} }}", opts.replay_seed);
    let _ = writeln!(out, "\tfor trial := 0; trial < {}; trial++ {{", opts.replay_dst_trials);
    let _ = writeln!(out, "\t\tsut := ilvmMakeSut_{}()", fsm.module_name);
    let _ = writeln!(out, "\t\tprevFp, prevRes := ilvmProjectState_{}(sut)", fsm.module_name);
    let _ = writeln!(out, "\t\ttornDown := false");
    let _ = writeln!(out, "\t\tfor step := 0; step < {}; step++ {{", opts.replay_dst_steps);
    let _ = writeln!(out, "\t\t\tact := int(rng.next() % uint64(nActions))");
    let _ = writeln!(
        out,
        "\t\t\tlabel, isTd, fault, pmsg := ilvmExecAction_{}(sut, act)",
        fsm.module_name
    );
    let _ = writeln!(out, "\t\t\tif pmsg != \"\" {{");
    let _ = writeln!(
        out,
        "\t\t\t\tt.Fatalf(\"ILVM_DST_BUG seed={} trial=%d step=%d action=%s panic=%s\", trial, step, label, pmsg)",
        opts.replay_seed
    );
    let _ = writeln!(out, "\t\t\t}}");
    let _ = writeln!(out, "\t\t\tcurrFp, currRes := ilvmProjectState_{}(sut)", fsm.module_name);
    let _ = writeln!(
        out,
        "\t\t\tif err := ilvmCheckStepInvariants_{}(prevFp, prevRes, currFp, currRes, tornDown, isTd, fault); err != \"\" {{",
        fsm.module_name
    );
    let _ = writeln!(
        out,
        "\t\t\t\tt.Fatalf(\"ILVM_DST_BUG seed={} trial=%d step=%d action=%s err=%s\", trial, step, label, err)",
        opts.replay_seed
    );
    let _ = writeln!(out, "\t\t\t}}");
    let _ = writeln!(out, "\t\t\tif isTd {{ tornDown = true }}");
    let _ = writeln!(out, "\t\t\tprevFp, prevRes = currFp, currRes");
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(
        out,
        "\tfmt.Printf(\"ILVM_REPLAY_OK target={} states=%d replays=%d dst_trials={}\\n\", len(seen), replays)",
        fsm.type_name, opts.replay_dst_trials
    );
    let _ = writeln!(out, "}}");
    out
}

// ---------------------------------------------------------------------------
// Java Concrete CEGAR Repro & Zero-Clone Stateless Replay / DST Emitters
// ---------------------------------------------------------------------------

fn detect_java_package(src: &str) -> Option<String> {
    for line in src.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("package ") {
            let pkg = rest.trim_end_matches(';').trim();
            if !pkg.is_empty() {
                return Some(pkg.to_string());
            }
        }
    }
    None
}

fn java_arg_candidates(param: &ExtractedParam) -> Vec<String> {
    let base = crate::workspace::java_simple_type_name(&param.ty);
    match base.as_str() {
        "boolean" | "Boolean" => vec!["false".to_string(), "true".to_string()],
        "int" | "Integer" | "short" | "byte" => {
            vec!["0".to_string(), "1".to_string(), "2".to_string()]
        }
        "long" | "Long" => vec!["0L".to_string(), "1L".to_string(), "2L".to_string()],
        "double" | "Double" => vec!["0.0".to_string(), "1.0".to_string()],
        "float" | "Float" => vec!["0.0f".to_string(), "1.0f".to_string()],
        "String" => vec!["\"\"".to_string(), "\"ilvm\"".to_string()],
        "Optional" => vec!["java.util.Optional.empty()".to_string()],
        "List" | "ArrayList" => vec!["new java.util.ArrayList<>()".to_string()],
        "Map" | "HashMap" => vec!["new java.util.HashMap<>()".to_string()],
        "Set" | "HashSet" => vec!["new java.util.HashSet<>()".to_string()],
        _ => vec!["null".to_string()],
    }
}

fn java_variant_arg_expr(param: &ExtractedParam, disable_v06: bool) -> String {
    let cands = java_arg_candidates(param);
    if disable_v06 || cands.len() <= 1 {
        return cands
            .into_iter()
            .next()
            .unwrap_or_else(|| "null".to_string());
    }
    let n = cands.len();
    let mut expr = cands[n - 1].clone();
    for idx in (0..n - 1).rev() {
        expr = format!("(variant % {n} == {idx} ? {} : {expr})", cands[idx]);
    }
    expr
}

fn java_ctor_expr(fsm: &ExtractedFsm) -> String {
    if fsm.is_default_constructible || fsm.ctor_params.is_empty() {
        format!("new {}()", fsm.type_name)
    } else {
        let args: Vec<String> = fsm
            .ctor_params
            .iter()
            .map(|p| {
                java_arg_candidates(p)
                    .into_iter()
                    .next()
                    .unwrap_or_else(|| "null".to_string())
            })
            .collect();
        format!("new {}({})", fsm.type_name, args.join(", "))
    }
}

fn java_emit_common_runtime(out: &mut String, _fsm: &ExtractedFsm, opts: &ReproEmitOptions) {
    if let Some(pkg) = detect_java_package(&opts.source_text) {
        let _ = writeln!(out, "package {pkg};");
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "import java.lang.reflect.Array;");
    let _ = writeln!(out, "import java.lang.reflect.Constructor;");
    let _ = writeln!(out, "import java.lang.reflect.Field;");
    let _ = writeln!(out, "import java.lang.reflect.Proxy;");
    let _ = writeln!(out, "import java.util.*;");
    let _ = writeln!(out, "import java.util.concurrent.atomic.*;");
    let _ = writeln!(out);
}

fn java_emit_projection_methods(out: &mut String, fsm: &ExtractedFsm, opts: &ReproEmitOptions) {
    if !opts.disable_v06_cegar {
        let _ = writeln!(out, "    private static Object makeDiArg(Class<?> t) {{");
        let _ = writeln!(out, "        if (t == boolean.class || t == Boolean.class) return false;");
        let _ = writeln!(out, "        if (t == int.class || t == Integer.class) return 1;");
        let _ = writeln!(out, "        if (t == long.class || t == Long.class) return 1L;");
        let _ = writeln!(out, "        if (t == double.class || t == Double.class) return 1.0;");
        let _ = writeln!(out, "        if (t == float.class || t == Float.class) return 1.0f;");
        let _ = writeln!(out, "        if (t == short.class || t == Short.class) return (short) 1;");
        let _ = writeln!(out, "        if (t == byte.class || t == Byte.class) return (byte) 1;");
        let _ = writeln!(out, "        if (t == char.class || t == Character.class) return 'a';");
        let _ = writeln!(out, "        if (t == String.class) return \"ilvm\";");
        let _ = writeln!(out, "        if (t == Optional.class) return Optional.empty();");
        let _ = writeln!(out, "        if (List.class.isAssignableFrom(t)) return new ArrayList<>();");
        let _ = writeln!(out, "        if (Map.class.isAssignableFrom(t)) return new HashMap<>();");
        let _ = writeln!(out, "        if (Set.class.isAssignableFrom(t)) return new HashSet<>();");
        let _ = writeln!(out, "        if (t.isInterface()) {{");
        let _ = writeln!(out, "            return Proxy.newProxyInstance(t.getClassLoader(), new Class<?>[]{{ t }}, (proxy, method, args) -> {{");
        let _ = writeln!(out, "                Class<?> rt = method.getReturnType();");
        let _ = writeln!(out, "                if (rt == void.class) return null;");
        let _ = writeln!(out, "                if (rt == boolean.class) return false;");
        let _ = writeln!(out, "                if (rt == int.class) return 0;");
        let _ = writeln!(out, "                if (rt == long.class) return 0L;");
        let _ = writeln!(out, "                if (rt == double.class) return 0.0;");
        let _ = writeln!(out, "                if (rt == float.class) return 0.0f;");
        let _ = writeln!(out, "                if (rt == short.class) return (short) 0;");
        let _ = writeln!(out, "                if (rt == byte.class) return (byte) 0;");
        let _ = writeln!(out, "                if (rt == char.class) return '\\0';");
        let _ = writeln!(out, "                if (rt == String.class) return \"\";");
        let _ = writeln!(out, "                if (rt == Optional.class) return Optional.empty();");
        let _ = writeln!(out, "                if (rt.isInterface()) return makeDiArg(rt);");
        let _ = writeln!(out, "                return null;");
        let _ = writeln!(out, "            }});");
        let _ = writeln!(out, "        }}");
        let _ = writeln!(out, "        return null;");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "    private static {} makeSut() throws Exception {{", fsm.type_name);
    if opts.disable_v06_cegar || fsm.ctor_params.is_empty() {
        let _ = writeln!(out, "        return {};", java_ctor_expr(fsm));
    } else {
        let _ = writeln!(out, "        try {{");
        let _ = writeln!(out, "            return {};", java_ctor_expr(fsm));
        let _ = writeln!(out, "        }} catch (NullPointerException | IllegalArgumentException ex) {{");
        let _ = writeln!(out, "            for (Constructor<?> c : {}.class.getDeclaredConstructors()) {{", fsm.type_name);
        let _ = writeln!(out, "                try {{");
        let _ = writeln!(out, "                    c.setAccessible(true);");
        let _ = writeln!(out, "                    Class<?>[] pts = c.getParameterTypes();");
        let _ = writeln!(out, "                    Object[] args = new Object[pts.length];");
        let _ = writeln!(out, "                    for (int i = 0; i < pts.length; i++) args[i] = makeDiArg(pts[i]);");
        let _ = writeln!(out, "                    return ({}) c.newInstance(args);", fsm.type_name);
        let _ = writeln!(out, "                }} catch (Throwable ignored) {{}}");
        let _ = writeln!(out, "            }}");
        let _ = writeln!(out, "            throw ex;");
        let _ = writeln!(out, "        }}");
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
    let _ = writeln!(out, "    private static Object readField(Object obj, String name) {{");
    let _ = writeln!(out, "        Class<?> cls = obj.getClass();");
    let _ = writeln!(out, "        while (cls != null) {{");
    let _ = writeln!(out, "            try {{");
    let _ = writeln!(out, "                Field f = cls.getDeclaredField(name);");
    let _ = writeln!(out, "                f.setAccessible(true);");
    let _ = writeln!(out, "                return f.get(obj);");
    let _ = writeln!(out, "            }} catch (NoSuchFieldException e) {{");
    let _ = writeln!(out, "                cls = cls.getSuperclass();");
    let _ = writeln!(out, "            }} catch (IllegalAccessException e) {{");
    let _ = writeln!(out, "                return null;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        return null;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
    let _ = writeln!(out, "    private static boolean isResourceActive(Object v) {{");
    let _ = writeln!(out, "        if (v == null) return false;");
    let _ = writeln!(out, "        if (v instanceof Boolean) return (Boolean) v;");
    let _ = writeln!(out, "        if (v instanceof Collection<?>) return !((Collection<?>) v).isEmpty();");
    let _ = writeln!(out, "        if (v instanceof Map<?, ?>) return !((Map<?, ?>) v).isEmpty();");
    let _ = writeln!(out, "        if (v instanceof Optional<?>) return ((Optional<?>) v).isPresent();");
    let _ = writeln!(out, "        if (v instanceof AtomicBoolean) return ((AtomicBoolean) v).get();");
    let _ = writeln!(out, "        if (v instanceof AtomicReference<?>) return ((AtomicReference<?>) v).get() != null;");
    let _ = writeln!(out, "        if (v.getClass().isArray()) return Array.getLength(v) > 0;");
    let _ = writeln!(out, "        return true;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
    let _ = writeln!(out, "    private static final class Projected {{");
    let _ = writeln!(out, "        final String fp;");
    let _ = writeln!(out, "        final int activeRes;");
    let _ = writeln!(out, "        final Map<String, Boolean> bools;");
    let _ = writeln!(out, "        final Map<String, String> enums;");
    let _ = writeln!(out, "        Projected(String fp, int activeRes, Map<String, Boolean> bools, Map<String, String> enums) {{");
    let _ = writeln!(out, "            this.fp = fp; this.activeRes = activeRes; this.bools = bools; this.enums = enums;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
    let _ = writeln!(out, "    private static Projected projectState(Object sut) {{");
    let _ = writeln!(out, "        StringBuilder sb = new StringBuilder();");
    let _ = writeln!(out, "        int activeRes = 0;");
    let _ = writeln!(out, "        Map<String, Boolean> bools = new HashMap<>();");
    let _ = writeln!(out, "        Map<String, String> enums = new HashMap<>();");
    for (idx, fld) in fsm.fields.iter().enumerate() {
        let sep = if idx > 0 { "," } else { "" };
        let res_inc = if fld.is_resource {
            "if (act) activeRes++;"
        } else {
            ""
        };
        match &fld.domain {
            ExtractedFieldDomain::Enum { .. } => {
                let _ = writeln!(
                    out,
                    "        {{ Object v = readField(sut, {:?}); String es = (v == null ? \"null\" : (v instanceof Enum<?> ? ((Enum<?>) v).name() : String.valueOf(v))); enums.put({:?}, es); sb.append({:?}).append(es); }}",
                    fld.source_name,
                    fld.ilvm_name,
                    format!("{sep}{}=", fld.ilvm_name)
                );
            }
            _ => {
                let _ = writeln!(
                    out,
                    "        {{ Object v = readField(sut, {:?}); boolean act = isResourceActive(v); bools.put({:?}, act); sb.append({:?}).append(act); {res_inc} }}",
                    fld.source_name,
                    fld.ilvm_name,
                    format!("{sep}{}=", fld.ilvm_name)
                );
            }
        }
    }
    let _ = writeln!(out, "        return new Projected(sb.toString(), activeRes, bools, enums);");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "    private static String checkStepInvariants(Projected prev, Projected curr, boolean tornDown, boolean isTeardown, boolean stepFault) {{"
    );
    let _ = writeln!(
        out,
        "        if (isTeardown && curr.activeRes > 0) return \"INV_TEARDOWN_CLEAN violated: \" + curr.activeRes + \" active resource(s) remained (\" + curr.fp + \")\";"
    );
    let _ = writeln!(
        out,
        "        if (tornDown && curr.activeRes > 0) return \"TERMINAL_RESURRECTION violated: resource re-acquired after teardown (\" + curr.fp + \")\";"
    );
    let _ = writeln!(
        out,
        "        if (stepFault && curr.activeRes > prev.activeRes) return \"INV_CANCEL_SAFE violated: failed/interrupted call leaked resources \" + prev.activeRes + \" -> \" + curr.activeRes + \" (\" + curr.fp + \")\";"
    );
    let _ = writeln!(out, "        return null;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
}

fn emit_java_case_body(
    out: &mut String,
    indent: &str,
    fsm: &ExtractedFsm,
    v: &ReproViolationPlan,
    opts: &ReproEmitOptions,
) {
    let calls = parse_violation_calls(fsm, &v.trace);
    let target_invs: Vec<(String, String, String)> = if opts.disable_v06_cegar {
        Vec::new()
    } else {
        resolve_violation_invariant_specs(fsm, &v.id, &v.kind)
            .into_iter()
            .filter_map(|(id, expr)| {
                compile_inv_expr(&expr, fsm, Language::Java).map(|compiled| (id, expr, compiled))
            })
            .collect()
    };
    let is_user_inv_case =
        !opts.disable_v06_cegar && is_user_or_fault_invariant_case(fsm, &v.id, &v.kind);
    let cancel_safe_fld = if opts.disable_v06_cegar {
        None
    } else {
        resolve_cancel_safe_field(fsm, &v.id)
    };
    let _ = writeln!(out, "{indent}String verdict = \"SPURIOUS_ABSTRACT_PATH\";");
    let _ = writeln!(
        out,
        "{indent}String detail = \"All concrete variants satisfied invariants\";"
    );
    if !opts.disable_v06_cegar && !calls.is_empty() {
        let _ = writeln!(out, "{indent}boolean[] matchedStep = new boolean[{}];", calls.len());
    }
    let _ = writeln!(out, "{indent}for (int variant = 0; variant < 4; variant++) {{");
    if opts.disable_v06_cegar {
        let _ = writeln!(out, "{indent}    {} sut = makeSut();", fsm.type_name);
    } else {
        let _ = writeln!(out, "{indent}    {} sut;", fsm.type_name);
        let _ = writeln!(out, "{indent}    try {{ sut = makeSut(); }} catch (Throwable ce) {{");
        let _ = writeln!(out, "{indent}        verdict = \"UNOBSERVED\";");
        let _ = writeln!(out, "{indent}        detail = \"constructor failed: \" + ce;");
        let _ = writeln!(out, "{indent}        break;");
        let _ = writeln!(out, "{indent}    }}");
    }
    let _ = writeln!(out, "{indent}    Projected prev = projectState(sut);");
    let _ = writeln!(out, "{indent}    boolean tornDown = false;");
    let _ = writeln!(out, "{indent}    boolean confirmed = false;");
    if !target_invs.is_empty() {
        let _ = writeln!(out, "{indent}    {{");
        let _ = writeln!(out, "{indent}        Projected curr = prev;");
        let _ = writeln!(out, "{indent}        boolean currTornDown = false;");
        for (inv_id, inv_expr, compiled) in &target_invs {
            let _ = writeln!(out, "{indent}        if (!confirmed && !({compiled})) {{");
            let _ = writeln!(out, "{indent}            verdict = \"CONFIRMED_REAL_BUG\";");
            let _ = writeln!(
                out,
                "{indent}            detail = \"init violates {}: {} (state: \" + curr.fp + \")\";",
                escape_str(inv_id),
                escape_str(inv_expr)
            );
            let _ = writeln!(out, "{indent}            confirmed = true;");
            let _ = writeln!(out, "{indent}        }}");
        }
        let _ = writeln!(out, "{indent}    }}");
    }
    for (sidx, step) in calls.iter().enumerate() {
        let args: Vec<String> = step
            .flow
            .params
            .iter()
            .map(|p| java_variant_arg_expr(p, opts.disable_v06_cegar))
            .collect();
        let _ = writeln!(out, "{indent}    if (!confirmed) {{");
        let _ = writeln!(out, "{indent}        boolean stepFault = false;");
        if step.wants_cancel() {
            let _ = writeln!(out, "{indent}        Thread.currentThread().interrupt();");
        }
        let _ = writeln!(out, "{indent}        try {{");
        let _ = writeln!(
            out,
            "{indent}            sut.{}({});",
            step.flow.source_name,
            args.join(", ")
        );
        let _ = writeln!(out, "{indent}        }} catch (AssertionError ae) {{");
        let _ = writeln!(out, "{indent}            verdict = \"CONFIRMED_REAL_BUG\";");
        let _ = writeln!(
            out,
            "{indent}            detail = \"step {} `{}` assertion failed: \" + ae.getMessage();",
            sidx + 1,
            escape_str(&step.flow.source_name)
        );
        let _ = writeln!(out, "{indent}            confirmed = true;");
        let _ = writeln!(out, "{indent}        }} catch (Throwable th) {{");
        let _ = writeln!(out, "{indent}            stepFault = true;");
        let _ = writeln!(out, "{indent}        }} finally {{");
        let _ = writeln!(out, "{indent}            Thread.interrupted();");
        let _ = writeln!(out, "{indent}        }}");
        let _ = writeln!(out, "{indent}        if (!confirmed) {{");
        let _ = writeln!(out, "{indent}            Projected curr = projectState(sut);");
        if !opts.disable_v06_cegar
            && let Some(match_expr) = compile_expected_state_match_expr(
                &step.expected_state_summary,
                fsm,
                Language::Java,
            )
        {
            let _ = writeln!(out, "{indent}            if ({match_expr}) matchedStep[{sidx}] = true;");
        }
        if is_user_inv_case {
            let _ = writeln!(
                out,
                "{indent}            boolean currTornDown = tornDown || {};",
                if step.flow.is_teardown { "true" } else { "false" }
            );
            for (inv_id, inv_expr, compiled) in &target_invs {
                let _ = writeln!(out, "{indent}            if (!confirmed && !({compiled})) {{");
                let _ = writeln!(out, "{indent}                verdict = \"CONFIRMED_REAL_BUG\";");
                let _ = writeln!(
                    out,
                    "{indent}                detail = \"step {} `{}`: {} violated: {} (state: \" + curr.fp + \")\";",
                    sidx + 1,
                    escape_str(&step.flow.source_name),
                    escape_str(inv_id),
                    escape_str(inv_expr)
                );
                let _ = writeln!(out, "{indent}                confirmed = true;");
                let _ = writeln!(out, "{indent}            }}");
            }
        } else {
            let _ = writeln!(
                out,
                "{indent}            String err = checkStepInvariants(prev, curr, tornDown, {}, stepFault);",
                if step.flow.is_teardown { "true" } else { "false" }
            );
            if !opts.disable_v06_cegar
                && let Some(req) = target_builtin_prefix(&v.id)
            {
                let _ = writeln!(out, "{indent}            if (err != null && err.startsWith({req:?})) {{");
            } else {
                let _ = writeln!(out, "{indent}            if (err != null) {{");
            }
            let _ = writeln!(out, "{indent}                verdict = \"CONFIRMED_REAL_BUG\";");
            let _ = writeln!(
                out,
                "{indent}                detail = \"step {} `{}`: \" + err;",
                sidx + 1,
                escape_str(&step.flow.source_name)
            );
            let _ = writeln!(out, "{indent}                confirmed = true;");
            let _ = writeln!(out, "{indent}            }}");
            if let Some(cf) = cancel_safe_fld {
                let _ = writeln!(
                    out,
                    "{indent}            if (!confirmed && stepFault && !{} && !Boolean.TRUE.equals(prev.bools.get({:?})) && Boolean.TRUE.equals(curr.bools.get({:?}))) {{",
                    if step.flow.is_teardown { "true" } else { "false" },
                    cf.ilvm_name,
                    cf.ilvm_name
                );
                let _ = writeln!(out, "{indent}                verdict = \"CONFIRMED_REAL_BUG\";");
                let _ = writeln!(
                    out,
                    "{indent}                detail = \"step {} `{}`: {} violated: field `{}` remained set after fault/cancel (state: \" + curr.fp + \")\";",
                    sidx + 1,
                    escape_str(&step.flow.source_name),
                    escape_str(&v.id),
                    escape_str(&cf.ilvm_name)
                );
                let _ = writeln!(out, "{indent}                confirmed = true;");
                let _ = writeln!(out, "{indent}            }}");
            }
        }
        if step.flow.is_teardown {
            let _ = writeln!(out, "{indent}            tornDown = true;");
        }
        let _ = writeln!(out, "{indent}            prev = curr;");
        let _ = writeln!(out, "{indent}        }}");
        let _ = writeln!(out, "{indent}    }}");
    }
    let _ = writeln!(out, "{indent}    if (confirmed) break;");
    let _ = writeln!(out, "{indent}}}");
    if !opts.disable_v06_cegar && !calls.is_empty() {
        let _ = writeln!(out, "{indent}if (\"SPURIOUS_ABSTRACT_PATH\".equals(verdict)) {{");
        let mut first = true;
        for (sidx, step) in calls.iter().enumerate() {
            if !step.flow.ext_params.is_empty() {
                let kw = if first { "if" } else { "} else if" };
                first = false;
                let _ = writeln!(out, "{indent}    {kw} (!matchedStep[{sidx}]) {{");
                let _ = writeln!(
                    out,
                    "{indent}        detail = \"All concrete variants satisfied invariants (refuted_step={} flow={})\";",
                    sidx + 1,
                    escape_str(&step.flow.ilvm_name)
                );
            }
        }
        if !first {
            let _ = writeln!(out, "{indent}    }}");
        }
        let _ = writeln!(out, "{indent}}}");
    }
    let _ = writeln!(
        out,
        "{indent}System.out.println(\"ILVM_CEGAR_VERDICT case={} kind={} confidence={} verdict=\" + verdict + \" detail=\" + detail);",
        escape_str(&v.id),
        escape_str(&v.kind),
        escape_str(&v.confidence)
    );
}

fn emit_java_repro(
    fsm: &ExtractedFsm,
    violations: &[ReproViolationPlan],
    opts: &ReproEmitOptions,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-repro` (Tier 2.8 Zero-Intrusion Concrete CEGAR Harness)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO production edits. Run: `javac Repro{}.java && java Repro{}`",
        fsm.type_name, fsm.file, fsm.line, fsm.type_name, fsm.type_name
    );
    java_emit_common_runtime(&mut out, fsm, opts);
    let _ = writeln!(out, "public final class Repro{} {{", fsm.type_name);
    java_emit_projection_methods(&mut out, fsm, opts);

    let trace_violations: Vec<&ReproViolationPlan> = violations
        .iter()
        .filter(|v| !v.trace.is_empty())
        .collect();

    let _ = writeln!(out, "    public static void main(String[] args) throws Exception {{");
    if trace_violations.is_empty() {
        let _ = writeln!(out, "        {} sut = makeSut();", fsm.type_name);
        let _ = writeln!(out, "        Projected p = projectState(sut);");
        let _ = writeln!(
            out,
            "        System.out.println(\"ILVM_CEGAR_VERDICT case=smoke verdict=OK_NO_ABSTRACT_VIOLATIONS detail=state=\" + p.fp);"
        );
    } else {
        for (idx, v) in trace_violations.iter().enumerate() {
            let _ = writeln!(out, "        // Case {}: [{}] {}", idx + 1, v.id, v.message);
            let _ = writeln!(out, "        {{");
            emit_java_case_body(&mut out, "            ", fsm, v, opts);
            let _ = writeln!(out, "        }}");
        }
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    out
}

/// Emit a repo-native JUnit 5 test class (`IlvmRepro<TypeName>Test.java`) runnable under Maven or Gradle.
fn emit_java_junit_repro(
    fsm: &ExtractedFsm,
    violations: &[ReproViolationPlan],
    opts: &ReproEmitOptions,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-repro --runner junit` (Tier 2.8 Repo-Native JUnit 5 CEGAR Harness)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO production edits. Run: `mvn -q test -Dtest=IlvmRepro{}Test` or `./gradlew test --tests *IlvmRepro{}Test`",
        fsm.type_name, fsm.file, fsm.line, fsm.type_name, fsm.type_name
    );
    java_emit_common_runtime(&mut out, fsm, opts);
    let _ = writeln!(out, "import org.junit.jupiter.api.Test;");
    let _ = writeln!(out);
    let _ = writeln!(out, "public final class IlvmRepro{}Test {{", fsm.type_name);
    java_emit_projection_methods(&mut out, fsm, opts);

    let trace_violations: Vec<&ReproViolationPlan> = violations
        .iter()
        .filter(|v| !v.trace.is_empty())
        .collect();

    if trace_violations.is_empty() {
        let _ = writeln!(out, "    @Test");
        let _ = writeln!(out, "    void reproSmokeInitialInvariants() throws Exception {{");
        let _ = writeln!(out, "        {} sut = makeSut();", fsm.type_name);
        let _ = writeln!(out, "        Projected p = projectState(sut);");
        let _ = writeln!(
            out,
            "        System.out.println(\"ILVM_CEGAR_VERDICT case=smoke verdict=OK_NO_ABSTRACT_VIOLATIONS detail=state=\" + p.fp);"
        );
        let _ = writeln!(out, "    }}");
    } else {
        for (idx, v) in trace_violations.iter().enumerate() {
            let test_name = format!("repro_{}_{}", idx + 1, sanitize_ident(&v.id));
            let _ = writeln!(out, "    @Test");
            let _ = writeln!(out, "    void {test_name}() throws Exception {{");
            let _ = writeln!(out, "        // Case {}: [{}] {}", idx + 1, v.id, v.message);
            emit_java_case_body(&mut out, "        ", fsm, v, opts);
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out);
        }
    }
    let _ = writeln!(out, "}}");
    out
}

fn emit_java_replay(fsm: &ExtractedFsm, opts: &ReproEmitOptions) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-generated by `ilvm fsm-check --emit-replay` (Tier 2.8 Zero-Clone Stateless Replay + Seeded DST)"
    );
    let _ = writeln!(
        out,
        "// Target: `{}` ({}:{}) — ZERO Clone/Hash/Eq intrusion. Run: `javac Replay{}.java && java Replay{}`",
        fsm.type_name, fsm.file, fsm.line, fsm.type_name, fsm.type_name
    );
    java_emit_common_runtime(&mut out, fsm, opts);
    let _ = writeln!(out, "public final class Replay{} {{", fsm.type_name);
    java_emit_projection_methods(&mut out, fsm, opts);

    let n_actions = fsm.flows.len();
    let _ = writeln!(out, "    private static long splitMixState = {}L;", opts.replay_seed as i64);
    let _ = writeln!(out, "    private static long nextRand() {{");
    let _ = writeln!(out, "        splitMixState += 0x9e3779b97f4a7c15L;");
    let _ = writeln!(out, "        long z = splitMixState;");
    let _ = writeln!(out, "        z = (z ^ (z >>> 30)) * 0xbf58476d1ce4e5b9L;");
    let _ = writeln!(out, "        z = (z ^ (z >>> 27)) * 0x94d049bb133111ebL;");
    let _ = writeln!(out, "        return z ^ (z >>> 31);");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let _ = writeln!(out, "    private static final class ActionOutcome {{");
    let _ = writeln!(out, "        final String label;");
    let _ = writeln!(out, "        final boolean isTeardown;");
    let _ = writeln!(out, "        final boolean fault;");
    let _ = writeln!(out, "        final String assertionErr;");
    let _ = writeln!(
        out,
        "        ActionOutcome(String label, boolean isTeardown, boolean fault, String assertionErr) {{ this.label = label; this.isTeardown = isTeardown; this.fault = fault; this.assertionErr = assertionErr; }}"
    );
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let _ = writeln!(out, "    private static ActionOutcome execAction({} sut, int action) {{", fsm.type_name);
    let _ = writeln!(out, "        switch (action) {{");
    for (idx, fl) in fsm.flows.iter().enumerate() {
        let args: Vec<String> = fl
            .params
            .iter()
            .map(|p| {
                java_arg_candidates(p)
                    .into_iter()
                    .next()
                    .unwrap_or_else(|| "null".to_string())
            })
            .collect();
        let _ = writeln!(out, "            case {idx}: {{");
        let _ = writeln!(out, "                try {{");
        let _ = writeln!(out, "                    sut.{}({});", fl.source_name, args.join(", "));
        let _ = writeln!(
            out,
            "                    return new ActionOutcome({:?}, {}, false, null);",
            fl.source_name, fl.is_teardown
        );
        let _ = writeln!(out, "                }} catch (AssertionError ae) {{");
        let _ = writeln!(
            out,
            "                    return new ActionOutcome({:?}, {}, true, String.valueOf(ae));",
            fl.source_name, fl.is_teardown
        );
        let _ = writeln!(out, "                }} catch (Throwable th) {{");
        let _ = writeln!(
            out,
            "                    return new ActionOutcome({:?}, {}, true, null);",
            fl.source_name, fl.is_teardown
        );
        let _ = writeln!(out, "                }}");
        let _ = writeln!(out, "            }}");
    }
    let _ = writeln!(
        out,
        "            default: return new ActionOutcome(\"noop\", false, false, null);"
    );
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let _ = writeln!(out, "    public static void main(String[] args) throws Exception {{");
    let _ = writeln!(out, "        final int nActions = {n_actions};");
    let _ = writeln!(out, "        if (nActions == 0) return;");
    let _ = writeln!(out, "        Set<String> seen = new HashSet<>();");
    let _ = writeln!(out, "        Deque<List<Integer>> queue = new ArrayDeque<>();");
    let _ = writeln!(out, "        queue.add(Collections.emptyList());");
    let _ = writeln!(out, "        int replays = 0;");
    let _ = writeln!(
        out,
        "        while (!queue.isEmpty() && replays < {}) {{",
        opts.replay_max_runs
    );
    let _ = writeln!(out, "            List<Integer> prefix = queue.pollFirst();");
    let _ = writeln!(out, "            replays++;");
    let _ = writeln!(out, "            {} sut = makeSut();", fsm.type_name);
    let _ = writeln!(out, "            Projected prev = projectState(sut);");
    let _ = writeln!(out, "            boolean tornDown = false;");
    let _ = writeln!(out, "            for (int act : prefix) {{");
    let _ = writeln!(out, "                ActionOutcome ao = execAction(sut, act);");
    let _ = writeln!(
        out,
        "                if (ao.assertionErr != null) throw new AssertionError(\"ILVM_REPLAY_BUG action=\" + ao.label + \" err=\" + ao.assertionErr);"
    );
    let _ = writeln!(out, "                Projected curr = projectState(sut);");
    let _ = writeln!(
        out,
        "                String err = checkStepInvariants(prev, curr, tornDown, ao.isTeardown, ao.fault);"
    );
    let _ = writeln!(
        out,
        "                if (err != null) throw new AssertionError(\"ILVM_REPLAY_BUG action=\" + ao.label + \" err=\" + err);"
    );
    let _ = writeln!(out, "                if (ao.isTeardown) tornDown = true;");
    let _ = writeln!(out, "                prev = curr;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(
        out,
        "            if (seen.add(prev.fp) && prefix.size() < {}) {{",
        opts.replay_max_depth
    );
    let _ = writeln!(out, "                for (int a = 0; a < nActions; a++) {{");
    let _ = writeln!(out, "                    List<Integer> next = new ArrayList<>(prefix);");
    let _ = writeln!(out, "                    next.add(a);");
    let _ = writeln!(out, "                    queue.addLast(next);");
    let _ = writeln!(out, "                }}");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(
        out,
        "        for (int trial = 0; trial < {}; trial++) {{",
        opts.replay_dst_trials
    );
    let _ = writeln!(out, "            {} sut = makeSut();", fsm.type_name);
    let _ = writeln!(out, "            Projected prev = projectState(sut);");
    let _ = writeln!(out, "            boolean tornDown = false;");
    let _ = writeln!(
        out,
        "            for (int step = 0; step < {}; step++) {{",
        opts.replay_dst_steps
    );
    let _ = writeln!(out, "                int act = (int) Long.remainderUnsigned(nextRand(), nActions);");
    let _ = writeln!(out, "                ActionOutcome ao = execAction(sut, act);");
    let _ = writeln!(
        out,
        "                if (ao.assertionErr != null) throw new AssertionError(\"ILVM_DST_BUG trial=\" + trial + \" action=\" + ao.label + \" err=\" + ao.assertionErr);"
    );
    let _ = writeln!(out, "                Projected curr = projectState(sut);");
    let _ = writeln!(
        out,
        "                String err = checkStepInvariants(prev, curr, tornDown, ao.isTeardown, ao.fault);"
    );
    let _ = writeln!(
        out,
        "                if (err != null) throw new AssertionError(\"ILVM_DST_BUG trial=\" + trial + \" action=\" + ao.label + \" err=\" + err);"
    );
    let _ = writeln!(out, "                if (ao.isTeardown) tornDown = true;");
    let _ = writeln!(out, "                prev = curr;");
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(
        out,
        "        System.out.println(\"ILVM_REPLAY_OK target={} states=\" + seen.size() + \" replays=\" + replays + \" dst_trials={}\");",
        fsm.type_name, opts.replay_dst_trials
    );
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    out
}
