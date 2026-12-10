use std::collections::{BTreeMap, BTreeSet};

pub(crate) type MethodClearSets = (BTreeSet<String>, BTreeSet<String>, BTreeSet<String>);
pub(crate) type HelperClearsMap = BTreeMap<String, MethodClearSets>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Language {
    Rust,
    TypeScript,
    Python,
    Go,
    Java,
}

impl Language {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::TypeScript => "typescript",
            Self::Python => "python",
            Self::Go => "go",
            Self::Java => "java",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    High,
    Medium,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::High => "HIGH",
            Self::Medium => "MEDIUM",
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ScanOptions {
    /// Emit `OUTER_STATEFUL_ENUM` findings for explicit enums outside `--core` that still carry
    /// state-transition/validation logic. Disabled by default so generic third-party scans stay
    /// focused on implicit state machines and CFG hazards.
    pub audit_outer_enums: bool,
    /// Opt-in high-recall audit heuristic mode (`--audit`, default `false`).
    /// Keeps default CI mode strictly zero-wordlist & alpha-invariant while allowing human/AI
    /// auditors to opt into ecosystem container/reactive-subject/poll-FSM & lifecycle-teardown
    /// advisory heuristics (`Severity::Medium`).
    pub heuristic_audit: bool,
    /// Controlled single-commit ablation switch (`OFF` vs `ON`, Issue `#5`): when `true`
    /// (`--no-extract-v06` / `ILVM_EXTRACT_V06=0`), disables v0.6 extractor semantics
    /// (returned-closure lowering, inter-procedural `try/except/finally` unwinding on inlined
    /// helpers, `Pin<&mut Self>` / returning `match`-arm precision, and multi-object delegation)
    /// so exact `OFF vs ON` ablation snapshots can be regenerated without cross-commit drift.
    pub disable_v06_extractor_semantics: bool,
    /// Controlled single-commit ablation switch (`OFF` vs `ON`, Issue `#8`): when `true`
    /// (`--no-go-java-v06` / `ILVM_GO_JAVA_V06=0`), disables v0.6 Go & Java precision upgrades
    /// (Java sync-primitive exclusion, `catch` rollback before re-throw, 32-bit/non-counter atomic
    /// FSM precision, fluent builder suppression, Go 3-arg empty slice `make([]T, 0, cap)` /
    /// `s[0:0]` clear recognition, lazy-init `option` exclusion, precision sink-teardown, and
    /// multi-hop intra-type clear propagation).
    pub disable_v06_go_java_precision: bool,
    /// Controlled single-commit ablation switch (`OFF` vs `ON`, Issue `#14`): when `true`
    /// (`--no-frontend-v06` / `ILVM_FRONTEND_V06=0`), disables v0.6 frontend/browser async FSM
    /// lifecycle modeling (synchronous throwing browser constructors `new WebSocket`/`Worker`/
    /// `EventSource`/`URL`, React `useEffect` inner async IIFE stale-closure races & StrictMode
    /// resource leaks, React `Component` `state`/`setState`/`getDerivedStateFromError`, Vue
    /// `onWatcherCleanup`/`onCleanup` & 1-hop sibling cleanup inlining, and router `signal.aborted`
    /// lowering).
    pub disable_v06_frontend_lifecycle: bool,
    /// Controlled single-commit ablation switch (`OFF` vs `ON`, Issue `#21`): when `true`
    /// (`--no-sync-fsm` / `ILVM_SYNC_FSM=0`), disables first-class synchronization primitive
    /// FSM projection (`Mutex`, `RwLock`, Go `chan`, `sync.Once` -> `FlowIR` & AST CFG radar)
    /// so controlled `OFF vs ON` ablation snapshots can be regenerated without cross-commit drift.
    pub disable_sync_primitive_fsm: bool,
    /// Controlled single-commit ablation switch (`OFF` vs `ON`, Issue `#25`): when `true`
    /// (`--no-lock-set` / `ILVM_LOCK_SET=0`), disables v0.7 universal Lock-Set (`guarded_by`)
    /// inference, call-site mutex / loop-break / nested-goroutine channel-leak discovery, Java
    /// CERT FIO03-J server `deleteOnExit()`, cross-instance `synchronized` AB-BA, and `Semaphore`
    /// permit conservation so controlled single-commit `OFF vs ON` ablation tables stay exact.
    pub disable_lock_set_inference: bool,
    /// Controlled single-commit ablation switch (`OFF` vs `ON`): when `true`
    /// (`--no-cf-fp-filter` / `ILVM_CF_FP_FILTER=0`), disables pure control-flow / data-flow
    /// FP refinements (Rust save-then-restore before `?`, TS `catch` inter-procedural rollback
    /// helper, TS `Promise` executor `satisfies`/type-assertion/optional-chain settler escape,
    /// TS closure terminal disposal-latch dead-collection filtering, and Python standard
    /// `.release()` / workspace-level alpha-invariant class release-effect inference /
    /// parallel tuple-unpacking clear / multi-hop teardown clear closure /
    /// teardown-drained append-only registry exemption for early-`raise` tears).
    pub disable_cf_fp_refinement: bool,
}

impl ScanOptions {
    pub fn v06_semantics_enabled(self) -> bool {
        !self.disable_v06_extractor_semantics
    }

    pub fn v06_go_java_precision_enabled(self) -> bool {
        !self.disable_v06_go_java_precision
    }

    pub fn v06_frontend_lifecycle_enabled(self) -> bool {
        !self.disable_v06_frontend_lifecycle
    }

    pub fn sync_primitive_fsm_enabled(self) -> bool {
        !self.disable_sync_primitive_fsm
    }

    pub fn lock_set_inference_enabled(self) -> bool {
        !self.disable_lock_set_inference
    }

    pub fn cf_fp_refinement_enabled(self) -> bool {
        !self.disable_cf_fp_refinement
    }
}

/// Lifecycle teardown method-name heuristic, strictly gated behind `ScanOptions::heuristic_audit`.
/// Intentionally excludes reusable container resets (`clear`, `reset`, `remove_*`, `flush`, `evict`).
pub(crate) fn is_audit_teardown_name(name: &str) -> bool {
    let low = name.trim_start_matches('_').to_ascii_lowercase();
    matches!(
        low.as_str(),
        "close"
            | "aclose"
            | "doclose"
            | "shutdown"
            | "destroy"
            | "dispose"
            | "disconnect"
            | "cleanup"
            | "abort"
            | "cancel"
            | "terminate"
            | "aexit__"
            | "exit__"
    ) || low.starts_with("close_")
        || low.starts_with("shutdown_")
        || low.starts_with("destroy_")
        || low.starts_with("cleanup_")
        || low.ends_with("_close")
        || low.ends_with("_cleanup")
        || low.ends_with("_shutdown")
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FindingKind {
    /// Structural implicit state machine (patterns: `multi_flag`, `atomic_encoded`,
    /// `coupled_collections`, `barrier_drain`, `closure_flags`). At most one per type (or closure method).
    ImplicitFsm,
    AsymmetricCleanup,
    /// Collection/Map field whose removed elements are passed to an effectful release call,
    /// yet the owning type has neither `Drop`/destructor nor any bulk `.clear()`/`.drain()` teardown.
    MissingTeardownCleanup,
    EarlyReturnStateTear,
    AsyncAwaitCancelUnsafe,
    /// Synchronization primitive lifecycle hazard (`Mutex`/`RwLock` early-return leak,
    /// double-lock, `RwLock` read->write upgrade, AB-BA lock-order inversion, sync lock held
    /// across `.await`, or Go channel double-close / send-on-closed).
    SyncPrimitiveHazard,
    /// FVDD boundary governance finding (only emitted when `--core` / `audit_outer_enums` is set).
    OuterStatefulEnum,
}

impl FindingKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ImplicitFsm => "IMPLICIT_FSM",
            Self::AsymmetricCleanup => "ASYMMETRIC_CLEANUP",
            Self::MissingTeardownCleanup => "MISSING_TEARDOWN_CLEANUP",
            Self::EarlyReturnStateTear => "EARLY_RETURN_STATE_TEAR",
            Self::AsyncAwaitCancelUnsafe => "ASYNC_AWAIT_CANCEL_UNSAFE",
            Self::SyncPrimitiveHazard => "SYNC_PRIMITIVE_HAZARD",
            Self::OuterStatefulEnum => "OUTER_STATEFUL_ENUM",
        }
    }
}

/// Classification of an explicit state-machine enum living outside `--core`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct OuterEnumSummary {
    pub file: String,
    pub line: usize,
    pub name: String,
    pub variant_count: usize,
    pub has_transition_logic: bool,
    pub is_serde_dto: bool,
    pub methods_or_fns: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct AstStateField {
    pub name: String,
    pub ty: String,
    /// Stdlib/type category: `"bool" | "atomic_bool" | "option" | "collection" | "timer" | "handle" | "once_lock"`
    pub kind: String,
    pub populated_in: BTreeSet<String>,
    pub cleared_in: BTreeSet<String>,
    pub read_in: BTreeSet<String>,
    /// Methods where this field (or a 1-hop local alias of it) participates in a control-flow branch guard.
    pub guarded_in: BTreeSet<String>,
}

impl AstStateField {
    pub fn is_mutated(&self) -> bool {
        !self.populated_in.is_empty() || !self.cleared_in.is_empty()
    }

    /// Pure data-flow criterion for an active state-machine variable:
    /// mutated AND (participates in a control-flow guard OR has a non-monotone populate+clear lifecycle).
    /// Automatically excludes write-only telemetry/caches, teardown-only RAII handles, and static attributes
    /// without relying on identifier-name blacklists.
    pub fn is_active_state_var(&self) -> bool {
        self.is_mutated()
            && (!self.guarded_in.is_empty()
                || (!self.populated_in.is_empty() && !self.cleared_in.is_empty()))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MethodFieldSummary {
    pub method_name: String,
    pub line: usize,
    pub is_async: bool,
    pub is_constructor: bool,
    pub is_teardown: bool,
    pub is_drop_teardown: bool,
    pub is_sink_return: bool,
    pub is_fluent_builder_step: bool,
    pub reads: BTreeSet<String>,
    pub guards: BTreeSet<String>,
    pub populates: BTreeSet<String>,
    pub clears: BTreeSet<String>,
    /// Fields released as a whole (`clear()`, `drain()`, `take()`, `abort()`, `cancel()`, `= None/undefined/null/new Map()`).
    pub whole_clears: BTreeSet<String>,
    /// Fields released via bulk/terminal operations (`clear()`, `drain()`, `abort()`, `cancel()`, `close()`, `clearInterval`, `= new Map()`),
    /// excluding single-element `Option::take()` consumption.
    pub bulk_clears: BTreeSet<String>,
    /// Direct intra-type helper calls (`self.helper()` / `this.helper()`) for 1-hop teardown propagation.
    pub self_calls: BTreeSet<String>,
    pub await_points: usize,
    pub early_exits: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct TypeStateMatrix {
    pub file: String,
    pub line: usize,
    pub language: Language,
    pub type_name: String,
    pub suppressed_clippy_bools: bool,
    pub has_teardown_method: bool,
    pub state_fields: Vec<AstStateField>,
    pub methods: Vec<MethodFieldSummary>,
    pub combo_states: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AstFinding {
    pub severity: Severity,
    pub kind: FindingKind,
    /// Sub-pattern tags for `ImplicitFsm` (e.g. `multi_flag`, `atomic_encoded`,
    /// `coupled_collections`, `barrier_drain`); empty for other kinds.
    pub patterns: Vec<String>,
    pub language: Language,
    pub file: String,
    pub line: usize,
    pub type_name: String,
    pub method_name: Option<String>,
    /// Lightweight intra-file caller reachability tag (`public` | `internal_only` | `drop_only` | `constructor_only`).
    pub caller_scope: Option<String>,
    pub fields: Vec<String>,
    pub summary: String,
    pub fix_hint: String,
}

impl AstFinding {
    /// Deterministic 0..=100 Signal-to-Noise Ratio (SNR) priority score.
    pub fn signal_score(&self) -> u16 {
        crate::ranking::compute_signal_score(self)
    }
}

impl Ord for AstFinding {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.severity
            .cmp(&other.severity)
            .then_with(|| self.kind.cmp(&other.kind))
            .then_with(|| self.file.cmp(&other.file))
            .then_with(|| self.line.cmp(&other.line))
            .then_with(|| self.type_name.cmp(&other.type_name))
            .then_with(|| self.method_name.cmp(&other.method_name))
    }
}

impl PartialOrd for AstFinding {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Lightweight multi-file AST workspace index metrics (zero compilation).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WorkspaceIndexStats {
    /// Rust `impl` blocks resolved to a `struct` declared in another file.
    pub cross_file_impls: usize,
    /// Rust wrapper fields (`Arc<Mutex<Inner>>`, `Box<Inner>`, etc.) resolved to an inner struct.
    pub wrapper_inner_links: usize,
    /// TypeScript / Python subclasses linked to a superclass declared in another file.
    pub cross_file_superclasses: usize,
    /// TypeScript / Python `super.<method>()` / inherited helper teardown calls resolved across files.
    pub cross_file_super_calls: usize,
}

impl WorkspaceIndexStats {
    pub fn total_links(&self) -> usize {
        self.cross_file_impls
            + self.wrapper_inner_links
            + self.cross_file_superclasses
            + self.cross_file_super_calls
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AstScanReport {
    pub files_scanned: usize,
    pub rust_files: usize,
    pub ts_files: usize,
    pub py_files: usize,
    pub go_files: usize,
    pub java_files: usize,
    pub workspace_links: WorkspaceIndexStats,
    pub matrices: Vec<TypeStateMatrix>,
    pub outer_stateful_enums: Vec<OuterEnumSummary>,
    pub findings: Vec<AstFinding>,
    pub parse_errors: Vec<String>,
}

impl AstScanReport {
    pub fn high_count(&self) -> usize {
        self.findings
            .iter()
            .filter(|f| f.severity == Severity::High)
            .count()
    }

    /// Findings sorted deterministically from highest SNR priority (`signal_score` DESC) to lowest.
    pub fn prioritized_findings(&self) -> Vec<&AstFinding> {
        crate::ranking::prioritize_findings(&self.findings)
    }

    pub fn format_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n");
        out.push_str(&format!("  \"files_scanned\": {},\n", self.files_scanned));
        out.push_str(&format!("  \"rust_files\": {},\n", self.rust_files));
        out.push_str(&format!("  \"ts_files\": {},\n", self.ts_files));
        out.push_str(&format!("  \"py_files\": {},\n", self.py_files));
        out.push_str(&format!("  \"go_files\": {},\n", self.go_files));
        out.push_str(&format!("  \"java_files\": {},\n", self.java_files));
        out.push_str(&format!(
            "  \"workspace_links\": {{\"cross_file_impls\": {}, \"wrapper_inner_links\": {}, \"cross_file_superclasses\": {}, \"cross_file_super_calls\": {}}},\n",
            self.workspace_links.cross_file_impls,
            self.workspace_links.wrapper_inner_links,
            self.workspace_links.cross_file_superclasses,
            self.workspace_links.cross_file_super_calls,
        ));
        out.push_str(&format!("  \"finding_count\": {},\n", self.findings.len()));
        out.push_str(&format!("  \"high_finding_count\": {},\n", self.high_count()));
        out.push_str("  \"findings\": [\n");
        for (i, f) in self.findings.iter().enumerate() {
            let patterns_json: Vec<String> = f
                .patterns
                .iter()
                .map(|s| format!("\"{}\"", json_escape(s)))
                .collect();
            let fields_json: Vec<String> = f
                .fields
                .iter()
                .map(|s| format!("\"{}\"", json_escape(s)))
                .collect();
            let method_json = match &f.method_name {
                Some(m) => format!("\"{}\"", json_escape(m)),
                None => "null".to_string(),
            };
            let scope_json = match &f.caller_scope {
                Some(s) => format!("\"{}\"", json_escape(s)),
                None => "null".to_string(),
            };
            out.push_str(&format!(
                "    {{\n      \"severity\": \"{}\",\n      \"signal_score\": {},\n      \"kind\": \"{}\",\n      \"patterns\": [{}],\n      \"language\": \"{}\",\n      \"file\": \"{}\",\n      \"line\": {},\n      \"type_name\": \"{}\",\n      \"method_name\": {},\n      \"caller_scope\": {},\n      \"fields\": [{}],\n      \"summary\": \"{}\",\n      \"fix_hint\": \"{}\"\n    }}{}\n",
                f.severity.as_str(),
                f.signal_score(),
                f.kind.as_str(),
                patterns_json.join(", "),
                f.language.as_str(),
                json_escape(&f.file),
                f.line,
                json_escape(&f.type_name),
                method_json,
                scope_json,
                fields_json.join(", "),
                json_escape(&f.summary),
                json_escape(&f.fix_hint),
                if i + 1 < self.findings.len() { "," } else { "" }
            ));
        }
        out.push_str("  ],\n");

        out.push_str("  \"matrices\": [\n");
        for (i, m) in self.matrices.iter().enumerate() {
            out.push_str(&format!(
                "    {{\n      \"file\": \"{}\",\n      \"line\": {},\n      \"language\": \"{}\",\n      \"type_name\": \"{}\",\n      \"combo_states\": {},\n      \"suppressed_clippy_bools\": {},\n      \"has_teardown_method\": {},\n      \"state_fields\": [",
                json_escape(&m.file),
                m.line,
                m.language.as_str(),
                json_escape(&m.type_name),
                m.combo_states,
                m.suppressed_clippy_bools,
                m.has_teardown_method
            ));
            for (fi, sf) in m.state_fields.iter().enumerate() {
                out.push_str(&format!(
                    "{{\"name\": \"{}\", \"type\": \"{}\", \"kind\": \"{}\", \"populated_in\": {}, \"cleared_in\": {}, \"guarded_in\": {}}}",
                    json_escape(&sf.name),
                    json_escape(&sf.ty),
                    json_escape(&sf.kind),
                    json_str_set(&sf.populated_in),
                    json_str_set(&sf.cleared_in),
                    json_str_set(&sf.guarded_in),
                ));
                if fi + 1 < m.state_fields.len() {
                    out.push_str(", ");
                }
            }
            out.push_str("],\n      \"methods\": [");
            for (mi, meth) in m.methods.iter().enumerate() {
                out.push_str(&format!(
                    "{{\"name\": \"{}\", \"line\": {}, \"is_async\": {}, \"is_teardown\": {}, \"populates\": {}, \"clears\": {}, \"guards\": {}, \"reads\": {}, \"await_points\": {}, \"early_exits\": {}}}",
                    json_escape(&meth.method_name),
                    meth.line,
                    meth.is_async,
                    meth.is_teardown,
                    json_str_set(&meth.populates),
                    json_str_set(&meth.clears),
                    json_str_set(&meth.guards),
                    json_str_set(&meth.reads),
                    meth.await_points,
                    meth.early_exits,
                ));
                if mi + 1 < m.methods.len() {
                    out.push_str(", ");
                }
            }
            out.push_str(&format!(
                "]\n    }}{}\n",
                if i + 1 < self.matrices.len() { "," } else { "" }
            ));
        }
        out.push_str("  ],\n");
        out.push_str("  \"outer_stateful_enums\": [\n");
        for (i, e) in self.outer_stateful_enums.iter().enumerate() {
            let fns_json: Vec<String> = e
                .methods_or_fns
                .iter()
                .map(|s| format!("\"{}\"", json_escape(s)))
                .collect();
            out.push_str(&format!(
                "    {{\"file\": \"{}\", \"line\": {}, \"name\": \"{}\", \"variant_count\": {}, \"has_transition_logic\": {}, \"is_serde_dto\": {}, \"methods_or_fns\": [{}]}}{}\n",
                json_escape(&e.file),
                e.line,
                json_escape(&e.name),
                e.variant_count,
                e.has_transition_logic,
                e.is_serde_dto,
                fns_json.join(", "),
                if i + 1 < self.outer_stateful_enums.len() {
                    ","
                } else {
                    ""
                }
            ));
        }
        out.push_str("  ],\n");
        out.push_str(&format!(
            "  \"parse_errors\": [{}]\n",
            self.parse_errors
                .iter()
                .map(|e| format!("\"{}\"", json_escape(e)))
                .collect::<Vec<_>>()
                .join(", ")
        ));
        out.push_str("}\n");
        out
    }
}

fn json_str_set(set: &BTreeSet<String>) -> String {
    let items: Vec<String> = set
        .iter()
        .map(|s| format!("\"{}\"", json_escape(s)))
        .collect();
    format!("[{}]", items.join(", "))
}

pub(crate) fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}
