use std::collections::BTreeSet;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Language {
    Rust,
    TypeScript,
}

impl Language {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::TypeScript => "typescript",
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum FindingKind {
    ImplicitMultiFlagStateMachine,
    AsymmetricCleanup,
    EarlyReturnStateTear,
    AsyncAwaitCancelUnsafe,
}

impl FindingKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ImplicitMultiFlagStateMachine => "IMPLICIT_MULTI_FLAG_FSM",
            Self::AsymmetricCleanup => "ASYMMETRIC_CLEANUP",
            Self::EarlyReturnStateTear => "EARLY_RETURN_STATE_TEAR",
            Self::AsyncAwaitCancelUnsafe => "ASYNC_AWAIT_CANCEL_UNSAFE",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct AstStateField {
    pub name: String,
    pub ty: String,
    /// `"bool" | "atomic_bool" | "option" | "collection" | "timer" | "handle" | "once_lock"`
    pub kind: String,
    pub populated_in: BTreeSet<String>,
    pub cleared_in: BTreeSet<String>,
    pub read_in: BTreeSet<String>,
}

impl AstStateField {
    pub fn is_mutated(&self) -> bool {
        !self.populated_in.is_empty() || !self.cleared_in.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MethodFieldSummary {
    pub method_name: String,
    pub line: usize,
    pub is_async: bool,
    pub is_constructor: bool,
    pub is_teardown: bool,
    pub reads: BTreeSet<String>,
    pub populates: BTreeSet<String>,
    pub clears: BTreeSet<String>,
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
    pub language: Language,
    pub file: String,
    pub line: usize,
    pub type_name: String,
    pub method_name: Option<String>,
    pub fields: Vec<String>,
    pub summary: String,
    pub fix_hint: String,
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

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AstScanReport {
    pub files_scanned: usize,
    pub rust_files: usize,
    pub ts_files: usize,
    pub matrices: Vec<TypeStateMatrix>,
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

    pub fn format_json(&self) -> String {
        let mut out = String::new();
        out.push_str("{\n");
        out.push_str(&format!("  \"files_scanned\": {},\n", self.files_scanned));
        out.push_str(&format!("  \"rust_files\": {},\n", self.rust_files));
        out.push_str(&format!("  \"ts_files\": {},\n", self.ts_files));
        out.push_str(&format!("  \"finding_count\": {},\n", self.findings.len()));
        out.push_str(&format!("  \"high_finding_count\": {},\n", self.high_count()));
        out.push_str("  \"findings\": [\n");
        for (i, f) in self.findings.iter().enumerate() {
            let fields_json: Vec<String> = f
                .fields
                .iter()
                .map(|s| format!("\"{}\"", json_escape(s)))
                .collect();
            let method_json = match &f.method_name {
                Some(m) => format!("\"{}\"", json_escape(m)),
                None => "null".to_string(),
            };
            out.push_str(&format!(
                "    {{\n      \"severity\": \"{}\",\n      \"kind\": \"{}\",\n      \"language\": \"{}\",\n      \"file\": \"{}\",\n      \"line\": {},\n      \"type_name\": \"{}\",\n      \"method_name\": {},\n      \"fields\": [{}],\n      \"summary\": \"{}\",\n      \"fix_hint\": \"{}\"\n    }}{}\n",
                f.severity.as_str(),
                f.kind.as_str(),
                f.language.as_str(),
                json_escape(&f.file),
                f.line,
                json_escape(&f.type_name),
                method_json,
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
                    "{{\"name\": \"{}\", \"type\": \"{}\", \"kind\": \"{}\", \"populated_in\": {}, \"cleared_in\": {}}}",
                    json_escape(&sf.name),
                    json_escape(&sf.ty),
                    json_escape(&sf.kind),
                    json_str_set(&sf.populated_in),
                    json_str_set(&sf.cleared_in),
                ));
                if fi + 1 < m.state_fields.len() {
                    out.push_str(", ");
                }
            }
            out.push_str("],\n      \"methods\": [");
            for (mi, meth) in m.methods.iter().enumerate() {
                out.push_str(&format!(
                    "{{\"name\": \"{}\", \"line\": {}, \"is_async\": {}, \"is_teardown\": {}, \"populates\": {}, \"clears\": {}, \"reads\": {}, \"await_points\": {}, \"early_exits\": {}}}",
                    json_escape(&meth.method_name),
                    meth.line,
                    meth.is_async,
                    meth.is_teardown,
                    json_str_set(&meth.populates),
                    json_str_set(&meth.clears),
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

pub(crate) fn is_dto_or_config_name(name: &str) -> bool {
    const IGNORE_SUFFIXES: &[&str] = &[
        "Config",
        "Cfg",
        "Options",
        "Opts",
        "Args",
        "Request",
        "Response",
        "Summary",
        "Report",
        "Metrics",
        "Stats",
        "Capabilities",
        "Flags",
        "Spec",
        "Params",
        "Header",
        "Headers",
        "Record",
        "Row",
        "Dto",
        "Payload",
        "Policy",
        "Profile",
        "Input",
        "Output",
        "Meta",
        "Metadata",
        "Snapshot",
    ];
    IGNORE_SUFFIXES.iter().any(|s| name.ends_with(s))
}

pub(crate) fn is_teardown_method_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "drop"
            | "close"
            | "cleanup"
            | "clean_up"
            | "shutdown"
            | "abort"
            | "dispose"
            | "destroy"
            | "terminate"
            | "stop"
            | "teardown"
            | "tear_down"
            | "reset"
            | "cancel"
            | "release"
            | "abandon"
    ) || lower.starts_with("cleanup_")
        || lower.starts_with("close_")
        || lower.starts_with("abort_")
        || lower.starts_with("shutdown_")
        || lower.starts_with("terminate_")
        || lower.starts_with("abandon_")
        || lower.starts_with("implicit_close")
        || lower.ends_with("_cleanup")
        || lower.ends_with("_teardown")
}

pub(crate) fn is_constructor_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "new" | "constructor" | "default" | "from" | "with_config" | "build"
    ) || lower.starts_with("new_")
        || lower.starts_with("with_")
}
