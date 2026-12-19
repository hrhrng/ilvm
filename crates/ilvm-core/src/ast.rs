use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

impl fmt::Display for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SecondarySpan {
    pub file: Option<String>,
    pub span: Span,
    pub label: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DiagnosticExtra {
    pub span_len: Option<usize>,
    pub file: Option<String>,
    pub secondary_spans: Vec<SecondarySpan>,
    pub hint: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Option<Span>,
    pub code: String,
    pub message: String,
    /// Boxed optional rich metadata (file path, underline length, secondary spans, fix hints)
    /// so `size_of::<Diagnostic>()` stays compact (80 bytes) on hot `Result<T, Diagnostic>` paths.
    pub extra: Option<Box<DiagnosticExtra>>,
}

impl Diagnostic {
    pub fn new(span: Option<Span>, code: impl Into<String>, message: impl Into<String>) -> Self {
        let code = code.into();
        let hint = crate::diagnostics::default_hint_for_code(&code).map(str::to_string);
        let extra = hint.map(|h| {
            Box::new(DiagnosticExtra {
                hint: Some(h),
                ..DiagnosticExtra::default()
            })
        });
        Self {
            span,
            code,
            message: message.into(),
            extra,
        }
    }

    fn extra_mut(&mut self) -> &mut DiagnosticExtra {
        self.extra
            .get_or_insert_with(|| Box::new(DiagnosticExtra::default()))
    }

    pub fn span_len(&self) -> Option<usize> {
        self.extra.as_deref().and_then(|e| e.span_len)
    }

    pub fn file(&self) -> Option<&str> {
        self.extra.as_deref().and_then(|e| e.file.as_deref())
    }

    pub fn secondary_spans(&self) -> &[SecondarySpan] {
        self.extra
            .as_deref()
            .map(|e| e.secondary_spans.as_slice())
            .unwrap_or(&[])
    }

    pub fn hint(&self) -> Option<&str> {
        self.extra.as_deref().and_then(|e| e.hint.as_deref())
    }

    pub fn with_len(mut self, len: usize) -> Self {
        self.extra_mut().span_len = Some(len.max(1));
        self
    }

    pub fn with_file(mut self, file: impl Into<String>) -> Self {
        self.extra_mut().file = Some(file.into());
        self
    }

    pub fn with_secondary(
        mut self,
        file: Option<String>,
        span: Span,
        label: impl Into<String>,
    ) -> Self {
        self.extra_mut().secondary_spans.push(SecondarySpan {
            file,
            span,
            label: label.into(),
        });
        self
    }

    pub fn with_hint(mut self, hint: impl Into<String>) -> Self {
        self.extra_mut().hint = Some(hint.into());
        self
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.file(), self.span) {
            (Some(file), Some(span)) => {
                write!(f, "[{}] at {}:{}: {}", self.code, file, span, self.message)?;
            }
            (None, Some(span)) => {
                write!(f, "[{}] at {}: {}", self.code, span, self.message)?;
            }
            (Some(file), None) => {
                write!(f, "[{}] in {}: {}", self.code, file, self.message)?;
            }
            (None, None) => {
                write!(f, "[{}] {}", self.code, self.message)?;
            }
        }
        if let Some(hint) = self.hint() {
            write!(f, "\n  help: {hint}")?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportDecl {
    pub path: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module {
    pub name: String,
    pub version: u64,
    pub imports: Vec<ImportDecl>,
    pub types: Vec<TypeDecl>,
    pub structs: Vec<StructDecl>,
    pub opaques: Vec<OpaqueDecl>,
    pub functions: Vec<FnDecl>,
    pub state: StateDecl,
    pub effects: Vec<EffectDecl>,
    pub invariants: Vec<InvariantDecl>,
    pub liveness: Vec<LivenessDecl>,
    pub flows: Vec<FlowDecl>,
    pub interrupts: Vec<InterruptDecl>,
    pub migrations: Vec<MigrateDecl>,
    pub cluster: Option<ClusterDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpaqueDecl {
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDecl {
    pub name: String,
    pub variants: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructDecl {
    pub name: String,
    pub fields: Vec<Param>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    pub body: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InterruptDecl {
    pub name: String,
    pub checkpoint: String,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TypeExpr {
    Bool,
    U64,
    String,
    Unit,
    Set(Box<TypeExpr>),
    Map(Box<TypeExpr>, Box<TypeExpr>),
    Option(Box<TypeExpr>),
    Secret(Box<TypeExpr>),
    Named(String),
}

impl fmt::Display for TypeExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool => write!(f, "bool"),
            Self::U64 => write!(f, "u64"),
            Self::String => write!(f, "string"),
            Self::Unit => write!(f, "()"),
            Self::Set(inner) => write!(f, "set<{inner}>"),
            Self::Map(k, v) => write!(f, "map<{k}, {v}>"),
            Self::Option(inner) => write!(f, "option<{inner}>"),
            Self::Secret(inner) => write!(f, "secret<{inner}>"),
            Self::Named(name) => write!(f, "{name}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateDecl {
    pub name: String,
    pub fields: Vec<StateField>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateField {
    pub name: String,
    pub ty: TypeExpr,
    pub init: Expr,
    pub monotonic: bool,
    pub ghost: bool,
    /// TrueTime 3-state lease field (`Valid | Expired | Uncertain`); BFS injects adversarial
    /// clock-drift transitions (`Valid -> Uncertain -> Expired` and `Valid -> Expired`).
    pub lease: bool,
    /// Optional Eraser Lock-Set guarding lock field (`guarded_by(mu)`). Any flow or interrupt
    /// reading/writing this field while `mu == false` violates `INV_LOCK_GUARD_<field>` across
    /// BFS, Z3 SMT, TLA+, Lean 4, and generated `observe()` monitors.
    pub guarded_by: Option<String>,
    /// First-class epistemic observability modifier (`hidden`). Marks state fields that are
    /// initially hidden from an interacting agent/low observer until revealed by a flow or
    /// readonly effect declaring `reveals(<field>)`. Enables both 2-safety Non-Interference
    /// verification and deterministic POMDP belief-state `(obs, known_mask)` planning.
    pub hidden: bool,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EffectKind {
    ReadOnly,
    Mutating,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EffectDecl {
    pub kind: EffectKind,
    /// When `true` on a `readonly` effect, BFS injects adversarial `StaleRead` values
    /// (modeling Informer caches, read replicas, or stale local state).
    pub stale_allowed: bool,
    /// Optional parameter name acting as an idempotency key (`mutating idempotent(op_id)`).
    pub idempotent_key: Option<String>,
    pub name: String,
    pub params: Vec<Param>,
    pub ret: TypeExpr,
    /// Optional typed error enum for `Rejected(code)` outcomes (`rejects ErrCode`).
    pub rejects: Option<TypeExpr>,
    /// Optional capability required to invoke this effect (`requires_cap(CapName)`).
    pub requires_cap: Option<String>,
    /// Optional list of `hidden` state fields deterministically revealed by this effect (`reveals(f1, f2)`).
    pub reveals: Vec<String>,
    pub apply: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvariantDecl {
    pub id: String,
    pub description: String,
    pub expr: Expr,
    pub span: Span,
}

/// Fairness assumption for temporal liveness checking (`eventually`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub enum FairnessMode {
    /// No fairness assumptions: adversarial scheduling may starve any enabled action forever.
    None,
    /// Weak Fairness (WF): every fair progress action continuously enabled across a cycle must run.
    Weak,
    /// Strong Fairness (SF, Anvil OSDI 2024 ESR default): every fair progress action enabled
    /// infinitely often across a cycle must eventually run.
    #[default]
    Strong,
}

impl FairnessMode {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "none" | "unfair" => Some(Self::None),
            "weak" | "wf" | "weak_fair" => Some(Self::Weak),
            "strong" | "sf" | "strong_fair" => Some(Self::Strong),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Weak => "weak",
            Self::Strong => "strong",
        }
    }
}

impl fmt::Display for FairnessMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LivenessDecl {
    pub id: String,
    pub description: String,
    /// Optional per-property fairness override (`unfair` / `weak_fair` / `strong_fair`).
    /// When `None`, inherits `CheckConfig::fairness` (default `Strong`).
    pub fairness: Option<FairnessMode>,
    /// Optional trigger predicate `P` in `P ~> Q`; `None` means unconditional `<> Q`.
    pub trigger: Option<Expr>,
    /// Goal predicate `Q` that must eventually hold.
    pub goal: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RouteDelivery {
    /// Deliver message to every peer node `j != sender`.
    Broadcast,
    /// Deliver message to a single peer node `j != sender`.
    Unicast,
    /// Deliver reply back to the peer node that sent the message currently being handled.
    Reply,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClusterRouteDecl {
    pub effect: String,
    pub delivery: RouteDelivery,
    pub target_flow: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClusterInvariantKind {
    /// At most one node in the cluster satisfies `pred` at any global state.
    AtMostOne { pred: Expr },
    /// Any two nodes satisfying `guard` must agree on `value`.
    Agreement { guard: Expr, value: Expr },
    /// If any node satisfies `guard`, at least `min_nodes` nodes satisfy `witness`.
    QuorumSupport {
        guard: Expr,
        witness: Expr,
        min_nodes: usize,
    },
    /// Every node in the cluster satisfies `pred`.
    AllNodes { pred: Expr },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClusterInvariantDecl {
    pub id: String,
    pub description: String,
    pub kind: ClusterInvariantKind,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClusterQuantifier {
    /// Holds when EVERY node in the cluster satisfies `pred`.
    AllNodes,
    /// Holds when AT LEAST ONE node in the cluster satisfies `pred`.
    AnyNode,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClusterLivenessDecl {
    pub id: String,
    pub description: String,
    pub fairness: Option<FairnessMode>,
    pub trigger: Option<(ClusterQuantifier, Expr)>,
    pub goal_quantifier: ClusterQuantifier,
    pub goal: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClusterDecl {
    pub node_count: usize,
    pub routes: Vec<ClusterRouteDecl>,
    pub durable_fields: Vec<String>,
    pub invariants: Vec<ClusterInvariantDecl>,
    pub liveness: Vec<ClusterLivenessDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlowDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub required_caps: Vec<String>,
    /// Optional list of `hidden` state fields deterministically revealed by invoking this flow (`reveals(f1, f2)`).
    pub reveals: Vec<String>,
    pub requires: Option<Expr>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MigrateDecl {
    pub from_version: u64,
    pub to_version: u64,
    pub rules: Vec<MigrateRule>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MigrateRule {
    pub from_label: String,
    pub to_label: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OutcomePattern {
    Rejected,
    RejectedBind(String),
    Ambiguous,
    Both,
    Wildcard,
}

impl OutcomePattern {
    pub fn covers_rejected(&self) -> bool {
        matches!(
            self,
            Self::Rejected | Self::RejectedBind(_) | Self::Both | Self::Wildcard
        )
    }

    pub fn covers_ambiguous(&self) -> bool {
        matches!(self, Self::Ambiguous | Self::Both | Self::Wildcard)
    }

    pub fn rejected_bind(&self) -> Option<&str> {
        match self {
            Self::RejectedBind(name) => Some(name.as_str()),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OutcomeArm {
    pub pattern: OutcomePattern,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuorumBranch {
    pub effect: String,
    pub args: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QuorumOutcomePattern {
    QuorumMet,
    QuorumFailed,
    Ambiguous,
    FailedOrAmbiguous,
    Wildcard,
}

impl QuorumOutcomePattern {
    pub fn covers_met(self) -> bool {
        matches!(self, Self::QuorumMet)
    }

    pub fn covers_failed(self) -> bool {
        matches!(
            self,
            Self::QuorumFailed | Self::FailedOrAmbiguous | Self::Wildcard
        )
    }

    pub fn covers_ambiguous(self) -> bool {
        matches!(
            self,
            Self::Ambiguous | Self::FailedOrAmbiguous | Self::Wildcard
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuorumArm {
    pub pattern: QuorumOutcomePattern,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReturnValue {
    OkUnit,
    OkExpr(Expr),
    ErrMsg(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    Let {
        name: String,
        expr: Expr,
        span: Span,
    },
    Assign {
        field: String,
        expr: Expr,
        span: Span,
    },
    SetInsert {
        field: String,
        expr: Expr,
        span: Span,
    },
    MapInsert {
        field: String,
        key: Expr,
        value: Expr,
        span: Span,
    },
    SetRemove {
        field: String,
        expr: Expr,
        span: Span,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        span: Span,
    },
    /// Compile-time finite-domain iteration (`for x in EnumType { ... }` or `for x in set_expr { ... }`).
    /// Statically unrolled during `lower_module`, preserving guaranteed termination, zero-alloc codegen,
    /// and full Z3 / Lean 4 / TLC / `fast_bfs` compatibility.
    For {
        var: String,
        domain: QuantifierDomain,
        body: Vec<Stmt>,
        span: Span,
    },
    Perform {
        label: String,
        bind: Option<String>,
        effect: String,
        args: Vec<Expr>,
        handlers: Vec<OutcomeArm>,
        span: Span,
    },
    Quorum {
        label: String,
        required: usize,
        total: usize,
        branches: Vec<QuorumBranch>,
        handlers: Vec<QuorumArm>,
        span: Span,
    },
    Return {
        value: ReturnValue,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnaryOp {
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BinOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    And,
    Or,
    Implies,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QuantifierKind {
    ForAll,
    Exists,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum QuantifierDomain {
    Expr(Box<Expr>),
    EnumType(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Bool(bool),
    U64(u64),
    Str(String),
    Unit,
    None,
    Some(Box<Expr>),
    Secret(Box<Expr>),
    /// Host-supplied opaque payload placeholder (`opaque(TypeName)` or `opaque()`).
    /// Erased to a singleton value during BFS (Wolper Data Independence, 0 state explosion).
    Opaque(Option<String>),
    SetLit(Vec<Expr>),
    MapLit(Vec<(Expr, Expr)>),
    StructLit {
        struct_name: String,
        fields: Vec<(String, Expr)>,
    },
    Ident(String),
    EnumVariant {
        enum_name: String,
        variant: String,
    },
    FieldAccess {
        receiver: Box<Expr>,
        field: String,
    },
    FnCall {
        name: String,
        args: Vec<Expr>,
    },
    IfExpr {
        cond: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
    },
    Quantifier {
        kind: QuantifierKind,
        var: String,
        domain: QuantifierDomain,
        body: Box<Expr>,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<Expr>,
    },
}
