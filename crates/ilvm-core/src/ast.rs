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
pub struct Diagnostic {
    pub span: Option<Span>,
    pub code: String,
    pub message: String,
}

impl Diagnostic {
    pub fn new(span: Option<Span>, code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            span,
            code: code.into(),
            message: message.into(),
        }
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.span {
            Some(span) => write!(f, "[{}] at {}: {}", self.code, span, self.message),
            None => write!(f, "[{}] {}", self.code, self.message),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module {
    pub name: String,
    pub version: u64,
    pub types: Vec<TypeDecl>,
    pub structs: Vec<StructDecl>,
    pub functions: Vec<FnDecl>,
    pub state: StateDecl,
    pub effects: Vec<EffectDecl>,
    pub invariants: Vec<InvariantDecl>,
    pub liveness: Vec<LivenessDecl>,
    pub flows: Vec<FlowDecl>,
    pub interrupts: Vec<InterruptDecl>,
    pub migrations: Vec<MigrateDecl>,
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

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LivenessDecl {
    pub id: String,
    pub description: String,
    /// Optional trigger predicate `P` in `P ~> Q`; `None` means unconditional `<> Q`.
    pub trigger: Option<Expr>,
    /// Goal predicate `Q` that must eventually hold.
    pub goal: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlowDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub required_caps: Vec<String>,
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
