//! Canonical Translation-Validation (TV) target AST model (pure, zero I/O).
//!
//! Populated by independent target-language AST parsers (`syn` for Rust, `oxc_parser` for
//! TypeScript, `tree-sitter-go` for Go, `tree-sitter-java` for Java) in `ilvm-scan::tv_extract`,
//! and consumed by `emit::lean_tv` to emit Official Lean 4 strong-bisimulation proofs over the
//! **actual emitted target source code** — moving `emit/rust.rs`, `emit/typescript.rs`,
//! `emit/go.rs`, and `emit/java.rs` out of the TCB.

use std::collections::BTreeMap;

use crate::ast::TypeExpr;
use crate::ir::{IrModule, to_pascal_case};

/// Target language whose real emitted source code was parsed for Translation Validation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TvLanguage {
    Rust,
    TypeScript,
    Go,
    Java,
}

impl TvLanguage {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::TypeScript => "ts",
            Self::Go => "go",
            Self::Java => "java",
        }
    }

    pub fn pascal_name(self) -> &'static str {
        match self {
            Self::Rust => "Rust",
            Self::TypeScript => "TypeScript",
            Self::Go => "Go",
            Self::Java => "Java",
        }
    }
}

/// Extracted low-level bitmask set operator from real emitted target code (e.g., Rust `NodeIdSet`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TvBitmaskOp {
    /// Exact bitwise OR of `1u64 << tag`: `s.0 |= (1u64 << tag)`
    BitOrMask,
    /// Exact bitwise AND-NOT of `1u64 << tag`: `s.0 &= !(1u64 << tag)`
    BitAndNotMask,
    /// Exact bitwise test `(s.0 & (1u64 << tag)) != 0`
    BitTestMask,
    /// Bitwise XOR `s.0 ^= mask` (bug if used for insert/remove!)
    BitXorMask,
    /// No-op leaving bits unchanged (bug if used for insert/remove!)
    NoOp,
    /// Any other unexpected / corrupted bitwise expression
    Corrupted(String),
}

/// Extracted implementation of a bitmask enum set (`struct <Enum>Set(u64)`) from target AST.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TvBitmaskSetImpl {
    pub enum_name: String,
    pub insert_op: TvBitmaskOp,
    pub remove_op: TvBitmaskOp,
    pub contains_op: TvBitmaskOp,
    pub len_uses_popcnt: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TvBinOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Add,
    Sub,
}

/// Canonical pure expression lifted directly from parsed target-language AST.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TvExpr {
    BoolLit(bool),
    IntLit(u64),
    StrLit(String),
    EnumLit {
        enum_name: String,
        variant: String,
    },
    NoneLit,
    SomeExpr(Box<TvExpr>),
    OpaqueLit(String),
    SetEmpty {
        enum_name: String,
    },
    SetLit {
        enum_name: String,
        elems: Vec<TvExpr>,
    },
    MapEmpty,
    StateField(String),
    LocalVar(String),
    Not(Box<TvExpr>),
    BinOp {
        op: TvBinOp,
        lhs: Box<TvExpr>,
        rhs: Box<TvExpr>,
    },
    SetContains {
        target: Box<TvExpr>,
        elem: Box<TvExpr>,
    },
    SetLen(Box<TvExpr>),
    SetInsert {
        target: Box<TvExpr>,
        elem: Box<TvExpr>,
    },
    SetRemove {
        target: Box<TvExpr>,
        elem: Box<TvExpr>,
    },
    MapInsert {
        target: Box<TvExpr>,
        key: Box<TvExpr>,
        val: Box<TvExpr>,
    },
    MapContainsKey {
        target: Box<TvExpr>,
        key: Box<TvExpr>,
    },
    MapGet {
        target: Box<TvExpr>,
        key: Box<TvExpr>,
    },
    OptionIsSome(Box<TvExpr>),
    OptionIsNone(Box<TvExpr>),
    SecretWrap(Box<TvExpr>),
    StructLit {
        struct_name: String,
        fields: Vec<(String, TvExpr)>,
    },
    FieldAccess {
        base: Box<TvExpr>,
        field: String,
    },
    FnCall {
        name: String,
        args: Vec<TvExpr>,
    },
    IfExpr {
        cond: Box<TvExpr>,
        then_expr: Box<TvExpr>,
        else_expr: Box<TvExpr>,
    },
    /// Finite enum domain `[E::V1, E::V2, ...]` for quantifiers.
    EnumAll(String),
    /// Quantifier (`forall` / `exists`) over a finite enum, set, or map domain.
    Quantifier {
        is_forall: bool,
        var: String,
        domain: Box<TvExpr>,
        body: Box<TvExpr>,
    },
    /// Unrecognized / mutated target expression — intentionally fails Lean proof (fail-closed!).
    Unrecognized(String),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TvFrameCtor {
    /// Canonical checkpoint label in snake_case (e.g. `"bump"`, `"ec_put"`).
    pub checkpoint_label: String,
    /// Captured local variable expressions keyed by canonical snake_case local name.
    pub fields: Vec<(String, TvExpr)>,
    pub is_quorum: bool,
}

/// Canonical imperative statement lifted directly from parsed target-language `step` / `execute`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TvStmt {
    Let {
        name: String,
        expr: TvExpr,
    },
    AssignField {
        field: String,
        expr: TvExpr,
    },
    SetInsert {
        field: String,
        elem: TvExpr,
    },
    SetRemove {
        field: String,
        elem: TvExpr,
    },
    MapInsert {
        field: String,
        key: TvExpr,
        val: TvExpr,
    },
    If {
        cond: TvExpr,
        then_stmts: Vec<TvStmt>,
        else_stmts: Vec<TvStmt>,
    },
    SetFrame {
        frame: Option<TvFrameCtor>,
    },
    EmitEffect {
        effect_name: String,
        args: Vec<(String, TvExpr)>,
    },
    SetFinished,
    Reject(String),
}

/// Extracted `Start<Flow>` arm from target-language `step`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TvFlowArm {
    pub flow_name: String,
    pub requires_idle: bool,
    pub params: Vec<String>,
    pub guards: Vec<TvExpr>,
    pub stmts: Vec<TvStmt>,
}

/// Outcome arm kind extracted from target-language `Resume` handler.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TvOutcomeKind {
    EffectOk {
        effect_name: String,
        bind_var: Option<String>,
    },
    Rejected {
        effect_name: Option<String>,
        code_var: Option<String>,
    },
    Ambiguous,
    StaleRead {
        bind_var: Option<String>,
    },
    Cancel,
    Interrupt {
        name: String,
    },
}

/// Extracted single-checkpoint `Resume` outcome arm from target-language `step`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TvResumeArm {
    pub checkpoint_label: String,
    pub captured_vars: Vec<String>,
    pub outcome: TvOutcomeKind,
    pub stmts: Vec<TvStmt>,
}

/// Extracted quorum `ResumeBranch` checkpoint handler from target-language `step`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TvQuorumArm {
    pub checkpoint_label: String,
    pub captured_vars: Vec<String>,
    pub required_k: u64,
    pub branch_count: usize,
    pub checks_bounds: bool,
    pub checks_dup_bit: bool,
    pub on_met_stmts: Vec<TvStmt>,
    pub on_amb_stmts: Vec<TvStmt>,
    pub on_fail_stmts: Vec<TvStmt>,
}

/// Extracted `InMemoryPort::execute` effect-apply mutations from target-language source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TvEffectApply {
    pub effect_name: String,
    pub params: Vec<String>,
    pub apply_on_ok: Vec<TvStmt>,
    pub apply_on_ambiguous: Vec<TvStmt>,
}

/// Extracted runtime invariant check from target-language `check_state_invariants`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TvInvariantCheck {
    pub id: String,
    pub expr: TvExpr,
}

/// Complete target-language transition semantics parsed purely from the emitted source file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TvExtractedModel {
    pub language: TvLanguage,
    pub source_label: String,
    pub bitmask_sets: Vec<TvBitmaskSetImpl>,
    pub initial_fields: BTreeMap<String, TvExpr>,
    pub invariants: Vec<TvInvariantCheck>,
    pub flow_arms: Vec<TvFlowArm>,
    pub resume_arms: Vec<TvResumeArm>,
    pub interrupt_arms: Vec<TvResumeArm>,
    pub quorum_arms: Vec<TvQuorumArm>,
    pub effect_applies: Vec<TvEffectApply>,
    pub parse_warnings: Vec<String>,
}

/// Pure structural naming/typing schema derived from `.ilvm` declarations (types, field names,
/// flow/checkpoint/effect names) — contains ZERO transition bodies, guards, or mutations.
#[derive(Debug, Clone)]
pub struct TvTypeSchema {
    pub module_name: String,
    pub version: u64,
    pub state_name: String,
    pub enums: BTreeMap<String, Vec<String>>,
    pub opaques: Vec<String>,
    pub fields: BTreeMap<String, TypeExpr>,
    /// Canonical mapping from camelCase/PascalCase field name -> snake_case field name.
    pub field_aliases: BTreeMap<String, String>,
    /// Canonical mapping from PascalCase flow variant (`StartMigrate`) -> snake_case flow name (`migrate`).
    pub flow_variants: BTreeMap<String, String>,
    /// Canonical mapping from checkpoint variant (`V1_Bump`, `v1_bump`) -> snake_case label (`bump`).
    pub cp_variants: BTreeMap<String, String>,
    /// Checkpoint captured-local aliases (`bumpOld`, `BumpOld` -> `old`) keyed by checkpoint label.
    pub cp_local_aliases: BTreeMap<String, BTreeMap<String, String>>,
    /// Canonical mapping from PascalCase effect name (`BumpFence`) -> snake_case effect name (`bump_fence`).
    pub effect_variants: BTreeMap<String, String>,
    /// Effect parameter names per snake_case effect name.
    pub effect_params: BTreeMap<String, Vec<String>>,
    /// Effect Ok outcome variant (`BumpFenceOk`) -> snake_case effect name (`bump_fence`).
    pub outcome_ok_variants: BTreeMap<String, String>,
    /// Flow parameter aliases (`startMigrateTarget`, `StartMigrateTarget` -> `target`) keyed by flow name.
    pub flow_param_aliases: BTreeMap<String, BTreeMap<String, String>>,
    /// Pure helper function aliases (`isToolAllowed` -> `is_tool_allowed`).
    pub fn_aliases: BTreeMap<String, String>,
    /// Interrupt variant aliases (`InterruptUserCancel`, `InputInterruptUserCancel` -> `user_cancel`).
    pub interrupt_variants: BTreeMap<String, String>,
    /// Struct type names and their canonical field names.
    pub structs: BTreeMap<String, Vec<String>>,
    /// Effect typed-rejection outcome variants (`ChargeCardRejected`, `OutcomeChargeCardRejected` -> `charge_card`).
    pub outcome_rej_variants: BTreeMap<String, String>,
}

impl TvTypeSchema {
    pub fn from_ir(ir: &IrModule) -> Self {
        let mut field_aliases = BTreeMap::new();
        let mut fields = BTreeMap::new();
        for f in &ir.fields {
            fields.insert(f.name.clone(), f.ty.clone());
            field_aliases.insert(f.name.clone(), f.name.clone());
            field_aliases.insert(to_pascal_case(&f.name), f.name.clone());
            field_aliases.insert(to_camel_case(&f.name), f.name.clone());
        }

        let mut flow_variants = BTreeMap::new();
        let mut flow_param_aliases = BTreeMap::new();
        for fl in &ir.flows {
            let v = format!("Start{}", to_pascal_case(&fl.name));
            flow_variants.insert(v.clone(), fl.name.clone());
            flow_variants.insert(format!("Input{v}"), fl.name.clone());
            let mut pa = BTreeMap::new();
            for p in &fl.params {
                pa.insert(p.name.clone(), p.name.clone());
                pa.insert(to_camel_case(&p.name), p.name.clone());
                pa.insert(
                    format!("{}{}", to_camel_case(&v), to_pascal_case(&p.name)),
                    p.name.clone(),
                );
                pa.insert(
                    format!("{}{}", v, to_pascal_case(&p.name)),
                    p.name.clone(),
                );
            }
            flow_param_aliases.insert(fl.name.clone(), pa);
        }

        let mut cp_variants = BTreeMap::new();
        let mut cp_local_aliases = BTreeMap::new();
        for (_, cp) in ir.all_checkpoints() {
            let rust_v = format!("V{}_{}", ir.version, cp.variant_name);
            let str_v = format!("v{}_{}", ir.version, cp.label);
            cp_variants.insert(rust_v, cp.label.clone());
            cp_variants.insert(str_v, cp.label.clone());
            cp_variants.insert(cp.variant_name.clone(), cp.label.clone());
            cp_variants.insert(cp.label.clone(), cp.label.clone());

            let mut la = BTreeMap::new();
            let cp_pascal = to_pascal_case(&cp.label);
            let cp_camel = to_camel_case(&cp.label);
            for (ln, _) in &cp.live_locals {
                la.insert(ln.clone(), ln.clone());
                la.insert(to_camel_case(ln), ln.clone());
                la.insert(format!("{cp_pascal}{}", to_pascal_case(ln)), ln.clone());
                la.insert(format!("{cp_camel}{}", to_pascal_case(ln)), ln.clone());
            }
            cp_local_aliases.insert(cp.label.clone(), la);
        }

        let mut effect_variants = BTreeMap::new();
        let mut effect_params = BTreeMap::new();
        let mut outcome_ok_variants = BTreeMap::new();
        let mut outcome_rej_variants = BTreeMap::new();
        for (ename, edecl) in &ir.effects {
            let ep = to_pascal_case(ename);
            effect_variants.insert(ep.clone(), ename.clone());
            effect_variants.insert(format!("Effect{ep}"), ename.clone());
            effect_variants.insert(ename.clone(), ename.clone());
            outcome_ok_variants.insert(format!("{ep}Ok"), ename.clone());
            outcome_ok_variants.insert(format!("Outcome{ep}Ok"), ename.clone());
            outcome_rej_variants.insert(format!("{ep}Rejected"), ename.clone());
            outcome_rej_variants.insert(format!("Outcome{ep}Rejected"), ename.clone());
            effect_params.insert(
                ename.clone(),
                edecl.params.iter().map(|p| p.name.clone()).collect(),
            );
        }

        let mut fn_aliases = BTreeMap::new();
        for fname in ir.functions.keys() {
            fn_aliases.insert(fname.clone(), fname.clone());
            fn_aliases.insert(to_camel_case(fname), fname.clone());
            fn_aliases.insert(to_pascal_case(fname), fname.clone());
        }

        let mut interrupt_variants = BTreeMap::new();
        for (_, cp) in ir.all_checkpoints() {
            for intr in &cp.interrupts {
                let ip = to_pascal_case(&intr.name);
                interrupt_variants.insert(format!("Interrupt{ip}"), intr.name.clone());
                interrupt_variants.insert(format!("InputInterrupt{ip}"), intr.name.clone());
                interrupt_variants.insert(intr.name.clone(), intr.name.clone());
            }
        }

        let mut structs = BTreeMap::new();
        for (sname, sdecl) in &ir.structs {
            structs.insert(
                sname.clone(),
                sdecl.iter().map(|p| p.name.clone()).collect(),
            );
        }

        Self {
            module_name: ir.name.clone(),
            version: ir.version,
            state_name: ir.state_name.clone(),
            enums: ir.enums.clone(),
            opaques: ir.opaques.iter().cloned().collect(),
            fields,
            field_aliases,
            flow_variants,
            cp_variants,
            cp_local_aliases,
            effect_variants,
            effect_params,
            outcome_ok_variants,
            flow_param_aliases,
            fn_aliases,
            interrupt_variants,
            structs,
            outcome_rej_variants,
        }
    }

    pub fn resolve_field(&self, ident: &str) -> Option<String> {
        self.field_aliases.get(ident).cloned()
    }

    pub fn resolve_enum_variant(&self, enum_hint: Option<&str>, variant: &str) -> Option<(String, String)> {
        if let Some(eh) = enum_hint
            && let Some(vars) = self.enums.get(eh)
            && vars.iter().any(|v| v == variant)
        {
            return Some((eh.to_string(), variant.to_string()));
        }
        // Go prefixes enum constants with `<EnumName><Variant>`, e.g., `PhaseRunning`, `NodeIdNodeA`
        for (en, vars) in &self.enums {
            for v in vars {
                if variant == v || variant == &format!("{en}{v}") {
                    return Some((en.clone(), v.clone()));
                }
            }
        }
        None
    }
}

pub fn to_camel_case(s: &str) -> String {
    let pascal = to_pascal_case(s);
    let mut chars = pascal.chars();
    match chars.next() {
        None => String::new(),
        Some(first) => format!("{}{}", first.to_ascii_lowercase(), chars.as_str()),
    }
}
