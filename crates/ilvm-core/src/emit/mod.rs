pub mod lean;
pub mod quint;
pub mod rust;
pub mod typescript;

use crate::ir::IrModule;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Target {
    Rust,
    TypeScript,
    Quint,
    Lean,
}

impl Target {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "rust" | "rs" => Some(Self::Rust),
            "ts" | "typescript" => Some(Self::TypeScript),
            "quint" | "qnt" => Some(Self::Quint),
            "lean" | "lean4" => Some(Self::Lean),
            _ => None,
        }
    }

    pub fn extension(self) -> &'static str {
        match self {
            Self::Rust => "rs",
            Self::TypeScript => "ts",
            Self::Quint => "qnt",
            Self::Lean => "lean",
        }
    }
}

pub fn emit_target(ir: &IrModule, target: Target) -> String {
    match target {
        Target::Rust => rust::emit_rust(ir),
        Target::TypeScript => typescript::emit_typescript(ir),
        Target::Quint => quint::emit_quint(ir),
        Target::Lean => lean::emit_lean(ir),
    }
}
