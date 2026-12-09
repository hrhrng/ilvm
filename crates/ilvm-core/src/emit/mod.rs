pub mod go;
pub mod java;
pub mod lean;
pub mod lean_cluster;
pub mod lean_cluster_param;
pub mod lean_liveness;
pub mod lean_lowering;
pub mod lean_refinement;
pub mod lean_tv;
pub mod mermaid;
pub mod python;
pub mod quint;
pub mod rust;
pub mod smt;
pub mod test_harness;
pub mod tla;
pub mod tla_cluster;
pub mod typescript;

use crate::ir::IrModule;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Target {
    Rust,
    TypeScript,
    Python,
    Go,
    Java,
    Quint,
    Tla,
    Lean,
    Smt,
    Mermaid,
}

impl Target {
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "rust" | "rs" => Some(Self::Rust),
            "ts" | "typescript" => Some(Self::TypeScript),
            "py" | "python" | "python3" => Some(Self::Python),
            "go" | "golang" => Some(Self::Go),
            "java" => Some(Self::Java),
            "quint" | "qnt" => Some(Self::Quint),
            "tla" | "tla+" => Some(Self::Tla),
            "lean" | "lean4" => Some(Self::Lean),
            "smt" | "smt2" | "z3" | "cvc5" => Some(Self::Smt),
            "mermaid" | "mmd" => Some(Self::Mermaid),
            _ => None,
        }
    }

    pub fn extension(self) -> &'static str {
        match self {
            Self::Rust => "rs",
            Self::TypeScript => "ts",
            Self::Python => "py",
            Self::Go => "go",
            Self::Java => "java",
            Self::Quint => "qnt",
            Self::Tla => "tla",
            Self::Lean => "lean",
            Self::Smt => "smt2",
            Self::Mermaid => "mmd",
        }
    }

    pub fn output_file_name(self, ir: &IrModule) -> String {
        match self {
            Self::Java => format!("{}.java", java::java_class_name(ir)),
            _ => format!("{}_v{}.{}", ir.name, ir.version, self.extension()),
        }
    }
}

pub fn emit_target(ir: &IrModule, target: Target) -> String {
    match target {
        Target::Rust => rust::emit_rust(ir),
        Target::TypeScript => typescript::emit_typescript(ir),
        Target::Python => python::emit_python(ir),
        Target::Go => go::emit_go(ir),
        Target::Java => java::emit_java(ir),
        Target::Quint => quint::emit_quint(ir),
        Target::Tla => tla::emit_tla(ir),
        Target::Lean => lean::emit_lean(ir),
        Target::Smt => smt::emit_smt(ir),
        Target::Mermaid => mermaid::emit_mermaid(ir, None),
    }
}
