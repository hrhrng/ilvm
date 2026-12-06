use std::collections::BTreeMap;

use crate::ast::{EffectDecl, Expr, InvariantDecl, MigrateDecl, Param, StateField, TypeExpr};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrModule {
    pub name: String,
    pub version: u64,
    pub enums: BTreeMap<String, Vec<String>>,
    pub state_name: String,
    pub fields: Vec<StateField>,
    pub effects: BTreeMap<String, EffectDecl>,
    pub invariants: Vec<InvariantDecl>,
    pub flows: Vec<IrFlow>,
    pub migrations: Vec<MigrateDecl>,
}

impl IrModule {
    pub fn find_checkpoint(&self, label: &str) -> Option<(&IrFlow, &IrCheckpoint)> {
        for flow in &self.flows {
            for cp in &flow.checkpoints {
                if cp.label == label {
                    return Some((flow, cp));
                }
            }
        }
        None
    }

    pub fn all_checkpoints(&self) -> Vec<(&IrFlow, &IrCheckpoint)> {
        let mut out = Vec::new();
        for flow in &self.flows {
            for cp in &flow.checkpoints {
                out.push((flow, cp));
            }
        }
        out
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrFlow {
    pub name: String,
    pub params: Vec<Param>,
    pub requires: Option<Expr>,
    pub start: Vec<IrAction>,
    pub checkpoints: Vec<IrCheckpoint>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrCheckpoint {
    pub label: String,
    pub variant_name: String,
    pub live_locals: Vec<(String, TypeExpr)>,
    pub effect: String,
    pub args: Vec<Expr>,
    pub bind: Option<(String, TypeExpr)>,
    pub on_ok: Vec<IrAction>,
    pub on_rejected: Vec<IrAction>,
    pub on_ambiguous: Vec<IrAction>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IrAction {
    Let {
        name: String,
        expr: Expr,
    },
    Assign {
        field: String,
        expr: Expr,
    },
    SetInsert {
        field: String,
        expr: Expr,
    },
    SetRemove {
        field: String,
        expr: Expr,
    },
    If {
        cond: Expr,
        then_actions: Vec<IrAction>,
        else_actions: Vec<IrAction>,
    },
    ParkAt {
        checkpoint: String,
        captured_locals: Vec<String>,
        effect: String,
        args: Vec<Expr>,
    },
    ReturnOk(Option<Expr>),
    ReturnErr(String),
}

pub fn to_pascal_case(s: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in s.chars() {
        if ch == '_' || ch == '-' {
            cap = true;
        } else if cap {
            out.extend(ch.to_uppercase());
            cap = false;
        } else {
            out.push(ch);
        }
    }
    out
}
