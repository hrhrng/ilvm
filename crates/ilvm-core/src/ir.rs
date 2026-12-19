use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    ClusterDecl, EffectDecl, Expr, FnDecl, InvariantDecl, LivenessDecl, MigrateDecl, Param,
    StateField, TypeExpr,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrModule {
    pub name: String,
    pub version: u64,
    pub enums: BTreeMap<String, Vec<String>>,
    pub structs: BTreeMap<String, Vec<Param>>,
    /// Data-independent host payload types (`type T = opaque` / `opaque type T`).
    pub opaques: BTreeSet<String>,
    pub functions: BTreeMap<String, FnDecl>,
    pub state_name: String,
    pub fields: Vec<StateField>,
    pub effects: BTreeMap<String, EffectDecl>,
    pub invariants: Vec<InvariantDecl>,
    pub liveness: Vec<LivenessDecl>,
    pub flows: Vec<IrFlow>,
    pub migrations: Vec<MigrateDecl>,
    pub cluster: Option<ClusterDecl>,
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

    /// Names of all `hidden` state fields declared on this module.
    pub fn hidden_fields(&self) -> Vec<&str> {
        self.fields
            .iter()
            .filter(|f| f.hidden)
            .map(|f| f.name.as_str())
            .collect()
    }

    /// Names of all initially observable (non-`hidden`, non-`ghost`) state fields.
    pub fn observable_fields(&self) -> Vec<&str> {
        self.fields
            .iter()
            .filter(|f| !f.hidden && !f.ghost)
            .map(|f| f.name.as_str())
            .collect()
    }

    /// All `hidden` state fields deterministically revealed by executing `flow_name`
    /// (union of flow-level `reveals(...)` and `reveals(...)` on effects invoked at checkpoints).
    pub fn flow_reveals(&self, flow_name: &str) -> Vec<&str> {
        let Some(flow) = self.flows.iter().find(|f| f.name == flow_name) else {
            return Vec::new();
        };
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        for r in &flow.reveals {
            if seen.insert(r.as_str()) {
                out.push(r.as_str());
            }
        }
        for cp in &flow.checkpoints {
            if let Some(eff) = self.effects.get(&cp.effect) {
                for r in &eff.reveals {
                    if seen.insert(r.as_str()) {
                        out.push(r.as_str());
                    }
                }
            }
            if let Some(q) = &cp.quorum {
                for br in &q.branches {
                    if let Some(eff) = self.effects.get(&br.effect) {
                        for r in &eff.reveals {
                            if seen.insert(r.as_str()) {
                                out.push(r.as_str());
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// Names of all flows that mutate at least one `hidden` state field (directly in actions,
    /// checkpoint handlers, interrupts, or via an invoked effect's `apply` block).
    pub fn hidden_mutating_flows(&self) -> Vec<&str> {
        let hidden: BTreeSet<&str> = self.hidden_fields().into_iter().collect();
        if hidden.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for flow in &self.flows {
            let mut mutates = actions_mutate_any(&flow.start, &hidden);
            if !mutates {
                for cp in &flow.checkpoints {
                    if actions_mutate_any(&cp.on_ok, &hidden)
                        || actions_mutate_any(&cp.on_rejected, &hidden)
                        || actions_mutate_any(&cp.on_ambiguous, &hidden)
                        || cp
                            .interrupts
                            .iter()
                            .any(|ir| actions_mutate_any(&ir.actions, &hidden))
                    {
                        mutates = true;
                        break;
                    }
                    if let Some(eff) = self.effects.get(&cp.effect)
                        && stmts_mutate_any(&eff.apply, &hidden)
                    {
                        mutates = true;
                        break;
                    }
                    if let Some(q) = &cp.quorum
                        && q.branches.iter().any(|br| {
                            self.effects
                                .get(&br.effect)
                                .is_some_and(|e| stmts_mutate_any(&e.apply, &hidden))
                        })
                    {
                        mutates = true;
                        break;
                    }
                }
            }
            if mutates {
                out.push(flow.name.as_str());
            }
        }
        out
    }
}

fn actions_mutate_any(actions: &[IrAction], target_fields: &BTreeSet<&str>) -> bool {
    for a in actions {
        match a {
            IrAction::Assign { field, .. }
            | IrAction::SetInsert { field, .. }
            | IrAction::MapInsert { field, .. }
            | IrAction::SetRemove { field, .. } => {
                if target_fields.contains(field.as_str()) {
                    return true;
                }
            }
            IrAction::If {
                then_actions,
                else_actions,
                ..
            } => {
                if actions_mutate_any(then_actions, target_fields)
                    || actions_mutate_any(else_actions, target_fields)
                {
                    return true;
                }
            }
            IrAction::Let { .. }
            | IrAction::ParkAt { .. }
            | IrAction::ParkQuorum { .. }
            | IrAction::ReturnOk(_)
            | IrAction::ReturnErr(_) => {}
        }
    }
    false
}

fn stmts_mutate_any(stmts: &[crate::ast::Stmt], target_fields: &BTreeSet<&str>) -> bool {
    use crate::ast::Stmt;
    for s in stmts {
        match s {
            Stmt::Assign { field, .. }
            | Stmt::SetInsert { field, .. }
            | Stmt::MapInsert { field, .. }
            | Stmt::SetRemove { field, .. } => {
                if target_fields.contains(field.as_str()) {
                    return true;
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_mutate_any(then_body, target_fields)
                    || stmts_mutate_any(else_body, target_fields)
                {
                    return true;
                }
            }
            Stmt::For { body, .. } => {
                if stmts_mutate_any(body, target_fields) {
                    return true;
                }
            }
            Stmt::Perform { handlers, .. } => {
                if handlers
                    .iter()
                    .any(|h| stmts_mutate_any(&h.body, target_fields))
                {
                    return true;
                }
            }
            Stmt::Quorum { handlers, .. } => {
                if handlers
                    .iter()
                    .any(|h| stmts_mutate_any(&h.body, target_fields))
                {
                    return true;
                }
            }
            Stmt::Let { .. } | Stmt::Return { .. } => {}
        }
    }
    false
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrFlow {
    pub name: String,
    pub params: Vec<Param>,
    /// Optional list of `hidden` state fields revealed by invoking this flow (`reveals(...)`).
    pub reveals: Vec<String>,
    pub requires: Option<Expr>,
    pub start: Vec<IrAction>,
    pub checkpoints: Vec<IrCheckpoint>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrQuorumBranch {
    pub effect: String,
    pub args: Vec<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrQuorumSpec {
    pub required: usize,
    pub branches: Vec<IrQuorumBranch>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrInterrupt {
    pub name: String,
    pub actions: Vec<IrAction>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrCheckpoint {
    pub label: String,
    pub variant_name: String,
    pub live_locals: Vec<(String, TypeExpr)>,
    pub effect: String,
    pub args: Vec<Expr>,
    pub bind: Option<(String, TypeExpr)>,
    /// Optional variable binding for typed `Rejected(code)` error enum.
    pub rejected_bind: Option<(String, TypeExpr)>,
    /// Present for structured `quorum(k of n)` checkpoints (`1 of n` = race, `n of n` = parallel).
    pub quorum: Option<IrQuorumSpec>,
    /// Interrupt handlers (`on <signal> while @<label> { ... }`) active while parked here.
    pub interrupts: Vec<IrInterrupt>,
    pub on_ok: Vec<IrAction>,
    pub on_rejected: Vec<IrAction>,
    pub on_ambiguous: Vec<IrAction>,
}

impl IrCheckpoint {
    pub fn is_mutating(&self, ir: &IrModule) -> bool {
        if let Some(q) = &self.quorum {
            q.branches.iter().any(|b| {
                ir.effects
                    .get(&b.effect)
                    .is_some_and(|e| e.kind == crate::ast::EffectKind::Mutating)
            })
        } else {
            ir.effects
                .get(&self.effect)
                .is_some_and(|e| e.kind == crate::ast::EffectKind::Mutating)
        }
    }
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
    MapInsert {
        field: String,
        key: Expr,
        value: Expr,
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
    ParkQuorum {
        checkpoint: String,
        captured_locals: Vec<String>,
        required: usize,
        branches: Vec<IrQuorumBranch>,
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
