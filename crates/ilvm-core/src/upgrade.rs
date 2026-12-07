use std::collections::BTreeMap;

use crate::ast::Diagnostic;
use crate::checker::{
    ActiveFrame, CheckConfig, MachineState, build_initial_state, check_all_invariants, check_module,
};
use crate::ir::IrModule;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpgradeReport {
    pub from_version: u64,
    pub to_version: u64,
    pub checkpoint_mappings: BTreeMap<String, String>,
    pub states_migrated_and_verified: usize,
    pub issues: Vec<Diagnostic>,
}

impl UpgradeReport {
    pub fn is_compatible(&self) -> bool {
        self.issues.is_empty()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BidirectionalUpgradeReport {
    pub forward: UpgradeReport,
    pub rollback: UpgradeReport,
}

impl BidirectionalUpgradeReport {
    pub fn is_compatible(&self) -> bool {
        self.forward.is_compatible() && self.rollback.is_compatible()
    }
}

/// Verify rolling-upgrade safety from `v1` to `v2`:
/// 1. Every live checkpoint `@label` in `v1` must exist compatibly in `v2` or be mapped via `migrate v1 -> v2`.
/// 2. State schema evolution must not silently drop or change the type of existing persisted fields.
/// 3. Every reachable `v1` state migrated via the `v1 -> v2` lens must satisfy ALL `v2` invariants.
pub fn verify_upgrade(
    v1: &IrModule,
    v2: &IrModule,
    cfg: &CheckConfig,
) -> Result<UpgradeReport, Diagnostic> {
    verify_upgrade_direction(v1, v2, cfg, false)
}

/// Verify bidirectional canary upgrade & rollback safety (`v1 ↔ v2`):
/// proves BOTH forward migration (`v1 -> v2`) AND safe rollback (`v2 -> v1`),
/// using `migrate v1 -> v2` and `migrate v2 -> v1` rules declared on either module
/// (typically both live in `v2.ilvm` so deployed `v1` never needs retroactive edits).
pub fn verify_bidirectional_upgrade(
    v1: &IrModule,
    v2: &IrModule,
    cfg: &CheckConfig,
) -> Result<BidirectionalUpgradeReport, Diagnostic> {
    let forward = verify_upgrade_direction(v1, v2, cfg, false)?;
    let rollback = verify_upgrade_direction(v2, v1, cfg, true)?;
    Ok(BidirectionalUpgradeReport { forward, rollback })
}

fn verify_upgrade_direction(
    from: &IrModule,
    to: &IrModule,
    cfg: &CheckConfig,
    allow_rollback: bool,
) -> Result<UpgradeReport, Diagnostic> {
    let mut issues = Vec::new();
    let mut checkpoint_mappings = BTreeMap::new();

    if !allow_rollback && to.version <= from.version {
        issues.push(Diagnostic::new(
            None,
            "E_UPGRADE_VERSION",
            format!(
                "target version v{} must be strictly greater than source version v{}",
                to.version, from.version
            ),
        ));
    } else if allow_rollback && to.version >= from.version {
        issues.push(Diagnostic::new(
            None,
            "E_UPGRADE_VERSION",
            format!(
                "rollback target version v{} must be strictly less than source version v{}",
                to.version, from.version
            ),
        ));
    }

    // Collect explicit migrate rules matching from.version -> to.version from either module
    // (`to` takes precedence over `from`, while allowing `v2.ilvm` to host `migrate v2 -> v1` for rollback).
    let mut explicit_rules: BTreeMap<String, String> = BTreeMap::new();
    for m in &from.migrations {
        if m.from_version == from.version && m.to_version == to.version {
            for r in &m.rules {
                explicit_rules.insert(r.from_label.clone(), r.to_label.clone());
            }
        }
    }
    for m in &to.migrations {
        if m.from_version == from.version && m.to_version == to.version {
            for r in &m.rules {
                explicit_rules.insert(r.from_label.clone(), r.to_label.clone());
            }
        }
    }

    // 1. Verify every source checkpoint maps cleanly to a target checkpoint
    for (_, cp1) in from.all_checkpoints() {
        let target_label = explicit_rules
            .get(&cp1.label)
            .cloned()
            .unwrap_or_else(|| cp1.label.clone());

        match to.find_checkpoint(&target_label) {
            Some((_, cp2)) => {
                // Ensure quorum arity/shape compatibility
                match (&cp1.quorum, &cp2.quorum) {
                    (Some(q1), Some(q2)) if q1.branches.len() != q2.branches.len() => {
                        issues.push(Diagnostic::new(
                            None,
                            "E_UPGRADE_QUORUM_MISMATCH",
                            format!(
                                "checkpoint '@{}' -> '@{}': quorum branch count changed from {} to {}",
                                cp1.label,
                                target_label,
                                q1.branches.len(),
                                q2.branches.len()
                            ),
                        ));
                    }
                    (Some(_), None) | (None, Some(_)) => {
                        issues.push(Diagnostic::new(
                            None,
                            "E_UPGRADE_QUORUM_MISMATCH",
                            format!(
                                "checkpoint '@{}' -> '@{}': incompatible single-effect vs quorum checkpoint shape",
                                cp1.label, target_label
                            ),
                        ));
                    }
                    _ => {}
                }
                // Ensure every local required by cp2 is present in cp1 with the same type
                let cp1_locals: BTreeMap<&str, _> = cp1
                    .live_locals
                    .iter()
                    .map(|(k, t)| (k.as_str(), t))
                    .collect();
                for (req_name, req_ty) in &cp2.live_locals {
                    match cp1_locals.get(req_name.as_str()) {
                        Some(old_ty) if *old_ty == req_ty => {}
                        Some(old_ty) => issues.push(Diagnostic::new(
                            None,
                            "E_UPGRADE_LOCAL_TYPE",
                            format!(
                                "checkpoint '@{}' -> '@{}': local '{}' changed type from '{}' to '{}'",
                                cp1.label, target_label, req_name, old_ty, req_ty
                            ),
                        )),
                        None => issues.push(Diagnostic::new(
                            None,
                            "E_UPGRADE_MISSING_LOCAL",
                            format!(
                                "checkpoint '@{}' -> '@{}': v{} requires captured local '{}' which does not exist in v{}",
                                cp1.label, target_label, to.version, req_name, from.version
                            ),
                        )),
                    }
                }
                checkpoint_mappings.insert(cp1.label.clone(), target_label);
            }
            None => {
                let kind = if allow_rollback {
                    "breaking canary rollback"
                } else {
                    "breaking rolling upgrade"
                };
                issues.push(Diagnostic::new(
                    None,
                    "E_UPGRADE_DROPPED_CHECKPOINT",
                    format!(
                        "{kind}: v{} checkpoint '@{}' has no target in v{} (add 'migrate v{} -> v{} {{ @{} => @... }}')",
                        from.version, cp1.label, to.version, from.version, to.version, cp1.label
                    ),
                ));
            }
        }
    }

    // 2. Verify state field schema compatibility
    let to_fields: BTreeMap<&str, _> = to.fields.iter().map(|f| (f.name.as_str(), f)).collect();
    for f1 in &from.fields {
        match to_fields.get(f1.name.as_str()) {
            Some(f2) => {
                if f1.ty != f2.ty {
                    issues.push(Diagnostic::new(
                        None,
                        "E_UPGRADE_FIELD_TYPE",
                        format!(
                            "state field '{}' changed type from '{}' to '{}'",
                            f1.name, f1.ty, f2.ty
                        ),
                    ));
                }
                if f1.monotonic && !f2.monotonic {
                    issues.push(Diagnostic::new(
                        None,
                        "E_UPGRADE_DROPPED_MONOTONIC",
                        format!(
                            "monotonic field '{}' in v{} lost 'monotonic' qualifier in v{}",
                            f1.name, from.version, to.version
                        ),
                    ));
                }
            }
            None if !f1.ghost => {
                issues.push(Diagnostic::new(
                    None,
                    "E_UPGRADE_DROPPED_FIELD",
                    format!(
                        "persisted state field '{}' in v{} was removed in v{} (breaks rolling upgrade / rollback)",
                        f1.name, from.version, to.version
                    ),
                ));
            }
            None => {}
        }
    }

    // 3. Invariant-preservation lens proof over all reachable source states
    let from_check = check_module(from, cfg)?;
    let to_init = build_initial_state(to)?;
    let mut states_migrated_and_verified = 0usize;

    if issues.is_empty() {
        for s1 in &from_check.reachable_states {
            let mut migrated_fields = to_init.fields.clone();
            for (k, v) in &s1.fields {
                if migrated_fields.contains_key(k) {
                    migrated_fields.insert(k.clone(), v.clone());
                }
            }
            let mut migrated_frames: Vec<ActiveFrame> = s1
                .active_frames
                .iter()
                .filter_map(|f| {
                    let mapped_label = checkpoint_mappings.get(&f.checkpoint)?;
                    let (flow2, cp2) = to.find_checkpoint(mapped_label)?;
                    let mut locals = BTreeMap::new();
                    for (name, _) in &cp2.live_locals {
                        if let Some(val) = f.locals.get(name) {
                            locals.insert(name.clone(), val.clone());
                        }
                    }
                    Some(ActiveFrame {
                        flow: flow2.name.clone(),
                        checkpoint: cp2.label.clone(),
                        locals,
                        pending_effect: cp2.effect.clone(),
                        pending_args: f.pending_args.clone(),
                        quorum_branches: f.quorum_branches.clone(),
                    })
                })
                .collect();
            migrated_frames.sort();

            let s2 = MachineState {
                fields: migrated_fields,
                active_frames: migrated_frames,
                applied_idempotent_ops: s1.applied_idempotent_ops.clone(),
            };
            states_migrated_and_verified += 1;

            if let Some((inv_id, desc)) = check_all_invariants(to, &s2)? {
                issues.push(Diagnostic::new(
                    None,
                    "E_UPGRADE_INVARIANT_BROKEN",
                    format!(
                        "migrated v{} state ({}) violates v{} invariant {} ({})",
                        from.version,
                        s1.format_summary(),
                        to.version,
                        inv_id,
                        desc
                    ),
                ));
                break;
            }
        }
    }

    Ok(UpgradeReport {
        from_version: from.version,
        to_version: to.version,
        checkpoint_mappings,
        states_migrated_and_verified,
        issues,
    })
}
