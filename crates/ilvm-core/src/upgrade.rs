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

/// Verify rolling-upgrade safety from `v1` to `v2`:
/// 1. Every live checkpoint `@label` in `v1` must exist compatibly in `v2` or be mapped via `migrate v1 -> v2`.
/// 2. State schema evolution must not silently drop or change the type of existing persisted fields.
/// 3. Every reachable `v1` state migrated via the `v1 -> v2` lens must satisfy ALL `v2` invariants.
pub fn verify_upgrade(
    v1: &IrModule,
    v2: &IrModule,
    cfg: &CheckConfig,
) -> Result<UpgradeReport, Diagnostic> {
    let mut issues = Vec::new();
    let mut checkpoint_mappings = BTreeMap::new();

    if v2.version <= v1.version {
        issues.push(Diagnostic::new(
            None,
            "E_UPGRADE_VERSION",
            format!(
                "target version v{} must be strictly greater than source version v{}",
                v2.version, v1.version
            ),
        ));
    }

    // Collect explicit migrate rules in v2 matching v1 -> v2
    let mut explicit_rules: BTreeMap<String, String> = BTreeMap::new();
    for m in &v2.migrations {
        if m.from_version == v1.version && m.to_version == v2.version {
            for r in &m.rules {
                explicit_rules.insert(r.from_label.clone(), r.to_label.clone());
            }
        }
    }

    // 1. Verify every v1 checkpoint maps cleanly to a v2 checkpoint
    for (_, cp1) in v1.all_checkpoints() {
        let target_label = explicit_rules
            .get(&cp1.label)
            .cloned()
            .unwrap_or_else(|| cp1.label.clone());

        match v2.find_checkpoint(&target_label) {
            Some((_, cp2)) => {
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
                                "checkpoint '@{}' -> '@{}': v2 requires captured local '{}' which does not exist in v1",
                                cp1.label, target_label, req_name
                            ),
                        )),
                    }
                }
                checkpoint_mappings.insert(cp1.label.clone(), target_label);
            }
            None => {
                issues.push(Diagnostic::new(
                    None,
                    "E_UPGRADE_DROPPED_CHECKPOINT",
                    format!(
                        "breaking rolling upgrade: v1 checkpoint '@{}' has no target in v{} (add 'migrate v{} -> v{} {{ @{} => @... }}')",
                        cp1.label, v2.version, v1.version, v2.version, cp1.label
                    ),
                ));
            }
        }
    }

    // 2. Verify state field schema compatibility
    let v2_fields: BTreeMap<&str, _> = v2.fields.iter().map(|f| (f.name.as_str(), f)).collect();
    for f1 in &v1.fields {
        match v2_fields.get(f1.name.as_str()) {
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
                            f1.name, v1.version, v2.version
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
                        f1.name, v1.version, v2.version
                    ),
                ));
            }
            None => {}
        }
    }

    // 3. Invariant-preservation lens proof over all reachable v1 states
    let v1_check = check_module(v1, cfg)?;
    let v2_init = build_initial_state(v2)?;
    let mut states_migrated_and_verified = 0usize;

    if issues.is_empty() {
        for s1 in &v1_check.reachable_states {
            let mut migrated_fields = v2_init.fields.clone();
            for (k, v) in &s1.fields {
                if migrated_fields.contains_key(k) {
                    migrated_fields.insert(k.clone(), v.clone());
                }
            }
            let migrated_frame = s1.active_frame.as_ref().and_then(|f| {
                let mapped_label = checkpoint_mappings.get(&f.checkpoint)?;
                let (flow2, cp2) = v2.find_checkpoint(mapped_label)?;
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
                })
            });

            let s2 = MachineState {
                fields: migrated_fields,
                active_frame: migrated_frame,
            };
            states_migrated_and_verified += 1;

            if let Some((inv_id, desc)) = check_all_invariants(v2, &s2)? {
                issues.push(Diagnostic::new(
                    None,
                    "E_UPGRADE_INVARIANT_BROKEN",
                    format!(
                        "migrated v{} state ({}) violates v{} invariant {} ({})",
                        v1.version,
                        s1.format_summary(),
                        v2.version,
                        inv_id,
                        desc
                    ),
                ));
                break;
            }
        }
    }

    Ok(UpgradeReport {
        from_version: v1.version,
        to_version: v2.version,
        checkpoint_mappings,
        states_migrated_and_verified,
        issues,
    })
}
