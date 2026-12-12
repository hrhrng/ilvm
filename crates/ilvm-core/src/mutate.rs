use crate::ast::Diagnostic;
use crate::checker::{CheckConfig, check_module};
use crate::hyper::{HyperConfig, check_refinement_equivalence};
use crate::ir::{IrAction, IrModule};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MutantStatus {
    Killed {
        invariant_id: String,
        business_description: String,
    },
    /// Behaviorally identical to the baseline across all reachable states on all declared fields
    /// (proved via non-truncated lock-step strong bisimulation). Excluded from mutation score
    /// denominator because no invariant over the state fields can distinguish it.
    Equivalent {
        pairs_explored: usize,
    },
    Survived,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutantResult {
    pub id: String,
    pub kind: String,
    pub description: String,
    pub status: MutantStatus,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutationReport {
    pub module_name: String,
    pub total_mutants: usize,
    pub killed: usize,
    pub equivalent: usize,
    pub survived: usize,
    pub results: Vec<MutantResult>,
}

impl MutationReport {
    /// Non-equivalent mutants that invariants are expected to kill.
    pub fn effective_mutants(&self) -> usize {
        self.total_mutants.saturating_sub(self.equivalent)
    }

    pub fn mutation_score_pct(&self) -> usize {
        (self.killed * 100)
            .checked_div(self.effective_mutants())
            .unwrap_or(100)
    }
}

/// Generate up to `max_mutants` realistic protocol mutants directly on `FlowIR`
/// (dropping flow `requires`, skipping a mutating checkpoint, treating `Ambiguous` as `Ok`).
pub(crate) fn generate_mutants(
    ir: &IrModule,
    max_mutants: usize,
) -> Vec<(String, String, String, IrModule)> {
    let mut mutants: Vec<(String, String, String, IrModule)> = Vec::new();
    if max_mutants == 0 {
        return mutants;
    }

    'outer: for (fi, flow) in ir.flows.iter().enumerate() {
        // Mutant Class 1: Drop `requires` precondition on a flow
        if flow.requires.is_some() {
            let mut m = ir.clone();
            m.flows[fi].requires = None;
            mutants.push((
                format!("M_DROP_REQ_{}", flow.name),
                "DropRequires".to_string(),
                format!("remove `requires` guard from flow `{}`", flow.name),
                m,
            ));
            if mutants.len() >= max_mutants {
                break 'outer;
            }
        }

        // Checkpoints inside this flow
        for (ci, cp) in flow.checkpoints.iter().enumerate() {
            if !cp.is_mutating(ir) {
                continue;
            }

            // Mutant Class 2: Skip `@checkpoint` effect (jump directly to its `on_ok` continuation
            // without running the remote effect apply model!)
            if cp.bind.is_none() {
                let mut m = ir.clone();
                let on_ok = cp.on_ok.clone();
                rewrite_suspend_target(&mut m.flows[fi].start, &cp.label, &on_ok);
                for other_cp in &mut m.flows[fi].checkpoints {
                    rewrite_suspend_target(&mut other_cp.on_ok, &cp.label, &on_ok);
                    rewrite_suspend_target(&mut other_cp.on_rejected, &cp.label, &on_ok);
                    rewrite_suspend_target(&mut other_cp.on_ambiguous, &cp.label, &on_ok);
                    for intr in &mut other_cp.interrupts {
                        rewrite_suspend_target(&mut intr.actions, &cp.label, &on_ok);
                    }
                }
                mutants.push((
                    format!("M_SKIP_CP_{}", cp.label),
                    "SkipCheckpoint".to_string(),
                    format!(
                        "bypass mutating checkpoint `@{}` (`{}`) and continue as if succeeded",
                        cp.label, cp.effect
                    ),
                    m,
                ));
                if mutants.len() >= max_mutants {
                    break 'outer;
                }
            }

            // Mutant Class 3: Optimistically treat `Ambiguous` as `Ok` (only when bind is none so locals stay valid)
            if cp.bind.is_none() && cp.on_ambiguous != cp.on_ok {
                let mut m = ir.clone();
                m.flows[fi].checkpoints[ci].on_ambiguous = cp.on_ok.clone();
                mutants.push((
                    format!("M_AMB_AS_OK_{}", cp.label),
                    "AmbiguousAsOk".to_string(),
                    format!(
                        "at `@{}` (`{}`), optimistically follow `Ok` continuation on `Ambiguous`",
                        cp.label, cp.effect
                    ),
                    m,
                ));
                if mutants.len() >= max_mutants {
                    break 'outer;
                }
            }
        }
    }

    mutants
}

/// Anti-vacuity spec mutation testing directly on `FlowIR`:
/// injects realistic protocol bugs (skipping a mutating checkpoint, treating `Ambiguous` as `Ok`,
/// dropping a flow `requires` guard) and checks whether the spec's invariants kill each mutant.
pub fn mutate_module(ir: &IrModule, cfg: &CheckConfig) -> Result<MutationReport, Diagnostic> {
    // Baseline must pass before mutating
    let base = check_module(ir, cfg)?;
    if let Some(cex) = base.violation {
        return Err(Diagnostic::new(
            None,
            "E_MUTATE_BROKEN_BASE",
            format!(
                "cannot run mutation testing: baseline spec already violates [{}]: {}",
                cex.invariant_id, cex.business_description
            ),
        ));
    }

    let mutants = generate_mutants(ir, usize::MAX);

    let all_fields: Vec<String> = ir.fields.iter().map(|f| f.name.clone()).collect();
    let hyper_cfg = HyperConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames,
    };

    let mut results = Vec::with_capacity(mutants.len());
    let mut killed = 0usize;
    let mut equivalent = 0usize;
    let mut survived = 0usize;

    for (id, kind, description, mutant_ir) in mutants {
        let rep = check_module(&mutant_ir, cfg)?;
        let status = match rep.violation {
            Some(cex) => {
                killed += 1;
                MutantStatus::Killed {
                    invariant_id: cex.invariant_id,
                    business_description: cex.business_description,
                }
            }
            None => {
                // Fail-closed: only mark Equivalent when neither BFS nor product bisimulation
                // truncated and all declared fields stay lock-step strongly bisimilar.
                let equiv_pairs = if !base.truncated
                    && !rep.truncated
                    && rep.liveness_violation.is_none()
                    && !all_fields.is_empty()
                {
                    match check_refinement_equivalence(ir, &mutant_ir, &all_fields, &hyper_cfg) {
                        Ok(hrep) if hrep.is_ok() && !hrep.truncated => Some(hrep.pairs_explored),
                        _ => None,
                    }
                } else {
                    None
                };
                if let Some(pairs_explored) = equiv_pairs {
                    equivalent += 1;
                    MutantStatus::Equivalent { pairs_explored }
                } else {
                    survived += 1;
                    MutantStatus::Survived
                }
            }
        };
        results.push(MutantResult {
            id,
            kind,
            description,
            status,
        });
    }

    Ok(MutationReport {
        module_name: ir.name.clone(),
        total_mutants: results.len(),
        killed,
        equivalent,
        survived,
        results,
    })
}

fn rewrite_suspend_target(actions: &mut Vec<IrAction>, target_cp: &str, replacement: &[IrAction]) {
    let mut i = 0;
    while i < actions.len() {
        let matches_target = matches!(
            &actions[i],
            IrAction::ParkAt { checkpoint, .. } | IrAction::ParkQuorum { checkpoint, .. }
                if checkpoint == target_cp
        );
        if matches_target {
            actions.splice(i..=i, replacement.iter().cloned());
            i += replacement.len();
            continue;
        }
        if let IrAction::If {
            then_actions,
            else_actions,
            ..
        } = &mut actions[i]
        {
            rewrite_suspend_target(then_actions, target_cp, replacement);
            rewrite_suspend_target(else_actions, target_cp, replacement);
        }
        i += 1;
    }
}
