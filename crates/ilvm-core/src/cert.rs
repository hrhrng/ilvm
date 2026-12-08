//! Certifying Model Checking & De Bruijn Trusted Proof Kernel (`INV-ILVM-39`, Namjoshi CAV 2001).
//!
//! 100% pure, zero-I/O, zero-external-dependency, deterministic (`BTreeMap`/`BTreeSet`),
//! `#![forbid(unsafe_code)]`.
//!
//! Follows the **De Bruijn Criterion**: an untrusted prover (ILVM's BFS, POR, Tarjan SCC, or
//! Hyper-product engine) produces a compact, self-contained JSON **Proof Certificate**, and a
//! small, independent, zero-trust **Kernel** re-checks every mathematical proof obligation from
//! scratch directly against the target `IrModule`(s):
//!
//! 1. **Safety Inductive-Closure Certificate (`ModelCheckCertificate`)**:
//!    - Verifies $s_0 \in R$ (initial state membership),
//!    - Verifies $\forall s \in R$: every declared `invariant` holds on $s$,
//!    - Verifies $\forall s \in R, \forall (e, s') \in \text{Post}_{\text{exact}}(s)$:
//!      (a) zero `max_u64_bound` transition clipping,
//!      (b) CALM `monotonic` non-regression from $s$ to $s'$,
//!      (c) $s' \in R$ (exact inductive closure — even a buggy POR/BFS cannot omit a single state!).
//! 2. **Deductive Liveness Ranking / Streett Certificate (`LivenessPropertyCertificate`)**:
//!    - `FairnessMode::None`: verifies a strict finite DAG ranking function `rank : B -> u32`
//!      (zero deadlocks, every transition strictly drops `rank` or enters goal `Q`).
//!    - `FairnessMode::Weak` (`WF`): verifies topologically ordered strata where every state in a
//!      stratum shares a continuously enabled helpful fair action whose non-stuttering execution
//!      strictly drops stratum or enters `Q` (zero Tarjan SCC needed in the kernel!).
//!    - `FairnessMode::Strong` (`SF`): verifies an explicit Namjoshi / Emerson-Lei **Streett
//!      Deduction Tree** partitioning every reachable `¬Q` state by nested fair exit obligations.
//! 3. **Stutter-Invariant Bisimulation / Abadi-Lamport Refinement Certificate (`BisimCertificate`)**:
//!    - Verifies $(s_{1,0}, s_{2,0}) \in R$, observable projection agreement $\pi_L(s_1) = \pi_R(s_2)$
//!      on every pair in $R$, and exact transfer-simulation closure (`Bisim`: $L \leftrightarrow R$;
//!      `Refine`: $R \to L$ plus happy-path $L \to R$).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write;

use crate::ast::{Diagnostic, Expr, FairnessMode, TypeExpr};
use crate::checker::{
    ActiveFrame, CheckConfig, MachineState, QuorumBranchFrame, QuorumBranchStatus, Value,
    build_initial_state, check_all_invariants, check_monotonicity, eval_expr, json_esc,
    next_transitions_tracking_clip,
};
use crate::hyper::{
    EquivLens, EquivalenceMode, HyperConfig, MacroOutcomeClass, check_equivalence_with_lens,
    compute_lens_moves, project_left_obs, project_right_obs,
};
use crate::ir::IrModule;
use crate::liveness::{collect_taken_fair_actions, compute_subgraph_sccs, fair_action_key};
use crate::parser::parse_standalone_expr;

pub const CERT_SCHEMA_VERSION: u32 = 1;

// ---------------------------------------------------------------------------
// 1. Certificate Data Structures
// ---------------------------------------------------------------------------

/// A single node in a Namjoshi / Emerson-Lei Streett Deduction Tree for a finite `¬Q` subgraph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StreettDeductionNode {
    /// Sorted indices into `ModelCheckCertificate::states` covered by this deduction node.
    pub states: Vec<usize>,
    /// Fair progress action (`fair_action_key`) whose non-stuttering execution strictly exits `states`.
    pub helpful_action: String,
    /// Non-empty subset of `states` at which `helpful_action` is enabled (non-stuttering).
    /// For `FairnessMode::Weak`, `enabling_states` MUST equal `states` (continuous enablement)
    /// and `children` MUST be empty.
    pub enabling_states: Vec<usize>,
    /// Recursive Streett partition of `states \ enabling_states` (used for `FairnessMode::Strong`).
    pub children: Vec<StreettDeductionNode>,
}

/// Deductive liveness proof witness for one `eventually` property (`P ~> Q`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LivenessWitness {
    /// No `¬Q` state is reachable from any `P` state (trivially satisfied).
    EmptyBadRegion,
    /// Strict well-founded DAG rank (`state_idx -> rank >= 1`) for `FairnessMode::None`.
    UnfairDagRank(BTreeMap<usize, u32>),
    /// Reverse-topological Streett Deduction Forest for `FairnessMode::Weak` or `Strong`.
    StreettForest(Vec<StreettDeductionNode>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LivenessPropertyCertificate {
    pub property_id: String,
    pub fairness: FairnessMode,
    /// Sorted indices into `states` forming the closed `¬Q` region reachable from trigger `P`.
    pub bad_region: Vec<usize>,
    pub witness: LivenessWitness,
}

/// Combined Safety Inductive-Closure + Deductive Liveness Proof Certificate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelCheckCertificate {
    pub schema_version: u32,
    pub module_name: String,
    pub module_version: u64,
    pub max_u64_bound: u64,
    pub max_concurrent_frames: usize,
    pub default_fairness: FairnessMode,
    /// Canonical list of all states in the inductive-closure set `R`.
    pub states: Vec<MachineState>,
    /// Deductive liveness certificates, one per `ir.liveness` property.
    pub liveness: Vec<LivenessPropertyCertificate>,
    /// Canonical FNV-1a 64-bit integrity digest over the certificate body.
    pub digest: String,
}

/// Explicit Bisimulation / Abadi-Lamport Refinement Relation Certificate (`R ⊆ S_1 × S_2`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BisimCertificate {
    pub schema_version: u32,
    pub left_module: String,
    pub left_version: u64,
    pub right_module: String,
    pub right_version: u64,
    pub max_u64_bound: u64,
    pub max_concurrent_frames: usize,
    pub mode: EquivalenceMode,
    pub stutter_invariant: bool,
    pub field_map: BTreeMap<String, String>,
    pub flow_map: BTreeMap<String, String>,
    pub variant_map: BTreeMap<String, String>,
    pub right_projections: BTreeMap<String, String>,
    /// Explicit witness relation `R ⊆ S_1 × S_2` over Idle boundary states.
    pub pairs: Vec<(MachineState, MachineState)>,
    pub digest: String,
}

/// Result returned by the independent De Bruijn Trusted Kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CertVerificationReport {
    pub kind: String,
    pub valid: bool,
    pub states_checked: usize,
    pub transitions_checked: usize,
    pub invariants_checked: usize,
    pub liveness_checked: usize,
    pub digest_matches: bool,
    pub errors: Vec<String>,
}

impl CertVerificationReport {
    pub fn is_ok(&self) -> bool {
        self.valid && self.errors.is_empty()
    }
}

// ---------------------------------------------------------------------------
// 2. Prover: Generate Safety + Liveness Certificate
// ---------------------------------------------------------------------------

/// Build a self-contained Safety + Liveness Proof Certificate for `ir` under `cfg`.
///
/// Fails closed if `ir` has any safety/liveness violation, hits `max_states` truncation,
/// or clips any transition against `max_u64_bound`.
pub fn generate_model_check_certificate(
    ir: &IrModule,
    cfg: &CheckConfig,
) -> Result<ModelCheckCertificate, Diagnostic> {
    // Always run exact non-POR exploration so the closure set R is exact under the kernel.
    let exact_cfg = CheckConfig {
        concurrent_por: false,
        ..cfg.clone()
    };

    let init = build_initial_state(ir)?;
    if let Some((inv_id, desc)) = check_all_invariants(ir, &init)? {
        return Err(Diagnostic::new(
            None,
            "E_CERT_UNSAFE",
            format!("cannot issue certificate: initial state violates {inv_id} ({desc})"),
        ));
    }

    let mut state_to_idx: BTreeMap<MachineState, usize> = BTreeMap::new();
    let mut states: Vec<MachineState> = Vec::new();
    let mut adj: Vec<Vec<(String, usize)>> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut u64_clipped = false;

    state_to_idx.insert(init.clone(), 0);
    states.push(init);
    adj.push(Vec::new());
    queue.push_back(0);

    while let Some(u) = queue.pop_front() {
        let cur = states[u].clone();
        let nexts = next_transitions_tracking_clip(ir, &cur, &exact_cfg, &mut u64_clipped)?;
        if u64_clipped {
            return Err(Diagnostic::new(
                None,
                "E_CERT_U64_CLIPPED",
                format!(
                    "cannot issue certificate: transitions were clipped at max_u64_bound={}; raise --max-u64 or discharge unboundedly via --emit-lean",
                    exact_cfg.max_u64_bound
                ),
            ));
        }

        for (ev, _tag, next_st) in nexts {
            if let Some(mfield) = check_monotonicity(ir, &cur, &next_st) {
                return Err(Diagnostic::new(
                    None,
                    "E_CERT_MONOTONIC_VIOLATION",
                    format!("cannot issue certificate: monotonic field '{mfield}' decreased"),
                ));
            }
            if let Some((inv_id, desc)) = check_all_invariants(ir, &next_st)? {
                return Err(Diagnostic::new(
                    None,
                    "E_CERT_UNSAFE",
                    format!("cannot issue certificate: reachable state violates {inv_id} ({desc})"),
                ));
            }
            let v = if let Some(&existing) = state_to_idx.get(&next_st) {
                existing
            } else {
                if states.len() >= exact_cfg.max_states {
                    return Err(Diagnostic::new(
                        None,
                        "E_CERT_TRUNCATED",
                        format!(
                            "cannot issue certificate: exploration reached max_states={}",
                            exact_cfg.max_states
                        ),
                    ));
                }
                let id = states.len();
                state_to_idx.insert(next_st.clone(), id);
                states.push(next_st);
                adj.push(Vec::new());
                queue.push_back(id);
                id
            };
            adj[u].push((ev, v));
        }
    }

    // Synthesize deductive liveness witnesses for every `eventually` declaration.
    let mut liveness_certs = Vec::with_capacity(ir.liveness.len());
    let empty_locals = BTreeMap::new();
    for prop in &ir.liveness {
        let eff_fairness = prop.fairness.unwrap_or(exact_cfg.fairness);
        let mut starts = Vec::new();
        let mut is_goal = vec![false; states.len()];
        for (idx, st) in states.iter().enumerate() {
            let g = eval_expr(
                &prop.goal,
                ir,
                &st.fields,
                &empty_locals,
                Some(&TypeExpr::Bool),
            )?;
            if matches!(g, Value::Bool(true)) {
                is_goal[idx] = true;
            }
            let trig_ok = match &prop.trigger {
                Some(t) => matches!(
                    eval_expr(t, ir, &st.fields, &empty_locals, Some(&TypeExpr::Bool))?,
                    Value::Bool(true)
                ),
                None => idx == 0,
            };
            if trig_ok {
                starts.push(idx);
            }
        }
        let cert = synthesize_liveness_certificate(
            &prop.id,
            eff_fairness,
            states.len(),
            &adj,
            &starts,
            &is_goal,
        )?;
        liveness_certs.push(cert);
    }

    let mut cert = ModelCheckCertificate {
        schema_version: CERT_SCHEMA_VERSION,
        module_name: ir.name.clone(),
        module_version: ir.version,
        max_u64_bound: exact_cfg.max_u64_bound,
        max_concurrent_frames: exact_cfg.max_concurrent_frames,
        default_fairness: exact_cfg.fairness,
        states,
        liveness: liveness_certs,
        digest: String::new(),
    };
    cert.digest = compute_model_cert_digest(&cert);
    Ok(cert)
}

fn synthesize_liveness_certificate(
    prop_id: &str,
    fairness: FairnessMode,
    num_nodes: usize,
    adj: &[Vec<(String, usize)>],
    starts: &[usize],
    is_goal: &[bool],
) -> Result<LivenessPropertyCertificate, Diagnostic> {
    // 1. Collect closed ¬Q region reachable from `starts`.
    let mut in_bad = vec![false; num_nodes];
    let mut q = VecDeque::new();
    for &s in starts {
        if s < num_nodes && !is_goal[s] && !in_bad[s] {
            in_bad[s] = true;
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for (_, v) in &adj[u] {
            if !is_goal[*v] && !in_bad[*v] {
                in_bad[*v] = true;
                q.push_back(*v);
            }
        }
    }
    let bad_nodes: Vec<usize> = (0..num_nodes).filter(|&i| in_bad[i]).collect();
    if bad_nodes.is_empty() {
        return Ok(LivenessPropertyCertificate {
            property_id: prop_id.to_string(),
            fairness,
            bad_region: Vec::new(),
            witness: LivenessWitness::EmptyBadRegion,
        });
    }

    // 2. Check deadlocks / adversarial stalls.
    let mut enabled_fair: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    for &u in &bad_nodes {
        let mut acts = BTreeSet::new();
        for (ev, v) in &adj[u] {
            if *v != u
                && let Some(k) = fair_action_key(ev)
            {
                acts.insert(k);
            }
        }
        enabled_fair.insert(u, acts);
    }

    for &u in &bad_nodes {
        let is_dead = if fairness == FairnessMode::None {
            adj[u].is_empty()
        } else {
            !adj[u].iter().any(|(_, v)| *v != u)
        };
        if is_dead {
            return Err(Diagnostic::new(
                None,
                "E_CERT_LIVENESS_FAILED",
                format!("cannot certify liveness '{prop_id}': deadlock at state #{u}"),
            ));
        }
        if fairness != FairnessMode::None && enabled_fair[&u].is_empty() {
            return Err(Diagnostic::new(
                None,
                "E_CERT_LIVENESS_FAILED",
                format!("cannot certify liveness '{prop_id}': adversarial stall at state #{u}"),
            ));
        }
    }

    // 3. Synthesize fairness-specific deductive witness.
    match fairness {
        FairnessMode::None => {
            let sccs = compute_subgraph_sccs(&bad_nodes, adj);
            let mut ranks: BTreeMap<usize, u32> = BTreeMap::new();
            for comp in sccs {
                let comp_set: BTreeSet<usize> = comp.iter().copied().collect();
                let has_cycle = comp
                    .iter()
                    .any(|&u| adj[u].iter().any(|(_, v)| comp_set.contains(v)));
                if has_cycle {
                    return Err(Diagnostic::new(
                        None,
                        "E_CERT_LIVENESS_FAILED",
                        format!("cannot certify unfair liveness '{prop_id}': cycle in ¬Q region"),
                    ));
                }
                let u = comp[0];
                let mut max_child = 0u32;
                for (_, v) in &adj[u] {
                    if !is_goal[*v] {
                        let r = ranks.get(v).copied().unwrap_or(0);
                        if r > max_child {
                            max_child = r;
                        }
                    }
                }
                ranks.insert(u, max_child + 1);
            }
            Ok(LivenessPropertyCertificate {
                property_id: prop_id.to_string(),
                fairness,
                bad_region: bad_nodes,
                witness: LivenessWitness::UnfairDagRank(ranks),
            })
        }
        FairnessMode::Weak => {
            let sccs = compute_subgraph_sccs(&bad_nodes, adj);
            let mut forest = Vec::with_capacity(sccs.len());
            for comp in sccs {
                let comp_set: BTreeSet<usize> = comp.iter().copied().collect();
                let helpful = if comp.len() == 1 {
                    enabled_fair[&comp[0]].iter().next().cloned().ok_or_else(|| {
                        Diagnostic::new(
                            None,
                            "E_CERT_LIVENESS_FAILED",
                            format!("no fair action enabled at state #{}", comp[0]),
                        )
                    })?
                } else {
                    let mut cont_enabled: Option<BTreeSet<String>> = None;
                    for &u in &comp {
                        let acts = &enabled_fair[&u];
                        cont_enabled = Some(match cont_enabled {
                            None => acts.clone(),
                            Some(acc) => acc.intersection(acts).cloned().collect(),
                        });
                    }
                    let cont = cont_enabled.unwrap_or_default();
                    let taken = collect_taken_fair_actions(&comp, &comp_set, adj);
                    cont.difference(&taken).next().cloned().ok_or_else(|| {
                        Diagnostic::new(
                            None,
                            "E_CERT_LIVENESS_FAILED",
                            format!("cannot certify WF liveness '{prop_id}': fair cycle in ¬Q SCC"),
                        )
                    })?
                };
                forest.push(StreettDeductionNode {
                    enabling_states: comp.clone(),
                    states: comp,
                    helpful_action: helpful,
                    children: Vec::new(),
                });
            }
            Ok(LivenessPropertyCertificate {
                property_id: prop_id.to_string(),
                fairness,
                bad_region: bad_nodes,
                witness: LivenessWitness::StreettForest(forest),
            })
        }
        FairnessMode::Strong => {
            let forest = synthesize_streett_forest(prop_id, &bad_nodes, adj, &enabled_fair)?;
            Ok(LivenessPropertyCertificate {
                property_id: prop_id.to_string(),
                fairness,
                bad_region: bad_nodes,
                witness: LivenessWitness::StreettForest(forest),
            })
        }
    }
}

fn synthesize_streett_forest(
    prop_id: &str,
    nodes: &[usize],
    adj: &[Vec<(String, usize)>],
    enabled_fair: &BTreeMap<usize, BTreeSet<String>>,
) -> Result<Vec<StreettDeductionNode>, Diagnostic> {
    if nodes.is_empty() {
        return Ok(Vec::new());
    }
    let sccs = compute_subgraph_sccs(nodes, adj);
    let mut forest = Vec::with_capacity(sccs.len());
    for comp in sccs {
        let comp_set: BTreeSet<usize> = comp.iter().copied().collect();
        if comp.len() == 1 {
            let u = comp[0];
            let helpful = enabled_fair[&u].iter().next().cloned().ok_or_else(|| {
                Diagnostic::new(
                    None,
                    "E_CERT_LIVENESS_FAILED",
                    format!("cannot certify SF liveness '{prop_id}': no fair action at #{u}"),
                )
            })?;
            forest.push(StreettDeductionNode {
                states: vec![u],
                helpful_action: helpful,
                enabling_states: vec![u],
                children: Vec::new(),
            });
            continue;
        }
        let mut enabled_somewhere = BTreeSet::new();
        for &u in &comp {
            for a in &enabled_fair[&u] {
                enabled_somewhere.insert(a.clone());
            }
        }
        let taken_inside = collect_taken_fair_actions(&comp, &comp_set, adj);
        let helpful = enabled_somewhere
            .difference(&taken_inside)
            .next()
            .cloned()
            .ok_or_else(|| {
                Diagnostic::new(
                    None,
                    "E_CERT_LIVENESS_FAILED",
                    format!("cannot certify SF liveness '{prop_id}': SF-fair cycle in ¬Q SCC"),
                )
            })?;

        let enabling: Vec<usize> = comp
            .iter()
            .copied()
            .filter(|u| enabled_fair[u].contains(&helpful))
            .collect();
        let remaining: Vec<usize> = comp
            .iter()
            .copied()
            .filter(|u| !enabled_fair[u].contains(&helpful))
            .collect();
        let children = synthesize_streett_forest(prop_id, &remaining, adj, enabled_fair)?;
        forest.push(StreettDeductionNode {
            states: comp,
            helpful_action: helpful,
            enabling_states: enabling,
            children,
        });
    }
    Ok(forest)
}

// ---------------------------------------------------------------------------
// 3. Prover: Generate Bisimulation / Refinement Certificate
// ---------------------------------------------------------------------------

/// Build an explicit Bisimulation / Abadi-Lamport Refinement Relation Certificate
/// (`R ⊆ S_1 × S_2`) between `left_ir` and `right_ir` under `lens`.
pub fn generate_bisim_certificate(
    left_ir: &IrModule,
    right_ir: &IrModule,
    lens: &EquivLens,
    cfg: &HyperConfig,
) -> Result<BisimCertificate, Diagnostic> {
    let report = check_equivalence_with_lens(left_ir, right_ir, lens, cfg)?;
    if !report.is_ok() {
        return Err(Diagnostic::new(
            None,
            "E_CERT_BISIM_FAILED",
            format!(
                "cannot issue equivalence certificate: {}",
                report
                    .hyper
                    .violation
                    .as_ref()
                    .map(|v| v.description.as_str())
                    .unwrap_or("divergence detected")
            ),
        ));
    }
    if report.hyper.truncated {
        return Err(Diagnostic::new(
            None,
            "E_CERT_TRUNCATED",
            format!(
                "cannot issue equivalence certificate: product exploration reached max_states={}",
                cfg.max_states
            ),
        ));
    }

    // Collect the exact closed Idle relation R ⊆ S_1 × S_2.
    let compiled = compile_lens_for_cert(left_ir, right_ir, lens)?;
    let observable_keys = compiled.observable_keys;
    let effective_field_map = compiled.effective_field_map;
    let compiled_right_projs = compiled.compiled_right_projs;
    let init_left = build_initial_state(left_ir)?;
    let init_right = build_initial_state(right_ir)?;
    let check_cfg = CheckConfig {
        max_states: cfg.max_states,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames,
        ..CheckConfig::default()
    };

    let mut visited: BTreeSet<(MachineState, MachineState)> = BTreeSet::new();
    let mut queue: VecDeque<(MachineState, MachineState)> = VecDeque::new();
    let start = (init_left, init_right);
    visited.insert(start.clone());
    queue.push_back(start);

    while let Some((s_left, s_right)) = queue.pop_front() {
        let left_moves = compute_lens_moves(
            left_ir,
            &s_left,
            &check_cfg,
            &lens.flow_map,
            true,
            lens.stutter_invariant,
        )?;
        let right_moves = compute_lens_moves(
            right_ir,
            &s_right,
            &check_cfg,
            &lens.flow_map,
            false,
            lens.stutter_invariant,
        )?;
        let all_keys: BTreeSet<(String, MacroOutcomeClass)> = left_moves
            .keys()
            .chain(right_moves.keys())
            .cloned()
            .collect();
        let left_obs_now = project_left_obs(&s_left, &observable_keys, &lens.variant_map);

        for (ev_name, outcome_class) in all_keys {
            let key = (ev_name.clone(), outcome_class);
            let l_proj: Vec<(&MachineState, BTreeMap<String, Value>)> = left_moves
                .get(&key)
                .map(|ls| {
                    ls.iter()
                        .map(|st| (st, project_left_obs(st, &observable_keys, &lens.variant_map)))
                        .collect()
                })
                .unwrap_or_default();
            let mut r_proj: Vec<(&MachineState, BTreeMap<String, Value>)> = Vec::new();
            if let Some(rs) = right_moves.get(&key) {
                for st in rs {
                    let obs = project_right_obs(
                        right_ir,
                        st,
                        &observable_keys,
                        &effective_field_map,
                        &compiled_right_projs,
                    )?;
                    r_proj.push((st, obs));
                }
            }
            let l_alt_proj: Vec<(&MachineState, BTreeMap<String, Value>)> =
                if lens.mode == EquivalenceMode::Refine && outcome_class == MacroOutcomeClass::Fault
                {
                    let alt_key = (ev_name.clone(), MacroOutcomeClass::Happy);
                    left_moves
                        .get(&alt_key)
                        .map(|ls| {
                            ls.iter()
                                .map(|st| {
                                    (st, project_left_obs(st, &observable_keys, &lens.variant_map))
                                })
                                .collect()
                        })
                        .unwrap_or_default()
                } else {
                    Vec::new()
                };

            for (r_next, r_obs) in &r_proj {
                let mut matched_left: Vec<&MachineState> = l_proj
                    .iter()
                    .chain(l_alt_proj.iter())
                    .filter(|(_, lo)| lo == r_obs)
                    .map(|(st, _)| *st)
                    .collect();
                if matched_left.is_empty()
                    && lens.mode == EquivalenceMode::Refine
                    && outcome_class == MacroOutcomeClass::Fault
                    && !l_proj.is_empty()
                    && r_obs == &left_obs_now
                {
                    matched_left.push(&s_left);
                }
                for l_next in matched_left {
                    let pair = (l_next.clone(), (*r_next).clone());
                    if visited.insert(pair.clone()) {
                        queue.push_back(pair);
                    }
                }
            }
            let require_l_to_r = match lens.mode {
                EquivalenceMode::Bisim => true,
                EquivalenceMode::Refine => outcome_class == MacroOutcomeClass::Happy,
            };
            if require_l_to_r {
                for (l_next, l_obs) in &l_proj {
                    for (r_next, r_obs) in &r_proj {
                        if r_obs == l_obs {
                            let pair = ((*l_next).clone(), (*r_next).clone());
                            if visited.insert(pair.clone()) {
                                queue.push_back(pair);
                            }
                        }
                    }
                }
            }
        }
    }

    let mut cert = BisimCertificate {
        schema_version: CERT_SCHEMA_VERSION,
        left_module: left_ir.name.clone(),
        left_version: left_ir.version,
        right_module: right_ir.name.clone(),
        right_version: right_ir.version,
        max_u64_bound: cfg.max_u64_bound,
        max_concurrent_frames: cfg.max_concurrent_frames,
        mode: lens.mode,
        stutter_invariant: lens.stutter_invariant,
        field_map: effective_field_map,
        flow_map: lens.flow_map.clone(),
        variant_map: lens.variant_map.clone(),
        right_projections: lens.right_projections.clone(),
        pairs: visited.into_iter().collect(),
        digest: String::new(),
    };
    cert.digest = compute_bisim_cert_digest(&cert);
    Ok(cert)
}

// ---------------------------------------------------------------------------
// 4. Independent De Bruijn Trusted Kernel (Zero-Trust Verification)
// ---------------------------------------------------------------------------

/// Independently verify a `ModelCheckCertificate` (Safety Inductive Closure + CALM Monotonicity
/// + Deductive Liveness Ranking / Streett Trees) directly against `ir`.
///
/// Never trusts the prover's BFS, POR, or Tarjan SCC implementation — recomputes `s_0`,
/// `Post_exact(s)`, invariants, monotonic checks, and local Streett/rank inequalities directly.
pub fn verify_model_check_certificate(
    ir: &IrModule,
    cert: &ModelCheckCertificate,
) -> Result<CertVerificationReport, Diagnostic> {
    let mut errors = Vec::new();
    let expected_digest = compute_model_cert_digest(cert);
    let digest_matches = cert.digest == expected_digest;
    if !digest_matches {
        errors.push(format!(
            "E_CERT_DIGEST_MISMATCH: certificate digest '{}' != recomputed '{}'",
            cert.digest, expected_digest
        ));
    }
    if cert.schema_version != CERT_SCHEMA_VERSION {
        errors.push(format!(
            "E_CERT_SCHEMA_VERSION: unsupported schema_version={} (expected {})",
            cert.schema_version, CERT_SCHEMA_VERSION
        ));
    }
    if cert.module_name != ir.name || cert.module_version != ir.version {
        errors.push(format!(
            "E_CERT_MODULE_MISMATCH: cert is for '{} v{}' but target IR is '{} v{}'",
            cert.module_name, cert.module_version, ir.name, ir.version
        ));
    }
    if cert.states.is_empty() {
        errors.push("E_CERT_EMPTY_STATES: inductive closure set R is empty".to_string());
        return Ok(CertVerificationReport {
            kind: "model_check".to_string(),
            valid: false,
            states_checked: 0,
            transitions_checked: 0,
            invariants_checked: 0,
            liveness_checked: 0,
            digest_matches,
            errors,
        });
    }

    // Build exact index of claimed closed state set R (reject duplicate states).
    let mut r_index: BTreeMap<MachineState, usize> = BTreeMap::new();
    for (i, st) in cert.states.iter().enumerate() {
        if r_index.insert(st.clone(), i).is_some() {
            errors.push(format!(
                "E_CERT_DUPLICATE_STATE: state index #{i} duplicates an earlier state in R"
            ));
        }
    }

    // Kernel Axiom 1: Initial state membership (`s_0 ∈ R`).
    let init = build_initial_state(ir)?;
    let Some(&init_idx) = r_index.get(&init) else {
        errors.push(format!(
            "E_CERT_MISSING_INIT: initial state {{{}}} is not in R",
            init.format_summary()
        ));
        return Ok(CertVerificationReport {
            kind: "model_check".to_string(),
            valid: false,
            states_checked: 0,
            transitions_checked: 0,
            invariants_checked: 0,
            liveness_checked: 0,
            digest_matches,
            errors,
        });
    };

    // Kernel Axioms 2 & 3: Invariants on all `s ∈ R`, CALM monotonicity, and Inductive Closure
    // `∀ s ∈ R, ∀ s' ∈ Post_exact(s): s' ∈ R` with zero `max_u64_bound` clipping.
    let exact_cfg = CheckConfig {
        max_states: usize::MAX,
        max_u64_bound: cert.max_u64_bound,
        max_concurrent_frames: cert.max_concurrent_frames,
        concurrent_por: false,
        fairness: cert.default_fairness,
        ..CheckConfig::default()
    };

    let mut adj: Vec<Vec<(String, usize)>> = vec![Vec::new(); cert.states.len()];
    let mut transitions_checked = 0usize;
    let mut invariants_checked = 0usize;

    for (u, st) in cert.states.iter().enumerate() {
        if let Some((inv_id, desc)) = check_all_invariants(ir, st)? {
            errors.push(format!(
                "E_CERT_INVARIANT_FAILED: state #{u} ({{{}}}) violates {inv_id} ({desc})",
                st.format_summary()
            ));
        }
        invariants_checked += ir.invariants.len();

        let mut clipped = false;
        let nexts = next_transitions_tracking_clip(ir, st, &exact_cfg, &mut clipped)?;
        if clipped {
            errors.push(format!(
                "E_CERT_U64_CLIPPED: state #{u} has a transition clipped at max_u64_bound={}",
                cert.max_u64_bound
            ));
        }
        for (ev, _tag, next_st) in nexts {
            transitions_checked += 1;
            if let Some(mfield) = check_monotonicity(ir, st, &next_st) {
                errors.push(format!(
                    "E_CERT_MONOTONIC_FAILED: state #{u} --[{ev}]--> regressed monotonic field '{mfield}'"
                ));
            }
            if let Some(&v) = r_index.get(&next_st) {
                adj[u].push((ev, v));
            } else {
                errors.push(format!(
                    "E_CERT_CLOSURE_BROKEN: state #{u} --[{ev}]--> {{{}}} is NOT in R",
                    next_st.format_summary()
                ));
            }
        }
    }

    // Kernel Axiom 4: Verify deductive Liveness Ranking / Streett certificates for EVERY
    // declared `eventually` property in `ir.liveness`.
    let mut liveness_checked = 0usize;
    if errors.is_empty() {
        let cert_by_id: BTreeMap<&str, &LivenessPropertyCertificate> = cert
            .liveness
            .iter()
            .map(|c| (c.property_id.as_str(), c))
            .collect();
        let empty_locals = BTreeMap::new();

        for prop in &ir.liveness {
            let Some(lcert) = cert_by_id.get(prop.id.as_str()) else {
                errors.push(format!(
                    "E_CERT_MISSING_LIVENESS: missing liveness certificate for '{}'",
                    prop.id
                ));
                continue;
            };
            let required_fairness = prop.fairness.unwrap_or(cert.default_fairness);
            if lcert.fairness != required_fairness {
                errors.push(format!(
                    "E_CERT_FAIRNESS_MISMATCH: property '{}' certified under {:?} but requires {:?}",
                    prop.id, lcert.fairness, required_fairness
                ));
                continue;
            }

            let mut is_goal = vec![false; cert.states.len()];
            let mut triggers = Vec::new();
            for (idx, st) in cert.states.iter().enumerate() {
                if matches!(
                    eval_expr(
                        &prop.goal,
                        ir,
                        &st.fields,
                        &empty_locals,
                        Some(&TypeExpr::Bool)
                    )?,
                    Value::Bool(true)
                ) {
                    is_goal[idx] = true;
                }
                let trig = match &prop.trigger {
                    Some(t) => matches!(
                        eval_expr(t, ir, &st.fields, &empty_locals, Some(&TypeExpr::Bool))?,
                        Value::Bool(true)
                    ),
                    None => idx == init_idx,
                };
                if trig {
                    triggers.push(idx);
                }
            }

            verify_liveness_certificate_kernel(
                &prop.id,
                lcert,
                &triggers,
                &is_goal,
                &adj,
                &mut errors,
            );
            liveness_checked += 1;
        }
    }

    Ok(CertVerificationReport {
        kind: "model_check".to_string(),
        valid: errors.is_empty(),
        states_checked: cert.states.len(),
        transitions_checked,
        invariants_checked,
        liveness_checked,
        digest_matches,
        errors,
    })
}

fn verify_liveness_certificate_kernel(
    prop_id: &str,
    lcert: &LivenessPropertyCertificate,
    triggers: &[usize],
    is_goal: &[bool],
    adj: &[Vec<(String, usize)>],
    errors: &mut Vec<String>,
) {
    let n = is_goal.len();
    let mut bad_set = BTreeSet::new();
    for &u in &lcert.bad_region {
        if u >= n {
            errors.push(format!(
                "E_CERT_LIVENESS_OOB: '{prop_id}' bad_region index #{u} >= {n}"
            ));
            return;
        }
        if is_goal[u] {
            errors.push(format!(
                "E_CERT_LIVENESS_GOAL_IN_BAD: '{prop_id}' bad_region contains goal state #{u}"
            ));
            return;
        }
        if !bad_set.insert(u) {
            errors.push(format!(
                "E_CERT_LIVENESS_DUP_BAD: '{prop_id}' duplicate state #{u} in bad_region"
            ));
            return;
        }
    }

    // Inductive closure of `bad_region`:
    // 1. Every trigger state not already satisfying `Q` MUST be in `bad_region`.
    for &t in triggers {
        if !is_goal[t] && !bad_set.contains(&t) {
            errors.push(format!(
                "E_CERT_LIVENESS_MISSING_TRIGGER: '{prop_id}' trigger state #{t} (¬Q) omitted from bad_region"
            ));
            return;
        }
    }
    // 2. For every `u ∈ bad_region`, every successor `v` not satisfying `Q` MUST be in `bad_region`.
    for &u in &bad_set {
        for (ev, v) in &adj[u] {
            if !is_goal[*v] && !bad_set.contains(v) {
                errors.push(format!(
                    "E_CERT_LIVENESS_BAD_CLOSURE: '{prop_id}' state #{u} --[{ev}]--> #{v} (¬Q) escapes bad_region"
                ));
                return;
            }
        }
    }

    match (&lcert.fairness, &lcert.witness) {
        (_, LivenessWitness::EmptyBadRegion) => {
            if !bad_set.is_empty() {
                errors.push(format!(
                    "E_CERT_LIVENESS_EMPTY_WITNESS: '{prop_id}' claims EmptyBadRegion but bad_region has {} states",
                    bad_set.len()
                ));
            }
        }
        (FairnessMode::None, LivenessWitness::UnfairDagRank(ranks)) => {
            if ranks.len() != bad_set.len() {
                errors.push(format!(
                    "E_CERT_RANK_SIZE: '{prop_id}' rank map size {} != bad_region size {}",
                    ranks.len(),
                    bad_set.len()
                ));
                return;
            }
            for &u in &bad_set {
                let Some(&ru) = ranks.get(&u) else {
                    errors.push(format!(
                        "E_CERT_RANK_MISSING: '{prop_id}' missing rank for state #{u}"
                    ));
                    return;
                };
                if ru == 0 {
                    errors.push(format!(
                        "E_CERT_RANK_ZERO: '{prop_id}' rank for ¬Q state #{u} must be >= 1"
                    ));
                    return;
                }
                if adj[u].is_empty() {
                    errors.push(format!(
                        "E_CERT_LIVENESS_DEADLOCK: '{prop_id}' state #{u} has no outgoing transitions"
                    ));
                    return;
                }
                for (ev, v) in &adj[u] {
                    if !is_goal[*v] {
                        let rv = ranks.get(v).copied().unwrap_or(u32::MAX);
                        if rv >= ru {
                            errors.push(format!(
                                "E_CERT_RANK_NON_DECREASING: '{prop_id}' edge #{u}(rank={ru}) --[{ev}]--> #{v}(rank={rv}) does not strictly decrease"
                            ));
                            return;
                        }
                    }
                }
            }
        }
        (FairnessMode::Weak, LivenessWitness::StreettForest(forest)) => {
            verify_streett_forest_kernel(
                prop_id,
                true,
                forest,
                &bad_set,
                &BTreeSet::new(),
                is_goal,
                adj,
                errors,
            );
        }
        (FairnessMode::Strong, LivenessWitness::StreettForest(forest)) => {
            verify_streett_forest_kernel(
                prop_id,
                false,
                forest,
                &bad_set,
                &BTreeSet::new(),
                is_goal,
                adj,
                errors,
            );
        }
        (mode, _) => {
            errors.push(format!(
                "E_CERT_WITNESS_KIND_MISMATCH: '{prop_id}' witness variant incompatible with fairness {:?}",
                mode
            ));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_streett_forest_kernel(
    prop_id: &str,
    require_wf_continuous: bool,
    forest: &[StreettDeductionNode],
    expected_states: &BTreeSet<usize>,
    allowed_lower: &BTreeSet<usize>,
    is_goal: &[bool],
    adj: &[Vec<(String, usize)>],
    errors: &mut Vec<String>,
) {
    let mut covered = BTreeSet::new();
    let mut running_lower = allowed_lower.clone();

    for node in forest {
        if node.states.is_empty() {
            errors.push(format!(
                "E_CERT_STREETT_EMPTY_NODE: '{prop_id}' contains an empty Streett deduction node"
            ));
            return;
        }
        let mut node_set = BTreeSet::new();
        for &u in &node.states {
            if !expected_states.contains(&u) {
                errors.push(format!(
                    "E_CERT_STREETT_UNEXPECTED_STATE: '{prop_id}' node contains #{u} outside expected partition"
                ));
                return;
            }
            if !node_set.insert(u) || !covered.insert(u) {
                errors.push(format!(
                    "E_CERT_STREETT_OVERLAP: '{prop_id}' state #{u} appears twice in Streett partition"
                ));
                return;
            }
        }

        if node.enabling_states.is_empty() {
            errors.push(format!(
                "E_CERT_STREETT_EMPTY_ENABLING: '{prop_id}' node has empty enabling_states"
            ));
            return;
        }
        let mut enabling_set = BTreeSet::new();
        for &u in &node.enabling_states {
            if !node_set.contains(&u) || !enabling_set.insert(u) {
                errors.push(format!(
                    "E_CERT_STREETT_BAD_ENABLING: '{prop_id}' invalid enabling state #{u}"
                ));
                return;
            }
        }

        if require_wf_continuous && (enabling_set != node_set || !node.children.is_empty()) {
            errors.push(format!(
                "E_CERT_WF_NOT_CONTINUOUS: '{prop_id}' Weak Fairness requires enabling_states == states and empty children"
            ));
            return;
        }

        // Verify `helpful_action` is a genuine fair progress action (not an adversarial fault!).
        if fair_action_key(&node.helpful_action).as_deref() != Some(node.helpful_action.as_str()) {
            errors.push(format!(
                "E_CERT_STREETT_NON_FAIR_ACTION: '{prop_id}' helpful_action '{}' is not a canonical fair progress action",
                node.helpful_action
            ));
            return;
        }

        // Local deductive invariants on every state `u ∈ node_set`:
        for &u in &node_set {
            let mut has_any_fair_non_stutter = false;
            let mut has_helpful_non_stutter = false;
            for (ev, v) in &adj[u] {
                // 1. Closure: edges may ONLY land in `Q ∪ running_lower ∪ node_set`.
                if !is_goal[*v] && !running_lower.contains(v) && !node_set.contains(v) {
                    errors.push(format!(
                        "E_CERT_STREETT_UPWARD_EDGE: '{prop_id}' edge #{u} --[{ev}]--> #{v} jumps to higher stratum"
                    ));
                    return;
                }
                if *v != u
                    && let Some(fk) = fair_action_key(ev)
                {
                    has_any_fair_non_stutter = true;
                    if fk == node.helpful_action {
                        has_helpful_non_stutter = true;
                        // 2. Exit obligation: EVERY non-stuttering execution of `helpful_action`
                        //    from ANY state in `node_set` MUST strictly exit into `Q ∪ running_lower`!
                        if !is_goal[*v] && !running_lower.contains(v) {
                            errors.push(format!(
                                "E_CERT_STREETT_HELPFUL_INTERNAL: '{prop_id}' helpful action '{}' stays inside stratum (#{u} -> #{v})",
                                node.helpful_action
                            ));
                            return;
                        }
                    }
                }
            }
            if !has_any_fair_non_stutter {
                errors.push(format!(
                    "E_CERT_STREETT_STALL: '{prop_id}' state #{u} has zero non-stuttering fair actions"
                ));
                return;
            }
            if enabling_set.contains(&u) && !has_helpful_non_stutter {
                errors.push(format!(
                    "E_CERT_STREETT_NOT_ENABLED: '{prop_id}' enabling state #{u} does not enable helpful action '{}'",
                    node.helpful_action
                ));
                return;
            }
        }

        // 3. Recursively check `children` over strictly smaller `node_set \ enabling_set`.
        let rem: BTreeSet<usize> = node_set.difference(&enabling_set).copied().collect();
        if rem.is_empty() {
            if !node.children.is_empty() {
                errors.push(format!(
                    "E_CERT_STREETT_EXTRA_CHILDREN: '{prop_id}' has children despite empty remainder"
                ));
                return;
            }
        } else {
            let mut child_lower = running_lower.clone();
            child_lower.extend(&enabling_set);
            verify_streett_forest_kernel(
                prop_id,
                require_wf_continuous,
                &node.children,
                &rem,
                &child_lower,
                is_goal,
                adj,
                errors,
            );
            if !errors.is_empty() {
                return;
            }
        }

        running_lower.extend(&node_set);
    }

    if covered != *expected_states {
        errors.push(format!(
            "E_CERT_STREETT_INCOMPLETE_PARTITION: '{prop_id}' Streett forest covers {} of {} expected states",
            covered.len(),
            expected_states.len()
        ));
    }
}

/// Independently verify a `BisimCertificate` (`R ⊆ S_1 × S_2`) directly against `(left_ir, right_ir)`.
pub fn verify_bisim_certificate(
    left_ir: &IrModule,
    right_ir: &IrModule,
    cert: &BisimCertificate,
) -> Result<CertVerificationReport, Diagnostic> {
    let mut errors = Vec::new();
    let expected_digest = compute_bisim_cert_digest(cert);
    let digest_matches = cert.digest == expected_digest;
    if !digest_matches {
        errors.push(format!(
            "E_CERT_DIGEST_MISMATCH: certificate digest '{}' != recomputed '{}'",
            cert.digest, expected_digest
        ));
    }
    if cert.schema_version != CERT_SCHEMA_VERSION {
        errors.push(format!(
            "E_CERT_SCHEMA_VERSION: unsupported schema_version={}",
            cert.schema_version
        ));
    }
    if cert.left_module != left_ir.name
        || cert.left_version != left_ir.version
        || cert.right_module != right_ir.name
        || cert.right_version != right_ir.version
    {
        errors.push(format!(
            "E_CERT_MODULE_MISMATCH: cert is for '{} v{}' <-> '{} v{}', got '{} v{}' <-> '{} v{}'",
            cert.left_module,
            cert.left_version,
            cert.right_module,
            cert.right_version,
            left_ir.name,
            left_ir.version,
            right_ir.name,
            right_ir.version
        ));
    }

    let lens = EquivLens {
        field_map: cert.field_map.clone(),
        flow_map: cert.flow_map.clone(),
        variant_map: cert.variant_map.clone(),
        right_projections: cert.right_projections.clone(),
        stutter_invariant: cert.stutter_invariant,
        mode: cert.mode,
    };
    let compiled = compile_lens_for_cert(left_ir, right_ir, &lens)?;
    let observable_keys = compiled.observable_keys;
    let effective_field_map = compiled.effective_field_map;
    let compiled_right_projs = compiled.compiled_right_projs;

    let mut r_set: BTreeSet<(MachineState, MachineState)> = BTreeSet::new();
    for (i, pair) in cert.pairs.iter().enumerate() {
        if !r_set.insert(pair.clone()) {
            errors.push(format!(
                "E_CERT_DUPLICATE_PAIR: pair #{i} duplicates an earlier pair in R"
            ));
        }
    }

    // Kernel Axiom 1: Initial pair `(s_{1,0}, s_{2,0}) ∈ R`.
    let init_l = build_initial_state(left_ir)?;
    let init_r = build_initial_state(right_ir)?;
    if !r_set.contains(&(init_l, init_r)) {
        errors.push("E_CERT_MISSING_INIT_PAIR: initial pair (s1_0, s2_0) is not in R".to_string());
    }

    let check_cfg = CheckConfig {
        max_states: usize::MAX,
        max_u64_bound: cert.max_u64_bound,
        max_concurrent_frames: cert.max_concurrent_frames,
        concurrent_por: false,
        ..CheckConfig::default()
    };

    // Kernel Axioms 2 & 3: Observable projection equality & Transfer simulation closure in R.
    let mut transitions_checked = 0usize;
    for (idx, (s_left, s_right)) in cert.pairs.iter().enumerate() {
        let obs_l = project_left_obs(s_left, &observable_keys, &lens.variant_map);
        let obs_r = project_right_obs(
            right_ir,
            s_right,
            &observable_keys,
            &effective_field_map,
            &compiled_right_projs,
        )?;
        if obs_l != obs_r {
            errors.push(format!(
                "E_CERT_OBS_MISMATCH: pair #{idx} has differing projections (left != right)"
            ));
            continue;
        }

        let left_moves = compute_lens_moves(
            left_ir,
            s_left,
            &check_cfg,
            &lens.flow_map,
            true,
            lens.stutter_invariant,
        )?;
        let right_moves = compute_lens_moves(
            right_ir,
            s_right,
            &check_cfg,
            &lens.flow_map,
            false,
            lens.stutter_invariant,
        )?;

        let all_keys: BTreeSet<(String, MacroOutcomeClass)> = left_moves
            .keys()
            .chain(right_moves.keys())
            .cloned()
            .collect();

        for (ev_name, outcome_class) in all_keys {
            let key = (ev_name.clone(), outcome_class);
            let l_succs = left_moves.get(&key);
            let r_succs = right_moves.get(&key);

            let l_alt_succs =
                if lens.mode == EquivalenceMode::Refine && outcome_class == MacroOutcomeClass::Fault
                {
                    left_moves.get(&(ev_name.clone(), MacroOutcomeClass::Happy))
                } else {
                    None
                };

            // R -> L simulation (required in BOTH Bisim and Refine).
            if let Some(rs) = r_succs {
                for r_next in rs {
                    transitions_checked += 1;
                    let mut matched_in_r = false;
                    if let Some(ls) = l_succs {
                        for l_next in ls {
                            if r_set.contains(&(l_next.clone(), r_next.clone())) {
                                matched_in_r = true;
                                break;
                            }
                        }
                    }
                    if !matched_in_r
                        && let Some(ls_alt) = l_alt_succs
                    {
                        for l_next in ls_alt {
                            if r_set.contains(&(l_next.clone(), r_next.clone())) {
                                matched_in_r = true;
                                break;
                            }
                        }
                    }
                    if !matched_in_r
                        && lens.mode == EquivalenceMode::Refine
                        && outcome_class == MacroOutcomeClass::Fault
                        && l_succs.is_some_and(|v| !v.is_empty())
                        && r_set.contains(&(s_left.clone(), r_next.clone()))
                    {
                        matched_in_r = true;
                    }
                    if !matched_in_r {
                        errors.push(format!(
                            "E_CERT_SIM_R_TO_L_BROKEN: pair #{idx} right move `{ev_name}` has no matching (l', r') in R"
                        ));
                    }
                }
            }

            // L -> R simulation (all moves in Bisim; Happy moves in Refine).
            let req_l_to_r = match lens.mode {
                EquivalenceMode::Bisim => true,
                EquivalenceMode::Refine => outcome_class == MacroOutcomeClass::Happy,
            };
            if req_l_to_r
                && let Some(ls) = l_succs
            {
                for l_next in ls {
                    transitions_checked += 1;
                    let matched_in_r = r_succs.is_some_and(|rs| {
                        rs.iter()
                            .any(|r_next| r_set.contains(&(l_next.clone(), r_next.clone())))
                    });
                    if !matched_in_r {
                        errors.push(format!(
                            "E_CERT_SIM_L_TO_R_BROKEN: pair #{idx} left move `{ev_name}` has no matching (l', r') in R"
                        ));
                    }
                }
            }
        }
    }

    Ok(CertVerificationReport {
        kind: "bisim".to_string(),
        valid: errors.is_empty(),
        states_checked: cert.pairs.len(),
        transitions_checked,
        invariants_checked: cert.pairs.len(),
        liveness_checked: 0,
        digest_matches,
        errors,
    })
}

struct CompiledCertLens {
    observable_keys: Vec<String>,
    effective_field_map: BTreeMap<String, String>,
    compiled_right_projs: BTreeMap<String, Expr>,
}

fn compile_lens_for_cert(
    left_ir: &IrModule,
    right_ir: &IrModule,
    lens: &EquivLens,
) -> Result<CompiledCertLens, Diagnostic> {
    let left_known: BTreeSet<&str> = left_ir.fields.iter().map(|f| f.name.as_str()).collect();
    let right_known: BTreeSet<&str> = right_ir.fields.iter().map(|f| f.name.as_str()).collect();
    let mut effective_field_map = lens.field_map.clone();
    if effective_field_map.is_empty() && lens.right_projections.is_empty() {
        for f in &left_ir.fields {
            if right_known.contains(f.name.as_str()) {
                effective_field_map.insert(f.name.clone(), f.name.clone());
            }
        }
    }
    if effective_field_map.is_empty() && lens.right_projections.is_empty() {
        return Err(Diagnostic::new(
            None,
            "E_LENS_EMPTY_OBS",
            "empty observable projection in bisimulation certificate",
        ));
    }
    for (lf, rf) in &effective_field_map {
        if !left_known.contains(lf.as_str()) || !right_known.contains(rf.as_str()) {
            return Err(Diagnostic::new(
                None,
                "E_LENS_UNKNOWN_FIELD",
                format!("unknown field mapping '{lf}' -> '{rf}'"),
            ));
        }
    }
    let mut compiled_right_projs = BTreeMap::new();
    for (lf, expr_src) in &lens.right_projections {
        if !left_known.contains(lf.as_str()) {
            return Err(Diagnostic::new(
                None,
                "E_LENS_UNKNOWN_FIELD",
                format!("unknown left field '{lf}' in projection"),
            ));
        }
        compiled_right_projs.insert(lf.clone(), parse_standalone_expr(expr_src)?);
    }
    let mut obs_keys: Vec<String> = effective_field_map
        .keys()
        .chain(compiled_right_projs.keys())
        .cloned()
        .collect();
    obs_keys.sort();
    obs_keys.dedup();
    Ok(CompiledCertLens {
        observable_keys: obs_keys,
        effective_field_map,
        compiled_right_projs,
    })
}

// ---------------------------------------------------------------------------
// 5. Canonical Integrity Digests & Pure Zero-Dependency JSON Codec
// ---------------------------------------------------------------------------

fn fnv1a_64_hex(data: &str) -> String {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in data.as_bytes() {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("fnv1a64:{h:016x}")
}

pub fn compute_model_cert_digest(cert: &ModelCheckCertificate) -> String {
    let body = format_model_cert_body_json(cert);
    fnv1a_64_hex(&body)
}

pub fn compute_bisim_cert_digest(cert: &BisimCertificate) -> String {
    let body = format_bisim_cert_body_json(cert);
    fnv1a_64_hex(&body)
}

pub fn format_model_certificate_json(cert: &ModelCheckCertificate) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"cert_kind\": \"model_check\",");
    let _ = writeln!(out, "  \"digest\": \"{}\",", json_esc(&cert.digest));
    out.push_str("  \"body\": ");
    out.push_str(&format_model_cert_body_json(cert));
    out.push_str("\n}\n");
    out
}

fn format_model_cert_body_json(cert: &ModelCheckCertificate) -> String {
    let mut out = String::new();
    out.push('{');
    let _ = write!(
        out,
        "\"schema_version\":{},\"module_name\":\"{}\",\"module_version\":{},\"max_u64_bound\":{},\"max_concurrent_frames\":{},\"default_fairness\":\"{}\",\"states\":[",
        cert.schema_version,
        json_esc(&cert.module_name),
        cert.module_version,
        cert.max_u64_bound,
        cert.max_concurrent_frames,
        fairness_str(cert.default_fairness)
    );
    for (i, st) in cert.states.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_machine_state_json(&mut out, st);
    }
    out.push_str("],\"liveness\":[");
    for (i, lc) in cert.liveness.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_liveness_cert_json(&mut out, lc);
    }
    out.push_str("]}");
    out
}

pub fn format_bisim_certificate_json(cert: &BisimCertificate) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"cert_kind\": \"bisim\",");
    let _ = writeln!(out, "  \"digest\": \"{}\",", json_esc(&cert.digest));
    out.push_str("  \"body\": ");
    out.push_str(&format_bisim_cert_body_json(cert));
    out.push_str("\n}\n");
    out
}

fn format_bisim_cert_body_json(cert: &BisimCertificate) -> String {
    let mut out = String::new();
    out.push('{');
    let _ = write!(
        out,
        "\"schema_version\":{},\"left_module\":\"{}\",\"left_version\":{},\"right_module\":\"{}\",\"right_version\":{},\"max_u64_bound\":{},\"max_concurrent_frames\":{},\"mode\":\"{}\",\"stutter_invariant\":{},",
        cert.schema_version,
        json_esc(&cert.left_module),
        cert.left_version,
        json_esc(&cert.right_module),
        cert.right_version,
        cert.max_u64_bound,
        cert.max_concurrent_frames,
        cert.mode.as_str(),
        cert.stutter_invariant
    );
    out.push_str("\"field_map\":");
    write_str_map_json(&mut out, &cert.field_map);
    out.push_str(",\"flow_map\":");
    write_str_map_json(&mut out, &cert.flow_map);
    out.push_str(",\"variant_map\":");
    write_str_map_json(&mut out, &cert.variant_map);
    out.push_str(",\"right_projections\":");
    write_str_map_json(&mut out, &cert.right_projections);
    out.push_str(",\"pairs\":[");
    for (i, (l, r)) in cert.pairs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push('[');
        write_machine_state_json(&mut out, l);
        out.push(',');
        write_machine_state_json(&mut out, r);
        out.push(']');
    }
    out.push_str("]}");
    out
}

pub fn format_cert_verification_json(rep: &CertVerificationReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(out, "  \"kind\": \"{}\",", json_esc(&rep.kind));
    let _ = writeln!(out, "  \"valid\": {},", rep.valid);
    let _ = writeln!(out, "  \"digest_matches\": {},", rep.digest_matches);
    let _ = writeln!(out, "  \"states_checked\": {},", rep.states_checked);
    let _ = writeln!(
        out,
        "  \"transitions_checked\": {},",
        rep.transitions_checked
    );
    let _ = writeln!(
        out,
        "  \"invariants_checked\": {},",
        rep.invariants_checked
    );
    let _ = writeln!(out, "  \"liveness_checked\": {},", rep.liveness_checked);
    out.push_str("  \"errors\": [");
    for (i, e) in rep.errors.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "\"{}\"", json_esc(e));
    }
    out.push_str("]\n}\n");
    out
}

fn fairness_str(f: FairnessMode) -> &'static str {
    match f {
        FairnessMode::None => "none",
        FairnessMode::Weak => "weak",
        FairnessMode::Strong => "strong",
    }
}

fn parse_fairness(s: &str) -> Result<FairnessMode, Diagnostic> {
    match s {
        "none" => Ok(FairnessMode::None),
        "weak" => Ok(FairnessMode::Weak),
        "strong" => Ok(FairnessMode::Strong),
        _ => Err(Diagnostic::new(
            None,
            "E_CERT_PARSE",
            format!("unknown fairness mode '{s}'"),
        )),
    }
}

fn write_str_map_json(out: &mut String, m: &BTreeMap<String, String>) {
    out.push('{');
    for (i, (k, v)) in m.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "\"{}\":\"{}\"", json_esc(k), json_esc(v));
    }
    out.push('}');
}

fn write_usize_slice_json(out: &mut String, xs: &[usize]) {
    out.push('[');
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{x}");
    }
    out.push(']');
}

fn write_liveness_cert_json(out: &mut String, lc: &LivenessPropertyCertificate) {
    let _ = write!(
        out,
        "{{\"property_id\":\"{}\",\"fairness\":\"{}\",\"bad_region\":",
        json_esc(&lc.property_id),
        fairness_str(lc.fairness)
    );
    write_usize_slice_json(out, &lc.bad_region);
    out.push_str(",\"witness\":");
    match &lc.witness {
        LivenessWitness::EmptyBadRegion => out.push_str("{\"kind\":\"empty\"}"),
        LivenessWitness::UnfairDagRank(ranks) => {
            out.push_str("{\"kind\":\"dag_rank\",\"ranks\":{");
            for (i, (k, v)) in ranks.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "\"{k}\":{v}");
            }
            out.push_str("}}");
        }
        LivenessWitness::StreettForest(nodes) => {
            out.push_str("{\"kind\":\"streett\",\"forest\":[");
            for (i, n) in nodes.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_streett_node_json(out, n);
            }
            out.push_str("]}");
        }
    }
    out.push('}');
}

fn write_streett_node_json(out: &mut String, node: &StreettDeductionNode) {
    out.push_str("{\"states\":");
    write_usize_slice_json(out, &node.states);
    let _ = write!(
        out,
        ",\"helpful_action\":\"{}\",\"enabling_states\":",
        json_esc(&node.helpful_action)
    );
    write_usize_slice_json(out, &node.enabling_states);
    out.push_str(",\"children\":[");
    for (i, ch) in node.children.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_streett_node_json(out, ch);
    }
    out.push_str("]}");
}

fn write_machine_state_json(out: &mut String, st: &MachineState) {
    out.push_str("{\"fields\":{");
    for (i, (k, v)) in st.fields.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "\"{}\":", json_esc(k));
        write_value_json(out, v);
    }
    out.push_str("},\"active_frames\":[");
    for (i, fr) in st.active_frames.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_active_frame_json(out, fr);
    }
    out.push_str("],\"applied_idempotent_ops\":[");
    for (i, (eff, key)) in st.applied_idempotent_ops.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "[\"{}\",", json_esc(eff));
        write_value_json(out, key);
        out.push(']');
    }
    out.push_str("]}");
}

fn write_active_frame_json(out: &mut String, fr: &ActiveFrame) {
    let _ = write!(
        out,
        "{{\"flow\":\"{}\",\"checkpoint\":\"{}\",\"locals\":{{",
        json_esc(&fr.flow),
        json_esc(&fr.checkpoint)
    );
    for (i, (k, v)) in fr.locals.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "\"{}\":", json_esc(k));
        write_value_json(out, v);
    }
    let _ = write!(
        out,
        "}},\"pending_effect\":\"{}\",\"pending_args\":[",
        json_esc(&fr.pending_effect)
    );
    for (i, a) in fr.pending_args.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_value_json(out, a);
    }
    out.push_str("],\"quorum_branches\":[");
    for (i, qb) in fr.quorum_branches.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let status = match qb.status {
            QuorumBranchStatus::Pending => "Pending",
            QuorumBranchStatus::Ok => "Ok",
            QuorumBranchStatus::Rejected => "Rejected",
            QuorumBranchStatus::Ambiguous => "Ambiguous",
        };
        let _ = write!(
            out,
            "{{\"effect\":\"{}\",\"status\":\"{status}\",\"args\":[",
            json_esc(&qb.effect)
        );
        for (j, a) in qb.args.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            write_value_json(out, a);
        }
        out.push_str("]}");
    }
    out.push_str("]}");
}

fn write_value_json(out: &mut String, val: &Value) {
    match val {
        Value::Bool(b) => {
            let _ = write!(out, "{{\"k\":\"Bool\",\"v\":{b}}}");
        }
        Value::U64(n) => {
            let _ = write!(out, "{{\"k\":\"U64\",\"v\":{n}}}");
        }
        Value::Str(s) => {
            let _ = write!(out, "{{\"k\":\"Str\",\"v\":\"{}\"}}", json_esc(s));
        }
        Value::Unit => out.push_str("{\"k\":\"Unit\"}"),
        Value::None => out.push_str("{\"k\":\"None\"}"),
        Value::Some(inner) => {
            out.push_str("{\"k\":\"Some\",\"v\":");
            write_value_json(out, inner);
            out.push('}');
        }
        Value::Secret(inner) => {
            out.push_str("{\"k\":\"Secret\",\"v\":");
            write_value_json(out, inner);
            out.push('}');
        }
        Value::Opaque(name) => {
            let _ = write!(out, "{{\"k\":\"Opaque\",\"v\":\"{}\"}}", json_esc(name));
        }
        Value::Enum { enum_name, variant } => {
            let _ = write!(
                out,
                "{{\"k\":\"Enum\",\"e\":\"{}\",\"v\":\"{}\"}}",
                json_esc(enum_name),
                json_esc(variant)
            );
        }
        Value::Set(elems) => {
            out.push_str("{\"k\":\"Set\",\"v\":[");
            for (i, e) in elems.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                write_value_json(out, e);
            }
            out.push_str("]}");
        }
        Value::Map(entries) => {
            out.push_str("{\"k\":\"Map\",\"v\":[");
            for (i, (k, v)) in entries.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push('[');
                write_value_json(out, k);
                out.push(',');
                write_value_json(out, v);
                out.push(']');
            }
            out.push_str("]}");
        }
        Value::Struct {
            struct_name,
            fields,
        } => {
            let _ = write!(
                out,
                "{{\"k\":\"Struct\",\"s\":\"{}\",\"v\":{{",
                json_esc(struct_name)
            );
            for (i, (k, v)) in fields.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "\"{}\":", json_esc(k));
                write_value_json(out, v);
            }
            out.push_str("}}");
        }
    }
}

// ---------------------------------------------------------------------------
// 6. Pure Zero-Dependency JSON Parser for Proof Certificates
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum JVal {
    Null,
    Bool(bool),
    Num(u64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(src: &'a str) -> Self {
        Self {
            bytes: src.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                b' ' | b'\t' | b'\r' | b'\n' => self.pos += 1,
                _ => break,
            }
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.skip_ws();
        self.bytes.get(self.pos).copied()
    }

    fn expect(&mut self, ch: u8) -> Result<(), Diagnostic> {
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&ch) {
            self.pos += 1;
            Ok(())
        } else {
            Err(Diagnostic::new(
                None,
                "E_CERT_PARSE",
                format!("expected '{}' at byte {}", ch as char, self.pos),
            ))
        }
    }

    fn parse_val(&mut self) -> Result<JVal, Diagnostic> {
        match self.peek() {
            Some(b'{') => self.parse_obj(),
            Some(b'[') => self.parse_arr(),
            Some(b'"') => self.parse_str().map(JVal::Str),
            Some(b't') => {
                if self.bytes[self.pos..].starts_with(b"true") {
                    self.pos += 4;
                    Ok(JVal::Bool(true))
                } else {
                    Err(Diagnostic::new(None, "E_CERT_PARSE", "invalid literal"))
                }
            }
            Some(b'f') => {
                if self.bytes[self.pos..].starts_with(b"false") {
                    self.pos += 5;
                    Ok(JVal::Bool(false))
                } else {
                    Err(Diagnostic::new(None, "E_CERT_PARSE", "invalid literal"))
                }
            }
            Some(b'n') => {
                if self.bytes[self.pos..].starts_with(b"null") {
                    self.pos += 4;
                    Ok(JVal::Null)
                } else {
                    Err(Diagnostic::new(None, "E_CERT_PARSE", "invalid literal"))
                }
            }
            Some(c) if c.is_ascii_digit() => self.parse_num().map(JVal::Num),
            other => Err(Diagnostic::new(
                None,
                "E_CERT_PARSE",
                format!("unexpected JSON token {other:?} at byte {}", self.pos),
            )),
        }
    }

    fn parse_num(&mut self) -> Result<u64, Diagnostic> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|_| Diagnostic::new(None, "E_CERT_PARSE", "invalid utf8 number"))?;
        s.parse::<u64>()
            .map_err(|_| Diagnostic::new(None, "E_CERT_PARSE", format!("invalid u64 '{s}'")))
    }

    fn parse_str(&mut self) -> Result<String, Diagnostic> {
        self.expect(b'"')?;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                if self.pos >= self.bytes.len() {
                    return Err(Diagnostic::new(
                        None,
                        "E_CERT_PARSE",
                        "unterminated string escape",
                    ));
                }
                let esc = self.bytes[self.pos];
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        if self.pos + 4 > self.bytes.len() {
                            return Err(Diagnostic::new(
                                None,
                                "E_CERT_PARSE",
                                "truncated unicode escape",
                            ));
                        }
                        let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                            .map_err(|_| Diagnostic::new(None, "E_CERT_PARSE", "bad hex"))?;
                        self.pos += 4;
                        let code = u32::from_str_radix(hex, 16)
                            .map_err(|_| Diagnostic::new(None, "E_CERT_PARSE", "bad \\u hex"))?;
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                    }
                    other => out.push(other as char),
                }
            } else {
                // Handle multi-byte UTF-8 safely
                let start = self.pos - 1;
                let width = if b & 0x80 == 0 {
                    1
                } else if b & 0xE0 == 0xC0 {
                    2
                } else if b & 0xF0 == 0xE0 {
                    3
                } else {
                    4
                };
                if start + width > self.bytes.len() {
                    return Err(Diagnostic::new(None, "E_CERT_PARSE", "truncated utf8"));
                }
                let slice = std::str::from_utf8(&self.bytes[start..start + width])
                    .map_err(|_| Diagnostic::new(None, "E_CERT_PARSE", "invalid utf8"))?;
                self.pos = start + width;
                out.push_str(slice);
            }
        }
        Err(Diagnostic::new(None, "E_CERT_PARSE", "unterminated string"))
    }

    fn parse_arr(&mut self) -> Result<JVal, Diagnostic> {
        self.expect(b'[')?;
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JVal::Arr(items));
                }
                _ => {
                    return Err(Diagnostic::new(
                        None,
                        "E_CERT_PARSE",
                        "expected ',' or ']' in array",
                    ));
                }
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JVal, Diagnostic> {
        self.expect(b'{')?;
        let mut map = BTreeMap::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JVal::Obj(map));
        }
        loop {
            let k = self.parse_str()?;
            self.expect(b':')?;
            let v = self.parse_val()?;
            map.insert(k, v);
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JVal::Obj(map));
                }
                _ => {
                    return Err(Diagnostic::new(
                        None,
                        "E_CERT_PARSE",
                        "expected ',' or '}' in object",
                    ));
                }
            }
        }
    }
}

fn j_obj(v: &JVal) -> Result<&BTreeMap<String, JVal>, Diagnostic> {
    match v {
        JVal::Obj(m) => Ok(m),
        _ => Err(Diagnostic::new(None, "E_CERT_PARSE", "expected JSON object")),
    }
}

fn j_arr(v: &JVal) -> Result<&[JVal], Diagnostic> {
    match v {
        JVal::Arr(a) => Ok(a),
        _ => Err(Diagnostic::new(None, "E_CERT_PARSE", "expected JSON array")),
    }
}

fn j_str<'a>(m: &'a BTreeMap<String, JVal>, k: &str) -> Result<&'a str, Diagnostic> {
    match m.get(k) {
        Some(JVal::Str(s)) => Ok(s.as_str()),
        _ => Err(Diagnostic::new(
            None,
            "E_CERT_PARSE",
            format!("missing string field '{k}'"),
        )),
    }
}

fn j_u64(m: &BTreeMap<String, JVal>, k: &str) -> Result<u64, Diagnostic> {
    match m.get(k) {
        Some(JVal::Num(n)) => Ok(*n),
        _ => Err(Diagnostic::new(
            None,
            "E_CERT_PARSE",
            format!("missing u64 field '{k}'"),
        )),
    }
}

fn j_bool(m: &BTreeMap<String, JVal>, k: &str) -> Result<bool, Diagnostic> {
    match m.get(k) {
        Some(JVal::Bool(b)) => Ok(*b),
        _ => Err(Diagnostic::new(
            None,
            "E_CERT_PARSE",
            format!("missing bool field '{k}'"),
        )),
    }
}

fn j_str_map(m: &BTreeMap<String, JVal>, k: &str) -> Result<BTreeMap<String, String>, Diagnostic> {
    let sub = j_obj(m.get(k).ok_or_else(|| {
        Diagnostic::new(None, "E_CERT_PARSE", format!("missing map field '{k}'"))
    })?)?;
    let mut out = BTreeMap::new();
    for (mk, mv) in sub {
        match mv {
            JVal::Str(s) => {
                out.insert(mk.clone(), s.clone());
            }
            _ => {
                return Err(Diagnostic::new(
                    None,
                    "E_CERT_PARSE",
                    format!("non-string map value for '{mk}'"),
                ));
            }
        }
    }
    Ok(out)
}

fn j_usize_vec(v: &JVal) -> Result<Vec<usize>, Diagnostic> {
    let arr = j_arr(v)?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        match item {
            JVal::Num(n) => out.push(*n as usize),
            _ => {
                return Err(Diagnostic::new(
                    None,
                    "E_CERT_PARSE",
                    "expected integer in index array",
                ));
            }
        }
    }
    Ok(out)
}

fn decode_value(v: &JVal) -> Result<Value, Diagnostic> {
    let m = j_obj(v)?;
    match j_str(m, "k")? {
        "Bool" => Ok(Value::Bool(j_bool(m, "v")?)),
        "U64" => Ok(Value::U64(j_u64(m, "v")?)),
        "Str" => Ok(Value::Str(j_str(m, "v")?.to_string())),
        "Unit" => Ok(Value::Unit),
        "None" => Ok(Value::None),
        "Some" => Ok(Value::Some(Box::new(decode_value(m.get("v").ok_or_else(
            || Diagnostic::new(None, "E_CERT_PARSE", "missing Some.v"),
        )?)?))),
        "Secret" => Ok(Value::Secret(Box::new(decode_value(
            m.get("v")
                .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing Secret.v"))?,
        )?))),
        "Opaque" => Ok(Value::Opaque(j_str(m, "v")?.to_string())),
        "Enum" => Ok(Value::Enum {
            enum_name: j_str(m, "e")?.to_string(),
            variant: j_str(m, "v")?.to_string(),
        }),
        "Set" => {
            let arr = j_arr(
                m.get("v")
                    .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing Set.v"))?,
            )?;
            let mut s = BTreeSet::new();
            for item in arr {
                s.insert(decode_value(item)?);
            }
            Ok(Value::Set(s))
        }
        "Map" => {
            let arr = j_arr(
                m.get("v")
                    .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing Map.v"))?,
            )?;
            let mut map = BTreeMap::new();
            for entry in arr {
                let pair = j_arr(entry)?;
                if pair.len() != 2 {
                    return Err(Diagnostic::new(None, "E_CERT_PARSE", "map entry len != 2"));
                }
                map.insert(decode_value(&pair[0])?, decode_value(&pair[1])?);
            }
            Ok(Value::Map(map))
        }
        "Struct" => {
            let struct_name = j_str(m, "s")?.to_string();
            let fm = j_obj(
                m.get("v")
                    .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing Struct.v"))?,
            )?;
            let mut fields = BTreeMap::new();
            for (fk, fv) in fm {
                fields.insert(fk.clone(), decode_value(fv)?);
            }
            Ok(Value::Struct {
                struct_name,
                fields,
            })
        }
        other => Err(Diagnostic::new(
            None,
            "E_CERT_PARSE",
            format!("unknown Value tag '{other}'"),
        )),
    }
}

fn decode_machine_state(v: &JVal) -> Result<MachineState, Diagnostic> {
    let m = j_obj(v)?;
    let fm = j_obj(
        m.get("fields")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing state.fields"))?,
    )?;
    let mut fields = BTreeMap::new();
    for (fk, fv) in fm {
        fields.insert(fk.clone(), decode_value(fv)?);
    }

    let frames_arr = j_arr(
        m.get("active_frames")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing state.active_frames"))?,
    )?;
    let mut active_frames = Vec::with_capacity(frames_arr.len());
    for fv in frames_arr {
        let fr = j_obj(fv)?;
        let locals_obj = j_obj(
            fr.get("locals")
                .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing frame.locals"))?,
        )?;
        let mut locals = BTreeMap::new();
        for (lk, lv) in locals_obj {
            locals.insert(lk.clone(), decode_value(lv)?);
        }
        let pargs_arr = j_arr(
            fr.get("pending_args")
                .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing pending_args"))?,
        )?;
        let mut pending_args = Vec::with_capacity(pargs_arr.len());
        for a in pargs_arr {
            pending_args.push(decode_value(a)?);
        }
        let qbs_arr = j_arr(
            fr.get("quorum_branches")
                .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing quorum_branches"))?,
        )?;
        let mut quorum_branches = Vec::with_capacity(qbs_arr.len());
        for qbv in qbs_arr {
            let qb = j_obj(qbv)?;
            let status = match j_str(qb, "status")? {
                "Pending" => QuorumBranchStatus::Pending,
                "Ok" => QuorumBranchStatus::Ok,
                "Rejected" => QuorumBranchStatus::Rejected,
                "Ambiguous" => QuorumBranchStatus::Ambiguous,
                other => {
                    return Err(Diagnostic::new(
                        None,
                        "E_CERT_PARSE",
                        format!("unknown quorum status '{other}'"),
                    ));
                }
            };
            let qargs_arr = j_arr(
                qb.get("args")
                    .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing qb.args"))?,
            )?;
            let mut args = Vec::with_capacity(qargs_arr.len());
            for a in qargs_arr {
                args.push(decode_value(a)?);
            }
            quorum_branches.push(QuorumBranchFrame {
                effect: j_str(qb, "effect")?.to_string(),
                args,
                status,
            });
        }
        active_frames.push(ActiveFrame {
            flow: j_str(fr, "flow")?.to_string(),
            checkpoint: j_str(fr, "checkpoint")?.to_string(),
            locals,
            pending_effect: j_str(fr, "pending_effect")?.to_string(),
            pending_args,
            quorum_branches,
        });
    }

    let idemp_arr = j_arr(m.get("applied_idempotent_ops").ok_or_else(|| {
        Diagnostic::new(None, "E_CERT_PARSE", "missing applied_idempotent_ops")
    })?)?;
    let mut applied_idempotent_ops = BTreeSet::new();
    for item in idemp_arr {
        let pair = j_arr(item)?;
        if pair.len() != 2 {
            return Err(Diagnostic::new(None, "E_CERT_PARSE", "idemp pair len != 2"));
        }
        let eff = match &pair[0] {
            JVal::Str(s) => s.clone(),
            _ => {
                return Err(Diagnostic::new(
                    None,
                    "E_CERT_PARSE",
                    "idemp effect must be string",
                ));
            }
        };
        applied_idempotent_ops.insert((eff, decode_value(&pair[1])?));
    }

    Ok(MachineState {
        fields,
        active_frames,
        applied_idempotent_ops,
    })
}

fn decode_streett_node(v: &JVal) -> Result<StreettDeductionNode, Diagnostic> {
    let m = j_obj(v)?;
    let states = j_usize_vec(
        m.get("states")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing streett.states"))?,
    )?;
    let helpful_action = j_str(m, "helpful_action")?.to_string();
    let enabling_states = j_usize_vec(m.get("enabling_states").ok_or_else(|| {
        Diagnostic::new(None, "E_CERT_PARSE", "missing streett.enabling_states")
    })?)?;
    let ch_arr = j_arr(
        m.get("children")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing streett.children"))?,
    )?;
    let mut children = Vec::with_capacity(ch_arr.len());
    for ch in ch_arr {
        children.push(decode_streett_node(ch)?);
    }
    Ok(StreettDeductionNode {
        states,
        helpful_action,
        enabling_states,
        children,
    })
}

fn decode_liveness_cert(v: &JVal) -> Result<LivenessPropertyCertificate, Diagnostic> {
    let m = j_obj(v)?;
    let property_id = j_str(m, "property_id")?.to_string();
    let fairness = parse_fairness(j_str(m, "fairness")?)?;
    let bad_region = j_usize_vec(
        m.get("bad_region")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing bad_region"))?,
    )?;
    let w_obj = j_obj(
        m.get("witness")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing witness"))?,
    )?;
    let witness = match j_str(w_obj, "kind")? {
        "empty" => LivenessWitness::EmptyBadRegion,
        "dag_rank" => {
            let rm = j_obj(
                w_obj
                    .get("ranks")
                    .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing ranks"))?,
            )?;
            let mut ranks = BTreeMap::new();
            for (k, v) in rm {
                let idx = k.parse::<usize>().map_err(|_| {
                    Diagnostic::new(None, "E_CERT_PARSE", format!("bad rank key '{k}'"))
                })?;
                match v {
                    JVal::Num(n) => {
                        ranks.insert(idx, *n as u32);
                    }
                    _ => {
                        return Err(Diagnostic::new(
                            None,
                            "E_CERT_PARSE",
                            "rank value must be u32",
                        ));
                    }
                }
            }
            LivenessWitness::UnfairDagRank(ranks)
        }
        "streett" => {
            let farr = j_arr(
                w_obj
                    .get("forest")
                    .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing forest"))?,
            )?;
            let mut forest = Vec::with_capacity(farr.len());
            for node in farr {
                forest.push(decode_streett_node(node)?);
            }
            LivenessWitness::StreettForest(forest)
        }
        other => {
            return Err(Diagnostic::new(
                None,
                "E_CERT_PARSE",
                format!("unknown liveness witness kind '{other}'"),
            ));
        }
    };
    Ok(LivenessPropertyCertificate {
        property_id,
        fairness,
        bad_region,
        witness,
    })
}

/// Parse a serialized `ModelCheckCertificate` from JSON.
pub fn parse_model_certificate_json(json: &str) -> Result<ModelCheckCertificate, Diagnostic> {
    let mut parser = JsonParser::new(json);
    let root = parser.parse_val()?;
    let rm = j_obj(&root)?;
    if j_str(rm, "cert_kind")? != "model_check" {
        return Err(Diagnostic::new(
            None,
            "E_CERT_KIND",
            "expected cert_kind='model_check'",
        ));
    }
    let digest = j_str(rm, "digest")?.to_string();
    let body = j_obj(
        rm.get("body")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing body"))?,
    )?;
    let states_arr = j_arr(
        body.get("states")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing states"))?,
    )?;
    let mut states = Vec::with_capacity(states_arr.len());
    for sv in states_arr {
        states.push(decode_machine_state(sv)?);
    }
    let liv_arr = j_arr(
        body.get("liveness")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing liveness"))?,
    )?;
    let mut liveness = Vec::with_capacity(liv_arr.len());
    for lv in liv_arr {
        liveness.push(decode_liveness_cert(lv)?);
    }
    Ok(ModelCheckCertificate {
        schema_version: j_u64(body, "schema_version")? as u32,
        module_name: j_str(body, "module_name")?.to_string(),
        module_version: j_u64(body, "module_version")?,
        max_u64_bound: j_u64(body, "max_u64_bound")?,
        max_concurrent_frames: j_u64(body, "max_concurrent_frames")? as usize,
        default_fairness: parse_fairness(j_str(body, "default_fairness")?)?,
        states,
        liveness,
        digest,
    })
}

/// Parse a serialized `BisimCertificate` from JSON.
pub fn parse_bisim_certificate_json(json: &str) -> Result<BisimCertificate, Diagnostic> {
    let mut parser = JsonParser::new(json);
    let root = parser.parse_val()?;
    let rm = j_obj(&root)?;
    if j_str(rm, "cert_kind")? != "bisim" {
        return Err(Diagnostic::new(
            None,
            "E_CERT_KIND",
            "expected cert_kind='bisim'",
        ));
    }
    let digest = j_str(rm, "digest")?.to_string();
    let body = j_obj(
        rm.get("body")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing body"))?,
    )?;
    let mode = EquivalenceMode::parse(j_str(body, "mode")?).ok_or_else(|| {
        Diagnostic::new(None, "E_CERT_PARSE", "invalid bisim equivalence mode")
    })?;
    let pairs_arr = j_arr(
        body.get("pairs")
            .ok_or_else(|| Diagnostic::new(None, "E_CERT_PARSE", "missing pairs"))?,
    )?;
    let mut pairs = Vec::with_capacity(pairs_arr.len());
    for pv in pairs_arr {
        let pair = j_arr(pv)?;
        if pair.len() != 2 {
            return Err(Diagnostic::new(None, "E_CERT_PARSE", "pair len != 2"));
        }
        pairs.push((
            decode_machine_state(&pair[0])?,
            decode_machine_state(&pair[1])?,
        ));
    }
    Ok(BisimCertificate {
        schema_version: j_u64(body, "schema_version")? as u32,
        left_module: j_str(body, "left_module")?.to_string(),
        left_version: j_u64(body, "left_version")?,
        right_module: j_str(body, "right_module")?.to_string(),
        right_version: j_u64(body, "right_version")?,
        max_u64_bound: j_u64(body, "max_u64_bound")?,
        max_concurrent_frames: j_u64(body, "max_concurrent_frames")? as usize,
        mode,
        stutter_invariant: j_bool(body, "stutter_invariant")?,
        field_map: j_str_map(body, "field_map")?,
        flow_map: j_str_map(body, "flow_map")?,
        variant_map: j_str_map(body, "variant_map")?,
        right_projections: j_str_map(body, "right_projections")?,
        pairs,
        digest,
    })
}
