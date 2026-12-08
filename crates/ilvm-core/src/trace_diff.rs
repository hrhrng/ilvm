//! Pure, zero-I/O Formal Runtime Verification (RV) Shadow Diff, Zero-PII Information-Flow
//! Quotienting, Causal Prefix-Masking Lineage & Feature-Stratified A/B Clearance (`INV-ILVM-36`).
//!
//! Operates on paired runtime JSONL checkpoint streams `(old_jsonl, new_jsonl)`:
//! 1. **I/O Automata Environment Factorization**: verifies recorded external nondeterministic
//!    outcomes (`env_outcome`) match at `@checkpoint` boundaries before blaming divergence.
//! 2. **Zero-PII Information-Flow Non-Interference**: raw values of any `secret<T>` field
//!    (from an optional `.ilvm` spec or `"secret": true`) or `"payload"` text are NEVER echoed
//!    in reports or Agent Work Orders — only structural shape digests (`len`, `hash`,
//!    `first_diff_offset`, `piece`) are emitted.
//! 3. **First-Divergent-Checkpoint Equivalence-Class Quotienting**: collapses 100k duplicate
//!    divergence logs into 1 canonical structural fingerprint ranked by live hit frequency.
//! 4. **Causal Prefix-Masking Partial Order (`c_A < c_B`)**: records downstream checkpoints
//!    diverging in the same request so fixing upstream `c_A` cleanly distinguishes newly
//!    unmasked downstream `c_B` from regressions.
//! 5. **Outer-Loop Feature-Stratified A/B Clearance**: compares baseline vs. candidate shadow
//!    corpora stratified by identical `features` tags and exports unresolved witnesses back to
//!    canonical JSONL (`--counterexamples-dir` / `trace cov`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::ast::{Diagnostic, TypeExpr};
use crate::checker::json_esc;
use crate::contract_diff::{canonical_fingerprint, fnv1a_hex};
use crate::ir::IrModule;
use crate::trace_check::{JsonVal, parse_json};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowDigest {
    pub piece: String,
    pub len: u64,
    pub hash: String,
    pub first_diff_offset: Option<u64>,
    pub shape: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowCheckpointEvent {
    pub request_id: String,
    pub step_index: usize,
    pub kind: String,
    pub checkpoint: String,
    pub piece: String,
    pub outcome: String,
    pub env_outcome: Option<String>,
    pub features: BTreeSet<String>,
    pub digest: Option<ShadowDigest>,
    /// Low-security projected state fields (`secret<T>` fields are hashed to structural digests).
    pub low_state: BTreeMap<String, String>,
    /// Hashed digests of secret/redacted fields (never raw values!).
    pub secret_digests: BTreeMap<String, (u64, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ShadowDiffConfig {
    /// Additional field names treated as high-security `secret<T>` (never echoed raw).
    pub secret_fields: BTreeSet<String>,
    /// Audited known-issue / exemption map: `fingerprint -> issue_id_or_reason`.
    pub known_issues: BTreeMap<String, String>,
}

impl ShadowDiffConfig {
    /// Populate `secret_fields` automatically from all `secret<T>` state fields of an `IrModule`.
    pub fn with_spec_secrets(mut self, ir: &IrModule) -> Self {
        for f in &ir.fields {
            if matches!(f.ty, TypeExpr::Secret(_)) {
                self.secret_fields.insert(f.name.clone());
            }
        }
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowFingerprintCluster {
    pub fingerprint: String,
    pub checkpoint: String,
    pub piece: String,
    pub outcome_pair: String,
    pub first_diff_offset: Option<u64>,
    pub old_len: Option<u64>,
    pub new_len: Option<u64>,
    pub divergence_reason: String,
    pub hit_count: usize,
    pub feature_counts: BTreeMap<String, usize>,
    /// Downstream checkpoints observed diverging in the same request(s) after this first diff.
    pub masked_downstream_checkpoints: BTreeSet<String>,
    pub known_issue: Option<String>,
    /// Up to 3 anonymized request IDs (hashed if needed) for traceability.
    pub sample_request_ids: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShadowDiffReport {
    pub total_requests_compared: usize,
    pub matching_requests: usize,
    pub diverging_requests: usize,
    pub env_replay_mismatches: usize,
    pub unpaired_requests: usize,
    pub parity_pct_x100: usize,
    /// Total requests observed per feature tag (for Outer-Loop stratified A/B checks).
    pub feature_totals: BTreeMap<String, usize>,
    /// Canonical clusters sorted by `hit_count DESC`, then `fingerprint ASC`.
    pub clusters: Vec<ShadowFingerprintCluster>,
}

impl ShadowDiffReport {
    pub fn is_clean(&self) -> bool {
        self.clusters.iter().all(|c| c.known_issue.is_some()) && self.env_replay_mismatches == 0
    }

    pub fn parity_pct(&self) -> f64 {
        (self.parity_pct_x100 as f64) / 100.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AbFingerprintVerdict {
    Cleared,
    Persisting,
    UnmaskedDownstream,
    NewRegression,
    InsufficientTraffic,
}

impl AbFingerprintVerdict {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Cleared => "CLEARED",
            Self::Persisting => "PERSISTING",
            Self::UnmaskedDownstream => "UNMASKED_DOWNSTREAM",
            Self::NewRegression => "NEW_REGRESSION",
            Self::InsufficientTraffic => "INSUFFICIENT_TRAFFIC",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbFingerprintEntry {
    pub fingerprint: String,
    pub checkpoint: String,
    pub verdict: AbFingerprintVerdict,
    pub baseline_hits: usize,
    pub candidate_hits: usize,
    pub comparable_strata: BTreeMap<String, (usize, usize)>,
    pub note: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AbClearanceReport {
    pub baseline_parity_pct_x100: usize,
    pub candidate_parity_pct_x100: usize,
    pub entries: Vec<AbFingerprintEntry>,
    pub has_regressions_or_persisting: bool,
}

/// Compare paired `(old_jsonl, new_jsonl)` shadow checkpoint traces, enforcing zero-PII
/// information-flow projection and quotienting divergences into canonical bug fingerprints.
pub fn diff_shadow_traces(
    old_jsonl: &str,
    new_jsonl: &str,
    cfg: &ShadowDiffConfig,
) -> Result<ShadowDiffReport, Diagnostic> {
    let old_by_req = parse_shadow_stream(old_jsonl, "old", &cfg.secret_fields)?;
    let new_by_req = parse_shadow_stream(new_jsonl, "new", &cfg.secret_fields)?;

    let all_req_ids: BTreeSet<&String> = old_by_req.keys().chain(new_by_req.keys()).collect();
    let mut total_requests_compared = 0usize;
    let mut matching_requests = 0usize;
    let mut diverging_requests = 0usize;
    let mut env_replay_mismatches = 0usize;
    let mut unpaired_requests = 0usize;
    let mut feature_totals: BTreeMap<String, usize> = BTreeMap::new();

    let mut cluster_map: BTreeMap<String, ShadowFingerprintCluster> = BTreeMap::new();

    for req_id in all_req_ids {
        let (Some(old_evs), Some(new_evs)) = (old_by_req.get(req_id), new_by_req.get(req_id))
        else {
            unpaired_requests += 1;
            continue;
        };

        total_requests_compared += 1;
        let mut req_features: BTreeSet<String> = BTreeSet::new();
        for e in old_evs.iter().chain(new_evs.iter()) {
            for f in &e.features {
                req_features.insert(f.clone());
            }
        }
        if req_features.is_empty() {
            req_features.insert("_default".to_string());
        }
        for f in &req_features {
            *feature_totals.entry(f.clone()).or_insert(0) += 1;
        }

        // Check I/O Automata environment factorization first: if the two traces did not receive
        // identical recorded external `env_outcome` at a shared checkpoint, flag replay mismatch.
        let mut env_mismatch = false;
        let min_len = old_evs.len().min(new_evs.len());
        for i in 0..min_len {
            if old_evs[i].checkpoint == new_evs[i].checkpoint
                && let (Some(eo), Some(en)) = (&old_evs[i].env_outcome, &new_evs[i].env_outcome)
                && eo != en
            {
                env_mismatch = true;
                break;
            }
        }
        if env_mismatch {
            env_replay_mismatches += 1;
            continue;
        }

        // Walk checkpoints step-by-step to locate the FIRST divergence and any masked downstream diffs.
        let max_len = old_evs.len().max(new_evs.len());
        let mut first_diff: Option<SingleDiff> = None;
        let mut masked_downstream: BTreeSet<String> = BTreeSet::new();

        for i in 0..max_len {
            let diff_opt = match (old_evs.get(i), new_evs.get(i)) {
                (Some(oe), Some(ne)) => compare_checkpoint_events(oe, ne),
                (Some(oe), None) => Some(SingleDiff {
                    checkpoint: oe.checkpoint.clone(),
                    piece: oe.piece.clone(),
                    outcome_pair: format!("{}->MISSING", oe.outcome),
                    first_diff_offset: None,
                    old_len: oe.digest.as_ref().map(|d| d.len),
                    new_len: None,
                    reason: format!(
                        "new trace ended early before checkpoint `{}`",
                        oe.checkpoint
                    ),
                }),
                (None, Some(ne)) => Some(SingleDiff {
                    checkpoint: ne.checkpoint.clone(),
                    piece: ne.piece.clone(),
                    outcome_pair: format!("MISSING->{}", ne.outcome),
                    first_diff_offset: None,
                    old_len: None,
                    new_len: ne.digest.as_ref().map(|d| d.len),
                    reason: format!(
                        "new trace emitted extra checkpoint `{}` absent in old",
                        ne.checkpoint
                    ),
                }),
                (None, None) => None,
            };

            if let Some(d) = diff_opt {
                if first_diff.is_none() {
                    first_diff = Some(d);
                } else {
                    masked_downstream.insert(d.checkpoint);
                }
            }
        }

        match first_diff {
            None => {
                matching_requests += 1;
            }
            Some(d) => {
                diverging_requests += 1;
                let fp_key = format!(
                    "piece:{}::off:{}::len:{}->{}::out:{}",
                    d.piece,
                    d.first_diff_offset
                        .map(|n| n.to_string())
                        .unwrap_or_else(|| "none".to_string()),
                    d.old_len
                        .map(|n| n.to_string())
                        .unwrap_or_else(|| "none".to_string()),
                    d.new_len
                        .map(|n| n.to_string())
                        .unwrap_or_else(|| "none".to_string()),
                    d.outcome_pair
                );
                let fp = canonical_fingerprint(&d.checkpoint, "SHADOW_DIFF", &fp_key);
                let known_issue = cfg.known_issues.get(&fp).cloned();
                let entry = cluster_map.entry(fp.clone()).or_insert_with(|| {
                    ShadowFingerprintCluster {
                        fingerprint: fp,
                        checkpoint: d.checkpoint.clone(),
                        piece: d.piece.clone(),
                        outcome_pair: d.outcome_pair.clone(),
                        first_diff_offset: d.first_diff_offset,
                        old_len: d.old_len,
                        new_len: d.new_len,
                        divergence_reason: d.reason.clone(),
                        hit_count: 0,
                        feature_counts: BTreeMap::new(),
                        masked_downstream_checkpoints: BTreeSet::new(),
                        known_issue,
                        sample_request_ids: Vec::new(),
                    }
                });
                entry.hit_count += 1;
                for f in &req_features {
                    *entry.feature_counts.entry(f.clone()).or_insert(0) += 1;
                }
                for m in &masked_downstream {
                    entry.masked_downstream_checkpoints.insert(m.clone());
                }
                if entry.sample_request_ids.len() < 3 {
                    entry
                        .sample_request_ids
                        .push(format!("req#{}", &fnv1a_hex(req_id)[..8]));
                }
            }
        }
    }

    let mut clusters: Vec<ShadowFingerprintCluster> = cluster_map.into_values().collect();
    clusters.sort_by(|a, b| {
        b.hit_count
            .cmp(&a.hit_count)
            .then_with(|| a.fingerprint.cmp(&b.fingerprint))
    });

    let effective_compared = total_requests_compared.saturating_sub(env_replay_mismatches);
    let parity_pct_x100 = (matching_requests * 10000)
        .checked_div(effective_compared)
        .unwrap_or(10000);

    Ok(ShadowDiffReport {
        total_requests_compared,
        matching_requests,
        diverging_requests,
        env_replay_mismatches,
        unpaired_requests,
        parity_pct_x100,
        feature_totals,
        clusters,
    })
}

/// Outer-Loop Feature-Stratified A/B Clearance comparing baseline (pre-fix) vs. candidate
/// (post-fix) shadow reports. Distinguishes `CLEARED`, `PERSISTING`, `UNMASKED_DOWNSTREAM`
/// (newly revealed behind a cleared upstream checkpoint), `NEW_REGRESSION`, and
/// `INSUFFICIENT_TRAFFIC`.
pub fn compare_ab_shadow_clearance(
    baseline: &ShadowDiffReport,
    candidate: &ShadowDiffReport,
) -> AbClearanceReport {
    let base_map: BTreeMap<&str, &ShadowFingerprintCluster> = baseline
        .clusters
        .iter()
        .map(|c| (c.fingerprint.as_str(), c))
        .collect();
    let cand_map: BTreeMap<&str, &ShadowFingerprintCluster> = candidate
        .clusters
        .iter()
        .map(|c| (c.fingerprint.as_str(), c))
        .collect();

    let mut entries = Vec::new();
    let mut cleared_masked_checkpoints: BTreeSet<String> = BTreeSet::new();

    // 1. Evaluate every baseline fingerprint in candidate under identical feature strata.
    for bc in &baseline.clusters {
        let mut strata: BTreeMap<String, (usize, usize)> = BTreeMap::new();
        let mut comparable_candidate_traffic = 0usize;
        for feat in bc.feature_counts.keys() {
            let b_total = baseline.feature_totals.get(feat).copied().unwrap_or(0);
            let c_total = candidate.feature_totals.get(feat).copied().unwrap_or(0);
            strata.insert(feat.clone(), (b_total, c_total));
            comparable_candidate_traffic += c_total;
        }

        let cand_hits = cand_map
            .get(bc.fingerprint.as_str())
            .map(|c| c.hit_count)
            .unwrap_or(0);

        let (verdict, note) = if comparable_candidate_traffic == 0 {
            (
                AbFingerprintVerdict::InsufficientTraffic,
                "candidate corpus has 0 requests in baseline feature strata (fail-closed)"
                    .to_string(),
            )
        } else if cand_hits == 0 {
            for m in &bc.masked_downstream_checkpoints {
                cleared_masked_checkpoints.insert(m.clone());
            }
            (
                AbFingerprintVerdict::Cleared,
                format!(
                    "fingerprint eliminated ({} -> 0 hits across {} comparable candidate requests)",
                    bc.hit_count, comparable_candidate_traffic
                ),
            )
        } else {
            (
                AbFingerprintVerdict::Persisting,
                format!(
                    "fingerprint still observed in candidate ({} -> {} hits); return to Inner Loop",
                    bc.hit_count, cand_hits
                ),
            )
        };

        entries.push(AbFingerprintEntry {
            fingerprint: bc.fingerprint.clone(),
            checkpoint: bc.checkpoint.clone(),
            verdict,
            baseline_hits: bc.hit_count,
            candidate_hits: cand_hits,
            comparable_strata: strata,
            note,
        });
    }

    // 2. Evaluate fingerprints present ONLY in candidate: distinguish newly unmasked downstream
    //    checkpoints from genuine new regressions!
    for cc in &candidate.clusters {
        if base_map.contains_key(cc.fingerprint.as_str()) {
            continue;
        }
        let mut strata = BTreeMap::new();
        for feat in cc.feature_counts.keys() {
            let b_total = baseline.feature_totals.get(feat).copied().unwrap_or(0);
            let c_total = candidate.feature_totals.get(feat).copied().unwrap_or(0);
            strata.insert(feat.clone(), (b_total, c_total));
        }
        let (verdict, note) = if cleared_masked_checkpoints.contains(&cc.checkpoint) {
            (
                AbFingerprintVerdict::UnmaskedDownstream,
                format!(
                    "checkpoint `{}` was previously masked behind a cleared upstream divergence; triage as newly unmasked backlog item",
                    cc.checkpoint
                ),
            )
        } else {
            (
                AbFingerprintVerdict::NewRegression,
                format!(
                    "new divergence appeared at `{}` ({} hits) not masked in baseline",
                    cc.checkpoint, cc.hit_count
                ),
            )
        };
        entries.push(AbFingerprintEntry {
            fingerprint: cc.fingerprint.clone(),
            checkpoint: cc.checkpoint.clone(),
            verdict,
            baseline_hits: 0,
            candidate_hits: cc.hit_count,
            comparable_strata: strata,
            note,
        });
    }

    let has_regressions_or_persisting = entries.iter().any(|e| {
        matches!(
            e.verdict,
            AbFingerprintVerdict::Persisting
                | AbFingerprintVerdict::NewRegression
                | AbFingerprintVerdict::InsufficientTraffic
        )
    });

    AbClearanceReport {
        baseline_parity_pct_x100: baseline.parity_pct_x100,
        candidate_parity_pct_x100: candidate.parity_pct_x100,
        entries,
        has_regressions_or_persisting,
    }
}

/// Export top unresolved shadow clusters as zero-PII JSONL counterexample work orders
/// compatible with `--counterexamples-dir` and downstream agent Inner Loops.
pub fn export_shadow_work_orders_jsonl(report: &ShadowDiffReport) -> String {
    let mut out = String::new();
    for c in &report.clusters {
        if c.known_issue.is_some() {
            continue;
        }
        let feats: Vec<String> = c
            .feature_counts
            .keys()
            .map(|f| format!("\"{}\"", json_esc(f)))
            .collect();
        let masked: Vec<String> = c
            .masked_downstream_checkpoints
            .iter()
            .map(|m| format!("\"{}\"", json_esc(m)))
            .collect();
        let _ = writeln!(
            out,
            "{{\"kind\":\"shadow_work_order\",\"fingerprint\":\"{}\",\"checkpoint\":\"{}\",\"piece\":\"{}\",\"outcome_pair\":\"{}\",\"first_diff_offset\":{},\"old_len\":{},\"new_len\":{},\"hit_count\":{},\"features\":[{}],\"masked_downstream\":[{}],\"reason\":\"{}\"}}",
            json_esc(&c.fingerprint),
            json_esc(&c.checkpoint),
            json_esc(&c.piece),
            json_esc(&c.outcome_pair),
            c.first_diff_offset
                .map(|v| v.to_string())
                .unwrap_or_else(|| "null".to_string()),
            c.old_len
                .map(|v| v.to_string())
                .unwrap_or_else(|| "null".to_string()),
            c.new_len
                .map(|v| v.to_string())
                .unwrap_or_else(|| "null".to_string()),
            c.hit_count,
            feats.join(","),
            masked.join(","),
            json_esc(&c.divergence_reason),
        );
    }
    out
}

struct SingleDiff {
    checkpoint: String,
    piece: String,
    outcome_pair: String,
    first_diff_offset: Option<u64>,
    old_len: Option<u64>,
    new_len: Option<u64>,
    reason: String,
}

fn compare_checkpoint_events(
    old: &ShadowCheckpointEvent,
    new: &ShadowCheckpointEvent,
) -> Option<SingleDiff> {
    if old.checkpoint != new.checkpoint {
        return Some(SingleDiff {
            checkpoint: old.checkpoint.clone(),
            piece: old.piece.clone(),
            outcome_pair: format!("cp:{}->{}", old.checkpoint, new.checkpoint),
            first_diff_offset: None,
            old_len: old.digest.as_ref().map(|d| d.len),
            new_len: new.digest.as_ref().map(|d| d.len),
            reason: format!(
                "checkpoint sequence diverged: old=`{}` vs new=`{}`",
                old.checkpoint, new.checkpoint
            ),
        });
    }
    if old.outcome != new.outcome {
        return Some(SingleDiff {
            checkpoint: old.checkpoint.clone(),
            piece: old.piece.clone(),
            outcome_pair: format!("{}->{}", old.outcome, new.outcome),
            first_diff_offset: None,
            old_len: old.digest.as_ref().map(|d| d.len),
            new_len: new.digest.as_ref().map(|d| d.len),
            reason: format!(
                "outcome mismatch at `{}`: old=`{}` vs new=`{}`",
                old.checkpoint, old.outcome, new.outcome
            ),
        });
    }
    if let (Some(od), Some(nd)) = (&old.digest, &new.digest) {
        if od.piece != nd.piece || od.len != nd.len || od.hash != nd.hash || od.shape != nd.shape {
            let offset = od.first_diff_offset.or(nd.first_diff_offset);
            return Some(SingleDiff {
                checkpoint: old.checkpoint.clone(),
                piece: od.piece.clone(),
                outcome_pair: format!("{}=={}", old.outcome, new.outcome),
                first_diff_offset: offset,
                old_len: Some(od.len),
                new_len: Some(nd.len),
                reason: format!(
                    "zero-PII structural digest mismatch at `{}` piece `{}` (old_len={}, new_len={}, first_diff_offset={:?})",
                    old.checkpoint, od.piece, od.len, nd.len, offset
                ),
            });
        }
    } else if old.digest.is_some() != new.digest.is_some() {
        return Some(SingleDiff {
            checkpoint: old.checkpoint.clone(),
            piece: old.piece.clone(),
            outcome_pair: format!("{}=={}", old.outcome, new.outcome),
            first_diff_offset: None,
            old_len: old.digest.as_ref().map(|d| d.len),
            new_len: new.digest.as_ref().map(|d| d.len),
            reason: format!("digest presence mismatch at `{}`", old.checkpoint),
        });
    }

    // Compare secret field structural digests (zero raw values ever revealed!).
    if old.secret_digests != new.secret_digests {
        let all_skeys: BTreeSet<&String> = old
            .secret_digests
            .keys()
            .chain(new.secret_digests.keys())
            .collect();
        for sk in all_skeys {
            let ov = old.secret_digests.get(sk);
            let nv = new.secret_digests.get(sk);
            if ov != nv {
                return Some(SingleDiff {
                    checkpoint: old.checkpoint.clone(),
                    piece: format!("secret:{sk}"),
                    outcome_pair: format!("{}=={}", old.outcome, new.outcome),
                    first_diff_offset: None,
                    old_len: ov.map(|(l, _)| *l),
                    new_len: nv.map(|(l, _)| *l),
                    reason: format!(
                        "redacted secret field `{sk}` structural digest diverged at `{}` (zero PII emitted)",
                        old.checkpoint
                    ),
                });
            }
        }
    }

    // Compare low-security projected state fields
    if old.low_state != new.low_state {
        let all_keys: BTreeSet<&String> = old
            .low_state
            .keys()
            .chain(new.low_state.keys())
            .collect();
        for k in all_keys {
            let ov = old.low_state.get(k);
            let nv = new.low_state.get(k);
            if ov != nv {
                return Some(SingleDiff {
                    checkpoint: old.checkpoint.clone(),
                    piece: format!("state:{k}"),
                    outcome_pair: format!("{}=={}", old.outcome, new.outcome),
                    first_diff_offset: None,
                    old_len: ov.map(|s| s.len() as u64),
                    new_len: nv.map(|s| s.len() as u64),
                    reason: format!(
                        "observable state field `{k}` diverged at `{}`",
                        old.checkpoint
                    ),
                });
            }
        }
    }

    None
}

fn parse_shadow_stream(
    jsonl: &str,
    label: &str,
    secret_fields: &BTreeSet<String>,
) -> Result<BTreeMap<String, Vec<ShadowCheckpointEvent>>, Diagnostic> {
    let mut by_req: BTreeMap<String, Vec<ShadowCheckpointEvent>> = BTreeMap::new();

    for (idx, raw) in jsonl.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with('#') {
            continue;
        }
        let val = parse_json(trimmed).map_err(|msg| {
            Diagnostic::new(
                None,
                "E_TRACE_DIFF_JSON",
                format!("{label}:{line_no}: invalid JSON: {msg}"),
            )
        })?;
        let JsonVal::Object(obj) = val else {
            continue;
        };

        let request_id = match obj.get("request_id").or_else(|| obj.get("req_id")) {
            Some(JsonVal::Str(s)) => s.clone(),
            Some(JsonVal::U64(n)) => n.to_string(),
            _ => "default".to_string(),
        };
        let kind = match obj.get("kind") {
            Some(JsonVal::Str(s)) => s.clone(),
            _ => "checkpoint".to_string(),
        };
        let checkpoint = match obj
            .get("checkpoint")
            .or_else(|| obj.get("step"))
            .or_else(|| obj.get("effect"))
            .or_else(|| obj.get("flow"))
        {
            Some(JsonVal::Str(s)) => s.clone(),
            _ => kind.clone(),
        };
        let piece = match obj.get("piece") {
            Some(JsonVal::Str(s)) => s.clone(),
            Some(JsonVal::U64(n)) => n.to_string(),
            _ => "0".to_string(),
        };
        let outcome = match obj.get("outcome") {
            Some(JsonVal::Str(s)) => s.clone(),
            _ => kind.clone(),
        };
        let env_outcome = match obj.get("env_outcome") {
            Some(JsonVal::Str(s)) => Some(s.clone()),
            Some(JsonVal::U64(n)) => Some(n.to_string()),
            _ => None,
        };

        let mut features = BTreeSet::new();
        if let Some(JsonVal::Array(arr)) = obj.get("features") {
            for item in arr {
                if let JsonVal::Str(s) = item {
                    features.insert(s.clone());
                }
            }
        }

        // Parse explicit zero-PII digest object, OR compute structural digest from any
        // raw `payload` field without ever storing the raw payload text!
        let digest = if let Some(JsonVal::Object(dobj)) = obj.get("digest") {
            let d_piece = match dobj.get("piece") {
                Some(JsonVal::Str(s)) => s.clone(),
                Some(JsonVal::U64(n)) => n.to_string(),
                _ => piece.clone(),
            };
            let d_len = match dobj.get("len") {
                Some(JsonVal::U64(n)) => *n,
                _ => 0,
            };
            let d_hash = match dobj.get("hash") {
                Some(JsonVal::Str(s)) => s.clone(),
                _ => "0".to_string(),
            };
            let d_off = match dobj.get("first_diff_offset") {
                Some(JsonVal::U64(n)) => Some(*n),
                _ => None,
            };
            let d_shape = match dobj.get("shape") {
                Some(JsonVal::Str(s)) => s.clone(),
                _ => "bytes".to_string(),
            };
            Some(ShadowDigest {
                piece: d_piece,
                len: d_len,
                hash: d_hash,
                first_diff_offset: d_off,
                shape: d_shape,
            })
        } else if let Some(raw_payload) = obj.get("payload") {
            // Zero-PII low-security projection: immediately hash & discard raw payload!
            let serialized = json_val_compact(raw_payload);
            Some(ShadowDigest {
                piece: piece.clone(),
                len: serialized.len() as u64,
                hash: fnv1a_hex(&serialized),
                first_diff_offset: None,
                shape: json_val_shape(raw_payload).to_string(),
            })
        } else {
            None
        };

        let is_line_secret = matches!(obj.get("secret"), Some(JsonVal::Bool(true)));
        let mut low_state = BTreeMap::new();
        let mut secret_digests = BTreeMap::new();
        if let Some(JsonVal::Object(st)) = obj.get("state").or_else(|| obj.get("expect_state")) {
            for (k, v) in st {
                let s = json_val_compact(v);
                if is_line_secret || secret_fields.contains(k) {
                    secret_digests.insert(k.clone(), (s.len() as u64, fnv1a_hex(&s)));
                } else {
                    low_state.insert(k.clone(), s);
                }
            }
        }

        let seq = by_req.entry(request_id.clone()).or_default();
        let step_index = seq.len();
        seq.push(ShadowCheckpointEvent {
            request_id,
            step_index,
            kind,
            checkpoint,
            piece,
            outcome,
            env_outcome,
            features,
            digest,
            low_state,
            secret_digests,
        });
    }

    Ok(by_req)
}

fn json_val_shape(v: &JsonVal) -> &'static str {
    match v {
        JsonVal::Null => "null",
        JsonVal::Bool(_) => "bool",
        JsonVal::U64(_) => "u64",
        JsonVal::Str(_) => "str",
        JsonVal::Array(_) => "array",
        JsonVal::Object(_) => "object",
    }
}

fn json_val_compact(v: &JsonVal) -> String {
    match v {
        JsonVal::Null => "null".to_string(),
        JsonVal::Bool(b) => b.to_string(),
        JsonVal::U64(n) => n.to_string(),
        JsonVal::Str(s) => s.clone(),
        JsonVal::Array(arr) => {
            let items: Vec<String> = arr.iter().map(json_val_compact).collect();
            format!("[{}]", items.join(","))
        }
        JsonVal::Object(map) => {
            let items: Vec<String> = map
                .iter()
                .map(|(k, val)| format!("{k}:{}", json_val_compact(val)))
                .collect();
            format!("{{{}}}", items.join(","))
        }
    }
}

pub fn format_shadow_diff_json(report: &ShadowDiffReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(
        out,
        "  \"status\": \"{}\",",
        if report.is_clean() { "OK" } else { "DIVERGED" }
    );
    let _ = writeln!(
        out,
        "  \"total_requests_compared\": {},",
        report.total_requests_compared
    );
    let _ = writeln!(out, "  \"matching_requests\": {},", report.matching_requests);
    let _ = writeln!(
        out,
        "  \"diverging_requests\": {},",
        report.diverging_requests
    );
    let _ = writeln!(
        out,
        "  \"env_replay_mismatches\": {},",
        report.env_replay_mismatches
    );
    let _ = writeln!(out, "  \"unpaired_requests\": {},", report.unpaired_requests);
    let _ = writeln!(out, "  \"parity_pct\": {:.2},", report.parity_pct());
    let _ = writeln!(out, "  \"unique_fingerprints\": {},", report.clusters.len());
    out.push_str("  \"work_orders\": [");
    for (idx, c) in report.clusters.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let feats: Vec<String> = c
            .feature_counts
            .iter()
            .map(|(k, v)| format!("\"{}\": {v}", json_esc(k)))
            .collect();
        let masked: Vec<String> = c
            .masked_downstream_checkpoints
            .iter()
            .map(|m| format!("\"{}\"", json_esc(m)))
            .collect();
        let known = match &c.known_issue {
            Some(k) => format!("\"{}\"", json_esc(k)),
            None => "null".to_string(),
        };
        let _ = write!(
            out,
            "\n    {{\"fingerprint\": \"{}\", \"checkpoint\": \"{}\", \"piece\": \"{}\", \"outcome_pair\": \"{}\", \"first_diff_offset\": {}, \"old_len\": {}, \"new_len\": {}, \"hit_count\": {}, \"feature_counts\": {{{}}}, \"masked_downstream\": [{}], \"known_issue\": {}, \"reason\": \"{}\"}}",
            json_esc(&c.fingerprint),
            json_esc(&c.checkpoint),
            json_esc(&c.piece),
            json_esc(&c.outcome_pair),
            c.first_diff_offset
                .map(|n| n.to_string())
                .unwrap_or_else(|| "null".to_string()),
            c.old_len
                .map(|n| n.to_string())
                .unwrap_or_else(|| "null".to_string()),
            c.new_len
                .map(|n| n.to_string())
                .unwrap_or_else(|| "null".to_string()),
            c.hit_count,
            feats.join(", "),
            masked.join(", "),
            known,
            json_esc(&c.divergence_reason)
        );
    }
    if !report.clusters.is_empty() {
        out.push('\n');
        out.push_str("  ");
    }
    out.push_str("]\n}\n");
    out
}

pub fn format_ab_clearance_json(report: &AbClearanceReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    let _ = writeln!(
        out,
        "  \"status\": \"{}\",",
        if report.has_regressions_or_persisting {
            "FAIL"
        } else {
            "CLEARED"
        }
    );
    let _ = writeln!(
        out,
        "  \"baseline_parity_pct\": {:.2},",
        (report.baseline_parity_pct_x100 as f64) / 100.0
    );
    let _ = writeln!(
        out,
        "  \"candidate_parity_pct\": {:.2},",
        (report.candidate_parity_pct_x100 as f64) / 100.0
    );
    out.push_str("  \"entries\": [");
    for (idx, e) in report.entries.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "\n    {{\"fingerprint\": \"{}\", \"checkpoint\": \"{}\", \"verdict\": \"{}\", \"baseline_hits\": {}, \"candidate_hits\": {}, \"note\": \"{}\"}}",
            json_esc(&e.fingerprint),
            json_esc(&e.checkpoint),
            e.verdict.as_str(),
            e.baseline_hits,
            e.candidate_hits,
            json_esc(&e.note)
        );
    }
    if !report.entries.is_empty() {
        out.push('\n');
        out.push_str("  ");
    }
    out.push_str("]\n}\n");
    out
}
