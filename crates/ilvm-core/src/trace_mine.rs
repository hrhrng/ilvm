use std::collections::{BTreeMap, BTreeSet};

use crate::ast::Diagnostic;
use crate::ir::IrModule;
use crate::trace_check::{JsonVal, parse_json, validate_jsonl_trace};

/// Observed transition edge mined from real runtime JSONL traces.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct MinedEdge {
    pub from_node: String,
    pub event_label: String,
    pub to_node: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceMineReport {
    pub total_traces: usize,
    pub total_events: usize,
    pub observed_flows: BTreeSet<String>,
    pub observed_effects: BTreeSet<String>,
    pub observed_phases: BTreeSet<String>,
    pub edges: BTreeMap<MinedEdge, usize>,
    pub monotonic_candidates: BTreeSet<String>,
    pub non_monotonic_numeric: BTreeSet<String>,
    pub undocumented_divergences: Vec<(String, Diagnostic)>,
    pub mermaid_graph: String,
    pub scaffold_ilvm: String,
}

/// Pure, zero-dependency, language-agnostic L5 dynamic trace miner.
///
/// Consumes 1..N runtime JSONL logs (from Rust, TypeScript, Go, Python, ...) and:
/// - Clusters observed states, flows, effects, and transitions into a Mermaid flowchart;
/// - Auto-infers candidate CALM `monotonic` numeric fields (never decreased across any trace);
/// - Optionally diffs against an existing `.ilvm` spec to surface undocumented/divergent runtime behavior;
/// - Emits a starter `.ilvm` specification skeleton.
pub fn mine_jsonl_traces(
    traces: &[(&str, &str)],
    spec: Option<&IrModule>,
) -> Result<TraceMineReport, Diagnostic> {
    let mut total_events = 0usize;
    let mut observed_flows: BTreeSet<String> = BTreeSet::new();
    let mut observed_effects: BTreeSet<String> = BTreeSet::new();
    let mut observed_phases: BTreeSet<String> = BTreeSet::new();
    let mut edges: BTreeMap<MinedEdge, usize> = BTreeMap::new();
    let mut numeric_seen: BTreeSet<String> = BTreeSet::new();
    let mut non_monotonic_numeric: BTreeSet<String> = BTreeSet::new();
    let mut effect_sequences_by_flow: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut undocumented_divergences: Vec<(String, Diagnostic)> = Vec::new();

    for &(label, jsonl) in traces {
        if let Some(ir) = spec {
            let check = validate_jsonl_trace(ir, jsonl)?;
            if let Some(fail) = check.failure {
                undocumented_divergences.push((label.to_string(), fail));
            }
        }

        let mut cur_node = "Idle".to_string();
        let mut cur_flow: Option<String> = None;
        let mut last_nums: BTreeMap<String, u64> = BTreeMap::new();

        for (idx, raw_line) in jsonl.lines().enumerate() {
            let line_no = idx + 1;
            let trimmed = raw_line.trim();
            if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with('#') {
                continue;
            }
            let val = parse_json(trimmed).map_err(|msg| {
                Diagnostic::new(
                    None,
                    "E_MINE_JSON",
                    format!("{label}:{line_no}: invalid JSON: {msg}"),
                )
            })?;
            let JsonVal::Object(obj) = val else {
                continue;
            };
            total_events += 1;

            let kind = match obj.get("kind") {
                Some(JsonVal::Str(s)) => s.as_str(),
                _ => "event",
            };

            let state_obj = obj
                .get("expect_state")
                .or_else(|| obj.get("state"))
                .and_then(|v| match v {
                    JsonVal::Object(m) => Some(m),
                    _ => None,
                });

            if let Some(st) = state_obj {
                for (fname, fval) in st {
                    if let JsonVal::U64(n) = fval {
                        numeric_seen.insert(fname.clone());
                        if let Some(&prev) = last_nums.get(fname)
                            && *n < prev
                        {
                            non_monotonic_numeric.insert(fname.clone());
                        }
                        last_nums.insert(fname.clone(), *n);
                    }
                    if (fname == "phase" || fname == "state" || fname == "status")
                        && let JsonVal::Str(ph) = fval
                    {
                        observed_phases.insert(ph.clone());
                    }
                }
            }

            let (event_label, next_node) = match kind {
                "start" => {
                    let flow = match obj.get("flow") {
                        Some(JsonVal::Str(s)) => s.clone(),
                        _ => "unknown_flow".to_string(),
                    };
                    observed_flows.insert(flow.clone());
                    cur_flow = Some(flow.clone());
                    let target = state_obj
                        .and_then(|s| s.get("phase").or_else(|| s.get("state")))
                        .and_then(|v| match v {
                            JsonVal::Str(p) => Some(p.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| format!("In_{flow}"));
                    (format!("start:{flow}"), target)
                }
                "effect_ok" | "effect_rejected" | "effect_ambiguous" | "effect_cancel" => {
                    let eff = match obj.get("effect") {
                        Some(JsonVal::Str(s)) => s.clone(),
                        _ => "unknown_effect".to_string(),
                    };
                    observed_effects.insert(eff.clone());
                    if let Some(fl) = &cur_flow {
                        let seq = effect_sequences_by_flow.entry(fl.clone()).or_default();
                        if !seq.contains(&eff) {
                            seq.push(eff.clone());
                        }
                    }
                    let outcome_short = match kind {
                        "effect_ok" => "Ok",
                        "effect_rejected" => "Rejected",
                        "effect_ambiguous" => {
                            if matches!(obj.get("applied"), Some(JsonVal::Bool(true))) {
                                "Ambiguous(applied=true)"
                            } else {
                                "Ambiguous(applied=false)"
                            }
                        }
                        "effect_cancel" => "Cancel",
                        _ => kind,
                    };
                    let target = state_obj
                        .and_then(|s| s.get("phase").or_else(|| s.get("state")))
                        .and_then(|v| match v {
                            JsonVal::Str(p) => Some(p.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| {
                            if kind == "effect_cancel" {
                                cur_node.clone()
                            } else {
                                format!("After_{eff}_{outcome_short}")
                            }
                        });
                    (format!("{eff} -> {outcome_short}"), target)
                }
                other => {
                    let target = state_obj
                        .and_then(|s| s.get("phase").or_else(|| s.get("state")))
                        .and_then(|v| match v {
                            JsonVal::Str(p) => Some(p.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| format!("After_{other}"));
                    (other.to_string(), target)
                }
            };

            *edges
                .entry(MinedEdge {
                    from_node: cur_node.clone(),
                    event_label,
                    to_node: next_node.clone(),
                })
                .or_insert(0) += 1;
            cur_node = next_node;
        }
    }

    let monotonic_candidates: BTreeSet<String> = numeric_seen
        .difference(&non_monotonic_numeric)
        .cloned()
        .collect();

    let mermaid_graph = render_mined_mermaid(&edges);
    let scaffold_ilvm = render_mined_ilvm(
        &observed_flows,
        &observed_effects,
        &observed_phases,
        &monotonic_candidates,
        &effect_sequences_by_flow,
    );

    Ok(TraceMineReport {
        total_traces: traces.len(),
        total_events,
        observed_flows,
        observed_effects,
        observed_phases,
        edges,
        monotonic_candidates,
        non_monotonic_numeric,
        undocumented_divergences,
        mermaid_graph,
        scaffold_ilvm,
    })
}

fn render_mined_mermaid(edges: &BTreeMap<MinedEdge, usize>) -> String {
    let mut out = String::new();
    out.push_str("flowchart TD\n");
    for (edge, count) in edges {
        let from_id = mmd_id(&edge.from_node);
        let to_id = mmd_id(&edge.to_node);
        let from_lbl = mmd_escape(&edge.from_node);
        let to_lbl = mmd_escape(&edge.to_node);
        let ev_lbl = mmd_escape(&edge.event_label);
        out.push_str(&format!(
            "  {from_id}[\"{from_lbl}\"] -->|\"{ev_lbl} (x{count})\"| {to_id}[\"{to_lbl}\"]\n"
        ));
    }
    out
}

fn render_mined_ilvm(
    flows: &BTreeSet<String>,
    effects: &BTreeSet<String>,
    phases: &BTreeSet<String>,
    monotonic_fields: &BTreeSet<String>,
    effect_sequences_by_flow: &BTreeMap<String, Vec<String>>,
) -> String {
    let mut out = String::new();
    out.push_str("// Auto-mined starter `.ilvm` specification from runtime JSONL logs (`ilvm trace-mine`)\n");
    out.push_str("module mined_system version 1\n\n");

    let mut phase_list: Vec<String> = phases.iter().cloned().collect();
    if phase_list.is_empty() {
        phase_list.push("Running".to_string());
    }
    if !phase_list.iter().any(|p| p == "NeedsReconcile") {
        phase_list.push("NeedsReconcile".to_string());
    }
    out.push_str(&format!(
        "type Phase = enum {{ {} }}\n\n",
        phase_list.join(", ")
    ));

    out.push_str("state MinedState {\n");
    out.push_str(&format!("  phase: Phase = {},\n", phase_list[0]));
    for mf in monotonic_fields {
        out.push_str(&format!("  monotonic {mf}: u64 = 1,\n"));
    }
    out.push_str("}\n\n");

    out.push_str("effects {\n");
    for eff in effects {
        out.push_str(&format!("  mutating {eff}() -> ();\n"));
    }
    if effects.is_empty() {
        out.push_str("  mutating noop() -> ();\n");
    }
    out.push_str("}\n\n");

    out.push_str("invariant INV_MINED_1 \"Review and tighten mined invariants\" {\n");
    if let Some(first_mono) = monotonic_fields.iter().next() {
        out.push_str(&format!("  {first_mono} >= 1\n"));
    } else {
        out.push_str("  phase == phase\n");
    }
    out.push_str("}\n\n");

    if flows.is_empty() {
        out.push_str("flow run() {\n");
        for eff in effects {
            out.push_str(&format!(
                "  @step_{eff}\n  perform {eff}() on {{\n    Rejected | Ambiguous => {{ phase = NeedsReconcile; return Err(\"failed\"); }}\n  }};\n"
            ));
        }
        out.push_str("}\n");
    } else {
        for fl in flows {
            out.push_str(&format!("flow {fl}() {{\n"));
            if let Some(seq) = effect_sequences_by_flow.get(fl) {
                for eff in seq {
                    out.push_str(&format!(
                        "  @step_{eff}\n  perform {eff}() on {{\n    Rejected | Ambiguous => {{ phase = NeedsReconcile; return Err(\"{eff}_failed\"); }}\n  }};\n"
                    ));
                }
            }
            out.push_str("}\n\n");
        }
    }

    out
}

fn mmd_id(s: &str) -> String {
    let mut out = String::new();
    for ch in s.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("N_{out}")
    } else {
        out
    }
}

fn mmd_escape(s: &str) -> String {
    s.replace('"', "'")
}
