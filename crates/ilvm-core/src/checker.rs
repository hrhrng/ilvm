use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;

use crate::ast::{
    BinOp, Diagnostic, EffectKind, Expr, FairnessMode, QuantifierDomain, QuantifierKind, Stmt,
    TypeExpr, UnaryOp,
};
use crate::ir::{IrAction, IrModule};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    Bool(bool),
    U64(u64),
    Str(String),
    Unit,
    None,
    Some(Box<Value>),
    Secret(Box<Value>),
    /// Data-independent host payload erased to a singleton during BFS.
    Opaque(String),
    Enum { enum_name: String, variant: String },
    Set(BTreeSet<Value>),
    Map(BTreeMap<Value, Value>),
    Struct {
        struct_name: String,
        fields: BTreeMap<String, Value>,
    },
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(b) => write!(f, "{b}"),
            Self::U64(n) => write!(f, "{n}"),
            Self::Str(s) => write!(f, "\"{s}\""),
            Self::Unit => write!(f, "()"),
            Self::None => write!(f, "None"),
            Self::Some(v) => write!(f, "Some({v})"),
            Self::Secret(_) => write!(f, "<REDACTED>"),
            Self::Opaque(name) => write!(f, "<opaque:{name}>"),
            Self::Enum { variant, .. } => write!(f, "{variant}"),
            Self::Set(elems) => {
                write!(f, "{{")?;
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{e}")?;
                }
                write!(f, "}}")
            }
            Self::Map(entries) => {
                write!(f, "{{")?;
                for (i, (k, v)) in entries.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{k}: {v}")?;
                }
                write!(f, "}}")
            }
            Self::Struct {
                struct_name,
                fields,
            } => {
                write!(f, "{struct_name}{{")?;
                for (i, (k, v)) in fields.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{k}={v}")?;
                }
                write!(f, "}}")
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QuorumBranchStatus {
    Pending,
    Ok,
    Rejected,
    Ambiguous,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QuorumBranchFrame {
    pub effect: String,
    pub args: Vec<Value>,
    pub status: QuorumBranchStatus,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ActiveFrame {
    pub flow: String,
    pub checkpoint: String,
    pub locals: BTreeMap<String, Value>,
    pub pending_effect: String,
    pub pending_args: Vec<Value>,
    /// Empty for single-effect checkpoints; populated for `quorum(k of n)` checkpoints.
    pub quorum_branches: Vec<QuorumBranchFrame>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MachineState {
    pub fields: BTreeMap<String, Value>,
    /// Canonically sorted concurrent active frames (built-in task-ID symmetry reduction).
    /// Empty when Idle; length <= `CheckConfig::max_concurrent_frames`.
    pub active_frames: Vec<ActiveFrame>,
    /// Tracks `(effect_name, key_value)` pairs already applied remotely for `mutating idempotent(key)`.
    pub applied_idempotent_ops: BTreeSet<(String, Value)>,
}

impl MachineState {
    pub fn is_idle(&self) -> bool {
        self.active_frames.is_empty()
    }

    pub fn primary_frame(&self) -> Option<&ActiveFrame> {
        self.active_frames.first()
    }

    pub fn format_summary(&self) -> String {
        let mut parts = Vec::new();
        for (k, v) in &self.fields {
            parts.push(format!("{k}={v}"));
        }
        if self.active_frames.is_empty() {
            parts.push("at=Idle".to_string());
        } else if self.active_frames.len() == 1 {
            let frame = &self.active_frames[0];
            parts.push(format!("at={}", format_frame_brief(frame)));
        } else {
            let frames: Vec<String> = self
                .active_frames
                .iter()
                .map(format_frame_brief)
                .collect();
            parts.push(format!("at=[{}]", frames.join(", ")));
        }
        parts.join(", ")
    }
}

fn format_frame_brief(frame: &ActiveFrame) -> String {
    if frame.quorum_branches.is_empty() {
        format!("@{}({})", frame.checkpoint, frame.pending_effect)
    } else {
        let mut ok = 0usize;
        let mut rej = 0usize;
        let mut amb = 0usize;
        let mut pend = 0usize;
        for b in &frame.quorum_branches {
            match b.status {
                QuorumBranchStatus::Ok => ok += 1,
                QuorumBranchStatus::Rejected => rej += 1,
                QuorumBranchStatus::Ambiguous => amb += 1,
                QuorumBranchStatus::Pending => pend += 1,
            }
        }
        format!(
            "@{}(quorum ok={ok}/rej={rej}/amb={amb}/pend={pend})",
            frame.checkpoint
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraceStep {
    pub event: String,
    pub state_summary: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Counterexample {
    pub invariant_id: String,
    pub business_description: String,
    pub trace: Vec<TraceStep>,
    pub violating_state: MachineState,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckConfig {
    pub max_states: usize,
    pub max_u64_bound: u64,
    /// Maximum concurrent active frames allowed to interleave across `@checkpoint` points.
    /// Default = 1 (sequential). Set >= 2 to verify async re-entrancy & concurrent races.
    pub max_concurrent_frames: usize,
    /// Enable sound conflict-based Partial-Order Reduction (POR) when spawning concurrent frames
    /// (`max_concurrent_frames >= 2`): skips launching flows whose read/write/invariant footprints
    /// are provably independent of every currently suspended frame.
    pub concurrent_por: bool,
    /// Optional deterministic SplitMix64 seed for native DST exploration (especially after BFS truncation).
    pub dst_seed: Option<u64>,
    /// Number of DST trajectories when `dst_seed` is set.
    pub dst_trials: usize,
    /// Maximum steps per DST trajectory.
    pub dst_max_steps: usize,
    /// Enable Groce-style Swarm Testing (per-trial randomized fault-profile & flow-subset diversity)
    /// during seeded DST exploration.
    pub dst_swarm: bool,
    /// Default fairness mode for `eventually` liveness properties without an explicit per-property modifier.
    pub fairness: FairnessMode,
    /// Use O(1) deterministic FNV-1a open-addressing `CompactStateTable` (single `MachineState` copy
    /// per reachable state, integer parent/queue indices) instead of 3x `BTreeSet`/`BTreeMap` copies.
    /// Default = `true`; toggle `false` for controlled Issue #18 BFS scalability ablation.
    pub compact_table: bool,
    /// Use the flat-slot compiled `u64` arena BFS fast path for eligible scalar/bitmask-set modules
    /// (with constant-folded per-parameter transition specialization and zero `BTreeMap` hot-loop allocations).
    /// Default = `true`; toggle `false` for controlled `OFF vs ON` ablation against `CompactStateTable`.
    pub fast_slot_bfs: bool,
    /// Materialize `CheckReport::reachable_states` as `Vec<MachineState>`.
    /// Default = `true` for full library API compatibility; CLI `ilvm check` sets `false` when
    /// reachable state structs are not needed (e.g., no `--emit-lean` hints).
    pub materialize_states: bool,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            max_states: 50_000,
            max_u64_bound: 4,
            max_concurrent_frames: 1,
            concurrent_por: false,
            dst_seed: None,
            dst_trials: 128,
            dst_max_steps: 32,
            dst_swarm: false,
            fairness: FairnessMode::Strong,
            compact_table: true,
            fast_slot_bfs: true,
            materialize_states: true,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LivenessViolation {
    pub property_id: String,
    pub business_description: String,
    pub kind: String,
    pub stem: Vec<TraceStep>,
    pub cycle: Vec<TraceStep>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckReport {
    pub states_explored: usize,
    pub edges_explored: usize,
    pub reachable_checkpoints: BTreeSet<String>,
    pub reachable_outcomes: BTreeSet<(String, String)>,
    pub reachable_states: Vec<MachineState>,
    pub violation: Option<Counterexample>,
    pub liveness_violation: Option<LivenessViolation>,
    pub dst_runs: usize,
    pub dst_steps: usize,
    pub truncated: bool,
    /// True if any candidate transition was clipped by `cfg.max_u64_bound` during BFS.
    /// Alerts callers to potential bounded-domain masking (e.g. `cnt <= K` checked with `max_u64 = K`).
    pub u64_bound_clipped: bool,
}

impl CheckReport {
    pub fn is_ok(&self) -> bool {
        self.violation.is_none() && self.liveness_violation.is_none()
    }

    /// Return all declared `@checkpoints` in `ir` that were never reached during BFS
    /// (anti-vacuity dead-flow / dead-branch detector).
    pub fn unreachable_checkpoints(&self, ir: &IrModule) -> Vec<String> {
        let mut dead = Vec::new();
        for flow in &ir.flows {
            for cp in &flow.checkpoints {
                if !self.reachable_checkpoints.contains(&cp.label) {
                    dead.push(cp.label.clone());
                }
            }
        }
        dead
    }
}

/// Deterministic structured JSON formatter for `ilvm check --format json` (AI CEGIS loop).
pub fn format_check_report_json(ir: &IrModule, report: &CheckReport) -> String {
    let mut out = String::new();
    let dead = report.unreachable_checkpoints(ir);
    out.push_str("{\n");
    out.push_str(&format!(
        "  \"status\": \"{}\",\n",
        if report.is_ok() { "OK" } else { "FAIL" }
    ));
    out.push_str(&format!("  \"module\": \"{}\",\n", json_esc(&ir.name)));
    out.push_str(&format!("  \"version\": {},\n", ir.version));
    out.push_str(&format!("  \"states_explored\": {},\n", report.states_explored));
    out.push_str(&format!("  \"edges_explored\": {},\n", report.edges_explored));
    out.push_str(&format!("  \"dst_runs\": {},\n", report.dst_runs));
    out.push_str(&format!("  \"dst_steps\": {},\n", report.dst_steps));
    out.push_str(&format!("  \"truncated\": {},\n", report.truncated));
    out.push_str(&format!(
        "  \"u64_bound_clipped\": {},\n",
        report.u64_bound_clipped
    ));
    let cps: Vec<String> = report
        .reachable_checkpoints
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    out.push_str(&format!("  \"reachable_checkpoints\": [{}],\n", cps.join(", ")));
    let dead_json: Vec<String> = dead
        .iter()
        .map(|s| format!("\"{}\"", json_esc(s)))
        .collect();
    out.push_str(&format!(
        "  \"unreachable_checkpoints\": [{}],\n",
        dead_json.join(", ")
    ));
    if let Some(cex) = &report.violation {
        out.push_str("  \"violation\": {\n");
        out.push_str(&format!(
            "    \"invariant_id\": \"{}\",\n",
            json_esc(&cex.invariant_id)
        ));
        out.push_str(&format!(
            "    \"business_description\": \"{}\",\n",
            json_esc(&cex.business_description)
        ));
        out.push_str(&format!(
            "    \"violating_state\": \"{}\",\n",
            json_esc(&cex.violating_state.format_summary())
        ));
        let hint = if cex.trace.iter().any(|s| s.event.contains("Ambiguous(applied=true)")) {
            "A mutating effect may have applied remotely before timing out (`Ambiguous(applied=true)`). Fence or reconcile before falling back."
        } else if cex.trace.iter().any(|s| s.event.contains("-> StaleRead(")) {
            "A `readonly stale_allowed` effect returned a stale cached value (`StaleRead`). Guard the downstream write with a monotonic fence / CAS / authoritative check."
        } else if cex.invariant_id == "CALM_MONOTONIC" {
            "A `monotonic` field decreased. Ensure monotonic tokens/counters only advance."
        } else {
            "Ensure fencing/preconditions run BEFORE mutating downstream state so the invariant holds across Ok/Rejected/Ambiguous/Cancel branches."
        };
        out.push_str(&format!("    \"fix_hint\": \"{}\",\n", json_esc(hint)));
        out.push_str("    \"trace\": [\n");
        for (i, step) in cex.trace.iter().enumerate() {
            out.push_str(&format!(
                "      {{\"step\": {i}, \"event\": \"{}\", \"state\": \"{}\"}}{}\n",
                json_esc(&step.event),
                json_esc(&step.state_summary),
                if i + 1 < cex.trace.len() { "," } else { "" }
            ));
        }
        out.push_str("    ]\n  },\n");
    } else {
        out.push_str("  \"violation\": null,\n");
    }
    if let Some(lv) = &report.liveness_violation {
        out.push_str("  \"liveness_violation\": {\n");
        out.push_str(&format!(
            "    \"property_id\": \"{}\",\n",
            json_esc(&lv.property_id)
        ));
        out.push_str(&format!("    \"kind\": \"{}\",\n", json_esc(&lv.kind)));
        out.push_str(&format!(
            "    \"business_description\": \"{}\",\n",
            json_esc(&lv.business_description)
        ));
        out.push_str("    \"stem\": [\n");
        for (i, step) in lv.stem.iter().enumerate() {
            out.push_str(&format!(
                "      {{\"step\": {i}, \"event\": \"{}\", \"state\": \"{}\"}}{}\n",
                json_esc(&step.event),
                json_esc(&step.state_summary),
                if i + 1 < lv.stem.len() { "," } else { "" }
            ));
        }
        out.push_str("    ],\n    \"cycle\": [\n");
        for (i, step) in lv.cycle.iter().enumerate() {
            out.push_str(&format!(
                "      {{\"step\": {i}, \"event\": \"{}\", \"state\": \"{}\"}}{}\n",
                json_esc(&step.event),
                json_esc(&step.state_summary),
                if i + 1 < lv.cycle.len() { "," } else { "" }
            ));
        }
        out.push_str("    ]\n  }\n");
    } else {
        out.push_str("  \"liveness_violation\": null\n");
    }
    out.push_str("}\n");
    out
}

/// Convert a BFS `Counterexample` into a canonical JSONL trace file that can be persisted
/// in `--counterexamples-dir` and replayed in <1ms via `validate_jsonl_trace` (CEGIS bank).
pub fn counterexample_to_jsonl(cex: &Counterexample, ir: &IrModule) -> String {
    let mut lines = Vec::new();
    lines.push(format!(
        "// CEGIS counterexample for module `{}` v{} violating [{}] — {}",
        ir.name, ir.version, cex.invariant_id, cex.business_description
    ));
    for step in &cex.trace {
        let ev = step.event.as_str();
        if ev == "Init" {
            continue;
        }
        if let Some(rest) = ev.strip_prefix("call ")
            && let Some((fname, raw_args)) = rest.split_once('(')
            && let Some(args_inner) = raw_args.strip_suffix(')')
            && let Some(flow) = ir.flows.iter().find(|f| f.name == fname)
        {
            let vals: Vec<&str> = if args_inner.trim().is_empty() {
                Vec::new()
            } else {
                args_inner.split(", ").collect()
            };
            let mut kv = Vec::new();
            for (p, v) in flow.params.iter().zip(vals.iter()) {
                let jval = format_bfs_val_as_json(v);
                kv.push(format!("\"{}\":{}", json_esc(&p.name), jval));
            }
            lines.push(format!(
                "{{\"kind\":\"start\",\"flow\":\"{}\",\"args\":{{{}}}}}",
                json_esc(fname),
                kv.join(",")
            ));
            continue;
        }
        if let Some(rest) = ev.strip_prefix('@')
            && let Some((left, right)) = rest.split_once(" -> ")
            && let Some((_, eff_name)) = left.split_once(' ')
        {
            if let Some(val_inner) = right
                .strip_prefix("Ok(")
                .or_else(|| right.strip_prefix("StaleRead("))
                .and_then(|s| s.strip_suffix(')'))
            {
                if val_inner == "()" {
                    lines.push(format!(
                        "{{\"kind\":\"effect_ok\",\"effect\":\"{}\"}}",
                        json_esc(eff_name)
                    ));
                } else {
                    lines.push(format!(
                        "{{\"kind\":\"effect_ok\",\"effect\":\"{}\",\"value\":{}}}",
                        json_esc(eff_name),
                        format_bfs_val_as_json(val_inner)
                    ));
                }
            } else if right == "Rejected" {
                lines.push(format!(
                    "{{\"kind\":\"effect_rejected\",\"effect\":\"{}\"}}",
                    json_esc(eff_name)
                ));
            } else if let Some(code_inner) = right
                .strip_prefix("Rejected(")
                .and_then(|s| s.strip_suffix(')'))
            {
                lines.push(format!(
                    "{{\"kind\":\"effect_rejected\",\"effect\":\"{}\",\"code\":{}}}",
                    json_esc(eff_name),
                    format_bfs_val_as_json(code_inner)
                ));
            } else if right == "Ambiguous(applied=false)" {
                lines.push(format!(
                    "{{\"kind\":\"effect_ambiguous\",\"effect\":\"{}\",\"applied\":false}}",
                    json_esc(eff_name)
                ));
            } else if right == "Ambiguous(applied=true)" {
                lines.push(format!(
                    "{{\"kind\":\"effect_ambiguous\",\"effect\":\"{}\",\"applied\":true}}",
                    json_esc(eff_name)
                ));
            } else if right == "Cancel(applied=true)" {
                lines.push(format!(
                    "{{\"kind\":\"effect_cancel\",\"effect\":\"{}\",\"applied\":true}}",
                    json_esc(eff_name)
                ));
            }
        }
    }
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

fn format_bfs_val_as_json(raw: &str) -> String {
    let t = raw.trim();
    if t == "true"
        || t == "false"
        || t.parse::<u64>().is_ok()
        || (t.starts_with('"') && t.ends_with('"'))
    {
        t.to_string()
    } else {
        format!("\"{}\"", json_esc(t))
    }
}

pub(crate) fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

/// Deterministic 64-bit FNV-1a hasher (zero deps, zero `RandomState`, 100% pure-core clean).
struct DetFnvHasher(u64);

impl DetFnvHasher {
    fn new() -> Self {
        Self(0xcbf2_9ce4_8422_2325)
    }

    fn hash_state(st: &MachineState) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut h = Self::new();
        st.hash(&mut h);
        h.finish()
    }
}

impl std::hash::Hasher for DetFnvHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        let mut h = self.0;
        for &b in bytes {
            h ^= b as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        self.0 = h;
    }
}

/// Pure, zero-dependency, deterministic O(1) open-addressing state index referencing a single
/// canonical `Vec<MachineState>` arena (eliminates 5 redundant `MachineState` clones per state).
struct CompactStateTable {
    slots: Vec<Option<(u64, usize)>>,
    len: usize,
}

impl CompactStateTable {
    fn with_capacity(cap: usize) -> Self {
        let size = cap.next_power_of_two().max(64);
        Self {
            slots: vec![None; size],
            len: 0,
        }
    }

    fn get(&self, states: &[MachineState], target: &MachineState, hash: u64) -> Option<usize> {
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            match self.slots[idx] {
                None => return None,
                Some((h, state_idx)) => {
                    if h == hash && &states[state_idx] == target {
                        return Some(state_idx);
                    }
                    idx = (idx + 1) & mask;
                }
            }
        }
    }

    fn insert(&mut self, hash: u64, state_idx: usize) {
        if (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        while self.slots[idx].is_some() {
            idx = (idx + 1) & mask;
        }
        self.slots[idx] = Some((hash, state_idx));
        self.len += 1;
    }

    fn grow(&mut self) {
        let new_cap = self.slots.len() * 2;
        let mask = new_cap - 1;
        let mut new_slots = vec![None; new_cap];
        for slot in &self.slots {
            if let Some((h, state_idx)) = *slot {
                let mut idx = (h as usize) & mask;
                while new_slots[idx].is_some() {
                    idx = (idx + 1) & mask;
                }
                new_slots[idx] = Some((h, state_idx));
            }
        }
        self.slots = new_slots;
    }
}

fn reconstruct_trace_indexed(
    states: &[MachineState],
    parents: &[(Option<usize>, String)],
    mut cur: usize,
) -> Vec<TraceStep> {
    let mut rev = Vec::new();
    loop {
        let (prev, ev) = &parents[cur];
        rev.push(TraceStep {
            event: ev.clone(),
            state_summary: states[cur].format_summary(),
        });
        match *prev {
            Some(p) => cur = p,
            None => break,
        }
    }
    rev.reverse();
    rev
}

pub fn check_module(ir: &IrModule, cfg: &CheckConfig) -> Result<CheckReport, Diagnostic> {
    let init = build_initial_state(ir)?;

    if let Some((inv_id, desc)) = check_all_invariants(ir, &init)? {
        return Ok(CheckReport {
            states_explored: 1,
            edges_explored: 0,
            reachable_checkpoints: BTreeSet::new(),
            reachable_outcomes: BTreeSet::new(),
            reachable_states: vec![init.clone()],
            violation: Some(Counterexample {
                invariant_id: inv_id,
                business_description: desc,
                trace: vec![TraceStep {
                    event: "Init".to_string(),
                    state_summary: init.format_summary(),
                }],
                violating_state: init,
            }),
            liveness_violation: None,
            dst_runs: 0,
            dst_steps: 0,
            truncated: false,
            u64_bound_clipped: false,
        });
    }

    if cfg.compact_table {
        return check_module_compact(ir, cfg, init);
    }

    let mut visited: BTreeSet<MachineState> = BTreeSet::new();
    let mut parents: BTreeMap<MachineState, (Option<MachineState>, String)> = BTreeMap::new();
    let mut state_index: BTreeMap<MachineState, usize> = BTreeMap::new();
    let mut adj: Vec<Vec<(String, usize)>> = Vec::new();
    let mut queue: VecDeque<MachineState> = VecDeque::new();
    let mut reachable_checkpoints = BTreeSet::new();
    let mut reachable_outcomes = BTreeSet::new();
    let mut reachable_states = Vec::new();
    let mut edges_explored = 0usize;
    let mut truncated = false;
    let mut u64_bound_clipped = false;

    visited.insert(init.clone());
    parents.insert(init.clone(), (None, "Init".to_string()));
    state_index.insert(init.clone(), 0);
    reachable_states.push(init.clone());
    adj.push(Vec::new());
    queue.push_back(init.clone());

    let footprints = if cfg.concurrent_por && cfg.max_concurrent_frames > 1 {
        Some(ConcurrencyFootprints::compute(ir))
    } else {
        None
    };

    while let Some(state) = queue.pop_front() {
        let u_idx = state_index[&state];
        for frame in &state.active_frames {
            reachable_checkpoints.insert(frame.checkpoint.clone());
        }

        if visited.len() >= cfg.max_states {
            truncated = true;
            break;
        }

        let transitions = next_transitions_inner(
            ir,
            &state,
            cfg,
            footprints.as_ref(),
            true,
            true,
            &mut u64_bound_clipped,
        )?
        .into_iter()
        .map(|(ev, tag, _, st)| (ev, tag, st))
        .collect::<Vec<_>>();
        for (event, outcome_tag, next_state) in transitions {
            edges_explored += 1;
            if let Some((cp_label, tag)) = outcome_tag {
                reachable_outcomes.insert((cp_label, tag));
            }

            // Check CALM monotonic fields on every single transition
            if let Some(mono_violation) = check_monotonicity(ir, &state, &next_state) {
                let mut trace = reconstruct_trace(&parents, &state);
                trace.push(TraceStep {
                    event,
                    state_summary: next_state.format_summary(),
                });
                return Ok(CheckReport {
                    states_explored: visited.len(),
                    edges_explored,
                    reachable_checkpoints,
                    reachable_outcomes,
                    reachable_states,
                    violation: Some(Counterexample {
                        invariant_id: "CALM_MONOTONIC".to_string(),
                        business_description: mono_violation,
                        trace,
                        violating_state: next_state,
                    }),
                    liveness_violation: None,
                    dst_runs: 0,
                    dst_steps: 0,
                    truncated: false,
                    u64_bound_clipped,
                });
            }

            // Check all declared invariants on every reachable state
            if let Some((inv_id, desc)) = check_all_invariants(ir, &next_state)? {
                let mut trace = reconstruct_trace(&parents, &state);
                trace.push(TraceStep {
                    event,
                    state_summary: next_state.format_summary(),
                });
                return Ok(CheckReport {
                    states_explored: visited.len(),
                    edges_explored,
                    reachable_checkpoints,
                    reachable_outcomes,
                    reachable_states,
                    violation: Some(Counterexample {
                        invariant_id: inv_id,
                        business_description: desc,
                        trace,
                        violating_state: next_state,
                    }),
                    liveness_violation: None,
                    dst_runs: 0,
                    dst_steps: 0,
                    truncated: false,
                    u64_bound_clipped,
                });
            }

            let v_idx_opt = if let Some(&existing) = state_index.get(&next_state) {
                Some(existing)
            } else if visited.len() < cfg.max_states {
                let new_idx = reachable_states.len();
                visited.insert(next_state.clone());
                parents.insert(next_state.clone(), (Some(state.clone()), event.clone()));
                state_index.insert(next_state.clone(), new_idx);
                reachable_states.push(next_state.clone());
                adj.push(Vec::new());
                queue.push_back(next_state);
                Some(new_idx)
            } else {
                truncated = true;
                None
            };
            if let Some(v_idx) = v_idx_opt {
                adj[u_idx].push((event, v_idx));
            }
        }
    }

    // Native Tarjan SCC + Emerson-Lei Fairness Liveness check (only on complete, non-truncated state graphs)
    let liveness_violation = if !truncated && !ir.liveness.is_empty() {
        crate::liveness::check_liveness_properties(
            ir,
            &reachable_states,
            &adj,
            &parents,
            cfg.fairness,
        )?
    } else {
        None
    };

    // Native deterministic seeded DST exploration (complements BFS when truncated or requested via --seed)
    let mut dst_runs = 0usize;
    let mut dst_steps = 0usize;
    let mut dst_violation = None;
    if liveness_violation.is_none()
        && let Some(seed) = cfg.dst_seed
    {
        let (runs, steps, found) = run_seeded_dst(ir, &init, cfg, seed)?;
        dst_runs = runs;
        dst_steps = steps;
        dst_violation = found;
    }

    Ok(CheckReport {
        states_explored: visited.len(),
        edges_explored,
        reachable_checkpoints,
        reachable_outcomes,
        reachable_states,
        violation: dst_violation,
        liveness_violation,
        dst_runs,
        dst_steps,
        truncated,
        u64_bound_clipped,
    })
}

fn check_module_compact(
    ir: &IrModule,
    cfg: &CheckConfig,
    init: MachineState,
) -> Result<CheckReport, Diagnostic> {
    if cfg.fast_slot_bfs
        && let Some(report) = crate::fast_bfs::try_check_module_fast(ir, cfg, &init)?
    {
        return Ok(report);
    }

    let need_liveness = !ir.liveness.is_empty();
    let mut table = CompactStateTable::with_capacity(cfg.max_states.min(1024));
    let mut parents_idx: Vec<(Option<usize>, String)> = Vec::new();
    let mut adj: Vec<Vec<(String, usize)>> = Vec::new();
    let mut queue: VecDeque<usize> = VecDeque::new();
    let mut reachable_checkpoints = BTreeSet::new();
    let mut reachable_outcomes = BTreeSet::new();
    let mut reachable_states: Vec<MachineState> = Vec::new();
    let mut edges_explored = 0usize;
    let mut truncated = false;
    let mut u64_bound_clipped = false;

    let init_hash = DetFnvHasher::hash_state(&init);
    reachable_states.push(init);
    parents_idx.push((None, "Init".to_string()));
    if need_liveness {
        adj.push(Vec::new());
    }
    table.insert(init_hash, 0);
    queue.push_back(0);

    let footprints = if cfg.concurrent_por && cfg.max_concurrent_frames > 1 {
        Some(ConcurrencyFootprints::compute(ir))
    } else {
        None
    };

    while let Some(u_idx) = queue.pop_front() {
        for frame in &reachable_states[u_idx].active_frames {
            reachable_checkpoints.insert(frame.checkpoint.clone());
        }

        if reachable_states.len() >= cfg.max_states {
            truncated = true;
            break;
        }

        let transitions = next_transitions_inner(
            ir,
            &reachable_states[u_idx],
            cfg,
            footprints.as_ref(),
            true,
            true,
            &mut u64_bound_clipped,
        )?;
        for (event, outcome_tag, _, next_state) in transitions {
            edges_explored += 1;
            if let Some((cp_label, tag)) = outcome_tag {
                reachable_outcomes.insert((cp_label, tag));
            }

            if let Some(mono_violation) =
                check_monotonicity(ir, &reachable_states[u_idx], &next_state)
            {
                let mut trace = reconstruct_trace_indexed(&reachable_states, &parents_idx, u_idx);
                trace.push(TraceStep {
                    event,
                    state_summary: next_state.format_summary(),
                });
                return Ok(CheckReport {
                    states_explored: reachable_states.len(),
                    edges_explored,
                    reachable_checkpoints,
                    reachable_outcomes,
                    reachable_states,
                    violation: Some(Counterexample {
                        invariant_id: "CALM_MONOTONIC".to_string(),
                        business_description: mono_violation,
                        trace,
                        violating_state: next_state,
                    }),
                    liveness_violation: None,
                    dst_runs: 0,
                    dst_steps: 0,
                    truncated: false,
                    u64_bound_clipped,
                });
            }

            if let Some((inv_id, desc)) = check_all_invariants(ir, &next_state)? {
                let mut trace = reconstruct_trace_indexed(&reachable_states, &parents_idx, u_idx);
                trace.push(TraceStep {
                    event,
                    state_summary: next_state.format_summary(),
                });
                return Ok(CheckReport {
                    states_explored: reachable_states.len(),
                    edges_explored,
                    reachable_checkpoints,
                    reachable_outcomes,
                    reachable_states,
                    violation: Some(Counterexample {
                        invariant_id: inv_id,
                        business_description: desc,
                        trace,
                        violating_state: next_state,
                    }),
                    liveness_violation: None,
                    dst_runs: 0,
                    dst_steps: 0,
                    truncated: false,
                    u64_bound_clipped,
                });
            }

            let h = DetFnvHasher::hash_state(&next_state);
            if need_liveness {
                let v_idx_opt = if let Some(existing) = table.get(&reachable_states, &next_state, h) {
                    Some(existing)
                } else if reachable_states.len() < cfg.max_states {
                    let new_idx = reachable_states.len();
                    reachable_states.push(next_state);
                    parents_idx.push((Some(u_idx), event.clone()));
                    adj.push(Vec::new());
                    table.insert(h, new_idx);
                    queue.push_back(new_idx);
                    Some(new_idx)
                } else {
                    truncated = true;
                    None
                };
                if let Some(v_idx) = v_idx_opt {
                    adj[u_idx].push((event, v_idx));
                }
            } else if table.get(&reachable_states, &next_state, h).is_none() {
                if reachable_states.len() < cfg.max_states {
                    let new_idx = reachable_states.len();
                    reachable_states.push(next_state);
                    parents_idx.push((Some(u_idx), event));
                    table.insert(h, new_idx);
                    queue.push_back(new_idx);
                } else {
                    truncated = true;
                }
            }
        }
    }

    let liveness_violation = if !truncated && !ir.liveness.is_empty() {
        let mut parents: BTreeMap<MachineState, (Option<MachineState>, String)> = BTreeMap::new();
        for (idx, (prev_idx, ev)) in parents_idx.iter().enumerate() {
            parents.insert(
                reachable_states[idx].clone(),
                (prev_idx.map(|p| reachable_states[p].clone()), ev.clone()),
            );
        }
        crate::liveness::check_liveness_properties(
            ir,
            &reachable_states,
            &adj,
            &parents,
            cfg.fairness,
        )?
    } else {
        None
    };

    let mut dst_runs = 0usize;
    let mut dst_steps = 0usize;
    let mut dst_violation = None;
    if liveness_violation.is_none()
        && let Some(seed) = cfg.dst_seed
    {
        let init_ref = &reachable_states[0];
        let (runs, steps, found) = run_seeded_dst(ir, init_ref, cfg, seed)?;
        dst_runs = runs;
        dst_steps = steps;
        dst_violation = found;
    }

    Ok(CheckReport {
        states_explored: reachable_states.len(),
        edges_explored,
        reachable_checkpoints,
        reachable_outcomes,
        reachable_states,
        violation: dst_violation,
        liveness_violation,
        dst_runs,
        dst_steps,
        truncated,
        u64_bound_clipped,
    })
}

pub(crate) fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Per-trial Groce-style Swarm Testing profile (ISSTA 2012):
/// randomly enables/disables fault classes and focuses on a subset of flows per trial so deep
/// adversarial fault combinations are reached without drowning in uniform branching noise.
#[derive(Debug, Clone)]
struct SwarmProfile {
    allow_rejected: bool,
    allow_ambiguous_unapplied: bool,
    allow_ambiguous_applied: bool,
    allow_cancel: bool,
    allow_stale_read: bool,
    allow_clock: bool,
    allow_interrupt: bool,
    allow_concurrent: bool,
    active_flows: BTreeSet<String>,
}

impl SwarmProfile {
    fn sample(rng: &mut u64, ir: &IrModule) -> Self {
        let bits = splitmix64(rng);
        let mut active_flows = BTreeSet::new();
        for (idx, flow) in ir.flows.iter().enumerate() {
            // Each flow is included with ~75% probability; guarantees diverse subsets while preserving progress
            let r = splitmix64(rng);
            if (r & 0b11) != 0 || ir.flows.len() <= 2 || idx == (bits as usize % ir.flows.len()) {
                active_flows.insert(flow.name.clone());
            }
        }
        Self {
            allow_rejected: (bits & (1 << 0)) != 0,
            allow_ambiguous_unapplied: (bits & (1 << 1)) != 0,
            allow_ambiguous_applied: (bits & (1 << 2)) != 0,
            allow_cancel: (bits & (1 << 3)) != 0,
            allow_stale_read: (bits & (1 << 4)) != 0,
            allow_clock: (bits & (1 << 5)) != 0,
            allow_interrupt: (bits & (1 << 6)) != 0,
            allow_concurrent: (bits & (1 << 7)) != 0,
            active_flows,
        }
    }

    fn allows_event(&self, event: &str) -> bool {
        if event.starts_with("@clock ") {
            return self.allow_clock;
        }
        if event.contains(" interrupt ") {
            return self.allow_interrupt;
        }
        if event.contains("-> Rejected") || event.contains("=> QuorumFailed") {
            return self.allow_rejected;
        }
        if event.contains("-> Ambiguous(applied=false)") {
            return self.allow_ambiguous_unapplied;
        }
        if event.contains("-> Ambiguous(applied=true)") || event.contains("=> Ambiguous") {
            return self.allow_ambiguous_applied;
        }
        if event.contains("-> Cancel(") {
            return self.allow_cancel;
        }
        if event.contains("-> StaleRead(") {
            return self.allow_stale_read;
        }
        if let Some(rest) = event.strip_prefix("concurrent call ") {
            if !self.allow_concurrent {
                return false;
            }
            if let Some((fname, _)) = rest.split_once('(') {
                return self.active_flows.contains(fname);
            }
        } else if let Some(rest) = event.strip_prefix("call ")
            && let Some((fname, _)) = rest.split_once('(')
        {
            return self.active_flows.contains(fname);
        }
        true
    }

    fn summary(&self) -> String {
        let mut flags = Vec::new();
        if self.allow_rejected {
            flags.push("rej");
        }
        if self.allow_ambiguous_unapplied {
            flags.push("amb0");
        }
        if self.allow_ambiguous_applied {
            flags.push("amb1");
        }
        if self.allow_cancel {
            flags.push("cancel");
        }
        if self.allow_stale_read {
            flags.push("stale");
        }
        if self.allow_clock {
            flags.push("clock");
        }
        if self.allow_interrupt {
            flags.push("intr");
        }
        if self.allow_concurrent {
            flags.push("conc");
        }
        format!(
            "faults=[{}],flows={}",
            flags.join(","),
            self.active_flows.len()
        )
    }
}

pub(crate) fn run_seeded_dst(
    ir: &IrModule,
    init: &MachineState,
    cfg: &CheckConfig,
    seed: u64,
) -> Result<(usize, usize, Option<Counterexample>), Diagnostic> {
    let mut rng = seed;
    let mut total_steps = 0usize;
    let trials = cfg.dst_trials.max(1);
    let max_steps = cfg.dst_max_steps.max(1);

    for run_idx in 0..trials {
        let swarm_profile = if cfg.dst_swarm {
            Some(SwarmProfile::sample(&mut rng, ir))
        } else {
            None
        };
        let mut cur = init.clone();
        let init_label = match &swarm_profile {
            Some(prof) => format!(
                "Init (Swarm DST seed={seed} trial={run_idx} {})",
                prof.summary()
            ),
            None => format!("Init (DST seed={seed} trial={run_idx})"),
        };
        let mut trace = vec![TraceStep {
            event: init_label,
            state_summary: cur.format_summary(),
        }];
        for _ in 0..max_steps {
            let transitions = next_transitions(ir, &cur, cfg)?;
            if transitions.is_empty() {
                break;
            }
            let chosen_pool: Vec<TransitionStep> = if let Some(prof) = &swarm_profile {
                let filtered: Vec<TransitionStep> = transitions
                    .iter()
                    .filter(|(ev, _, _)| prof.allows_event(ev))
                    .cloned()
                    .collect();
                if filtered.is_empty() {
                    transitions
                } else {
                    filtered
                }
            } else {
                transitions
            };
            let pick = (splitmix64(&mut rng) as usize) % chosen_pool.len();
            let (event, _, next_state) = chosen_pool.into_iter().nth(pick).unwrap();
            total_steps += 1;
            trace.push(TraceStep {
                event: event.clone(),
                state_summary: next_state.format_summary(),
            });
            if let Some(mono) = check_monotonicity(ir, &cur, &next_state) {
                return Ok((
                    run_idx + 1,
                    total_steps,
                    Some(Counterexample {
                        invariant_id: "CALM_MONOTONIC".to_string(),
                        business_description: mono,
                        trace,
                        violating_state: next_state,
                    }),
                ));
            }
            if let Some((inv_id, desc)) = check_all_invariants(ir, &next_state)? {
                return Ok((
                    run_idx + 1,
                    total_steps,
                    Some(Counterexample {
                        invariant_id: inv_id,
                        business_description: desc,
                        trace,
                        violating_state: next_state,
                    }),
                ));
            }
            cur = next_state;
        }
    }
    Ok((trials, total_steps, None))
}

pub fn build_initial_state(ir: &IrModule) -> Result<MachineState, Diagnostic> {
    let mut fields = BTreeMap::new();
    let empty_locals = BTreeMap::new();
    for sf in &ir.fields {
        let val = eval_expr(&sf.init, ir, &fields, &empty_locals, Some(&sf.ty))?;
        fields.insert(sf.name.clone(), val);
    }
    Ok(MachineState {
        fields,
        active_frames: Vec::new(),
        applied_idempotent_ops: BTreeSet::new(),
    })
}

pub fn check_all_invariants(
    ir: &IrModule,
    state: &MachineState,
) -> Result<Option<(String, String)>, Diagnostic> {
    let empty_locals = BTreeMap::new();
    for inv in &ir.invariants {
        let val = eval_expr(
            &inv.expr,
            ir,
            &state.fields,
            &empty_locals,
            Some(&TypeExpr::Bool),
        )?;
        match val {
            Value::Bool(true) => {}
            Value::Bool(false) => {
                return Ok(Some((inv.id.clone(), inv.description.clone())));
            }
            other => {
                return Err(Diagnostic::new(
                    Some(inv.span),
                    "E_EVAL_INV",
                    format!("invariant '{}' evaluated to non-bool value {other}", inv.id),
                ));
            }
        }
    }
    Ok(None)
}

pub(crate) fn check_monotonicity(ir: &IrModule, prev: &MachineState, next: &MachineState) -> Option<String> {
    for sf in &ir.fields {
        if sf.monotonic
            && let (Some(Value::U64(a)), Some(Value::U64(b))) =
                (prev.fields.get(&sf.name), next.fields.get(&sf.name))
            && b < a
        {
            return Some(format!(
                "monotonic field '{}' decreased from {} to {}",
                sf.name, a, b
            ));
        }
    }
    None
}

pub(crate) fn reconstruct_trace(
    parents: &BTreeMap<MachineState, (Option<MachineState>, String)>,
    target: &MachineState,
) -> Vec<TraceStep> {
    let mut rev = Vec::new();
    let mut cur = target.clone();
    while let Some((parent, event)) = parents.get(&cur) {
        rev.push(TraceStep {
            event: event.clone(),
            state_summary: cur.format_summary(),
        });
        match parent {
            Some(p) => cur = p.clone(),
            None => break,
        }
    }
    rev.reverse();
    rev
}

pub(crate) fn canonical_frames(base: &[ActiveFrame], extra: Option<ActiveFrame>) -> Vec<ActiveFrame> {
    let mut v = Vec::with_capacity(base.len() + usize::from(extra.is_some()));
    v.extend_from_slice(base);
    if let Some(f) = extra {
        v.push(f);
    }
    v.sort();
    v
}

pub(crate) type TransitionStep = (String, Option<(String, String)>, MachineState);
/// `(event, checkpoint_outcome_tag, returned_err, next_state)`.
pub(crate) type ClassifiedTransitionStep = (String, Option<(String, String)>, bool, MachineState);

/// Static read/write/invariant footprints per flow for sound conflict-based Partial-Order
/// Reduction (POR) and targeted concurrent race probing (`--concurrency >= 2`).
#[derive(Debug, Clone)]
pub(crate) struct ConcurrencyFootprints {
    pub flow_reads: BTreeMap<String, BTreeSet<String>>,
    pub flow_writes: BTreeMap<String, BTreeSet<String>>,
    pub teardown_flows: BTreeSet<String>,
    pub invariant_fields: BTreeSet<String>,
}

impl ConcurrencyFootprints {
    pub fn compute(ir: &IrModule) -> Self {
        let state_field_names: BTreeSet<String> =
            ir.fields.iter().map(|f| f.name.clone()).collect();
        let mut invariant_fields = BTreeSet::new();
        for inv in &ir.invariants {
            collect_expr_state_reads(&inv.expr, &state_field_names, &mut invariant_fields);
        }

        let mut flow_reads = BTreeMap::new();
        let mut flow_writes = BTreeMap::new();
        let mut teardown_flows = BTreeSet::new();

        for flow in &ir.flows {
            let mut reads = BTreeSet::new();
            let mut writes = BTreeSet::new();
            if let Some(req) = &flow.requires {
                collect_expr_state_reads(req, &state_field_names, &mut reads);
            }
            collect_actions_rw(ir, &flow.start, &state_field_names, &mut reads, &mut writes);
            for cp in &flow.checkpoints {
                for arg in &cp.args {
                    collect_expr_state_reads(arg, &state_field_names, &mut reads);
                }
                if let Some(eff) = ir.effects.get(&cp.effect) {
                    collect_stmts_rw(&eff.apply, &state_field_names, &mut reads, &mut writes);
                }
                if let Some(q) = &cp.quorum {
                    for br in &q.branches {
                        for arg in &br.args {
                            collect_expr_state_reads(arg, &state_field_names, &mut reads);
                        }
                        if let Some(eff) = ir.effects.get(&br.effect) {
                            collect_stmts_rw(
                                &eff.apply,
                                &state_field_names,
                                &mut reads,
                                &mut writes,
                            );
                        }
                    }
                }
                for intr in &cp.interrupts {
                    collect_actions_rw(
                        ir,
                        &intr.actions,
                        &state_field_names,
                        &mut reads,
                        &mut writes,
                    );
                }
                collect_actions_rw(ir, &cp.on_ok, &state_field_names, &mut reads, &mut writes);
                collect_actions_rw(
                    ir,
                    &cp.on_rejected,
                    &state_field_names,
                    &mut reads,
                    &mut writes,
                );
                collect_actions_rw(
                    ir,
                    &cp.on_ambiguous,
                    &state_field_names,
                    &mut reads,
                    &mut writes,
                );
            }
            if writes.contains("torn_down")
                || flow.name == "drop"
                || flow.name.starts_with("teardown_")
            {
                teardown_flows.insert(flow.name.clone());
            }
            flow_reads.insert(flow.name.clone(), reads);
            flow_writes.insert(flow.name.clone(), writes);
        }

        Self {
            flow_reads,
            flow_writes,
            teardown_flows,
            invariant_fields,
        }
    }

    pub fn is_teardown(&self, flow_name: &str) -> bool {
        self.teardown_flows.contains(flow_name)
    }

    pub fn is_mutating_flow(&self, flow_name: &str) -> bool {
        self.flow_writes
            .get(flow_name)
            .is_some_and(|w| !w.is_empty())
    }

    /// Sound Mazurkiewicz conflict predicate: returns `true` iff concurrently launching
    /// `candidate_flow` while `active_frames` are suspended may interact with any active frame's
    /// reads, writes, teardown lifecycle, or shared invariant.
    pub fn conflicts_with_active(
        &self,
        active_frames: &[ActiveFrame],
        candidate_flow: &str,
    ) -> bool {
        if active_frames.is_empty() || self.is_teardown(candidate_flow) {
            return true;
        }
        let empty = BTreeSet::new();
        let cand_r = self.flow_reads.get(candidate_flow).unwrap_or(&empty);
        let cand_w = self.flow_writes.get(candidate_flow).unwrap_or(&empty);
        if cand_w.is_empty() {
            for f in active_frames {
                let act_w = self.flow_writes.get(&f.flow).unwrap_or(&empty);
                if !cand_r.is_disjoint(act_w) {
                    return true;
                }
            }
            return false;
        }
        let cand_touches_inv = !cand_w.is_disjoint(&self.invariant_fields);
        for f in active_frames {
            if f.flow == candidate_flow {
                return true;
            }
            let act_r = self.flow_reads.get(&f.flow).unwrap_or(&empty);
            let act_w = self.flow_writes.get(&f.flow).unwrap_or(&empty);
            if !cand_w.is_disjoint(act_r)
                || !cand_w.is_disjoint(act_w)
                || !cand_r.is_disjoint(act_w)
            {
                return true;
            }
            if cand_touches_inv && !act_w.is_disjoint(&self.invariant_fields) {
                return true;
            }
        }
        false
    }
}

fn collect_expr_state_reads(
    expr: &Expr,
    state_fields: &BTreeSet<String>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        Expr::Bool(_)
        | Expr::U64(_)
        | Expr::Str(_)
        | Expr::Unit
        | Expr::None
        | Expr::Opaque(_)
        | Expr::EnumVariant { .. } => {}
        Expr::Ident(name) => {
            if state_fields.contains(name) {
                out.insert(name.clone());
            }
        }
        Expr::Some(inner) | Expr::Secret(inner) | Expr::Unary { expr: inner, .. } => {
            collect_expr_state_reads(inner, state_fields, out);
        }
        Expr::FieldAccess { receiver, .. } => {
            collect_expr_state_reads(receiver, state_fields, out);
        }
        Expr::SetLit(items) => {
            for e in items {
                collect_expr_state_reads(e, state_fields, out);
            }
        }
        Expr::MapLit(entries) => {
            for (k, v) in entries {
                collect_expr_state_reads(k, state_fields, out);
                collect_expr_state_reads(v, state_fields, out);
            }
        }
        Expr::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_expr_state_reads(v, state_fields, out);
            }
        }
        Expr::FnCall { args, .. } => {
            for a in args {
                collect_expr_state_reads(a, state_fields, out);
            }
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_state_reads(cond, state_fields, out);
            collect_expr_state_reads(then_expr, state_fields, out);
            collect_expr_state_reads(else_expr, state_fields, out);
        }
        Expr::Quantifier { domain, body, .. } => {
            if let QuantifierDomain::Expr(de) = domain {
                collect_expr_state_reads(de, state_fields, out);
            }
            collect_expr_state_reads(body, state_fields, out);
        }
        Expr::Binary { left, right, .. } => {
            collect_expr_state_reads(left, state_fields, out);
            collect_expr_state_reads(right, state_fields, out);
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_state_reads(receiver, state_fields, out);
            for a in args {
                collect_expr_state_reads(a, state_fields, out);
            }
        }
    }
}

fn collect_stmts_rw(
    stmts: &[Stmt],
    state_fields: &BTreeSet<String>,
    reads: &mut BTreeSet<String>,
    writes: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { expr, .. } => collect_expr_state_reads(expr, state_fields, reads),
            Stmt::Assign { field, expr, .. } => {
                if state_fields.contains(field) {
                    writes.insert(field.clone());
                }
                collect_expr_state_reads(expr, state_fields, reads);
            }
            Stmt::SetInsert { field, expr, .. } | Stmt::SetRemove { field, expr, .. } => {
                if state_fields.contains(field) {
                    writes.insert(field.clone());
                    reads.insert(field.clone());
                }
                collect_expr_state_reads(expr, state_fields, reads);
            }
            Stmt::MapInsert {
                field, key, value, ..
            } => {
                if state_fields.contains(field) {
                    writes.insert(field.clone());
                    reads.insert(field.clone());
                }
                collect_expr_state_reads(key, state_fields, reads);
                collect_expr_state_reads(value, state_fields, reads);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_state_reads(cond, state_fields, reads);
                collect_stmts_rw(then_body, state_fields, reads, writes);
                collect_stmts_rw(else_body, state_fields, reads, writes);
            }
            Stmt::Return {
                value: crate::ast::ReturnValue::OkExpr(e),
                ..
            } => {
                collect_expr_state_reads(e, state_fields, reads);
            }
            _ => {}
        }
    }
}

fn collect_actions_rw(
    ir: &IrModule,
    actions: &[IrAction],
    state_fields: &BTreeSet<String>,
    reads: &mut BTreeSet<String>,
    writes: &mut BTreeSet<String>,
) {
    for act in actions {
        match act {
            IrAction::Let { expr, .. } => collect_expr_state_reads(expr, state_fields, reads),
            IrAction::Assign { field, expr } => {
                if state_fields.contains(field) {
                    writes.insert(field.clone());
                }
                collect_expr_state_reads(expr, state_fields, reads);
            }
            IrAction::SetInsert { field, expr } | IrAction::SetRemove { field, expr } => {
                if state_fields.contains(field) {
                    writes.insert(field.clone());
                    reads.insert(field.clone());
                }
                collect_expr_state_reads(expr, state_fields, reads);
            }
            IrAction::MapInsert { field, key, value } => {
                if state_fields.contains(field) {
                    writes.insert(field.clone());
                    reads.insert(field.clone());
                }
                collect_expr_state_reads(key, state_fields, reads);
                collect_expr_state_reads(value, state_fields, reads);
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                collect_expr_state_reads(cond, state_fields, reads);
                collect_actions_rw(ir, then_actions, state_fields, reads, writes);
                collect_actions_rw(ir, else_actions, state_fields, reads, writes);
            }
            IrAction::ParkAt { effect, args, .. } => {
                for a in args {
                    collect_expr_state_reads(a, state_fields, reads);
                }
                if let Some(eff) = ir.effects.get(effect) {
                    collect_stmts_rw(&eff.apply, state_fields, reads, writes);
                }
            }
            IrAction::ParkQuorum { branches, .. } => {
                for br in branches {
                    for a in &br.args {
                        collect_expr_state_reads(a, state_fields, reads);
                    }
                    if let Some(eff) = ir.effects.get(&br.effect) {
                        collect_stmts_rw(&eff.apply, state_fields, reads, writes);
                    }
                }
            }
            IrAction::ReturnOk(Some(e)) => collect_expr_state_reads(e, state_fields, reads),
            IrAction::ReturnOk(None) | IrAction::ReturnErr(_) => {}
        }
    }
}

pub(crate) fn next_transitions(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
) -> Result<Vec<TransitionStep>, Diagnostic> {
    let mut clipped = false;
    Ok(next_transitions_inner(ir, state, cfg, None, true, true, &mut clipped)?
        .into_iter()
        .map(|(ev, tag, _, st)| (ev, tag, st))
        .collect())
}

pub(crate) fn next_transitions_classified(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
) -> Result<Vec<ClassifiedTransitionStep>, Diagnostic> {
    let mut clipped = false;
    next_transitions_inner(ir, state, cfg, None, true, true, &mut clipped)
}

pub(crate) fn next_transitions_with_por(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
    footprints: &ConcurrencyFootprints,
) -> Result<Vec<TransitionStep>, Diagnostic> {
    let mut clipped = false;
    Ok(
        next_transitions_inner(ir, state, cfg, Some(footprints), true, true, &mut clipped)?
            .into_iter()
            .map(|(ev, tag, _, st)| (ev, tag, st))
            .collect(),
    )
}

pub(crate) fn next_transitions_classified_with_por(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
    footprints: &ConcurrencyFootprints,
) -> Result<Vec<ClassifiedTransitionStep>, Diagnostic> {
    let mut clipped = false;
    next_transitions_inner(ir, state, cfg, Some(footprints), true, true, &mut clipped)
}

/// Targeted concurrent interleaving transitions from a suspended state (`!state.is_idle()`):
/// prioritizes teardown flows first, then conflicting mutators — never spawning independent flows.
pub(crate) fn targeted_concurrent_spawns(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
    footprints: &ConcurrencyFootprints,
) -> Result<Vec<TransitionStep>, Diagnostic> {
    Ok(targeted_concurrent_spawns_classified(ir, state, cfg, footprints)?
        .into_iter()
        .map(|(ev, tag, _, st)| (ev, tag, st))
        .collect())
}

pub(crate) fn targeted_concurrent_spawns_classified(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
    footprints: &ConcurrencyFootprints,
) -> Result<Vec<ClassifiedTransitionStep>, Diagnostic> {
    if state.active_frames.is_empty() || state.active_frames.len() >= cfg.max_concurrent_frames {
        return Ok(Vec::new());
    }
    let mut teardown_steps = Vec::new();
    let mut conflict_steps = Vec::new();
    for flow in &ir.flows {
        let is_td = footprints.is_teardown(&flow.name);
        if !is_td
            && (!footprints.is_mutating_flow(&flow.name)
                || !footprints.conflicts_with_active(&state.active_frames, &flow.name))
        {
            continue;
        }
        let param_tuples = enumerate_params(ir, &flow.params);
        for args in param_tuples {
            let mut locals = BTreeMap::new();
            let mut arg_strs = Vec::new();
            for (p, v) in flow.params.iter().zip(args.iter()) {
                locals.insert(p.name.clone(), v.clone());
                arg_strs.push(format!("{v}"));
            }
            if let Some(req) = &flow.requires {
                let ok = eval_expr(req, ir, &state.fields, &locals, Some(&TypeExpr::Bool))?;
                if ok != Value::Bool(true) {
                    continue;
                }
            }
            let mut fields = state.fields.clone();
            let (next_frame, returned_err) =
                exec_actions_classified(ir, &flow.name, &flow.start, &mut fields, &mut locals)?;
            if exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                continue;
            }
            if next_frame.is_none() && fields == state.fields {
                continue;
            }
            let step = (
                format!("concurrent call {}({})", flow.name, arg_strs.join(", ")),
                None,
                returned_err,
                MachineState {
                    fields,
                    active_frames: canonical_frames(&state.active_frames, next_frame),
                    applied_idempotent_ops: state.applied_idempotent_ops.clone(),
                },
            );
            if is_td {
                teardown_steps.push(step);
            } else {
                conflict_steps.push(step);
            }
        }
    }
    teardown_steps.extend(conflict_steps);
    Ok(teardown_steps)
}

/// Step ONLY the currently parked frame(s) without launching new concurrent calls
/// (used in the targeted race probe to resume suspended frames right after concurrent teardown/mutation).
pub(crate) fn step_active_frames_only(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
) -> Result<Vec<TransitionStep>, Diagnostic> {
    let mut clipped = false;
    Ok(next_transitions_inner(ir, state, cfg, None, false, true, &mut clipped)?
        .into_iter()
        .map(|(ev, tag, _, st)| (ev, tag, st))
        .collect())
}

pub(crate) fn step_active_frames_only_classified(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
) -> Result<Vec<ClassifiedTransitionStep>, Diagnostic> {
    let mut clipped = false;
    next_transitions_inner(ir, state, cfg, None, false, true, &mut clipped)
}

fn next_transitions_inner(
    ir: &IrModule,
    state: &MachineState,
    cfg: &CheckConfig,
    footprints: Option<&ConcurrencyFootprints>,
    allow_launch: bool,
    allow_step_frames: bool,
    clipped: &mut bool,
) -> Result<Vec<ClassifiedTransitionStep>, Diagnostic> {
    let mut out = Vec::new();
    let max_c = cfg.max_concurrent_frames.max(1);

    // 0. TrueTime 3-state `lease` adversarial clock-drift transitions (`Valid -> Uncertain -> Expired`)
    for sf in &ir.fields {
        if sf.lease
            && let Some(Value::Enum { enum_name, variant }) = state.fields.get(&sf.name)
        {
            let next_variants: &[&str] = match variant.as_str() {
                "Valid" => &["Uncertain", "Expired"],
                "Uncertain" => &["Expired"],
                _ => &[],
            };
            for &nv in next_variants {
                let mut fields = state.fields.clone();
                fields.insert(
                    sf.name.clone(),
                    Value::Enum {
                        enum_name: enum_name.clone(),
                        variant: nv.to_string(),
                    },
                );
                out.push((
                    format!("@clock {}: {variant} -> {nv}", sf.name),
                    None,
                    false,
                    MachineState {
                        fields,
                        active_frames: state.active_frames.clone(),
                        applied_idempotent_ops: state.applied_idempotent_ops.clone(),
                    },
                ));
            }
        }
    }

    // 1. Launch any enabled flow if concurrent frame budget permits
    if allow_launch && state.active_frames.len() < max_c {
        let is_concurrent_spawn = !state.active_frames.is_empty();
        let prefix = if is_concurrent_spawn {
            "concurrent call"
        } else {
            "call"
        };
        for flow in &ir.flows {
            if is_concurrent_spawn
                && cfg.concurrent_por
                && let Some(fp) = footprints
                && !fp.conflicts_with_active(&state.active_frames, &flow.name)
            {
                continue;
            }
            let param_tuples = enumerate_params(ir, &flow.params);
            for args in param_tuples {
                let mut locals = BTreeMap::new();
                for (p, v) in flow.params.iter().zip(args.iter()) {
                    locals.insert(p.name.clone(), v.clone());
                }
                if let Some(req) = &flow.requires {
                    let ok = eval_expr(req, ir, &state.fields, &locals, Some(&TypeExpr::Bool))?;
                    if ok != Value::Bool(true) {
                        continue;
                    }
                }
                let mut fields = state.fields.clone();
                let (next_frame, returned_err) = exec_actions_classified(
                    ir,
                    &flow.name,
                    &flow.start,
                    &mut fields,
                    &mut locals,
                )?;
                if exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    *clipped = true;
                    continue;
                }
                // Sound self-loop pruning: a concurrent call that neither suspends nor mutates state
                // cannot create any new interleaving or state transition.
                if is_concurrent_spawn && next_frame.is_none() && fields == state.fields {
                    continue;
                }
                let arg_strs: Vec<String> = args.iter().map(|v| format!("{v}")).collect();
                out.push((
                    format!("{prefix} {}({})", flow.name, arg_strs.join(", ")),
                    None,
                    returned_err,
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&state.active_frames, next_frame),
                        applied_idempotent_ops: state.applied_idempotent_ops.clone(),
                    },
                ));
            }
        }
    }

    if !allow_step_frames {
        return Ok(out);
    }

    // 2. Step each distinct parked frame (canonical-order symmetry deduplication)
    for (frame_idx, frame) in state.active_frames.iter().enumerate() {
        if frame_idx > 0 && state.active_frames[frame_idx - 1] == *frame {
            continue;
        }
        let mut other_frames = state.active_frames.clone();
        other_frames.remove(frame_idx);

        let Some((_, cp)) = ir.find_checkpoint(&frame.checkpoint) else {
            return Err(Diagnostic::new(
                None,
                "E_CHECK_FRAME",
                format!("unknown active checkpoint '@{}'", frame.checkpoint),
            ));
        };

        // 2-I. Checkpoint interrupts (`on <signal> while @<label>`)
        for intr in &cp.interrupts {
            let mut fields = state.fields.clone();
            let mut locals = frame.locals.clone();
            let (next_frame, returned_err) =
                exec_actions_classified(ir, &frame.flow, &intr.actions, &mut fields, &mut locals)?;
            if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                out.push((
                    format!("@{} interrupt {}", cp.label, intr.name),
                    Some((cp.label.clone(), format!("Interrupt({})", intr.name))),
                    returned_err,
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&other_frames, next_frame),
                        applied_idempotent_ops: state.applied_idempotent_ops.clone(),
                    },
                ));
            } else {
                *clipped = true;
            }
        }

        // 2-Q. Structured concurrency `quorum(k of n)` checkpoint
        if !frame.quorum_branches.is_empty() {
            let Some(qspec) = &cp.quorum else {
                return Err(Diagnostic::new(
                    None,
                    "E_CHECK_QUORUM",
                    format!("checkpoint '@{}' missing quorum specification", cp.label),
                ));
            };
            step_quorum_frame(ir, state, frame, cp, qspec.required, &other_frames, cfg, &mut out, clipped)?;
            continue;
        }

        let Some(eff) = ir.effects.get(&frame.pending_effect) else {
            return Err(Diagnostic::new(
                None,
                "E_CHECK_EFFECT",
                format!("unknown pending effect '{}'", frame.pending_effect),
            ));
        };

        // 2a. Outcome::Ok (remote applied + response received; respects `idempotent(key)`)
        let ok_values = sample_effect_return(ir, eff, &frame.pending_args, cfg);
        for ret_val in &ok_values {
            let mut fields = state.fields.clone();
            let mut locals = frame.locals.clone();
            let mut idemp = state.applied_idempotent_ops.clone();
            run_effect_apply_tracked(ir, eff, &frame.pending_args, &mut fields, &mut idemp)?;
            if let Some((bname, _)) = &cp.bind {
                locals.insert(bname.clone(), ret_val.clone());
            }
            let (next_frame, returned_err) =
                exec_actions_classified(ir, &frame.flow, &cp.on_ok, &mut fields, &mut locals)?;
            if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                out.push((
                    format!("@{} {} -> Ok({})", cp.label, eff.name, ret_val),
                    Some((cp.label.clone(), "Ok".to_string())),
                    returned_err,
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&other_frames, next_frame),
                        applied_idempotent_ops: idemp,
                    },
                ));
            } else {
                *clipped = true;
            }
        }

        // 2a-stale. Adversarial `StaleRead` on `readonly stale_allowed` effects
        if eff.kind == EffectKind::ReadOnly && eff.stale_allowed {
            let stale_values =
                sample_stale_returns(ir, eff, &ok_values, cfg);
            for stale_val in stale_values {
                let mut fields = state.fields.clone();
                let mut locals = frame.locals.clone();
                if let Some((bname, _)) = &cp.bind {
                    locals.insert(bname.clone(), stale_val.clone());
                }
                let (next_frame, returned_err) =
                    exec_actions_classified(ir, &frame.flow, &cp.on_ok, &mut fields, &mut locals)?;
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{} {} -> StaleRead({})", cp.label, eff.name, stale_val),
                        Some((cp.label.clone(), "StaleRead".to_string())),
                        returned_err,
                        MachineState {
                            fields,
                            active_frames: canonical_frames(&other_frames, next_frame),
                            applied_idempotent_ops: state.applied_idempotent_ops.clone(),
                        },
                    ));
                } else {
                    *clipped = true;
                }
            }
        }

        // 2b. Outcome::Rejected (guaranteed not applied; forks typed error enum variants if `rejects E`)
        if let Some(TypeExpr::Named(err_enum)) = &eff.rejects
            && let Some(variants) = ir.enums.get(err_enum)
        {
            for variant in variants {
                let mut fields = state.fields.clone();
                let mut locals = frame.locals.clone();
                if let Some((err_var, _)) = &cp.rejected_bind {
                    locals.insert(
                        err_var.clone(),
                        Value::Enum {
                            enum_name: err_enum.clone(),
                            variant: variant.clone(),
                        },
                    );
                }
                let (next_frame, returned_err) = exec_actions_classified(
                    ir,
                    &frame.flow,
                    &cp.on_rejected,
                    &mut fields,
                    &mut locals,
                )?;
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{} {} -> Rejected({variant})", cp.label, eff.name),
                        Some((cp.label.clone(), format!("Rejected({variant})"))),
                        returned_err,
                        MachineState {
                            fields,
                            active_frames: canonical_frames(&other_frames, next_frame),
                            applied_idempotent_ops: state.applied_idempotent_ops.clone(),
                        },
                    ));
                } else {
                    *clipped = true;
                }
            }
        } else {
            let mut fields = state.fields.clone();
            let mut locals = frame.locals.clone();
            let (next_frame, returned_err) = exec_actions_classified(
                ir,
                &frame.flow,
                &cp.on_rejected,
                &mut fields,
                &mut locals,
            )?;
            if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                out.push((
                    format!("@{} {} -> Rejected", cp.label, eff.name),
                    Some((cp.label.clone(), "Rejected".to_string())),
                    returned_err,
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&other_frames, next_frame),
                        applied_idempotent_ops: state.applied_idempotent_ops.clone(),
                    },
                ));
            } else {
                *clipped = true;
            }
        }

        // 2c. Outcome::Ambiguous (dropped before remote applied)
        {
            let mut fields = state.fields.clone();
            let mut locals = frame.locals.clone();
            let (next_frame, returned_err) = exec_actions_classified(
                ir,
                &frame.flow,
                &cp.on_ambiguous,
                &mut fields,
                &mut locals,
            )?;
            if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                out.push((
                    format!("@{} {} -> Ambiguous(applied=false)", cp.label, eff.name),
                    Some((cp.label.clone(), "Ambiguous(applied=false)".to_string())),
                    returned_err,
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&other_frames, next_frame),
                        applied_idempotent_ops: state.applied_idempotent_ops.clone(),
                    },
                ));
            } else {
                *clipped = true;
            }
        }

        // 2d. Outcome::Ambiguous (remote APPLIED, response lost!) — mutating effects only
        if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
            let mut fields = state.fields.clone();
            let mut locals = frame.locals.clone();
            let mut idemp = state.applied_idempotent_ops.clone();
            run_effect_apply_tracked(ir, eff, &frame.pending_args, &mut fields, &mut idemp)?;
            let (next_frame, returned_err) = exec_actions_classified(
                ir,
                &frame.flow,
                &cp.on_ambiguous,
                &mut fields,
                &mut locals,
            )?;
            if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                out.push((
                    format!("@{} {} -> Ambiguous(applied=true)", cp.label, eff.name),
                    Some((cp.label.clone(), "Ambiguous(applied=true)".to_string())),
                    returned_err,
                    MachineState {
                        fields,
                        active_frames: canonical_frames(&other_frames, next_frame),
                        applied_idempotent_ops: idemp,
                    },
                ));
            } else {
                *clipped = true;
            }
        }

        // 2e. Cancel / Crash after remote applied (frame stays parked in durable Outbox)
        if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
            let mut fields = state.fields.clone();
            let mut idemp = state.applied_idempotent_ops.clone();
            run_effect_apply_tracked(ir, eff, &frame.pending_args, &mut fields, &mut idemp)?;
            if fields != state.fields || idemp != state.applied_idempotent_ops {
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{} {} -> Cancel(applied=true)", cp.label, eff.name),
                        Some((cp.label.clone(), "Cancel(applied=true)".to_string())),
                        true,
                        MachineState {
                            fields,
                            active_frames: canonical_frames(&other_frames, Some(frame.clone())),
                            applied_idempotent_ops: idemp,
                        },
                    ));
                } else {
                    *clipped = true;
                }
            }
        }
    }

    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn step_quorum_frame(
    ir: &IrModule,
    state: &MachineState,
    frame: &ActiveFrame,
    cp: &crate::ir::IrCheckpoint,
    required: usize,
    other_frames: &[ActiveFrame],
    cfg: &CheckConfig,
    out: &mut Vec<ClassifiedTransitionStep>,
    clipped: &mut bool,
) -> Result<(), Diagnostic> {
    for (bi, branch) in frame.quorum_branches.iter().enumerate() {
        if branch.status != QuorumBranchStatus::Pending {
            continue;
        }
        // Symmetry deduplication for identical pending branches within the same quorum
        if frame.quorum_branches[..bi].iter().any(|prev| prev == branch) {
            continue;
        }
        let Some(eff) = ir.effects.get(&branch.effect) else {
            return Err(Diagnostic::new(
                None,
                "E_CHECK_EFFECT",
                format!("unknown quorum branch effect '{}'", branch.effect),
            ));
        };

        // Candidate branch outcomes: (new_status, run_apply, event_label)
        let mut outcomes: Vec<(QuorumBranchStatus, bool, &'static str)> = vec![
            (QuorumBranchStatus::Ok, true, "Ok"),
            (QuorumBranchStatus::Rejected, false, "Rejected"),
            (QuorumBranchStatus::Ambiguous, false, "Ambiguous(applied=false)"),
        ];
        if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
            outcomes.push((QuorumBranchStatus::Ambiguous, true, "Ambiguous(applied=true)"));
        }

        for (new_status, do_apply, ev_label) in outcomes {
            let mut fields = state.fields.clone();
            let mut idemp = state.applied_idempotent_ops.clone();
            if do_apply {
                run_effect_apply_tracked(ir, eff, &branch.args, &mut fields, &mut idemp)?;
            }
            let mut next_branches = frame.quorum_branches.clone();
            next_branches[bi].status = new_status;

            let mut ok_cnt = 0usize;
            let mut amb_cnt = 0usize;
            let mut pend_cnt = 0usize;
            for b in &next_branches {
                match b.status {
                    QuorumBranchStatus::Ok => ok_cnt += 1,
                    QuorumBranchStatus::Ambiguous => amb_cnt += 1,
                    QuorumBranchStatus::Pending => pend_cnt += 1,
                    QuorumBranchStatus::Rejected => {}
                }
            }

            if ok_cnt >= required {
                let mut locals = frame.locals.clone();
                let (next_frame, returned_err) =
                    exec_actions_classified(ir, &frame.flow, &cp.on_ok, &mut fields, &mut locals)?;
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{}[{bi}] {} -> {ev_label} => QuorumMet", cp.label, eff.name),
                        Some((cp.label.clone(), "QuorumMet".to_string())),
                        returned_err,
                        MachineState {
                            fields,
                            active_frames: canonical_frames(other_frames, next_frame),
                            applied_idempotent_ops: idemp,
                        },
                    ));
                } else {
                    *clipped = true;
                }
            } else if ok_cnt + pend_cnt < required {
                let mut locals = frame.locals.clone();
                let (actions, tag) = if amb_cnt > 0 {
                    (&cp.on_ambiguous, "Ambiguous")
                } else {
                    (&cp.on_rejected, "QuorumFailed")
                };
                let (next_frame, returned_err) =
                    exec_actions_classified(ir, &frame.flow, actions, &mut fields, &mut locals)?;
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{}[{bi}] {} -> {ev_label} => {tag}", cp.label, eff.name),
                        Some((cp.label.clone(), tag.to_string())),
                        returned_err,
                        MachineState {
                            fields,
                            active_frames: canonical_frames(other_frames, next_frame),
                            applied_idempotent_ops: idemp,
                        },
                    ));
                } else {
                    *clipped = true;
                }
            } else if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                let mut updated = frame.clone();
                updated.quorum_branches = next_branches;
                out.push((
                    format!("@{}[{bi}] {} -> {ev_label}", cp.label, eff.name),
                    None,
                    false,
                    MachineState {
                        fields,
                        active_frames: canonical_frames(other_frames, Some(updated)),
                        applied_idempotent_ops: idemp,
                    },
                ));
            } else {
                *clipped = true;
            }
        }

        // Crash/Cancel after remote applied on a mutating pending branch (durable outbox stays parked)
        if eff.kind == EffectKind::Mutating && !eff.apply.is_empty() {
            let mut fields = state.fields.clone();
            let mut idemp = state.applied_idempotent_ops.clone();
            run_effect_apply_tracked(ir, eff, &branch.args, &mut fields, &mut idemp)?;
            if fields != state.fields || idemp != state.applied_idempotent_ops {
                if !exceeds_u64_bound(&fields, cfg.max_u64_bound) {
                    out.push((
                        format!("@{}[{bi}] {} -> Cancel(applied=true)", cp.label, eff.name),
                        Some((cp.label.clone(), "Cancel(applied=true)".to_string())),
                        true,
                        MachineState {
                            fields,
                            active_frames: canonical_frames(other_frames, Some(frame.clone())),
                            applied_idempotent_ops: idemp,
                        },
                    ));
                } else {
                    *clipped = true;
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn exceeds_u64_bound(fields: &BTreeMap<String, Value>, max_u64: u64) -> bool {
    fields.values().any(|v| value_exceeds_u64(v, max_u64))
}

fn value_exceeds_u64(v: &Value, max_u64: u64) -> bool {
    match v {
        Value::U64(n) => *n > max_u64,
        Value::Some(inner) | Value::Secret(inner) => value_exceeds_u64(inner, max_u64),
        Value::Struct { fields, .. } => fields.values().any(|f| value_exceeds_u64(f, max_u64)),
        Value::Map(m) => m
            .iter()
            .any(|(k, val)| value_exceeds_u64(k, max_u64) || value_exceeds_u64(val, max_u64)),
        _ => false,
    }
}

pub(crate) fn run_effect_apply_tracked(
    ir: &IrModule,
    eff: &crate::ast::EffectDecl,
    args: &[Value],
    fields: &mut BTreeMap<String, Value>,
    applied_idempotent_ops: &mut BTreeSet<(String, Value)>,
) -> Result<(), Diagnostic> {
    if let Some(ref key_name) = eff.idempotent_key
        && let Some(idx) = eff.params.iter().position(|p| &p.name == key_name)
        && let Some(key_val) = args.get(idx)
        && !applied_idempotent_ops.insert((eff.name.clone(), key_val.clone()))
    {
        // Idempotent effect with this key was already applied remotely — skip duplicate side effect!
        return Ok(());
    }
    run_effect_apply(ir, eff, args, fields)
}

fn run_effect_apply(
    ir: &IrModule,
    eff: &crate::ast::EffectDecl,
    args: &[Value],
    fields: &mut BTreeMap<String, Value>,
) -> Result<(), Diagnostic> {
    if eff.apply.is_empty() {
        return Ok(());
    }
    let mut locals = BTreeMap::new();
    for (p, v) in eff.params.iter().zip(args.iter()) {
        locals.insert(p.name.clone(), v.clone());
    }
    exec_raw_stmts(ir, &eff.apply, fields, &mut locals)
}

fn exec_raw_stmts(
    ir: &IrModule,
    stmts: &[Stmt],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
) -> Result<(), Diagnostic> {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, expr, .. } => {
                let v = eval_expr(expr, ir, fields, locals, None)?;
                locals.insert(name.clone(), v);
            }
            Stmt::Assign { field, expr, .. } => {
                let expected = ir.fields.iter().find(|f| f.name == *field).map(|f| &f.ty);
                let v = eval_expr(expr, ir, fields, locals, expected)?;
                fields.insert(field.clone(), v);
            }
            Stmt::SetInsert { field, expr, .. } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    if let TypeExpr::Set(inner) = &f.ty {
                        Some(inner.as_ref())
                    } else {
                        None
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                if let Some(Value::Set(set)) = fields.get_mut(field) {
                    set.insert(v);
                }
            }
            Stmt::MapInsert {
                field, key, value, ..
            } => {
                let (k_ty, v_ty) = ir
                    .fields
                    .iter()
                    .find(|f| f.name == *field)
                    .and_then(|f| {
                        if let TypeExpr::Map(k, v) = &f.ty {
                            Some((Some(k.as_ref()), Some(v.as_ref())))
                        } else {
                            None
                        }
                    })
                    .unwrap_or((None, None));
                let kv = eval_expr(key, ir, fields, locals, k_ty)?;
                let vv = eval_expr(value, ir, fields, locals, v_ty)?;
                if let Some(Value::Map(map)) = fields.get_mut(field) {
                    map.insert(kv, vv);
                }
            }
            Stmt::SetRemove { field, expr, .. } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    match &f.ty {
                        TypeExpr::Set(inner) => Some(inner.as_ref()),
                        TypeExpr::Map(k, _) => Some(k.as_ref()),
                        _ => None,
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                match fields.get_mut(field) {
                    Some(Value::Set(set)) => {
                        set.remove(&v);
                    }
                    Some(Value::Map(map)) => {
                        map.remove(&v);
                    }
                    _ => {}
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let c = eval_expr(cond, ir, fields, locals, Some(&TypeExpr::Bool))?;
                if c == Value::Bool(true) {
                    exec_raw_stmts(ir, then_body, fields, locals)?;
                } else {
                    exec_raw_stmts(ir, else_body, fields, locals)?;
                }
            }
            Stmt::For { .. } | Stmt::Perform { .. } | Stmt::Quorum { .. } | Stmt::Return { .. } => {}
        }
    }
    Ok(())
}

enum ExecControl {
    Continue,
    Returned(Value),
    ReturnedErr,
    Parked(ActiveFrame),
}

pub(crate) fn exec_actions(
    ir: &IrModule,
    flow_name: &str,
    actions: &[IrAction],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
) -> Result<Option<ActiveFrame>, Diagnostic> {
    Ok(exec_actions_classified(ir, flow_name, actions, fields, locals)?.0)
}

fn exec_actions_classified(
    ir: &IrModule,
    flow_name: &str,
    actions: &[IrAction],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
) -> Result<(Option<ActiveFrame>, bool), Diagnostic> {
    match exec_actions_inner(ir, flow_name, actions, fields, locals)? {
        ExecControl::Parked(frame) => Ok((Some(frame), false)),
        ExecControl::ReturnedErr => Ok((None, true)),
        ExecControl::Continue | ExecControl::Returned(_) => Ok((None, false)),
    }
}

/// Invoke a specific flow with concrete evaluated arguments on `state`.
/// Returns `Ok(None)` if `requires` evaluates to `false` or the resulting state exceeds `max_u64_bound`.
pub(crate) fn invoke_flow_with_args(
    ir: &IrModule,
    state: &MachineState,
    flow_name: &str,
    args: &[Value],
    max_u64_bound: u64,
) -> Result<Option<MachineState>, Diagnostic> {
    Ok(invoke_flow_returning(ir, state, flow_name, args, max_u64_bound)?.map(|(s, _)| s))
}

/// Invoke a specific flow with concrete arguments and capture its synchronous `ReturnOk(expr)` value
/// when the flow finishes immediately without parking at a checkpoint (used by `compose.rs`).
pub(crate) fn invoke_flow_returning(
    ir: &IrModule,
    state: &MachineState,
    flow_name: &str,
    args: &[Value],
    max_u64_bound: u64,
) -> Result<Option<(MachineState, Value)>, Diagnostic> {
    let Some(flow) = ir.flows.iter().find(|f| f.name == flow_name) else {
        return Err(Diagnostic::new(
            None,
            "E_UNKNOWN_FLOW",
            format!("unknown flow '{flow_name}'"),
        ));
    };
    let mut locals = BTreeMap::new();
    for (p, v) in flow.params.iter().zip(args.iter()) {
        locals.insert(p.name.clone(), v.clone());
    }
    if let Some(req) = &flow.requires {
        let ok = eval_expr(req, ir, &state.fields, &locals, Some(&TypeExpr::Bool))?;
        if ok != Value::Bool(true) {
            return Ok(None);
        }
    }
    let mut fields = state.fields.clone();
    let ctrl = exec_actions_inner(ir, &flow.name, &flow.start, &mut fields, &mut locals)?;
    if exceeds_u64_bound(&fields, max_u64_bound) {
        return Ok(None);
    }
    let (next_frame, ret_val) = match ctrl {
        ExecControl::Parked(frame) => (Some(frame), Value::Unit),
        ExecControl::Continue | ExecControl::ReturnedErr => (None, Value::Unit),
        ExecControl::Returned(v) => (None, v),
    };
    Ok(Some((
        MachineState {
            fields,
            active_frames: canonical_frames(&state.active_frames, next_frame),
            applied_idempotent_ops: state.applied_idempotent_ops.clone(),
        },
        ret_val,
    )))
}

fn exec_actions_inner(
    ir: &IrModule,
    flow_name: &str,
    actions: &[IrAction],
    fields: &mut BTreeMap<String, Value>,
    locals: &mut BTreeMap<String, Value>,
) -> Result<ExecControl, Diagnostic> {
    for action in actions {
        match action {
            IrAction::Let { name, expr } => {
                let v = eval_expr(expr, ir, fields, locals, None)?;
                locals.insert(name.clone(), v);
            }
            IrAction::Assign { field, expr } => {
                let expected = ir.fields.iter().find(|f| f.name == *field).map(|f| &f.ty);
                let v = eval_expr(expr, ir, fields, locals, expected)?;
                fields.insert(field.clone(), v);
            }
            IrAction::SetInsert { field, expr } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    if let TypeExpr::Set(inner) = &f.ty {
                        Some(inner.as_ref())
                    } else {
                        None
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                if let Some(Value::Set(set)) = fields.get_mut(field) {
                    set.insert(v);
                }
            }
            IrAction::MapInsert { field, key, value } => {
                let (k_ty, v_ty) = ir
                    .fields
                    .iter()
                    .find(|f| f.name == *field)
                    .and_then(|f| {
                        if let TypeExpr::Map(k, v) = &f.ty {
                            Some((Some(k.as_ref()), Some(v.as_ref())))
                        } else {
                            None
                        }
                    })
                    .unwrap_or((None, None));
                let kv = eval_expr(key, ir, fields, locals, k_ty)?;
                let vv = eval_expr(value, ir, fields, locals, v_ty)?;
                if let Some(Value::Map(map)) = fields.get_mut(field) {
                    map.insert(kv, vv);
                }
            }
            IrAction::SetRemove { field, expr } => {
                let elem_ty = ir.fields.iter().find(|f| f.name == *field).and_then(|f| {
                    match &f.ty {
                        TypeExpr::Set(inner) => Some(inner.as_ref()),
                        TypeExpr::Map(k, _) => Some(k.as_ref()),
                        _ => None,
                    }
                });
                let v = eval_expr(expr, ir, fields, locals, elem_ty)?;
                match fields.get_mut(field) {
                    Some(Value::Set(set)) => {
                        set.remove(&v);
                    }
                    Some(Value::Map(map)) => {
                        map.remove(&v);
                    }
                    _ => {}
                }
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                let c = eval_expr(cond, ir, fields, locals, Some(&TypeExpr::Bool))?;
                let branch = if c == Value::Bool(true) {
                    then_actions
                } else {
                    else_actions
                };
                match exec_actions_inner(ir, flow_name, branch, fields, locals)? {
                    ExecControl::Continue => {}
                    ExecControl::Returned(v) => return Ok(ExecControl::Returned(v)),
                    ExecControl::ReturnedErr => return Ok(ExecControl::ReturnedErr),
                    ExecControl::Parked(frame) => return Ok(ExecControl::Parked(frame)),
                }
            }
            IrAction::ParkAt {
                checkpoint,
                captured_locals,
                effect,
                args,
            } => {
                let eff = ir.effects.get(effect);
                let mut eval_args = Vec::with_capacity(args.len());
                for (i, arg) in args.iter().enumerate() {
                    let expected = eff.and_then(|e| e.params.get(i)).map(|p| &p.ty);
                    eval_args.push(eval_expr(arg, ir, fields, locals, expected)?);
                }
                let mut captured = BTreeMap::new();
                for name in captured_locals {
                    if let Some(v) = locals.get(name) {
                        captured.insert(name.clone(), v.clone());
                    }
                }
                return Ok(ExecControl::Parked(ActiveFrame {
                    flow: flow_name.to_string(),
                    checkpoint: checkpoint.clone(),
                    locals: captured,
                    pending_effect: effect.clone(),
                    pending_args: eval_args,
                    quorum_branches: Vec::new(),
                }));
            }
            IrAction::ParkQuorum {
                checkpoint,
                captured_locals,
                branches,
                ..
            } => {
                let mut q_branches = Vec::with_capacity(branches.len());
                for b in branches {
                    let eff = ir.effects.get(&b.effect);
                    let mut eval_args = Vec::with_capacity(b.args.len());
                    for (i, arg) in b.args.iter().enumerate() {
                        let expected = eff.and_then(|e| e.params.get(i)).map(|p| &p.ty);
                        eval_args.push(eval_expr(arg, ir, fields, locals, expected)?);
                    }
                    q_branches.push(QuorumBranchFrame {
                        effect: b.effect.clone(),
                        args: eval_args,
                        status: QuorumBranchStatus::Pending,
                    });
                }
                let mut captured = BTreeMap::new();
                for name in captured_locals {
                    if let Some(v) = locals.get(name) {
                        captured.insert(name.clone(), v.clone());
                    }
                }
                let first_eff = q_branches
                    .first()
                    .map(|b| b.effect.clone())
                    .unwrap_or_default();
                let first_args = q_branches
                    .first()
                    .map(|b| b.args.clone())
                    .unwrap_or_default();
                return Ok(ExecControl::Parked(ActiveFrame {
                    flow: flow_name.to_string(),
                    checkpoint: checkpoint.clone(),
                    locals: captured,
                    pending_effect: first_eff,
                    pending_args: first_args,
                    quorum_branches: q_branches,
                }));
            }
            IrAction::ReturnOk(Some(expr)) => {
                let v = eval_expr(expr, ir, fields, locals, None)?;
                return Ok(ExecControl::Returned(v));
            }
            IrAction::ReturnOk(None) => {
                return Ok(ExecControl::Returned(Value::Unit));
            }
            IrAction::ReturnErr(_) => {
                return Ok(ExecControl::ReturnedErr);
            }
        }
    }
    Ok(ExecControl::Continue)
}

fn sample_effect_return(
    ir: &IrModule,
    eff: &crate::ast::EffectDecl,
    args: &[Value],
    cfg: &CheckConfig,
) -> Vec<Value> {
    match &eff.ret {
        TypeExpr::Unit => vec![Value::Unit],
        TypeExpr::Bool => {
            if let Some(Value::Bool(b)) = args.first() {
                vec![Value::Bool(*b)]
            } else {
                vec![Value::Bool(true), Value::Bool(false)]
            }
        }
        TypeExpr::String => vec![Value::Str("ok".to_string())],
        TypeExpr::U64 => {
            // If the effect's first argument is u64 (e.g., bump_fence(fence + 1) -> u64
            // or read_epoch(current_epoch) -> u64), return that exact value for fresh Ok.
            if let Some(Value::U64(n)) = args.first() {
                vec![Value::U64((*n).min(cfg.max_u64_bound))]
            } else {
                vec![Value::U64(1)]
            }
        }
        TypeExpr::Named(ename) => {
            if let Some(v @ Value::Enum { enum_name, .. }) = args.first()
                && enum_name == ename
            {
                return vec![v.clone()];
            }
            if let Some(variants) = ir.enums.get(ename) {
                variants
                    .iter()
                    .map(|v| Value::Enum {
                        enum_name: ename.clone(),
                        variant: v.clone(),
                    })
                    .collect()
            } else if ir.opaques.contains(ename) {
                vec![Value::Opaque(ename.clone())]
            } else {
                vec![default_value_for_type(ir, &eff.ret)]
            }
        }
        TypeExpr::Option(_) => {
            if let Some(v @ (Value::None | Value::Some(_))) = args.first() {
                vec![v.clone()]
            } else {
                vec![Value::None]
            }
        }
        TypeExpr::Secret(inner) => vec![Value::Secret(Box::new(default_value_for_type(ir, inner)))],
        TypeExpr::Set(_) => vec![Value::Set(BTreeSet::new())],
        TypeExpr::Map(_, _) => vec![Value::Map(BTreeMap::new())],
    }
}

fn default_value_for_type(ir: &IrModule, ty: &TypeExpr) -> Value {
    match ty {
        TypeExpr::Bool => Value::Bool(false),
        TypeExpr::U64 => Value::U64(1),
        TypeExpr::String => Value::Str("s1".to_string()),
        TypeExpr::Unit => Value::Unit,
        TypeExpr::Option(_) => Value::None,
        TypeExpr::Secret(inner) => Value::Secret(Box::new(default_value_for_type(ir, inner))),
        TypeExpr::Set(_) => Value::Set(BTreeSet::new()),
        TypeExpr::Map(_, _) => Value::Map(BTreeMap::new()),
        TypeExpr::Named(name) => {
            if let Some(vs) = ir.enums.get(name)
                && let Some(v0) = vs.first()
            {
                Value::Enum {
                    enum_name: name.clone(),
                    variant: v0.clone(),
                }
            } else if let Some(sfields) = ir.structs.get(name) {
                let mut fields = BTreeMap::new();
                for f in sfields {
                    fields.insert(f.name.clone(), default_value_for_type(ir, &f.ty));
                }
                Value::Struct {
                    struct_name: name.clone(),
                    fields,
                }
            } else if ir.opaques.contains(name) {
                Value::Opaque(name.clone())
            } else {
                Value::Unit
            }
        }
    }
}

/// Adversarial stale values returned by a `readonly stale_allowed` effect
/// (modeling Informer caches, read replicas, or lagging local views).
fn sample_stale_returns(
    ir: &IrModule,
    eff: &crate::ast::EffectDecl,
    fresh_values: &[Value],
    cfg: &CheckConfig,
) -> Vec<Value> {
    let domain: Vec<Value> = match &eff.ret {
        TypeExpr::Bool => vec![Value::Bool(false), Value::Bool(true)],
        TypeExpr::U64 => (0..=cfg.max_u64_bound).map(Value::U64).collect(),
        TypeExpr::Named(ename) => ir
            .enums
            .get(ename)
            .map(|vs| {
                vs.iter()
                    .map(|v| Value::Enum {
                        enum_name: ename.clone(),
                        variant: v.clone(),
                    })
                    .collect()
            })
            .unwrap_or_default(),
        TypeExpr::Option(inner) => {
            let mut vals = vec![Value::None];
            match inner.as_ref() {
                TypeExpr::Bool => {
                    vals.push(Value::Some(Box::new(Value::Bool(false))));
                    vals.push(Value::Some(Box::new(Value::Bool(true))));
                }
                TypeExpr::U64 => {
                    for n in 0..=cfg.max_u64_bound {
                        vals.push(Value::Some(Box::new(Value::U64(n))));
                    }
                }
                TypeExpr::Named(ename) => {
                    if let Some(vs) = ir.enums.get(ename) {
                        for v in vs {
                            vals.push(Value::Some(Box::new(Value::Enum {
                                enum_name: ename.clone(),
                                variant: v.clone(),
                            })));
                        }
                    } else if ir.opaques.contains(ename) {
                        vals.push(Value::Some(Box::new(Value::Opaque(ename.clone()))));
                    }
                }
                _ => {}
            }
            vals
        }
        _ => Vec::new(),
    };
    domain
        .into_iter()
        .filter(|v| !fresh_values.contains(v))
        .collect()
}

fn enumerate_params(ir: &IrModule, params: &[crate::ast::Param]) -> Vec<Vec<Value>> {
    let mut acc = vec![Vec::new()];
    for p in params {
        let domain = match &p.ty {
            TypeExpr::Bool => vec![Value::Bool(false), Value::Bool(true)],
            TypeExpr::U64 => vec![Value::U64(1), Value::U64(2)],
            TypeExpr::String => vec![Value::Str("s1".to_string())],
            TypeExpr::Unit => vec![Value::Unit],
            TypeExpr::Named(ename) => {
                if let Some(vs) = ir.enums.get(ename) {
                    vs.iter()
                        .map(|v| Value::Enum {
                            enum_name: ename.clone(),
                            variant: v.clone(),
                        })
                        .collect()
                } else {
                    vec![default_value_for_type(ir, &p.ty)]
                }
            }
            TypeExpr::Option(_) => vec![Value::None],
            TypeExpr::Secret(inner) => {
                vec![Value::Secret(Box::new(default_value_for_type(ir, inner)))]
            }
            TypeExpr::Set(_) => vec![Value::Set(BTreeSet::new())],
            TypeExpr::Map(_, _) => vec![Value::Map(BTreeMap::new())],
        };
        let mut next_acc = Vec::new();
        for prefix in &acc {
            for v in &domain {
                let mut row = prefix.clone();
                row.push(v.clone());
                next_acc.push(row);
            }
        }
        acc = next_acc;
    }
    acc
}

pub fn eval_expr(
    expr: &Expr,
    ir: &IrModule,
    fields: &BTreeMap<String, Value>,
    locals: &BTreeMap<String, Value>,
    expected: Option<&TypeExpr>,
) -> Result<Value, Diagnostic> {
    match expr {
        Expr::Bool(b) => Ok(Value::Bool(*b)),
        Expr::U64(n) => Ok(Value::U64(*n)),
        Expr::Str(s) => Ok(Value::Str(s.clone())),
        Expr::Unit => Ok(Value::Unit),
        Expr::None => Ok(Value::None),
        Expr::Some(inner) => {
            let exp_inner = match expected {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            Ok(Value::Some(Box::new(eval_expr(
                inner, ir, fields, locals, exp_inner,
            )?)))
        }
        Expr::Secret(inner) => {
            let exp_inner = match expected {
                Some(TypeExpr::Secret(t)) => Some(t.as_ref()),
                _ => None,
            };
            Ok(Value::Secret(Box::new(eval_expr(
                inner, ir, fields, locals, exp_inner,
            )?)))
        }
        Expr::Opaque(opt_name) => {
            let name = match opt_name {
                Some(n) => n.clone(),
                None => match expected {
                    Some(TypeExpr::Named(n)) if ir.opaques.contains(n) => n.clone(),
                    _ => "Opaque".to_string(),
                },
            };
            Ok(Value::Opaque(name))
        }
        Expr::SetLit(elems) => {
            if elems.is_empty() && matches!(expected, Some(TypeExpr::Map(_, _))) {
                return Ok(Value::Map(BTreeMap::new()));
            }
            let exp_elem = match expected {
                Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                _ => None,
            };
            let mut set = BTreeSet::new();
            for e in elems {
                set.insert(eval_expr(e, ir, fields, locals, exp_elem)?);
            }
            Ok(Value::Set(set))
        }
        Expr::MapLit(entries) => {
            let (exp_k, exp_v) = match expected {
                Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                _ => (None, None),
            };
            let mut map = BTreeMap::new();
            for (k, v) in entries {
                let kv = eval_expr(k, ir, fields, locals, exp_k)?;
                let vv = eval_expr(v, ir, fields, locals, exp_v)?;
                map.insert(kv, vv);
            }
            Ok(Value::Map(map))
        }
        Expr::StructLit {
            struct_name,
            fields: lit_fields,
        } => {
            let decl = ir.structs.get(struct_name);
            let mut out_fields = BTreeMap::new();
            for (fname, fexpr) in lit_fields {
                let fty = decl
                    .and_then(|ds| ds.iter().find(|p| p.name == *fname))
                    .map(|p| &p.ty);
                let val = eval_expr(fexpr, ir, fields, locals, fty)?;
                out_fields.insert(fname.clone(), val);
            }
            Ok(Value::Struct {
                struct_name: struct_name.clone(),
                fields: out_fields,
            })
        }
        Expr::FieldAccess { receiver, field } => {
            let recv = eval_expr(receiver, ir, fields, locals, None)?;
            match recv {
                Value::Struct {
                    struct_name,
                    fields: sfields,
                } => sfields.get(field).cloned().ok_or_else(|| {
                    Diagnostic::new(
                        None,
                        "E_EVAL_FIELD",
                        format!("struct '{struct_name}' has no field '{field}'"),
                    )
                }),
                other => Err(Diagnostic::new(
                    None,
                    "E_EVAL_FIELD",
                    format!("cannot access field '.{field}' on {other}"),
                )),
            }
        }
        Expr::FnCall { name, args } => {
            let Some(fdecl) = ir.functions.get(name) else {
                return Err(Diagnostic::new(
                    None,
                    "E_EVAL_FN",
                    format!("unknown pure function '{name}'"),
                ));
            };
            let mut fn_locals = BTreeMap::new();
            for (p, a) in fdecl.params.iter().zip(args.iter()) {
                let val = eval_expr(a, ir, fields, locals, Some(&p.ty))?;
                fn_locals.insert(p.name.clone(), val);
            }
            let empty_fields = BTreeMap::new();
            eval_expr(&fdecl.body, ir, &empty_fields, &fn_locals, Some(&fdecl.ret))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let c = eval_expr(cond, ir, fields, locals, Some(&TypeExpr::Bool))?;
            if c == Value::Bool(true) {
                eval_expr(then_expr, ir, fields, locals, expected)
            } else {
                eval_expr(else_expr, ir, fields, locals, expected)
            }
        }
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => {
            let elements: Vec<Value> = match domain {
                QuantifierDomain::EnumType(ename) => ir
                    .enums
                    .get(ename)
                    .map(|vs| {
                        vs.iter()
                            .map(|v| Value::Enum {
                                enum_name: ename.clone(),
                                variant: v.clone(),
                            })
                            .collect()
                    })
                    .unwrap_or_default(),
                QuantifierDomain::Expr(dom_expr) => {
                    match eval_expr(dom_expr, ir, fields, locals, None)? {
                        Value::Set(s) => s.into_iter().collect(),
                        Value::Map(m) => m.into_keys().collect(),
                        other => {
                            return Err(Diagnostic::new(
                                None,
                                "E_EVAL_QUANT",
                                format!("cannot quantify over {other}"),
                            ));
                        }
                    }
                }
            };
            let mut q_locals = locals.clone();
            match kind {
                QuantifierKind::ForAll => {
                    for elem in elements {
                        q_locals.insert(var.clone(), elem);
                        if eval_expr(body, ir, fields, &q_locals, Some(&TypeExpr::Bool))?
                            != Value::Bool(true)
                        {
                            return Ok(Value::Bool(false));
                        }
                    }
                    Ok(Value::Bool(true))
                }
                QuantifierKind::Exists => {
                    for elem in elements {
                        q_locals.insert(var.clone(), elem);
                        if eval_expr(body, ir, fields, &q_locals, Some(&TypeExpr::Bool))?
                            == Value::Bool(true)
                        {
                            return Ok(Value::Bool(true));
                        }
                    }
                    Ok(Value::Bool(false))
                }
            }
        }
        Expr::Ident(name) => {
            if let Some(v) = locals.get(name) {
                return Ok(v.clone());
            }
            if let Some(v) = fields.get(name) {
                return Ok(v.clone());
            }
            if let Some(TypeExpr::Named(ename)) = expected
                && let Some(vs) = ir.enums.get(ename)
                && vs.iter().any(|v| v == name)
            {
                return Ok(Value::Enum {
                    enum_name: ename.clone(),
                    variant: name.clone(),
                });
            }
            // Fallback: unique enum variant lookup
            let mut matches = Vec::new();
            for (ename, vs) in &ir.enums {
                if vs.iter().any(|v| v == name) {
                    matches.push(ename.clone());
                }
            }
            if matches.len() == 1 {
                return Ok(Value::Enum {
                    enum_name: matches[0].clone(),
                    variant: name.clone(),
                });
            }
            Err(Diagnostic::new(
                None,
                "E_EVAL_IDENT",
                format!("cannot evaluate identifier '{name}'"),
            ))
        }
        Expr::EnumVariant { enum_name, variant } => Ok(Value::Enum {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
        }),
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => match eval_expr(expr, ir, fields, locals, Some(&TypeExpr::Bool))? {
            Value::Bool(b) => Ok(Value::Bool(!b)),
            other => Err(Diagnostic::new(
                None,
                "E_EVAL_UNARY",
                format!("expected bool for '!', got {other}"),
            )),
        },
        Expr::Binary { op, left, right } => match op {
            BinOp::And => {
                let l = eval_expr(left, ir, fields, locals, Some(&TypeExpr::Bool))?;
                if l == Value::Bool(false) {
                    return Ok(Value::Bool(false));
                }
                let r = eval_expr(right, ir, fields, locals, Some(&TypeExpr::Bool))?;
                Ok(Value::Bool(r == Value::Bool(true)))
            }
            BinOp::Or => {
                let l = eval_expr(left, ir, fields, locals, Some(&TypeExpr::Bool))?;
                if l == Value::Bool(true) {
                    return Ok(Value::Bool(true));
                }
                let r = eval_expr(right, ir, fields, locals, Some(&TypeExpr::Bool))?;
                Ok(Value::Bool(r == Value::Bool(true)))
            }
            BinOp::Implies => {
                let l = eval_expr(left, ir, fields, locals, Some(&TypeExpr::Bool))?;
                if l == Value::Bool(false) {
                    return Ok(Value::Bool(true));
                }
                let r = eval_expr(right, ir, fields, locals, Some(&TypeExpr::Bool))?;
                Ok(Value::Bool(r == Value::Bool(true)))
            }
            BinOp::Eq => {
                let l = eval_expr(left, ir, fields, locals, None)?;
                let l_ty = value_type(&l);
                let r = eval_expr(right, ir, fields, locals, l_ty.as_ref())?;
                Ok(Value::Bool(l == r))
            }
            BinOp::Ne => {
                let l = eval_expr(left, ir, fields, locals, None)?;
                let l_ty = value_type(&l);
                let r = eval_expr(right, ir, fields, locals, l_ty.as_ref())?;
                Ok(Value::Bool(l != r))
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Add | BinOp::Sub => {
                let l = eval_expr(left, ir, fields, locals, Some(&TypeExpr::U64))?;
                let r = eval_expr(right, ir, fields, locals, Some(&TypeExpr::U64))?;
                match (l, r) {
                    (Value::U64(a), Value::U64(b)) => match op {
                        BinOp::Lt => Ok(Value::Bool(a < b)),
                        BinOp::Le => Ok(Value::Bool(a <= b)),
                        BinOp::Gt => Ok(Value::Bool(a > b)),
                        BinOp::Ge => Ok(Value::Bool(a >= b)),
                        BinOp::Add => Ok(Value::U64(a.saturating_add(b))),
                        BinOp::Sub => Ok(Value::U64(a.saturating_sub(b))),
                        _ => unreachable!(),
                    },
                    (a, b) => Err(Diagnostic::new(
                        None,
                        "E_EVAL_NUM",
                        format!("expected u64 operands, got {a} and {b}"),
                    )),
                }
            }
        },
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let recv = eval_expr(receiver, ir, fields, locals, None)?;
            match (recv, method.as_str()) {
                (Value::Set(set), "len") => Ok(Value::U64(set.len() as u64)),
                (Value::Map(map), "len") => Ok(Value::U64(map.len() as u64)),
                (Value::Set(set), "contains") => {
                    let elem_ty = set.iter().next().and_then(value_type);
                    let target = eval_expr(&args[0], ir, fields, locals, elem_ty.as_ref())?;
                    Ok(Value::Bool(set.contains(&target)))
                }
                (Value::Map(map), "contains_key") => {
                    let key_ty = map.keys().next().and_then(value_type);
                    let target = eval_expr(&args[0], ir, fields, locals, key_ty.as_ref())?;
                    Ok(Value::Bool(map.contains_key(&target)))
                }
                (Value::Map(map), "get") => {
                    let key_ty = map.keys().next().and_then(value_type);
                    let target = eval_expr(&args[0], ir, fields, locals, key_ty.as_ref())?;
                    Ok(match map.get(&target) {
                        Some(v) => Value::Some(Box::new(v.clone())),
                        None => Value::None,
                    })
                }
                (other, m) => Err(Diagnostic::new(
                    None,
                    "E_EVAL_METHOD",
                    format!("cannot invoke '.{m}()' on {other}"),
                )),
            }
        }
    }
}

fn value_type(v: &Value) -> Option<TypeExpr> {
    match v {
        Value::Bool(_) => Some(TypeExpr::Bool),
        Value::U64(_) => Some(TypeExpr::U64),
        Value::Str(_) => Some(TypeExpr::String),
        Value::Unit => Some(TypeExpr::Unit),
        Value::Enum { enum_name, .. } => Some(TypeExpr::Named(enum_name.clone())),
        Value::Struct { struct_name, .. } => Some(TypeExpr::Named(struct_name.clone())),
        Value::Opaque(name) => Some(TypeExpr::Named(name.clone())),
        Value::Secret(inner) => value_type(inner).map(|t| TypeExpr::Secret(Box::new(t))),
        _ => None,
    }
}
