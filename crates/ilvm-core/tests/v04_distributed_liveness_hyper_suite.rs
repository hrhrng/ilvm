//! ILVM v0.4 Verification Suite (`INV-ILVM-27..32`):
//! - Weak (`WF`) / Strong (`SF`, Anvil ESR) / Unfair (`None`) Liveness + Swarm DST (`INV-ILVM-27`)
//! - Distributed `cluster` Model Checker + Exact $S_N$ Symmetry Reduction + Raft §5.2 Crash Split-Brain (`INV-ILVM-28`)
//! - Cross-Service Assume-Guarantee Composition & Precondition Checks (`INV-ILVM-29`)
//! - Dual-Trace Hyperproperties: Non-Interference, Crash Transparency, Core Equivalence (`INV-ILVM-30`)
//! - Invariant Gap Radar & Daikon-on-BFS Happy-vs-Fault Contract Mining (`INV-ILVM-31`)
//! - v0.4 Exit Criteria: MinIO EC Quorum+Heal & Ray Plasma `#![no_std]` 0-alloc + Independent Brute-Force Cross-Verifier Oracle + TLA+ Emission (`INV-ILVM-32`)

use std::process::Command;

use ilvm_core::ast::FairnessMode;
use ilvm_core::checker::{
    CheckConfig, build_initial_state, check_all_invariants, check_module, counterexample_to_jsonl,
};
use ilvm_core::compose::{
    CallerSide, CompositionConfig, EffectLink, JointInvariantSpec, check_composition,
};
use ilvm_core::distributed::{ClusterCheckConfig, NetFaultConfig};
use ilvm_core::emit::rust::{RustEmitOptions, emit_rust_with_options};
use ilvm_core::emit::test_harness::HarnessLang;
use ilvm_core::emit::tla::{emit_tla, emit_tla_cfg};
use ilvm_core::emit::tla_cluster::emit_tla_cluster;
use ilvm_core::emit::{Target, emit_target};
use ilvm_core::hyper::{
    HyperConfig, check_crash_transparency, check_non_interference, check_refinement_equivalence,
};
use ilvm_core::invariant_gap::{InvariantGapConfig, SuggestionKind, analyze_invariant_gaps};
use ilvm_core::{
    check_cluster_source, check_source, compile_source, mutate_source, test_harness_from_source,
    validate_trace_from_source,
};

const MINIO_EC_SRC: &str = include_str!("../../../examples/minio_ec_quorum_heal.ilvm");
const RAY_PLASMA_SRC: &str = include_str!("../../../examples/ray_plasma_lifecycle.ilvm");
const DIST_RAFT_SRC: &str = include_str!("../../../examples/distributed_leader_lease.ilvm");
const SANDBOX_OK_SRC: &str = include_str!("../../../examples/sandbox_migrate_v1.ilvm");
const SANDBOX_BUGGY_SRC: &str = include_str!("../../../examples/sandbox_migrate_v1_buggy.ilvm");
const LIVENESS_RETRY_OK_SRC: &str = include_str!("../../../examples/liveness_retry_ok.ilvm");
const LIVENESS_LIVELOCK_SRC: &str = include_str!("../../../examples/liveness_livelock_buggy.ilvm");

#[test]
fn test_v04_wf_vs_sf_vs_unfair_liveness_separation_and_anvil_esr() {
    // Case 1: Continuous-enablement spin loop (`finish()` is enabled at EVERY state of the spin cycle)
    //   None (Unfair) -> FAIL (starvation)
    //   Weak (WF)     -> PASS (continuously enabled `finish` cannot be neglected forever)
    //   Strong (SF)   -> PASS
    let continuous_spec = r#"
module cont_enable version 1
type Phase = enum { Idle, Done }
state S {
  phase: Phase = Idle,
}
effects { readonly noop() -> (); }
eventually LIVE_FINISH "Must eventually reach Done" {
  phase == Done
}
flow spin() requires phase == Idle {
  phase = Idle;
}
flow finish() requires phase == Idle {
  phase = Done;
}
"#;
    let (_, r_none) = check_source(
        continuous_spec,
        &CheckConfig {
            fairness: FairnessMode::None,
            ..CheckConfig::default()
        },
    )
    .expect("check none");
    assert_eq!(
        r_none.liveness_violation.as_ref().map(|v| v.kind.as_str()),
        Some("LIVENESS_UNFAIR_CYCLE"),
        "unfair scheduler must allow starving `finish()` via `spin()`"
    );

    let (_, r_wf) = check_source(
        continuous_spec,
        &CheckConfig {
            fairness: FairnessMode::Weak,
            ..CheckConfig::default()
        },
    )
    .expect("check wf");
    assert!(
        r_wf.is_ok(),
        "Weak Fairness must pass continuous-enablement progress: {:?}",
        r_wf.liveness_violation
    );

    let (_, r_sf) = check_source(
        continuous_spec,
        &CheckConfig {
            fairness: FairnessMode::Strong,
            ..CheckConfig::default()
        },
    )
    .expect("check sf");
    assert!(r_sf.is_ok(), "Strong Fairness must pass continuous-enablement progress");

    // Case 2: Intermittent-enablement Anvil (OSDI 2024) ESR loop:
    //   `toggle()` flips `net_up: false <-> true`; `heal()` requires `net_up == true`.
    //   `heal()` is enabled infinitely often (at `net_up == true`), NOT continuously!
    //   None -> FAIL, Weak (WF) -> FAIL (`LIVENESS_WF_VIOLATION`), Strong (SF) -> PASS!
    let intermittent_spec = r#"
module anvil_esr_intermittent version 1
state S {
  net_up: bool = false,
  done: bool = false,
}
effects { readonly noop() -> (); }
eventually LIVE_ESR "Controller eventually reconciles when network is infinitely often up" {
  done == true
}
flow toggle() requires done == false {
  if net_up == false {
    net_up = true;
  } else {
    net_up = false;
  }
}
flow heal() requires net_up == true && done == false {
  done = true;
}
"#;
    let (_, i_wf) = check_source(
        intermittent_spec,
        &CheckConfig {
            fairness: FairnessMode::Weak,
            ..CheckConfig::default()
        },
    )
    .expect("intermittent wf");
    assert_eq!(
        i_wf.liveness_violation.as_ref().map(|v| v.kind.as_str()),
        Some("LIVENESS_WF_VIOLATION"),
        "Weak Fairness must catch intermittent-enablement starvation"
    );

    let (_, i_sf) = check_source(
        intermittent_spec,
        &CheckConfig {
            fairness: FairnessMode::Strong,
            ..CheckConfig::default()
        },
    )
    .expect("intermittent sf");
    assert!(
        i_sf.is_ok(),
        "Strong Fairness (Anvil ESR) must pass intermittent-enablement convergence: {:?}",
        i_sf.liveness_violation
    );

    // Inline per-property `weak_fair` syntax must override default Strong config
    let inline_wf = intermittent_spec.replace("eventually LIVE_ESR", "eventually weak_fair LIVE_ESR");
    let (_, inline_rep) = check_source(&inline_wf, &CheckConfig::default()).expect("inline wf");
    assert_eq!(
        inline_rep.liveness_violation.as_ref().map(|v| v.kind.as_str()),
        Some("LIVENESS_WF_VIOLATION")
    );

    // Case 3: Retry loop (`liveness_retry_ok.ilvm`): fails WF (adversary can reject every attempt), passes SF
    let (_, retry_wf) = check_source(
        LIVENESS_RETRY_OK_SRC,
        &CheckConfig {
            fairness: FairnessMode::Weak,
            ..CheckConfig::default()
        },
    )
    .expect("retry wf");
    assert!(
        retry_wf.liveness_violation.is_some(),
        "retry loop must fail WF alone since Ok is not continuously enabled"
    );
    let (_, retry_sf) = check_source(LIVENESS_RETRY_OK_SRC, &CheckConfig::default()).expect("retry sf");
    assert!(retry_sf.is_ok(), "retry loop must pass SF");

    // Case 4: Adversarial-only escape trap — relying on `Rejected` to escape while `Ok` loops forever MUST fail SF!
    let fault_dependent_spec = r#"
module fault_dependent_escape version 1
type Phase = enum { Loop, Done }
state S { phase: Phase = Loop }
effects { readonly ping() -> (); }
eventually LIVE_DONE "Cannot depend on network errors to converge" {
  phase == Done
}
flow step() requires phase == Loop {
  @p perform ping() on {
    Rejected => { phase = Done; return Err("only_error_finishes"); }
    Ambiguous => { return Err("retry"); }
  };
  phase = Loop;
}
"#;
    let (_, fd_rep) =
        check_source(fault_dependent_spec, &CheckConfig::default()).expect("fault dependent");
    assert_eq!(
        fd_rep.liveness_violation.as_ref().map(|v| v.kind.as_str()),
        Some("LIVENESS_SF_VIOLATION"),
        "escaping only via adversarial Rejected must fail even under Strong Fairness"
    );

    // Case 5: True inescapable livelock (`liveness_livelock_buggy.ilvm`) fails ALL modes
    for mode in [FairnessMode::None, FairnessMode::Weak, FairnessMode::Strong] {
        let (_, rep) = check_source(
            LIVENESS_LIVELOCK_SRC,
            &CheckConfig {
                fairness: mode,
                ..CheckConfig::default()
            },
        )
        .expect("livelock check");
        assert_eq!(
            rep.liveness_violation.as_ref().map(|v| v.kind.as_str()),
            Some("LIVENESS_LIVELOCK"),
            "inescapable livelock must fail under {mode}"
        );
    }
}

#[test]
fn test_v04_swarm_dst_reproducibility_and_100k_step_benchmarks() {
    let deep_bug = r#"
module swarm_deep_bug version 1
state Counter {
  n: u64 = 0,
  boom: bool = false,
}
effects { readonly ping() -> (); }
invariant INV_NO_BOOM "must never reach boom" { boom == false }
flow noise_a() requires n < 6 { n = n; }
flow noise_b() requires n < 6 { n = n; }
flow advance() requires n < 5 {
  if n == 4 {
    boom = true;
  } else {
    n = n + 1;
  }
}
"#;
    let cfg = CheckConfig {
        max_states: 2, // force early BFS truncation so Swarm DST must discover it
        max_u64_bound: 8,
        dst_seed: Some(0x5a17_c0de_2026),
        dst_trials: 64,
        dst_max_steps: 24,
        dst_swarm: true,
        ..CheckConfig::default()
    };
    let (_, r1) = check_source(deep_bug, &cfg).expect("swarm run 1");
    let (_, r2) = check_source(deep_bug, &cfg).expect("swarm run 2");
    assert!(r1.truncated);
    let c1 = r1.violation.expect("Swarm DST must catch deep bug beyond BFS truncation");
    let c2 = r2.violation.expect("Swarm DST run 2 must catch same bug");
    assert_eq!(c1.invariant_id, "INV_NO_BOOM");
    assert!(c1.trace[0].event.contains("Swarm DST"));
    assert_eq!(c1.trace, c2.trace, "Swarm DST must be 100% seed-reproducible");

    // 100,000+ step Swarm DST on MinIO EC Quorum + Heal benchmark
    let minio_cfg = CheckConfig {
        dst_seed: Some(42),
        dst_swarm: true,
        dst_trials: 7_000,
        dst_max_steps: 100,
        ..CheckConfig::default()
    };
    let (_, mrep) = check_source(MINIO_EC_SRC, &minio_cfg).expect("MinIO 100k Swarm DST");
    assert!(mrep.is_ok(), "MinIO EC Quorum+Heal must pass 100k-step Swarm DST");
    assert!(
        mrep.dst_steps >= 100_000,
        "expected >= 100,000 Swarm DST steps on MinIO, got {}",
        mrep.dst_steps
    );

    // 100,000+ step Swarm DST on Ray Plasma lifecycle benchmark
    let plasma_cfg = CheckConfig {
        dst_seed: Some(99),
        dst_swarm: true,
        dst_trials: 4_000,
        dst_max_steps: 100,
        ..CheckConfig::default()
    };
    let (_, prep) = check_source(RAY_PLASMA_SRC, &plasma_cfg).expect("Ray Plasma 100k Swarm DST");
    assert!(prep.is_ok(), "Ray Plasma must pass 100k-step Swarm DST");
    assert!(
        prep.dst_steps >= 100_000,
        "expected >= 100,000 Swarm DST steps on Ray Plasma, got {}",
        prep.dst_steps
    );
}

#[test]
fn test_v04_distributed_cluster_raft_safety_symmetry_and_crash_split_brain() {
    // 1. Exact complete exploration of 3-node Raft election with crash-restart + drop + reorder
    //    Comparing S_3 Node Symmetry Reduction vs Raw unreduced BFS
    let base_faults = NetFaultConfig {
        drop: true,
        duplicate: false,
        reorder: true,
        partition: false,
        crash_restart: true,
        max_in_flight: 6,
        max_dup_count: 2,
    };
    let (_, rep_sym) = check_cluster_source(
        DIST_RAFT_SRC,
        &ClusterCheckConfig {
            faults: base_faults.clone(),
            symmetry_reduction: true,
            max_states: 25_000,
            ..ClusterCheckConfig::default()
        },
    )
    .expect("cluster check sym");
    let (_, rep_nosym) = check_cluster_source(
        DIST_RAFT_SRC,
        &ClusterCheckConfig {
            faults: base_faults.clone(),
            symmetry_reduction: false,
            max_states: 25_000,
            ..ClusterCheckConfig::default()
        },
    )
    .expect("cluster check nosym");

    assert!(rep_sym.is_ok() && !rep_sym.truncated);
    assert!(rep_nosym.is_ok() && !rep_nosym.truncated);
    assert!(
        rep_sym.states_explored * 4 < rep_nosym.states_explored,
        "exact S_3 symmetry must reduce state space >4x: sym={} vs nosym={}",
        rep_sym.states_explored,
        rep_nosym.states_explored
    );

    // 2. Anti-vacuity: classic Raft §5.2 volatile `voted_in_term` bug!
    //    Removing `voted_in_term` from `durable` lets a crashed node forget its vote and vote twice
    //    in term 1 -> split-brain caught under BOTH symmetry=true AND symmetry=false!
    let buggy_volatile_vote = DIST_RAFT_SRC.replace("durable term, voted_in_term;", "durable term;");
    for sym in [true, false] {
        let (_, bad) = check_cluster_source(
            &buggy_volatile_vote,
            &ClusterCheckConfig {
                faults: base_faults.clone(),
                symmetry_reduction: sym,
                max_states: 25_000,
                ..ClusterCheckConfig::default()
            },
        )
        .expect("buggy raft check");
        let cex = bad.violation.unwrap_or_else(|| {
            panic!("volatile voted_in_term MUST trigger split-brain violation (sym={sym})")
        });
        assert_eq!(cex.invariant_id, "INV_ONE_LEADER_T1");
        assert!(
            cex.trace.iter().any(|s| s.event.contains("crash")),
            "counterexample must exercise crash-restart fault: {:?}",
            cex.trace
        );
    }

    // 3. Cluster Liveness (`SF`) under partitions + crash-restart (Anvil/cluster convergence)
    let cluster_live_spec = r#"
module cluster_converge version 1
type Role = enum { Standby, Active }
state Node { role: Role = Standby }
effects { readonly ping() -> (); }
flow activate() requires role == Standby { role = Active; }
cluster 2 {
  eventually LIVE_ANY_ACTIVE "At least one node eventually becomes Active after partition heal / restart" {
    any(role == Active)
  }
}
"#;
    let (_, cl_ok) = check_cluster_source(
        cluster_live_spec,
        &ClusterCheckConfig {
            faults: NetFaultConfig {
                drop: false,
                duplicate: false,
                reorder: false,
                partition: true,
                crash_restart: true,
                max_in_flight: 2,
                max_dup_count: 1,
            },
            symmetry_reduction: true,
            fairness: FairnessMode::Strong,
            ..ClusterCheckConfig::default()
        },
    )
    .expect("cluster liveness ok");
    assert!(cl_ok.is_ok() && !cl_ok.truncated);

    // Anti-vacuity: cluster liveness MUST fail when activation is unreachable
    let cluster_live_dead = cluster_live_spec.replace("requires role == Standby", "requires false");
    let (_, cl_bad) = check_cluster_source(
        &cluster_live_dead,
        &ClusterCheckConfig {
            faults: NetFaultConfig {
                drop: false,
                duplicate: false,
                reorder: false,
                partition: false,
                crash_restart: false,
                max_in_flight: 2,
                max_dup_count: 1,
            },
            ..ClusterCheckConfig::default()
        },
    )
    .expect("cluster liveness dead");
    assert!(cl_bad.liveness_violation.is_some());
}

#[test]
fn test_v04_assume_guarantee_composition_and_ag_precondition_violation() {
    let client_ok = r#"
module client_svc version 1
type Phase = enum { Idle, Locking, Committed }
state Client {
  phase: Phase = Idle,
  has_lock: bool = false,
}
effects {
  mutating rpc_acquire() -> ();
  mutating rpc_write() -> ();
}
flow commit_safe() requires phase == Idle {
  phase = Locking;
  @acq perform rpc_acquire() on {
    Rejected | Ambiguous => { phase = Idle; return Err("acq_fail"); }
  };
  has_lock = true;
  @wr perform rpc_write() on {
    Rejected | Ambiguous => { return Err("wr_fail"); }
  };
  phase = Committed;
}
"#;

    let store_svc = r#"
module store_svc version 1
state Store {
  locked: bool = false,
  persisted: bool = false,
}
effects { readonly noop() -> (); }
flow acquire_lock() requires locked == false {
  locked = true;
}
flow persist_data() requires locked == true {
  persisted = true;
}
"#;

    let ir_a = compile_source(client_ok).expect("compile client");
    let ir_b = compile_source(store_svc).expect("compile store");

    let cfg = CompositionConfig {
        links: vec![
            EffectLink {
                caller: CallerSide::A,
                effect: "rpc_acquire".to_string(),
                callee_flow: "acquire_lock".to_string(),
            },
            EffectLink {
                caller: CallerSide::A,
                effect: "rpc_write".to_string(),
                callee_flow: "persist_data".to_string(),
            },
        ],
        joint_invariants: vec![JointInvariantSpec {
            id: "INV_JOINT_COMMIT_PERSISTED".to_string(),
            description: "Client Committed requires Store persisted and locked".to_string(),
            expr_src: "a.phase == Committed => (b.persisted == true && b.locked == true)".to_string(),
        }],
        strict_assume_guarantee: false,
        ..CompositionConfig::default()
    };

    let rep_ok = check_composition(&ir_a, &ir_b, &cfg).expect("compose safe");
    assert!(
        rep_ok.is_ok(),
        "safe composition must pass: {:?}",
        rep_ok.violation
    );

    // Negative 1: Client skips lock acquisition before calling `rpc_write` -> strict Assume-Guarantee catches `AG_ASSUMPTION_VIOLATED`!
    let client_skips_lock = r#"
module client_buggy version 1
type Phase = enum { Idle, Committed }
state Client { phase: Phase = Idle }
effects { mutating rpc_write() -> (); }
flow commit_unsafe() requires phase == Idle {
  @wr perform rpc_write() on {
    Rejected | Ambiguous => { return Err("wr_fail"); }
  };
  phase = Committed;
}
"#;
    let ir_bad = compile_source(client_skips_lock).expect("compile buggy client");
    let strict_cfg = CompositionConfig {
        links: vec![EffectLink {
            caller: CallerSide::A,
            effect: "rpc_write".to_string(),
            callee_flow: "persist_data".to_string(),
        }],
        strict_assume_guarantee: true,
        ..CompositionConfig::default()
    };
    let rep_ag = check_composition(&ir_bad, &ir_b, &strict_cfg).expect("compose strict ag");
    let cex = rep_ag
        .violation
        .expect("strict Assume-Guarantee MUST catch unsatisfied callee precondition");
    assert_eq!(cex.invariant_id, "AG_ASSUMPTION_VIOLATED");

    // Negative 2: Joint invariant violation (client marks Committed on Ambiguous(applied=false) without Store persisting!)
    let client_amb_bug = client_ok.replace(
        "Rejected | Ambiguous => { return Err(\"wr_fail\"); }",
        "Rejected => { return Err(\"wr_fail\"); } Ambiguous => { phase = Committed; return Ok(); }",
    );
    let ir_amb = compile_source(&client_amb_bug).expect("compile amb client");
    let rep_joint = check_composition(&ir_amb, &ir_b, &cfg).expect("compose joint fail");
    let jcex = rep_joint
        .violation
        .expect("joint invariant MUST catch client Committed without Store persisted");
    assert_eq!(jcex.invariant_id, "INV_JOINT_COMMIT_PERSISTED");
}

#[test]
fn test_v04_dual_trace_hyperproperties_non_interference_crash_and_equivalence() {
    // 1. Multi-Tenant Non-Interference (Clean vs Leaky)
    let tenant_clean = r#"
module multi_tenant_clean version 1
state S {
  tenant_a_count: u64 = 0,
  tenant_b_secret: u64 = 0,
}
effects { readonly noop() -> (); }
flow tenant_a_step() requires tenant_a_count < 2 { tenant_a_count = tenant_a_count + 1; }
flow tenant_b_secret_op() requires tenant_b_secret < 2 { tenant_b_secret = tenant_b_secret + 1; }
"#;
    let tenant_leaky = r#"
module multi_tenant_leaky version 1
state S {
  tenant_a_count: u64 = 0,
  tenant_b_secret: u64 = 0,
}
effects { readonly noop() -> (); }
flow tenant_a_step() requires tenant_a_count < 2 {
  if tenant_b_secret > 0 {
    tenant_a_count = tenant_a_count + 2;
  } else {
    tenant_a_count = tenant_a_count + 1;
  }
}
flow tenant_b_secret_op() requires tenant_b_secret < 2 { tenant_b_secret = tenant_b_secret + 1; }
"#;
    let ir_clean = compile_source(tenant_clean).expect("compile clean");
    let ir_leaky = compile_source(tenant_leaky).expect("compile leaky");
    let hcfg = HyperConfig::default();

    let ni_ok = check_non_interference(
        &ir_clean,
        &["tenant_a_count".to_string()],
        &["tenant_b_secret_op".to_string()],
        &hcfg,
    )
    .expect("ni clean");
    assert!(ni_ok.is_ok(), "isolated tenants must satisfy non-interference");

    let ni_bad = check_non_interference(
        &ir_leaky,
        &["tenant_a_count".to_string()],
        &["tenant_b_secret_op".to_string()],
        &hcfg,
    )
    .expect("ni leaky");
    assert_eq!(
        ni_bad.violation.as_ref().map(|v| v.kind.as_str()),
        Some("NON_INTERFERENCE_VIOLATION"),
        "secret-dependent tenant A mutation must be caught"
    );

    // 2. Crash / Sleep Transparency (Pure volatile metric vs decision-altering volatile flag)
    let crash_safe = r#"
module crash_transparent version 1
state S {
  durable_done: bool = false,
  volatile_cache_hits: u64 = 0,
}
effects { readonly noop() -> (); }
flow touch_cache() {
  if volatile_cache_hits < 2 {
    volatile_cache_hits = volatile_cache_hits + 1;
  }
}
flow finish() requires durable_done == false { durable_done = true; }
"#;
    let crash_buggy = r#"
module crash_opaque version 1
state S {
  durable_done: bool = false,
  volatile_ready: bool = false,
}
effects { readonly noop() -> (); }
flow warm() requires volatile_ready == false { volatile_ready = true; }
flow finish() requires durable_done == false {
  if volatile_ready == true {
    durable_done = true;
  }
}
"#;
    let ct_ok = check_crash_transparency(
        &compile_source(crash_safe).unwrap(),
        &["durable_done".to_string()],
        &["volatile_cache_hits".to_string()],
        &hcfg,
    )
    .expect("ct safe");
    assert!(ct_ok.is_ok(), "purely advisory volatile field must be crash-transparent");

    let ct_bad = check_crash_transparency(
        &compile_source(crash_buggy).unwrap(),
        &["durable_done".to_string()],
        &["volatile_ready".to_string()],
        &hcfg,
    )
    .expect("ct buggy");
    assert_eq!(
        ct_bad.violation.as_ref().map(|v| v.kind.as_str()),
        Some("CRASH_TRANSPARENCY_VIOLATION"),
        "volatile state controlling durable transition must violate crash transparency"
    );

    // 3. Reference vs Optimized Core Equivalence
    let ref_core = r#"
module ref_core version 1
state S {
  count: u64 = 0,
  ready: bool = false,
}
effects { readonly noop() -> (); }
flow bump() requires count < 2 {
  count = count + 1;
  if count == 2 { ready = true; }
}
"#;
    let opt_equiv = r#"
module opt_equiv version 1
fn is_two(x: u64) -> bool { x == 2 }
state S {
  count: u64 = 0,
  ready: bool = false,
  internal_hint: bool = false,
}
effects { readonly noop() -> (); }
flow bump() requires count < 2 {
  count = count + 1;
  internal_hint = true;
  if is_two(count) { ready = true; }
}
"#;
    let opt_broken = opt_equiv.replace("x == 2", "x >= 1");

    let eq_ok = check_refinement_equivalence(
        &compile_source(ref_core).unwrap(),
        &compile_source(opt_equiv).unwrap(),
        &["count".to_string(), "ready".to_string()],
        &hcfg,
    )
    .expect("eq ok");
    assert!(eq_ok.is_ok(), "equivalent optimized core must pass bisimulation");

    let eq_bad = check_refinement_equivalence(
        &compile_source(ref_core).unwrap(),
        &compile_source(&opt_broken).unwrap(),
        &["count".to_string(), "ready".to_string()],
        &hcfg,
    )
    .expect("eq bad");
    assert_eq!(
        eq_bad.violation.as_ref().map(|v| v.kind.as_str()),
        Some("EQUIVALENCE_OBSERVATION_DIVERGENCE"),
        "broken optimization must be caught by lock-step equivalence check"
    );
}

#[test]
fn test_v04_invariant_gap_radar_daikon_on_bfs_and_agent_loop() {
    let gcfg = InvariantGapConfig::default();

    // 1. Naked stateful FSM (Ray Plasma with all invariants stripped) -> must flag gap & mine mutant-killing LOCK_CANDIDATEs
    let naked_plasma: String = RAY_PLASMA_SRC
        .lines()
        .filter(|l| !l.trim_start().starts_with("invariant "))
        .collect::<Vec<_>>()
        .join("\n");
    // Remove multi-line invariant bodies cleanly by stripping `invariant ... { ... }`
    let mut naked_clean = String::new();
    let mut skip_inv = false;
    for line in RAY_PLASMA_SRC.lines() {
        if line.trim_start().starts_with("invariant ") {
            skip_inv = true;
            continue;
        }
        if skip_inv {
            if line.trim() == "}" {
                skip_inv = false;
            }
            continue;
        }
        naked_clean.push_str(line);
        naked_clean.push('\n');
    }
    let _ = naked_plasma;
    let ir_naked = compile_source(&naked_clean).expect("compile naked plasma");
    assert_eq!(ir_naked.invariants.len(), 0);
    let gap_naked = analyze_invariant_gaps(&ir_naked, &gcfg).expect("analyze naked plasma");
    assert!(gap_naked.has_gap, "naked stateful FSM must report invariant gap");
    assert!(
        gap_naked
            .gap_reasons
            .iter()
            .any(|r| r == "NO_INVARIANTS_ON_STATEFUL_FSM")
    );
    assert!(
        gap_naked
            .candidates
            .iter()
            .any(|c| c.kind == SuggestionKind::LockCandidate && c.kills_mutants.unwrap_or(0) >= 2),
        "Daikon-on-BFS must mine non-vacuous mutant-killing LockCandidates: {:?}",
        gap_naked.candidates
    );

    // 2. Ambiguous-fault dual-active bug with ZERO declared invariants ->
    //    MUST discover FAULT_BROKEN_CANDIDATE `live_nodes.len() <= 1` (holds on 100% of happy paths,
    //    VIOLATED on `Ambiguous(applied=true)` fallback)!
    let fault_broken_spec = r#"
module amb_dual_active_naked version 1
type NodeId = enum { NodeA, NodeB }
state Cluster {
  owner: NodeId = NodeA,
  live_nodes: set<NodeId> = {NodeA},
}
effects {
  mutating stop_old(n: NodeId) -> () apply { live_nodes.remove(n); };
  mutating start_new(n: NodeId) -> () apply { live_nodes.insert(n); };
}
flow migrate(target: NodeId) requires target != owner {
  let old = owner;
  @stop
  perform stop_old(old) on {
    Rejected => { return Err("stop_rej"); }
    Ambiguous => {
      // BUG: ignores Ambiguous(applied=false) and starts target anyway while old may still be alive!
      @bad_start
      perform start_new(target) on {
        Rejected | Ambiguous => { return Err("bad_start_fail"); }
      };
      owner = target;
      return Ok();
    }
  };
  @start
  perform start_new(target) on {
    Rejected | Ambiguous => { return Err("start_fail"); }
  };
  owner = target;
}
"#;
    let gap_buggy = analyze_invariant_gaps(&compile_source(fault_broken_spec).unwrap(), &gcfg)
        .expect("gap buggy");
    assert!(gap_buggy.has_gap, "fault-broken naked FSM must report gap");
    assert!(
        gap_buggy
            .gap_reasons
            .iter()
            .any(|r| r == "FAULT_BROKEN_IMPLICIT_CONTRACT")
    );
    let fb = gap_buggy
        .candidates
        .iter()
        .find(|c| c.kind == SuggestionKind::FaultBrokenCandidate && c.expr == "live_nodes.len() <= 1")
        .expect("must automatically discover `live_nodes.len() <= 1` as FAULT_BROKEN_CANDIDATE!");
    assert!(!fb.violating_trace.is_empty());

    // 3. Vacuous invariant (`invariant INV_FAKE "noop" { true }`) -> catches LOW_MUTATION_KILL_SCORE!
    let vacuous = format!(
        "{naked_clean}\ninvariant INV_FAKE \"always true vacuous\" {{ true }}\n"
    );
    let gap_vac = analyze_invariant_gaps(&compile_source(&vacuous).unwrap(), &gcfg).expect("gap vac");
    assert!(gap_vac.has_gap);
    assert_eq!(gap_vac.mutation_score_pct, Some(0));
    assert!(
        gap_vac
            .gap_reasons
            .iter()
            .any(|r| r.starts_with("LOW_MUTATION_KILL_SCORE"))
    );

    // 4. Trivial 1-field DTO -> ZERO noise (`has_gap == false`)
    let dto = r#"
module trivial_dto version 1
state Dto { flag: bool = false }
effects { readonly noop() -> (); }
flow set() { flag = true; }
"#;
    let gap_dto = analyze_invariant_gaps(&compile_source(dto).unwrap(), &gcfg).expect("gap dto");
    assert!(!gap_dto.has_gap, "1-field trivial DTO must produce 0 gap noise");
}

/// Independent unoptimized reference oracle (0 POR, 0 symmetry, direct invariant re-audit over
/// every reachable state + cross-check against `concurrent_por=true`) for differential validation.
fn independent_bruteforce_oracle(src: &str) -> (bool, usize, bool) {
    let ir = compile_source(src).expect("oracle compile");
    let init = build_initial_state(&ir).expect("oracle init");
    if check_all_invariants(&ir, &init).unwrap().is_some() {
        return (false, 1, true);
    }

    let rep_nopor = check_module(
        &ir,
        &CheckConfig {
            concurrent_por: false,
            ..CheckConfig::default()
        },
    )
    .expect("oracle nopor");
    let mut safety_ok = rep_nopor.violation.is_none();

    // Independent safety re-audit of every reachable state
    for s in &rep_nopor.reachable_states {
        if check_all_invariants(&ir, s).unwrap().is_some() {
            safety_ok = false;
            break;
        }
    }

    let liveness_ok = rep_nopor.liveness_violation.is_none();
    (safety_ok, rep_nopor.reachable_states.len(), liveness_ok)
}

#[test]
fn test_v04_exit_criteria_minio_and_ray_plasma_nostd_zero_alloc_and_tla_cross_oracle() {
    // 1. Cross-Verifier Oracle agreement across all canonical benchmarks
    for (name, src, expect_safe, expect_live) in [
        ("minio_ec_quorum_heal", MINIO_EC_SRC, true, true),
        ("ray_plasma_lifecycle", RAY_PLASMA_SRC, true, true),
        ("sandbox_migrate_v1", SANDBOX_OK_SRC, true, true),
        ("sandbox_migrate_v1_buggy", SANDBOX_BUGGY_SRC, false, true),
        ("liveness_retry_ok", LIVENESS_RETRY_OK_SRC, true, true),
        ("liveness_livelock_buggy", LIVENESS_LIVELOCK_SRC, true, false),
    ] {
        let (ir, rep) = check_source(src, &CheckConfig::default()).expect(name);
        let (oracle_safe, oracle_states, oracle_live) = independent_bruteforce_oracle(src);
        assert_eq!(rep.violation.is_none(), expect_safe, "{name} safety expectation");
        assert_eq!(rep.liveness_violation.is_none(), expect_live, "{name} liveness expectation");
        assert_eq!(rep.violation.is_none(), oracle_safe, "{name} oracle safety agreement");
        assert_eq!(rep.liveness_violation.is_none(), oracle_live, "{name} oracle liveness agreement");
        assert_eq!(rep.states_explored, oracle_states, "{name} oracle state count agreement");

        // Verify TLA+ (.tla + .cfg) and Quint export structural completeness
        let tla = emit_tla(&ir);
        let tla_cfg = emit_tla_cfg(&ir);
        let quint = emit_target(&ir, Target::Quint);
        assert!(tla.contains(&format!("---- MODULE {}_v{} ----", ir.name, ir.version)));
        assert!(tla.contains("Init ==") && tla.contains("Next ==") && tla.contains("Spec =="));
        assert!(tla_cfg.contains("SPECIFICATION Spec"));
        for inv in &ir.invariants {
            assert!(tla.contains(&inv.id), "{name} TLA+ missing invariant {}", inv.id);
            assert!(tla_cfg.contains(&format!("INVARIANT {}", inv.id)));
            assert!(quint.contains(&inv.id), "{name} Quint missing invariant {}", inv.id);
        }
        for prop in &ir.liveness {
            assert!(tla.contains(&prop.id), "{name} TLA+ missing liveness {}", prop.id);
            assert!(tla_cfg.contains(&format!("PROPERTY {}", prop.id)));
        }
    }

    // 2. Anti-vacuity mutation gate on MinIO (100%) and Ray Plasma (>=85%)
    let (_, minio_mut) = mutate_source(MINIO_EC_SRC, &CheckConfig::default()).expect("mutate minio");
    assert_eq!(
        minio_mut.mutation_score_pct(),
        100,
        "MinIO EC Quorum+Heal must achieve 100% mutation kill score"
    );
    let (_, plasma_mut) =
        mutate_source(RAY_PLASMA_SRC, &CheckConfig::default()).expect("mutate plasma");
    assert!(
        plasma_mut.mutation_score_pct() >= 85,
        "Ray Plasma must achieve >=85% mutation kill score, got {}%",
        plasma_mut.mutation_score_pct()
    );

    // 3. Anti-vacuity negative bug injection on Ray Plasma: allowing evict when `pin_count > 0` MUST catch SIGBUS!
    let buggy_plasma = RAY_PLASMA_SRC.replace(
        "flow spill_and_evict() requires phase == SealedInMem && pin_count == 0",
        "flow spill_and_evict() requires phase == SealedInMem",
    );
    let (_, bp_rep) = check_source(&buggy_plasma, &CheckConfig::default()).expect("buggy plasma");
    assert_eq!(
        bp_rep.violation.as_ref().map(|v| v.invariant_id.as_str()),
        Some("INV_NO_SIGBUS_EVICT_PINNED"),
        "removing pin_count == 0 guard must be caught by INV_NO_SIGBUS_EVICT_PINNED"
    );

    // 4. Live `#![no_std]` rlib compilation proof via `rustc` for BOTH MinIO & Ray Plasma benchmarks!
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_nostd_{}", std::process::id()));
    std::fs::create_dir_all(&tmp).expect("mkdir tmp");
    for (name, src) in [
        ("minio_ec_quorum_heal", MINIO_EC_SRC),
        ("ray_plasma_lifecycle", RAY_PLASMA_SRC),
    ] {
        let ir = compile_source(src).expect(name);
        let rs_code = emit_rust_with_options(&ir, RustEmitOptions { no_std: true, ..RustEmitOptions::default() });
        assert!(rs_code.contains("#![no_std]"), "{name} must emit #![no_std]");
        let rs_path = tmp.join(format!("{name}.rs"));
        let rlib_path = tmp.join(format!("lib{name}.rlib"));
        std::fs::write(&rs_path, &rs_code).expect("write no_std rs");
        let comp = Command::new("rustc")
            .args([
                "--edition",
                "2021",
                "--crate-type",
                "rlib",
                rs_path.to_str().unwrap(),
                "-o",
                rlib_path.to_str().unwrap(),
            ])
            .output()
            .expect("invoke rustc");
        assert!(
            comp.status.success(),
            "{name} #![no_std] Rust core failed to compile:\n{}",
            String::from_utf8_lossy(&comp.stderr)
        );
    }
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn test_tlc_audit_liveness_adversarial_stall_stuttering_fairness_and_tla_map_remove() {
    // Regression 1 (Bug L1 discovered via official TLC 2.19 cross-oracle):
    // A `!Q` state whose ONLY outgoing transitions are adversarial faults (`@clock` lease expiry)
    // has zero enabled fair progress actions -> MUST fail liveness under both WF and SF!
    let adv_stall_src = r#"
module adv_stall_reg version 1
type LeaseState = enum { Valid, Uncertain, Expired }
state S {
  lease lease_st: LeaseState = Valid,
  done: bool = false,
}
effects { readonly noop() -> (); }
eventually LIVE_DONE "cannot depend on adversarial clock expiry to finish" {
  done == true
}
flow finish() requires lease_st == Expired && done == false {
  done = true;
}
"#;
    for mode in [FairnessMode::Weak, FairnessMode::Strong] {
        let (_, rep) = check_source(
            adv_stall_src,
            &CheckConfig {
                fairness: mode,
                ..CheckConfig::default()
            },
        )
        .expect("check adv stall");
        assert_eq!(
            rep.liveness_violation.as_ref().map(|v| v.kind.as_str()),
            Some("LIVENESS_ADVERSARIAL_STALL"),
            "adversarial-only escape must fail under {mode}"
        );
    }

    // Regression 2 (Bug L2 discovered via official TLC 2.19 `<A>_vars` audit):
    // When `finish()` is a no-op self-loop at `ready == false` and completes at `ready == true`,
    // Lamport's `<Finish>_vars` is FALSE at `ready == false` and TRUE at `ready == true`:
    //   WF -> FAIL (`LIVENESS_WF_VIOLATION`), SF -> PASS!
    let stutter_src = r#"
module stutter_fair_reg version 1
state S {
  ready: bool = false,
  done: bool = false,
}
effects { readonly noop() -> (); }
eventually LIVE_DONE "stuttering no-op branch must not falsely satisfy SF" {
  done == true
}
flow toggle() requires done == false {
  if ready == false { ready = true; } else { ready = false; }
}
flow finish() requires done == false {
  if ready == true { done = true; }
}
"#;
    let (_, rep_wf) = check_source(
        stutter_src,
        &CheckConfig {
            fairness: FairnessMode::Weak,
            ..CheckConfig::default()
        },
    )
    .expect("stutter wf");
    assert_eq!(
        rep_wf.liveness_violation.as_ref().map(|v| v.kind.as_str()),
        Some("LIVENESS_WF_VIOLATION")
    );
    let (_, rep_sf) = check_source(
        stutter_src,
        &CheckConfig {
            fairness: FairnessMode::Strong,
            ..CheckConfig::default()
        },
    )
    .expect("stutter sf");
    assert!(
        rep_sf.is_ok(),
        "SF must pass when <finish>_vars is infinitely often enabled: {:?}",
        rep_sf.liveness_violation
    );

    // Regression 3 (discovered by F6_wild_ast_graph random fuzzer):
    // Sequential `map.remove` statements must emit `IlvmMapRemove(...)` without bound-var `__rk` shadowing.
    let nested_map_rm = r#"
module nested_map_rm version 1
type K = enum { K1, K2 }
type V = enum { V1 }
state S { kv: map<K, V> = {} }
effects { readonly noop() -> (); }
flow clean() {
  kv.remove(K1);
  kv.remove(K2);
}
"#;
    let ir = compile_source(nested_map_rm).expect("compile nested map remove");
    let tla = emit_tla(&ir);
    assert!(tla.contains("IlvmMapRemove(m, k) =="));
    assert!(tla.contains("IlvmMapRemove(IlvmMapRemove(kv, \"K1\"), \"K2\")"));
}

#[test]
fn test_tlc_audit_d3_to_d8_cluster_symmetry_tck_trace_and_unfair_stutter() {
    // Regression D3 (cluster S_N symmetry + per-node WF fairness):
    // Collapsing `node[0] call step()` and `node[1] call step()` to `node[*]` on the quotient graph
    // falsely failed LIVE_ALL_DONE. Phase-2 unreduced liveness must pass under BOTH sym=true and false.
    let sym_clash_src = r#"
module sym_live_clash version 1
state Node { done: bool = false, tok: bool = false }
effects { readonly nop() -> (); }
flow step() requires true {
  if done == true { tok = !tok; } else { done = true; }
}
cluster 2 {
  eventually LIVE_ALL_DONE "all nodes eventually done" { all(done == true) }
}
"#;
    for sym in [true, false] {
        let (_, rep) = check_cluster_source(
            sym_clash_src,
            &ClusterCheckConfig {
                faults: NetFaultConfig {
                    drop: false,
                    duplicate: false,
                    reorder: true,
                    partition: false,
                    crash_restart: false,
                    max_in_flight: 2,
                    max_dup_count: 1,
                },
                symmetry_reduction: sym,
                fairness: FairnessMode::Weak,
                ..ClusterCheckConfig::default()
            },
        )
        .expect("sym_live_clash check");
        assert!(
            rep.is_ok(),
            "sym={sym} must pass per-node WF cluster liveness: {:?}",
            rep.liveness_violation
        );
    }

    // Regression D4/D4b (TS test-harness executes InMemoryPort.execute on Resume & does not swallow invariant errors)
    let (_, ts_files, _) = test_harness_from_source(
        SANDBOX_OK_SRC,
        HarnessLang::TypeScript,
        &CheckConfig::default(),
    )
    .expect("ts harness");
    let ts_harness = &ts_files
        .iter()
        .find(|(name, _)| name.ends_with("_harness.ts"))
        .expect("harness ts file")
        .1;
    assert!(ts_harness.contains("new sut.InMemoryPort([desired]).execute(pending, m.state)"));
    assert!(ts_harness.contains("const probe = sut.tryStep(sut.initialMachine()"));
    assert!(!ts_harness.contains("catch (_e) { /* precondition"));

    // Regression D9 (TS test-harness opaque sample value must be non-null so option<Opaque> invariants hold)
    let fe_src = include_str!("../../../examples/frontend_checkout_flow.ilvm");
    let (_, fe_files, _) =
        test_harness_from_source(fe_src, HarnessLang::TypeScript, &CheckConfig::default())
            .expect("frontend ts harness");
    let fe_harness = &fe_files
        .iter()
        .find(|(name, _)| name.ends_with("_harness.ts"))
        .expect("frontend harness ts")
        .1;
    assert!(fe_harness.contains("__opaque: \"CartPayload\""));
    assert!(!fe_harness.contains("submitted_cart: null"));

    // Regression D5 (counterexample_to_jsonl + trace-check replays StaleRead faithfully)
    let stale_buggy = include_str!("../../../examples/stale_read_buggy.ilvm");
    let (stale_ir, stale_rep) = check_source(stale_buggy, &CheckConfig::default()).expect("stale");
    let cex = stale_rep.violation.expect("stale violation");
    let jsonl = counterexample_to_jsonl(&cex, &stale_ir);
    assert!(jsonl.contains("\"effect\":\"read_informer_phase\""));
    let (_, tc_rep) = validate_trace_from_source(stale_buggy, &jsonl).expect("trace-check");
    assert_eq!(
        tc_rep.failure.as_ref().map(|f| f.code.as_str()),
        Some("E_TRACE_INVARIANT")
    );

    // Regression D6 (Rust InMemoryPort rebinds Copy/non-Copy effect params by value for compound apply exprs)
    let set_lit_apply_ok = r#"
module set_lit_apply version 1
type Node = enum { N1, N2 }
type ErrCode = enum { Retry }
state S { active: set<Node> = {N1} }
effects {
  mutating reset_all(n: Node) -> () rejects ErrCode apply { active = {n}; };
}
flow f() {
  @cp
  perform reset_all(N2) on {
    Rejected(code) => { return Err("r"); }
    Ambiguous => { return Err("a"); }
  };
  return Ok();
}
"#;
    let d6_ir = compile_source(set_lit_apply_ok).expect("compile d6");
    let d6_rs = emit_rust_with_options(&d6_ir, RustEmitOptions::default());
    assert!(d6_rs.contains("let n = *n;"));
    assert!(d6_rs.contains("EffectOutcome::ResetAllRejected(_)"));

    // Regression D7 (TypeScript emits `never` for empty CheckpointFrame union)
    let no_cp_src = r#"
module no_cp_ts version 1
state S { done: bool = false }
effects { readonly noop() -> (); }
flow f() { done = true; }
"#;
    let d7_ir = compile_source(no_cp_src).expect("compile d7");
    let d7_ts = emit_target(&d7_ir, Target::TypeScript);
    assert!(d7_ts.contains("export type CheckpointFrame = never;"));

    // Regression D8 (FairnessMode::None explicit self-loop starvation vs TLA+ `FairNone`):
    // Under FairnessMode::None, explicit no-op `noop_self()` starves `finish()`, and emitted TLA+
    // uses `FairNone == WF_vars((~ENABLED NextNoop) /\ Next)` so TLC agrees 1-to-1 with 0 extra states!
    let unfair_stutter_src = r#"
module unfair_stutter version 1
state S { done: bool = false }
effects { readonly noop() -> (); }
eventually LIVE_DONE "explicit no-op spin starves finish under unfair scheduler" { done == true }
flow noop_self() requires !done { return Err("early"); }
flow finish() requires !done { done = true; }
"#;
    let d8_cfg = CheckConfig {
        fairness: FairnessMode::None,
        ..CheckConfig::default()
    };
    let (d8_ir, d8_rep) = check_source(unfair_stutter_src, &d8_cfg).expect("d8 check");
    assert_eq!(
        d8_rep.liveness_violation.as_ref().map(|v| v.kind.as_str()),
        Some("LIVENESS_UNFAIR_CYCLE")
    );
    let d8_tla = ilvm_core::emit::tla::emit_tla_with_config(&d8_ir, &d8_cfg);
    assert!(d8_tla.contains("NextNoop == Next /\\ UNCHANGED vars"));
    assert!(d8_tla.contains("FairNone == WF_vars((~ENABLED NextNoop) /\\ Next)"));

    // Cluster TLA+ emitter smoke test on 3-node Raft
    let raft_ir = compile_source(DIST_RAFT_SRC).expect("compile raft");
    let (cl_tla, cl_cfg) = emit_tla_cluster(&raft_ir, &ClusterCheckConfig::default());
    assert!(cl_tla.contains("---- MODULE distributed_leader_lease_cluster_v1 ----"));
    assert!(cl_tla.contains("NodeCrash(__n) =="));
    assert!(cl_tla.contains("NetDeliver_recv_vote_req("));
    assert!(cl_tla.contains("CALM_MONOTONIC =="));
    assert!(cl_cfg.contains("INVARIANT INV_ONE_LEADER_T1"));
    assert!(cl_cfg.contains("PROPERTY CALM_MONOTONIC"));
}

#[test]
fn test_unbounded_lean4_u64_clipping_and_d10_to_d12_regressions() {
    // 1. `u64_bound_clipped` anti-masking gate:
    //    `cnt <= 2` passes silently if BFS drops transitions exceeding `max_u64_bound = 2`,
    //    so `u64_bound_clipped` MUST be `true` at bound=2 and `INV_LE2` MUST fail at bound=4.
    let masked_spec = r#"
module bounded_mask_repro version 1
state Counter { cnt: u64 = 0 }
effects { readonly noop() -> (); }
invariant INV_LE2 "counter never exceeds 2" { cnt <= 2 }
flow inc() { cnt = cnt + 1; }
"#;
    let (_, rep_clipped) = check_source(
        masked_spec,
        &CheckConfig {
            max_u64_bound: 2,
            ..CheckConfig::default()
        },
    )
    .expect("check bound 2");
    assert!(rep_clipped.is_ok());
    assert!(
        rep_clipped.u64_bound_clipped,
        "clipped u64 transitions MUST set u64_bound_clipped=true to prevent silent bounded masking"
    );
    let (_, rep_unmasked) = check_source(
        masked_spec,
        &CheckConfig {
            max_u64_bound: 4,
            ..CheckConfig::default()
        },
    )
    .expect("check bound 4");
    assert_eq!(
        rep_unmasked.violation.as_ref().map(|v| v.invariant_id.as_str()),
        Some("INV_LE2")
    );

    // 2. Regression D10 (Go `Secret[T].UnmarshalJSON` for durable outbox JSON roundtrip)
    let codex_src = include_str!("../../../examples/codex_agent_harness.ilvm");
    let codex_ir = compile_source(codex_src).expect("compile codex");
    let go_src = emit_target(&codex_ir, Target::Go);
    assert!(
        go_src.contains("func (s *Secret[T]) UnmarshalJSON("),
        "Go emitter must provide Secret[T].UnmarshalJSON for durable outbox recovery"
    );

    // 3. Regression D11 (Java emitter omits unreachable `break;` when module has 0 non-quorum checkpoints)
    let no_cp_src = r#"
module no_cp_java version 1
state S { done: bool = false }
effects { readonly noop() -> (); }
flow f() { done = true; }
"#;
    let no_cp_ir = compile_source(no_cp_src).expect("compile no_cp");
    let java_src = emit_target(&no_cp_ir, Target::Java);
    assert!(
        !java_src.contains("default: throw new IllegalStateException(\"unknown checkpoint: \" + frame.step);\n            }\n            break;"),
        "Java emitter must not emit unreachable `break;` after empty checkpoint switch"
    );

    // 4. Regression D12 (Go test harness guards crash-point assertion on expected_cp_steps > 0)
    let (_, go_files, _) = test_harness_from_source(
        SANDBOX_OK_SRC,
        HarnessLang::Go,
        &CheckConfig::default(),
    )
    .expect("go harness");
    let go_test = &go_files
        .iter()
        .find(|(n, _)| n.ends_with("_test.go"))
        .expect("go test file")
        .1;
    assert!(go_test.contains("ILVM_TEST_HARNESS_GO_OK"));

    // 5. Unbounded Lean 4 Emitter (`Step`, `Reachable`, `unbounded_safety`, `unbounded_calm_monotonic_*`, 0 `sorry`)
    let sandbox_ir = compile_source(SANDBOX_OK_SRC).expect("compile sandbox");
    let sandbox_lean = emit_target(&sandbox_ir, Target::Lean);
    assert!(sandbox_lean.contains("inductive Step : Machine → Machine → Prop where"));
    assert!(sandbox_lean.contains("inductive Reachable : Machine → Prop where"));
    assert!(sandbox_lean.contains("theorem unbounded_safety : ∀ m, Reachable m → SafetyInv m := by"));
    let has_code_sorry = |src: &str| {
        src.lines()
            .filter(|l| !l.trim_start().starts_with("--"))
            .any(|l| l.contains("sorry"))
    };
    assert!(!has_code_sorry(&sandbox_lean), "emitted Lean 4 proof must contain zero `sorry`");

    let codex_lean = emit_target(&codex_ir, Target::Lean);
    assert!(codex_lean.contains("theorem unbounded_calm_monotonic_turn_epoch"));
    assert!(!has_code_sorry(&codex_lean));

    // Live Official Lean 4 Kernel Check (when `lean` or `$HOME/.elan/bin/lean` is present):
    // Proves `sandbox_migrate_v1` unboundedly with 0 `sorryAx` AND REJECTS both `sandbox_migrate_v1_buggy`
    // and bounded-masked `masked_spec` (`cnt <= 2` even with `--max-u64 2` hints!).
    let lean_bin = std::env::var("HOME")
        .ok()
        .map(|h| std::path::PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
        .or_else(|| {
            Command::new("which")
                .arg("lean")
                .output()
                .ok()
                .filter(|o| o.status.success())
                .map(|o| std::path::PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()))
        });
    if let Some(lean) = lean_bin {
        let tmp = std::env::temp_dir().join("ilvm_test_lean4_unbounded");
        let _ = std::fs::create_dir_all(&tmp);

        // Positive: `sandbox_migrate_v1` MUST prove with 0 errors and 0 `sorryAx`
        let ok_file = tmp.join("sandbox_ok.lean");
        std::fs::write(
            &ok_file,
            format!("{sandbox_lean}\n#print axioms SandboxMigrateV1.unbounded_safety\n"),
        )
        .expect("write ok lean");
        let ok_out = Command::new(&lean).arg(&ok_file).output().expect("run lean ok");
        let ok_txt = format!(
            "{}\n{}",
            String::from_utf8_lossy(&ok_out.stdout),
            String::from_utf8_lossy(&ok_out.stderr)
        );
        assert!(
            ok_out.status.success() && !ok_txt.contains("sorryAx") && ok_txt.contains("depends on axioms:"),
            "Lean 4 kernel must prove unbounded sandbox_migrate_v1 with zero sorryAx:\n{ok_txt}"
        );

        // Negative 1: `sandbox_migrate_v1_buggy` MUST be rejected by Lean 4 kernel
        let buggy_ir = compile_source(SANDBOX_BUGGY_SRC).expect("compile buggy");
        let buggy_file = tmp.join("sandbox_buggy.lean");
        std::fs::write(&buggy_file, emit_target(&buggy_ir, Target::Lean)).expect("write buggy lean");
        let buggy_out = Command::new(&lean).arg(&buggy_file).output().expect("run lean buggy");
        assert!(
            !buggy_out.status.success(),
            "Lean 4 kernel MUST reject buggy sandbox_migrate_v1_buggy"
        );

        // Negative 2: bounded-masked `cnt <= 2` (even fed `--max-u64 2` hints!) MUST be rejected by Lean 4 kernel!
        let masked_ir = compile_source(masked_spec).expect("compile masked");
        let masked_lean = ilvm_core::emit::lean::emit_lean_with_hints(
            &masked_ir,
            &rep_clipped.reachable_states,
        );
        let masked_file = tmp.join("masked_u64_2.lean");
        std::fs::write(&masked_file, masked_lean).expect("write masked lean");
        let masked_out = Command::new(&lean).arg(&masked_file).output().expect("run lean masked");
        assert!(
            !masked_out.status.success(),
            "Lean 4 unbounded kernel MUST reject bounded-masked cnt <= 2 even with max_u64=2 hints!"
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}

#[test]
fn lean4_unbounded_multiframe_and_cluster_raft_proofs_and_anti_vacuity() {
    use ilvm_core::checker::{CheckConfig, check_module};
    use ilvm_core::distributed::ClusterCheckConfig;
    use ilvm_core::emit::lean::emit_lean_concurrent_with_hints;
    use ilvm_core::emit::lean_cluster::emit_lean_cluster;
    use std::process::Command;

    // 1. Multi-frame concurrency (`--concurrency 2` & `--concurrency 3`) on async_close_race
    let acr_buggy_src = include_str!("../../../examples/async_close_race.ilvm");
    let acr_fixed_src = acr_buggy_src.replace("has_conn = true;", "if !closed { has_conn = true; }");

    let ir_buggy = compile_source(acr_buggy_src).expect("compile buggy async_close_race");
    let ir_fixed = compile_source(&acr_fixed_src).expect("compile fixed async_close_race");
    let cfg_k2 = CheckConfig {
        max_concurrent_frames: 2,
        ..CheckConfig::default()
    };
    let rep_fixed_k2 = check_module(&ir_fixed, &cfg_k2).expect("check fixed k=2");
    assert!(rep_fixed_k2.is_ok());
    let lean_k2_fixed = emit_lean_concurrent_with_hints(&ir_fixed, 2, &rep_fixed_k2.reachable_states);
    let lean_k2_buggy = emit_lean_concurrent_with_hints(&ir_buggy, 2, &[]);
    let has_code_sorry = |src: &str| {
        src.lines().any(|l| {
            let t = l.trim_start();
            !t.starts_with("--") && !t.starts_with("/-") && t.contains("sorry")
        })
    };
    assert!(lean_k2_fixed.contains("theorem unbounded_safety"));
    assert!(lean_k2_fixed.contains("frame_0 : CheckpointFrame"));
    assert!(lean_k2_fixed.contains("frame_1 : CheckpointFrame"));
    assert!(!has_code_sorry(&lean_k2_fixed));

    let cfg_k3 = CheckConfig {
        max_concurrent_frames: 3,
        ..CheckConfig::default()
    };
    let rep_fixed_k3 = check_module(&ir_fixed, &cfg_k3).expect("check fixed k=3");
    assert!(rep_fixed_k3.is_ok());
    let lean_k3_fixed = emit_lean_concurrent_with_hints(&ir_fixed, 3, &rep_fixed_k3.reachable_states);
    assert!(lean_k3_fixed.contains("frame_2 : CheckpointFrame"));
    assert!(!has_code_sorry(&lean_k3_fixed));

    // 2. Distributed 3-node Raft (`examples/distributed_leader_lease.ilvm`) under ALL 5 FAULTS + unbounded soup
    let raft_safe_src = include_str!("../../../examples/distributed_leader_lease.ilvm");
    let raft_buggy_src = raft_safe_src.replace("durable term, voted_in_term;", "durable term;");
    let ir_raft_safe = compile_source(raft_safe_src).expect("compile raft safe");
    let ir_raft_buggy = compile_source(&raft_buggy_src).expect("compile raft buggy");
    let ccfg = ClusterCheckConfig::default(); // ALL 5 faults enabled!
    let lean_raft_safe = emit_lean_cluster(&ir_raft_safe, &ccfg);
    let lean_raft_buggy = emit_lean_cluster(&ir_raft_buggy, &ccfg);
    assert!(lean_raft_safe.contains("theorem unbounded_cluster_safety"));
    assert!(lean_raft_safe.contains("theorem unbounded_calm_monotonic_term"));
    assert!(lean_raft_safe.contains("sent_recv_vote_grant"));
    assert!(lean_raft_safe.contains("SenderUnique_recv_vote_grant"));
    assert!(lean_raft_safe.contains("BackingInv_0"));
    assert!(!has_code_sorry(&lean_raft_safe));

    // Real-runtime verification via official Lean 4 kernel when installed
    let lean_bin = std::env::var("HOME")
        .ok()
        .map(|h| std::path::PathBuf::from(h).join(".elan/bin/lean"))
        .filter(|p| p.is_file())
        .or_else(|| {
            Command::new("which")
                .arg("lean")
                .output()
                .ok()
                .filter(|o| o.status.success())
                .map(|o| std::path::PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()))
        });
    if let Some(lean) = lean_bin {
        let tmp = std::env::temp_dir().join("ilvm_test_lean4_mf_cluster");
        let _ = std::fs::create_dir_all(&tmp);

        // Positive 1: Multi-frame k=2 fixed async_close_race MUST prove zero-sorry
        let f_k2 = tmp.join("acr_k2_fixed.lean");
        std::fs::write(
            &f_k2,
            format!("{lean_k2_fixed}\n#print axioms AsyncCloseRaceV1.unbounded_safety\n"),
        )
        .expect("write k2 fixed");
        let out_k2 = Command::new(&lean).arg(&f_k2).output().expect("run lean k2 fixed");
        let txt_k2 = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out_k2.stdout),
            String::from_utf8_lossy(&out_k2.stderr)
        );
        assert!(
            out_k2.status.success() && !txt_k2.contains("sorryAx") && txt_k2.contains("depends on axioms:"),
            "Lean 4 must prove fixed async_close_race k=2 with zero sorryAx:\n{txt_k2}"
        );

        // Positive 2: Multi-frame k=3 fixed async_close_race MUST prove zero-sorry
        let f_k3 = tmp.join("acr_k3_fixed.lean");
        std::fs::write(
            &f_k3,
            format!("{lean_k3_fixed}\n#print axioms AsyncCloseRaceV1.unbounded_safety\n"),
        )
        .expect("write k3 fixed");
        let out_k3 = Command::new(&lean).arg(&f_k3).output().expect("run lean k3 fixed");
        let txt_k3 = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out_k3.stdout),
            String::from_utf8_lossy(&out_k3.stderr)
        );
        assert!(
            out_k3.status.success() && !txt_k3.contains("sorryAx") && txt_k3.contains("depends on axioms:"),
            "Lean 4 must prove fixed async_close_race k=3 with zero sorryAx:\n{txt_k3}"
        );

        // Negative 1: Multi-frame k=2 buggy async_close_race MUST be rejected
        let f_k2_bug = tmp.join("acr_k2_buggy.lean");
        std::fs::write(&f_k2_bug, lean_k2_buggy).expect("write k2 buggy");
        let out_k2_bug = Command::new(&lean).arg(&f_k2_bug).output().expect("run lean k2 buggy");
        assert!(
            !out_k2_bug.status.success(),
            "Lean 4 kernel MUST reject buggy async_close_race k=2"
        );

        // Positive 3: 3-node Raft under ALL 5 FAULTS + unbounded soup MUST prove zero-sorry
        let f_raft = tmp.join("raft3_safe.lean");
        std::fs::write(
            &f_raft,
            format!(
                "{lean_raft_safe}\n#print axioms DistributedLeaderLeaseClusterV1.unbounded_cluster_safety\n#print axioms DistributedLeaderLeaseClusterV1.unbounded_calm_monotonic_term\n"
            ),
        )
        .expect("write raft safe");
        let out_raft = Command::new(&lean).arg(&f_raft).output().expect("run lean raft safe");
        let txt_raft = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out_raft.stdout),
            String::from_utf8_lossy(&out_raft.stderr)
        );
        assert!(
            out_raft.status.success()
                && !txt_raft.contains("sorryAx")
                && txt_raft.contains("unbounded_cluster_safety' depends on axioms:")
                && txt_raft.contains("unbounded_calm_monotonic_term' depends on axioms:"),
            "Lean 4 must prove 3-node Raft ALL 5 FAULTS with zero sorryAx:\n{txt_raft}"
        );

        // Negative 2: Buggy Raft §5.2 (volatile voted_in_term) MUST be rejected
        let f_raft_bug = tmp.join("raft3_buggy.lean");
        std::fs::write(&f_raft_bug, lean_raft_buggy).expect("write raft buggy");
        let out_raft_bug = Command::new(&lean).arg(&f_raft_bug).output().expect("run lean raft buggy");
        assert!(
            !out_raft_bug.status.success(),
            "Lean 4 kernel MUST reject buggy 3-node Raft §5.2 volatile voted_in_term"
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
