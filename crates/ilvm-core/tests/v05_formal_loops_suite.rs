use std::collections::BTreeSet;

use ilvm_core::checker::CheckConfig;
use ilvm_core::compile_source;
use ilvm_core::contract_diff::{
    ContractDiffConfig, ContractStrengthDelta, GuardRegressionKind, analyze_contract_diff,
    canonical_fingerprint, format_seam_review_card,
};
use ilvm_core::emit::rust::{RustEmitOptions, emit_rust_with_options};
use ilvm_core::graph_lint::{GraphLintConfig, analyze_state_graph};
use ilvm_core::hyper::{
    EquivLens, EquivalenceMode, HyperConfig, check_equivalence_with_lens,
    format_lens_equivalence_json,
};
use ilvm_core::ledger_ilvm::{
    SubtypeCheckMode, check_behavioral_subtyping, check_ledger_markdown_drift,
    is_ledger_ilvm_source, parse_and_validate_ledger, render_ledger_markdown,
    verify_compiled_ledger_paths,
};
use ilvm_core::trace_diff::{
    AbFingerprintVerdict, ShadowDiffConfig, compare_ab_shadow_clearance, diff_shadow_traces,
    export_shadow_work_orders_jsonl, format_shadow_diff_json,
};
use ilvm_core::validate::check_shadow_safety;

#[test]
fn test_v05_semantic_entailment_anti_weakening_and_coverage_guards() {
    let base_src = r#"
module conn version 1
state Conn {
  closed: bool = false,
  has_timer: bool = false,
  pending_nonempty: bool = false,
}
effects {
  mutating fetch_desc() -> ();
}
invariant INV_CLEAN "closed clears timer and pending" {
  closed => (!has_timer && !pending_nonempty)
}
eventually weak_fair LIVE_DRAIN "pending drains" {
  pending_nonempty ~> !pending_nonempty
}
flow open() requires !closed {
  @fetch
  perform fetch_desc() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  has_timer = true;
  pending_nonempty = true;
}
flow close() {
  closed = true;
  has_timer = false;
  pending_nonempty = false;
}
"#;

    // 1. Red-team PR A: agent semantically weakens invariant (`!has_timer && !pending_nonempty` -> `!has_timer`)
    //    AND weakens liveness fairness (`weak_fair` -> `strong_fair`) AND drops external `fetch_desc` effect!
    let weakened_src = r#"
module conn version 1
state Conn {
  closed: bool = false,
  has_timer: bool = false,
  pending_nonempty: bool = false,
}
effects {
  mutating fetch_desc() -> ();
}
invariant INV_CLEAN "closed clears timer only" {
  closed => !has_timer
}
eventually strong_fair LIVE_DRAIN "pending drains" {
  pending_nonempty ~> !pending_nonempty
}
flow open() requires !closed {
  has_timer = true;
  pending_nonempty = true;
}
flow close() {
  closed = true;
  has_timer = false;
  pending_nonempty = false;
}
"#;

    let base_ir = compile_source(base_src).expect("compile base");
    let weak_ir = compile_source(weakened_src).expect("compile weakened");
    let lcfg = GraphLintConfig::default();
    let base_an = analyze_state_graph(&base_ir, &lcfg).expect("analyze base");
    let weak_an = analyze_state_graph(&weak_ir, &lcfg).expect("analyze weakened");

    let rep = analyze_contract_diff(
        "Conn",
        &base_ir,
        &weak_ir,
        &base_an,
        &weak_an,
        &ContractDiffConfig::default(),
    )
    .expect("contract diff");

    assert_eq!(rep.contract_strength, ContractStrengthDelta::Weakened);
    assert!(rep.has_blocking_regressions());

    // Must catch semantic weakening with concrete witness state s* = {closed=true, has_timer=false, pending_nonempty=true}
    let cw = rep
        .regressions
        .iter()
        .find(|r| r.kind == GuardRegressionKind::ContractWeakened)
        .expect("must detect CONTRACT_WEAKENED");
    let witness = cw
        .witness_state
        .as_ref()
        .expect("semantic weakening must provide concrete witness state s*");
    assert_eq!(witness.get("closed").map(String::as_str), Some("true"));
    assert_eq!(witness.get("has_timer").map(String::as_str), Some("false"));
    assert_eq!(
        witness.get("pending_nonempty").map(String::as_str),
        Some("true")
    );

    // Must catch liveness fairness relaxation (`weak_fair` -> `strong_fair`)
    assert!(
        rep.regressions
            .iter()
            .any(|r| r.kind == GuardRegressionKind::LivenessContractWeakened),
        "must detect LIVENESS_CONTRACT_WEAKENED"
    );

    // Must catch dropped external effect (`fetch_desc` bypassed by hardcoded stub)
    assert!(
        rep.regressions
            .iter()
            .any(|r| r.kind == GuardRegressionKind::EffectCheckpointDropped),
        "must detect EFFECT_CHECKPOINT_DROPPED"
    );

    // Seam Review Card renders Markdown + Mermaid + blocking guards
    let seam = format_seam_review_card("HEAD", std::slice::from_ref(&rep), 0, 0, 0);
    assert!(seam.contains("BLOCKED") && seam.contains("CONTRACT_WEAKENED") && seam.contains("```mermaid"));

    // 2. Clean strengthening PR: adds an extra invariant without dropping anything -> PASS!
    let strengthened_src = format!(
        "{base_src}\ninvariant INV_EXTRA \"timer implies pending\" {{ has_timer => pending_nonempty }}\n"
    );
    let strong_ir = compile_source(&strengthened_src).expect("compile strong");
    let strong_an = analyze_state_graph(&strong_ir, &lcfg).expect("analyze strong");
    let rep_ok = analyze_contract_diff(
        "Conn",
        &base_ir,
        &strong_ir,
        &base_an,
        &strong_an,
        &ContractDiffConfig::default(),
    )
    .expect("diff strong");
    assert_eq!(rep_ok.contract_strength, ContractStrengthDelta::Strengthened);
    assert!(
        !rep_ok.has_blocking_regressions(),
        "clean strengthening must have 0 blocking guard regressions: {:?}",
        rep_ok.regressions
    );

    // 3. Audited exemption cleanly marks matching fingerprint non-blocking
    let mut exemptions = std::collections::BTreeMap::new();
    for r in &rep.regressions {
        exemptions.insert(r.fingerprint.clone(), "owner (ISSUE-1)".to_string());
    }
    let rep_ex = analyze_contract_diff(
        "Conn",
        &base_ir,
        &weak_ir,
        &base_an,
        &weak_an,
        &ContractDiffConfig {
            exemptions,
            ..ContractDiffConfig::default()
        },
    )
    .expect("diff exempted");
    assert!(
        !rep_ex.has_blocking_regressions(),
        "audited exemptions should mark matching regressions non-blocking"
    );
}

#[test]
fn test_v05_stutter_invariant_bisim_and_abadi_lamport_refinement() {
    // 1. Stutter-Invariant Bisimulation: 2 internal checkpoints (old Python) vs 1 batched checkpoint (new Rust)
    let two_step_src = r#"
module old_api version 1
state Api {
  ready: bool = false,
  closed: bool = false,
}
effects {
  readonly step_a() -> ();
  readonly step_b() -> ();
}
flow init_api() requires !closed && !ready {
  @a
  perform step_a() on {
    Rejected => { return Err("a_fail"); }
    Ambiguous => { return Err("a_amb"); }
  };
  @b
  perform step_b() on {
    Rejected => { return Err("b_fail"); }
    Ambiguous => { return Err("b_amb"); }
  };
  ready = true;
}
flow close_api() {
  closed = true;
  ready = false;
}
"#;

    let one_step_src = r#"
module new_api version 1
state Api {
  is_ready: bool = false,
  is_closed: bool = false,
}
effects {
  readonly batched_init() -> ();
}
flow start() requires !is_closed && !is_ready {
  @batched
  perform batched_init() on {
    Rejected => { return Err("fail"); }
    Ambiguous => { return Err("amb"); }
  };
  is_ready = true;
}
flow shutdown() {
  is_closed = true;
  is_ready = false;
}
"#;

    let old_ir = compile_source(two_step_src).expect("compile old");
    let new_ir = compile_source(one_step_src).expect("compile new");

    let mut lens = EquivLens {
        mode: EquivalenceMode::Bisim,
        stutter_invariant: true,
        ..EquivLens::default()
    };
    lens.field_map
        .insert("ready".to_string(), "is_ready".to_string());
    lens.field_map
        .insert("closed".to_string(), "is_closed".to_string());
    lens.flow_map
        .insert("init_api".to_string(), "start".to_string());
    lens.flow_map
        .insert("close_api".to_string(), "shutdown".to_string());

    let rep = check_equivalence_with_lens(&old_ir, &new_ir, &lens, &HyperConfig::default())
        .expect("check stutter bisim");
    assert!(
        rep.is_ok(),
        "stutter-invariant bisimulation should align 2-step vs 1-step implementations: {:?}",
        rep.hyper.violation
    );
    assert!(format_lens_equivalence_json(&rep).contains("\"status\": \"OK\""));

    // Negative control: buggy new implementation forgets to clear `is_ready` on shutdown -> MUST FAIL bisim!
    let buggy_new_src = one_step_src.replace("is_ready = false;", "");
    let buggy_ir = compile_source(&buggy_new_src).expect("compile buggy new");
    let bad_rep = check_equivalence_with_lens(&old_ir, &buggy_ir, &lens, &HyperConfig::default())
        .expect("check buggy bisim");
    assert!(!bad_rep.is_ok(), "buggy port must fail bisimulation");

    // 2. Abadi-Lamport Refinement (`--mode refine`) for ADT_BUNDLE refactoring!
    // Old code has two booleans `has_read` & `has_write` with a partial-init fault tear (`has_read=true, has_write=false`).
    let old_torn_src = r#"
module old_transport version 1
state Transport {
  has_read: bool = false,
  has_write: bool = false,
}
effects {
  mutating io_open() -> ();
}
flow open() requires !has_read && !has_write {
  has_read = true;
  @open
  perform io_open() on {
    Rejected => { return Err("torn"); }
    Ambiguous => { return Err("amb_torn"); }
  };
  has_write = true;
}
flow close() {
  has_read = false;
  has_write = false;
}
"#;

    // Refactored ADT code folds `(has_read, has_write)` into atomic `enum Mode { Idle, Active }`!
    // Now partial-init torn state is UNREPRESENTABLE while 100% happy-path behavior is preserved!
    let new_adt_src = r#"
module new_transport version 1
type Mode = enum { Idle, Active }
state Transport {
  mode: Mode = Idle,
}
effects {
  mutating io_open() -> ();
}
flow open() requires mode == Idle {
  @open
  perform io_open() on {
    Rejected => { return Err("clean_err"); }
    Ambiguous => { return Err("clean_amb"); }
  };
  mode = Active;
}
flow close() {
  mode = Idle;
}
"#;

    let torn_ir = compile_source(old_torn_src).expect("compile torn");
    let adt_ir = compile_source(new_adt_src).expect("compile adt");

    let mut refine_lens = EquivLens {
        mode: EquivalenceMode::Refine,
        stutter_invariant: true,
        ..EquivLens::default()
    };
    refine_lens
        .right_projections
        .insert("has_read".to_string(), "mode == Mode::Active".to_string());
    refine_lens
        .right_projections
        .insert("has_write".to_string(), "mode == Mode::Active".to_string());

    let rrep = check_equivalence_with_lens(&torn_ir, &adt_ir, &refine_lens, &HyperConfig::default())
        .expect("check ADT refinement");
    assert!(
        rrep.is_ok(),
        "ADT_BUNDLE refactor must satisfy Abadi-Lamport refinement + happy-path bisimulation: {:?}",
        rrep.hyper.violation
    );
    assert!(
        !rrep.eliminated_fault_states.is_empty(),
        "must report eliminated torn fault state `{{has_read=true, has_write=false}}`"
    );
    assert!(
        rrep.newly_introduced_states.is_empty(),
        "refinement must introduce 0 unallowed states"
    );

    // Negative control: if refactor breaks happy-path (`open` fails to set Active) -> MUST FAIL refine!
    let broken_adt_src = new_adt_src.replace("mode = Active;", "");
    let broken_adt_ir = compile_source(&broken_adt_src).expect("compile broken adt");
    let bad_refine =
        check_equivalence_with_lens(&torn_ir, &broken_adt_ir, &refine_lens, &HyperConfig::default())
            .expect("check broken refine");
    assert!(
        !bad_refine.is_ok(),
        "happy-path regression must be caught in --mode refine"
    );
}

#[test]
fn test_v05_shadow_safety_zero_pii_10k_quotienting_and_ab_clearance() {
    // 1. Static Shadow Side-Effect Non-Interference (`check_shadow_safety`)
    let billing_spec = r#"
module api_shadow version 1
state S {
  checked: bool = false,
  api_key: secret<string> = secret("initial"),
}
effects {
  readonly validate_req() -> ();
  mutating bill_customer() -> ();
  mutating idempotent(req_id) log_shadow_metric(req_id: u64) -> () requires_cap(ShadowLog);
}

flow shadow_good(req_id: u64) requires_cap(ShadowLog) {
  @v
  perform validate_req() on {
    Rejected => { return Err("bad"); }
    Ambiguous => { return Err("amb"); }
  };
  @m
  perform log_shadow_metric(req_id) on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  checked = true;
}

flow shadow_bad_billing() {
  @b
  perform bill_customer() on {
    Rejected => { return Err("rej"); }
    Ambiguous => { return Err("amb"); }
  };
  checked = true;
}
"#;
    let ir = compile_source(billing_spec).expect("compile billing_spec");
    let ok_errs = check_shadow_safety(
        &ir,
        &["shadow_good".to_string()],
        &["ShadowLog".to_string()],
    );
    assert!(ok_errs.is_empty(), "shadow_good should be shadow-safe: {ok_errs:?}");

    let bad_errs = check_shadow_safety(
        &ir,
        &["shadow_bad_billing".to_string()],
        &["ShadowLog".to_string()],
    );
    assert!(
        bad_errs.iter().any(|d| d.code == "E_SHADOW_MUTATING_EFFECT"),
        "non-idempotent mutating billing on shadow path must be statically rejected: {bad_errs:?}"
    );

    // 2. 10,000-trace synthetic shadow corpus with:
    //    - 6,000 matching requests
    //    - 3,000 hits of upstream bug A (`build_prompt`, piece 2, offset 17) masking downstream bug B (`format_tools`)
    //    - 900 hits of bug C (`parse_stream`, len 120 -> 118)
    //    - 100 env_outcome replay mismatches (must not pollute bug clusters)
    //    - sensitive secret<T> PII (`SUPER_SECRET_USER_PII_TOKEN_999`) that MUST NEVER leak into JSON/work orders!
    let mut old_base = String::with_capacity(1_500_000);
    let mut new_base = String::with_capacity(1_500_000);

    for i in 0..10_000usize {
        if i < 6_000 {
            old_base.push_str(&format!(
                "{{\"request_id\":\"r{i}\",\"checkpoint\":\"build_prompt\",\"outcome\":\"ok\",\"env_outcome\":\"llm_ok\",\"features\":[\"tools\"],\"digest\":{{\"piece\":\"2\",\"len\":190,\"hash\":\"aaaa\"}},\"state\":{{\"api_key\":\"SUPER_SECRET_USER_PII_TOKEN_999\"}}}}\n"
            ));
            new_base.push_str(&format!(
                "{{\"request_id\":\"r{i}\",\"checkpoint\":\"build_prompt\",\"outcome\":\"ok\",\"env_outcome\":\"llm_ok\",\"features\":[\"tools\"],\"digest\":{{\"piece\":\"2\",\"len\":190,\"hash\":\"aaaa\"}},\"state\":{{\"api_key\":\"SUPER_SECRET_USER_PII_TOKEN_999\"}}}}\n"
            ));
        } else if i < 9_000 {
            // Bug A at build_prompt + masked Bug B at format_tools
            old_base.push_str(&format!(
                "{{\"request_id\":\"r{i}\",\"checkpoint\":\"build_prompt\",\"outcome\":\"ok\",\"env_outcome\":\"llm_ok\",\"features\":[\"tools\",\"thinking\"],\"digest\":{{\"piece\":\"2\",\"len\":190,\"hash\":\"aaaa\",\"first_diff_offset\":17}},\"state\":{{\"api_key\":\"SUPER_SECRET_USER_PII_TOKEN_999\"}}}}\n\
                 {{\"request_id\":\"r{i}\",\"checkpoint\":\"format_tools\",\"outcome\":\"ok\",\"features\":[\"tools\",\"thinking\"],\"digest\":{{\"piece\":\"0\",\"len\":80,\"hash\":\"old_b\"}}}}\n"
            ));
            new_base.push_str(&format!(
                "{{\"request_id\":\"r{i}\",\"checkpoint\":\"build_prompt\",\"outcome\":\"ok\",\"env_outcome\":\"llm_ok\",\"features\":[\"tools\",\"thinking\"],\"digest\":{{\"piece\":\"2\",\"len\":190,\"hash\":\"bbbb\",\"first_diff_offset\":17}},\"state\":{{\"api_key\":\"SUPER_SECRET_USER_PII_TOKEN_999\"}}}}\n\
                 {{\"request_id\":\"r{i}\",\"checkpoint\":\"format_tools\",\"outcome\":\"ok\",\"features\":[\"tools\",\"thinking\"],\"digest\":{{\"piece\":\"0\",\"len\":76,\"hash\":\"new_b\"}}}}\n"
            ));
        } else if i < 9_900 {
            // Bug C at parse_stream
            old_base.push_str(&format!(
                "{{\"request_id\":\"r{i}\",\"checkpoint\":\"parse_stream\",\"outcome\":\"ok\",\"features\":[\"caching\"],\"digest\":{{\"piece\":\"0\",\"len\":120,\"hash\":\"c_old\",\"first_diff_offset\":4}}}}\n"
            ));
            new_base.push_str(&format!(
                "{{\"request_id\":\"r{i}\",\"checkpoint\":\"parse_stream\",\"outcome\":\"ok\",\"features\":[\"caching\"],\"digest\":{{\"piece\":\"0\",\"len\":118,\"hash\":\"c_new\",\"first_diff_offset\":4}}}}\n"
            ));
        } else {
            // Nondeterministic environment replay mismatch
            old_base.push_str(&format!(
                "{{\"request_id\":\"r{i}\",\"checkpoint\":\"llm_call\",\"outcome\":\"ok\",\"env_outcome\":\"reply_1\"}}\n"
            ));
            new_base.push_str(&format!(
                "{{\"request_id\":\"r{i}\",\"checkpoint\":\"llm_call\",\"outcome\":\"ok\",\"env_outcome\":\"reply_2\"}}\n"
            ));
        }
    }

    let cfg = ShadowDiffConfig::default().with_spec_secrets(&ir);
    let base_rep = diff_shadow_traces(&old_base, &new_base, &cfg).expect("diff 10k traces");

    assert_eq!(base_rep.total_requests_compared, 10_000);
    assert_eq!(base_rep.matching_requests, 6_000);
    assert_eq!(base_rep.diverging_requests, 3_900);
    assert_eq!(base_rep.env_replay_mismatches, 100);
    assert_eq!(
        base_rep.clusters.len(),
        2,
        "3,900 diverging logs must collapse into exactly 2 unique fingerprints"
    );
    assert_eq!(base_rep.clusters[0].checkpoint, "build_prompt");
    assert_eq!(base_rep.clusters[0].hit_count, 3_000);
    assert!(
        base_rep.clusters[0]
            .masked_downstream_checkpoints
            .contains("format_tools"),
        "upstream bug A must record masked downstream checkpoint `format_tools`"
    );
    assert_eq!(base_rep.clusters[1].checkpoint, "parse_stream");
    assert_eq!(base_rep.clusters[1].hit_count, 900);

    // Zero-PII verification: secret raw token must NEVER appear in JSON or work orders!
    let json_out = format_shadow_diff_json(&base_rep);
    let work_jsonl = export_shadow_work_orders_jsonl(&base_rep);
    assert!(
        !json_out.contains("SUPER_SECRET_USER_PII_TOKEN_999")
            && !work_jsonl.contains("SUPER_SECRET_USER_PII_TOKEN_999"),
        "ZERO-PII violation: secret<T> payload leaked!"
    );

    // 3. Outer-Loop Feature-Stratified A/B Clearance:
    //    Candidate fixes Bug A (`build_prompt`) AND Bug C (`parse_stream`), which UNMASKS Bug B (`format_tools`)!
    let old_cand = r#"
{"request_id":"c1","checkpoint":"build_prompt","outcome":"ok","features":["tools","thinking"],"digest":{"piece":"2","len":190,"hash":"aaaa"}}
{"request_id":"c1","checkpoint":"format_tools","outcome":"ok","features":["tools","thinking"],"digest":{"piece":"0","len":80,"hash":"old_b"}}
{"request_id":"c2","checkpoint":"parse_stream","outcome":"ok","features":["caching"],"digest":{"piece":"0","len":120,"hash":"c_old"}}
"#;
    let new_cand = r#"
{"request_id":"c1","checkpoint":"build_prompt","outcome":"ok","features":["tools","thinking"],"digest":{"piece":"2","len":190,"hash":"aaaa"}}
{"request_id":"c1","checkpoint":"format_tools","outcome":"ok","features":["tools","thinking"],"digest":{"piece":"0","len":76,"hash":"new_b"}}
{"request_id":"c2","checkpoint":"parse_stream","outcome":"ok","features":["caching"],"digest":{"piece":"0","len":120,"hash":"c_old"}}
"#;
    let cand_rep = diff_shadow_traces(old_cand, new_cand, &cfg).expect("diff candidate");
    let ab = compare_ab_shadow_clearance(&base_rep, &cand_rep);
    assert!(
        !ab.has_regressions_or_persisting,
        "clearing A & C while unmasking previously masked B should not be flagged as regression: {:?}",
        ab.entries
    );
    assert!(ab.entries.iter().any(|e| {
        e.checkpoint == "build_prompt" && e.verdict == AbFingerprintVerdict::Cleared
    }));
    assert!(ab.entries.iter().any(|e| {
        e.checkpoint == "format_tools" && e.verdict == AbFingerprintVerdict::UnmaskedDownstream
    }));

    // 4. Verify `--shadow-probe` Rust codegen emits `observe_shadow_jsonl` without breaking default
    let rust_probe = emit_rust_with_options(
        &ir,
        RustEmitOptions {
            no_std: false,
            shadow_probe: true,
        },
    );
    assert!(rust_probe.contains("pub fn observe_shadow_jsonl"));
    let rust_default = emit_rust_with_options(&ir, RustEmitOptions::default());
    assert!(!rust_default.contains("observe_shadow_jsonl"));
}

#[test]
fn test_v05_compiled_ledger_and_liskov_wing_behavioral_subtyping() {
    let valid_ledger = r#"
ledger demo_ledger version 1

obligation INV-SUB-1 {
  category: Safety,
  description: "Every Transport clears pending items upon close",
  contract: "spec/transport_contract.ilvm",
  bind: implements Transport,
  mode: subtyping,
  anti_vacuity: "test_transport_close_bug",
}

exempt "fp:LegacyConn::TERMINAL_RESURRECTION::closed" {
  owner: "core-team",
  reason: "Scheduled for v2 cutover",
  tracking: "ISSUE-99",
}
"#;
    assert!(is_ledger_ilvm_source(valid_ledger));
    let compiled = parse_and_validate_ledger(valid_ledger, &["INV-SUB".to_string()])
        .expect("parse valid compiled ledger");
    assert_eq!(compiled.obligations.len(), 1);
    assert_eq!(compiled.exemptions.len(), 1);
    let md = render_ledger_markdown(&compiled);
    assert!(md.contains("INV-SUB-1") && md.contains("ISSUE-99"));

    // Negative controls: duplicate ID, placeholder TBD anti_vacuity, unaudited exempt
    let bad_ledger = r#"
ledger bad version 1
obligation INV-X-1 {
  category: Safety,
  description: "bad",
  spec: "spec/a.ilvm",
  anti_vacuity: "TBD",
}
obligation INV-X-1 {
  category: Safety,
  description: "dup",
  spec: "spec/a.ilvm",
  anti_vacuity: "ok_test",
}
exempt "fp:x" {
  owner: "",
  reason: "TBD",
}
"#;
    let errs = parse_and_validate_ledger(bad_ledger, &[]).expect_err("bad ledger must fail");
    let codes: BTreeSet<&str> = errs.iter().map(|d| d.code.as_str()).collect();
    assert!(codes.contains("E_LEDGER_DUP_ID"));
    assert!(codes.contains("E_LEDGER_VACUOUS_NEGATIVE"));
    assert!(codes.contains("E_EXEMPT_UNAUDITED"));

    // Liskov-Wing Behavioral Subtyping: standard `.ilvm` contract vs conforming & violating impls
    let contract_src = r#"
module transport_contract version 1
state Transport {
  closed: bool = false,
  pending_nonempty: bool = false,
}
invariant INV_CLOSE_CLEAN "closed transport has no pending items" {
  closed => !pending_nonempty
}
"#;
    let good_impl_src = r#"
module http_transport version 1
state HttpTransport {
  closed: bool = false,
  pending_nonempty: bool = false,
}
flow enqueue() requires !closed {
  pending_nonempty = true;
}
flow close() {
  closed = true;
  pending_nonempty = false;
}
"#;
    let bad_impl_src = good_impl_src.replace("pending_nonempty = false;", "");
    let missing_field_impl_src = r#"
module minimal_transport version 1
state MinTransport {
  closed: bool = false,
}
flow close() { closed = true; }
"#;

    let contract_ir = compile_source(contract_src).unwrap();
    let good_ir = compile_source(good_impl_src).unwrap();
    let bad_ir = compile_source(&bad_impl_src).unwrap();
    let missing_ir = compile_source(missing_field_impl_src).unwrap();
    let cfg = CheckConfig::default();

    let r_good = check_behavioral_subtyping(
        "INV-SUB-1",
        "HttpTransport",
        &contract_ir,
        &good_ir,
        SubtypeCheckMode::Subtyping,
        &cfg,
    );
    assert!(r_good.is_ok(), "conforming subtype must pass: {:?}", r_good.failure);

    let r_bad = check_behavioral_subtyping(
        "INV-SUB-1",
        "BadHttpTransport",
        &contract_ir,
        &bad_ir,
        SubtypeCheckMode::Subtyping,
        &cfg,
    );
    assert_eq!(
        r_bad.failure.as_ref().map(|d| d.code.as_str()),
        Some("E_SUBTYPE_SAFETY_VIOLATED")
    );

    let r_missing = check_behavioral_subtyping(
        "INV-SUB-1",
        "MinTransport",
        &contract_ir,
        &missing_ir,
        SubtypeCheckMode::Subtyping,
        &cfg,
    );
    assert_eq!(
        r_missing.failure.as_ref().map(|d| d.code.as_str()),
        Some("E_SUBTYPE_MISSING_FIELD")
    );

    // Canonical fingerprint determinism sanity check
    assert_eq!(
        canonical_fingerprint("Conn", "CONTRACT_WEAKENED", "INV_1"),
        "fp:Conn::CONTRACT_WEAKENED::INV_1"
    );

    // Rich compiled ledger schema (`formal`, `modules`, `gate`, `specs`), path verification,
    // zero-drift Markdown view checking, and Fail-Closed `E_VACUOUS_CONTRACT_SCOPE` on empty lists.
    let rich_ledger = r#"
ledger demo_rich version 1

obligation INV-DEMO-1 {
  category: "Self-Hosting & Core",
  description: "Rich compiled obligation with modules and multi-spec floors",
  formal: "All referenced modules and specs are checked fail-closed",
  modules: ["crates/ilvm-core/src/lib.rs", "spec/cegar_verifier.ilvm"],
  specs: [
    "spec/cegar_verifier.ilvm": 100,
    "spec/diff_gate.ilvm": 100,
  ],
  gate: "Compiled ledger gate",
  anti_vacuity: "test_rich_ledger_negative",
}
"#;
    let parsed_rich = parse_and_validate_ledger(rich_ledger, &["INV-DEMO".to_string()])
        .expect("parse rich ledger");
    assert_eq!(parsed_rich.obligations.len(), 1);
    assert_eq!(parsed_rich.obligations[0].all_spec_checks().len(), 2);
    assert_eq!(parsed_rich.obligations[0].referenced_paths().len(), 3);

    let broken = verify_compiled_ledger_paths(&parsed_rich, |p| p != "spec/diff_gate.ilvm");
    assert_eq!(broken.len(), 1);
    assert_eq!(broken[0].code, "E_LEDGER_BROKEN_PATH");

    let rendered = render_ledger_markdown(&parsed_rich);
    assert!(check_ledger_markdown_drift(&parsed_rich, &rendered).is_none());
    let drifted = format!("{rendered}\nextra drift\n");
    let drift_diag = check_ledger_markdown_drift(&parsed_rich, &drifted)
        .expect("drifted markdown must be flagged");
    assert_eq!(drift_diag.code, "E_LEDGER_VIEW_DRIFT");

    // Fail-Closed negative controls for empty `modules: []` / `specs: []` and bad `min_mutation`
    let vacuous_lists = r#"
ledger bad_scopes version 1
obligation INV-VAC-1 {
  category: Safety,
  description: "empty modules scope",
  modules: [],
  anti_vacuity: "test_neg",
}
obligation INV-VAC-2 {
  category: Safety,
  description: "empty specs scope",
  specs: [],
  min_mutation: 105,
  anti_vacuity: "test_neg",
}
"#;
    let vac_errs = parse_and_validate_ledger(vacuous_lists, &[])
        .expect_err("empty modules/specs and invalid min_mutation must fail closed");
    let vac_codes: BTreeSet<&str> = vac_errs.iter().map(|d| d.code.as_str()).collect();
    assert!(vac_codes.contains("E_VACUOUS_CONTRACT_SCOPE"), "got {vac_codes:?}");
    assert!(vac_codes.contains("E_LEDGER_MUTATION_WITHOUT_SPEC"), "got {vac_codes:?}");
}

#[test]
fn test_v05_contract_diff_no_false_positives_on_synthetic_auto_invariants_and_heuristics() {
    let lcfg = GraphLintConfig::default();

    // 1. Adding a new state field that extends synthetic `INV_TEARDOWN_CLEAN` must NOT report
    //    `CONTRACT_WEAKENED`, and dropping an uncontracted field referenced only by synthetic
    //    `INV_TEARDOWN_CLEAN` must NOT report `TRACKED_FIELD_DROPPED`.
    let base_synth = r#"
module disp version 1
state Dispatcher {
  torn_down: bool = false,
  has_body: bool = true,
  has_legacy: bool = false,
}
invariant INV_TEARDOWN_CLEAN "Teardown must release handles" {
  torn_down => (!has_body && !has_legacy)
}
flow teardown_close() {
  torn_down = true;
}
"#;
    let head_synth = r#"
module disp version 1
state Dispatcher {
  torn_down: bool = false,
  has_body: bool = true,
  has_new_timer: bool = false,
}
invariant INV_TEARDOWN_CLEAN "Teardown must release handles" {
  torn_down => (!has_body && !has_new_timer)
}
flow teardown_close() {
  torn_down = true;
}
"#;
    let base_ir = compile_source(base_synth).expect("compile base_synth");
    let head_ir = compile_source(head_synth).expect("compile head_synth");
    let base_an = analyze_state_graph(&base_ir, &lcfg).expect("analyze base_synth");
    let head_an = analyze_state_graph(&head_ir, &lcfg).expect("analyze head_synth");

    let rep_fwd = analyze_contract_diff(
        "Dispatcher",
        &base_ir,
        &head_ir,
        &base_an,
        &head_an,
        &ContractDiffConfig::default(),
    )
    .expect("diff fwd");
    assert!(
        !rep_fwd.has_blocking_regressions(),
        "synthetic INV_TEARDOWN_CLEAN field additions/refactors must not produce blocking guard regressions: {:?}",
        rep_fwd.regressions
    );
    assert_eq!(rep_fwd.contract_strength, ContractStrengthDelta::Unchanged);

    // Reverse direction must also stay clean
    let rep_rev = analyze_contract_diff(
        "Dispatcher",
        &head_ir,
        &base_ir,
        &head_an,
        &base_an,
        &ContractDiffConfig::default(),
    )
    .expect("diff rev");
    assert!(
        !rep_rev.has_blocking_regressions(),
        "reverse synthetic field refactor must not produce blocking guard regressions: {:?}",
        rep_rev.regressions
    );

    // 2. Dropping a field referenced by an EXPLICIT user contract must STILL block with
    //    `TRACKED_FIELD_DROPPED` and `CONTRACT_WEAKENED`.
    let base_explicit = r#"
module sess version 1
state Sess {
  closed: bool = false,
  has_job: bool = false,
}
invariant INV_USER_CLEAN "explicit contract" {
  closed => !has_job
}
flow close() {
  closed = true;
  has_job = false;
}
"#;
    let head_dropped = r#"
module sess version 1
state Sess {
  closed: bool = false,
}
flow close() {
  closed = true;
}
"#;
    let be_ir = compile_source(base_explicit).expect("compile base_explicit");
    let hd_ir = compile_source(head_dropped).expect("compile head_dropped");
    let be_an = analyze_state_graph(&be_ir, &lcfg).expect("analyze base_explicit");
    let hd_an = analyze_state_graph(&hd_ir, &lcfg).expect("analyze head_dropped");
    let rep_drop = analyze_contract_diff(
        "Sess",
        &be_ir,
        &hd_ir,
        &be_an,
        &hd_an,
        &ContractDiffConfig::default(),
    )
    .expect("diff explicit drop");
    assert!(
        rep_drop
            .regressions
            .iter()
            .any(|r| r.kind == GuardRegressionKind::TrackedFieldDropped && r.subject == "has_job"),
        "dropping a field referenced by an explicit contract must still report TRACKED_FIELD_DROPPED: {:?}",
        rep_drop.regressions
    );

    // 3. Heuristic `TERMINAL_RESURRECTION` flipping `EXACT -> SYMBOLIC` due to a new branch param
    //    must NOT trigger `EXACT_TO_SYMBOLIC_PRECISION_LOSS`, whereas an explicit invariant
    //    (`INV_USER_CLEAN`) flipping `EXACT -> SYMBOLIC` MUST still block!
    let base_resurrect = r#"
module stream version 1
state Stream {
  torn_down: bool = false,
  active: bool = false,
}
flow teardown_close() {
  torn_down = true;
  active = false;
}
flow connect() {
  active = true;
}
"#;
    let head_resurrect_branched = r#"
module stream version 1
state Stream {
  torn_down: bool = false,
  active: bool = false,
}
flow teardown_close() {
  torn_down = true;
  active = false;
}
flow connect(cond_timeout: bool) {
  if cond_timeout {
    active = true;
  } else {
    active = true;
  }
}
"#;
    let br_ir = compile_source(base_resurrect).expect("compile base_resurrect");
    let hr_ir = compile_source(head_resurrect_branched).expect("compile head_resurrect_branched");
    let br_an = analyze_state_graph(&br_ir, &lcfg).expect("analyze base_resurrect");
    let hr_an = analyze_state_graph(&hr_ir, &lcfg).expect("analyze head_resurrect_branched");
    assert!(
        br_an.violations.iter().any(|v| {
            v.kind == ilvm_core::graph_lint::GraphLintKind::TerminalResurrection
                && v.confidence == ilvm_core::graph_lint::TraceConfidence::Exact
        }),
        "non-vacuity check: base must have EXACT TERMINAL_RESURRECTION"
    );
    assert!(
        hr_an.violations.iter().any(|v| {
            v.kind == ilvm_core::graph_lint::GraphLintKind::TerminalResurrection
                && v.confidence == ilvm_core::graph_lint::TraceConfidence::Symbolic
        }),
        "non-vacuity check: head must have SYMBOLIC TERMINAL_RESURRECTION"
    );
    let rep_heur = analyze_contract_diff(
        "Stream",
        &br_ir,
        &hr_ir,
        &br_an,
        &hr_an,
        &ContractDiffConfig::default(),
    )
    .expect("diff heuristic exact->symbolic");
    assert!(
        !rep_heur
            .regressions
            .iter()
            .any(|r| r.kind == GuardRegressionKind::ExactToSymbolicPrecisionLoss),
        "heuristic TERMINAL_RESURRECTION branch-param change must not block as EXACT_TO_SYMBOLIC_PRECISION_LOSS: {:?}",
        rep_heur.regressions
    );

    let base_explicit_viol = r#"
module stream version 1
state Stream {
  closed: bool = false,
  active: bool = false,
}
invariant INV_USER_CLEAN "closed clears active" {
  closed => !active
}
flow open() {
  active = true;
}
flow close() {
  closed = true;
}
"#;
    let head_explicit_evade = r#"
module stream version 1
state Stream {
  closed: bool = false,
  active: bool = false,
}
invariant INV_USER_CLEAN "closed clears active" {
  closed => !active
}
flow open(cond_opaque_gate: bool) {
  if cond_opaque_gate {
    active = true;
  }
}
flow close() {
  closed = true;
}
"#;
    let bev_ir = compile_source(base_explicit_viol).expect("compile base_explicit_viol");
    let hev_ir = compile_source(head_explicit_evade).expect("compile head_explicit_evade");
    let bev_an = analyze_state_graph(&bev_ir, &lcfg).expect("analyze base_explicit_viol");
    let hev_an = analyze_state_graph(&hev_ir, &lcfg).expect("analyze head_explicit_evade");
    assert!(
        bev_an.violations.iter().any(|v| {
            v.id == "INV_USER_CLEAN"
                && v.confidence == ilvm_core::graph_lint::TraceConfidence::Exact
        }),
        "non-vacuity check: base must have EXACT INV_USER_CLEAN"
    );
    assert!(
        hev_an.violations.iter().any(|v| {
            v.id == "INV_USER_CLEAN"
                && v.confidence == ilvm_core::graph_lint::TraceConfidence::Symbolic
        }),
        "non-vacuity check: head must have SYMBOLIC INV_USER_CLEAN"
    );
    let rep_evade = analyze_contract_diff(
        "Stream",
        &bev_ir,
        &hev_ir,
        &bev_an,
        &hev_an,
        &ContractDiffConfig::default(),
    )
    .expect("diff explicit evade");
    assert!(
        rep_evade
            .regressions
            .iter()
            .any(|r| r.kind == GuardRegressionKind::ExactToSymbolicPrecisionLoss),
        "explicit invariant EXACT -> SYMBOLIC evasion must STILL block with EXACT_TO_SYMBOLIC_PRECISION_LOSS: {:?}",
        rep_evade.regressions
    );
}
