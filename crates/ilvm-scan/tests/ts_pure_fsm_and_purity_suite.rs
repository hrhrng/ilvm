//! Regression & Alpha-Invariance Suite for:
//! 1. TypeScript Pure-Function Discriminated-Union FSM Extraction & `cross_variant_field_leak`
//! 2. Multi-Language `--purity-check` (TypeScript, Python, Go, Java)
//! 3. `render_inline_arm` Recursive `If`, Identity-Guarded `finally`, and Promise `.finally`/`.then(s, s)`
//! 4. TS Closure Factory & Type-Driven Options Object Synthesis in CEGAR Repro Harnesses

use ilvm_core::graph_lint::GraphLintConfig;
use ilvm_core::lint_graph_source;
use ilvm_scan::extract::{extract_all_stateful_fsms, extract_fsm_from_sources};
use ilvm_scan::model::{FindingKind, Language};
use ilvm_scan::purity::check_multilang_purity;
use ilvm_scan::repro::{
    emit_repro_harness, ReproEmitOptions, ReproRunnerKind, ReproTraceInputStep, ReproViolationPlan,
};
use ilvm_scan::scan_sources;

#[test]
fn test_ts_pure_discriminated_union_table_extraction_and_alpha_invariance() {
    let original_ts = r#"
export type SandboxState =
  | { kind: "none" }
  | { kind: "provisioning"; requestId: string }
  | { kind: "ready"; sandboxId: string }
  | { kind: "terminated"; reason: string };

export type SandboxAction =
  | { type: "provision"; requestId: string }
  | { type: "ready"; sandboxId: string }
  | { type: "terminate"; reason: string }
  | { type: "reset" };

const SANDBOX_TRANSITIONS: Record<
  SandboxAction["type"],
  Partial<Record<SandboxState["kind"], (s: SandboxState, a: SandboxAction) => SandboxState>>
> = {
  provision: {
    none: (_s, a) => ({ kind: "provisioning", requestId: a.requestId }),
  },
  ready: {
    provisioning: (_s, a) => ({ kind: "ready", sandboxId: a.sandboxId }),
  },
  terminate: {
    none: (_s, a) => ({ kind: "terminated", reason: a.reason }),
    provisioning: (_s, a) => ({ kind: "terminated", reason: a.reason }),
    ready: (_s, a) => ({ kind: "terminated", reason: a.reason }),
  },
  reset: {
    terminated: () => ({ kind: "none" }),
  },
};

export function createInitialSandboxState(): SandboxState {
  return { kind: "none" };
}

export function transitionSandbox(state: SandboxState, action: SandboxAction): SandboxState {
  const handler = SANDBOX_TRANSITIONS[action.type][state.kind];
  if (!handler) {
    throw new Error(`Invalid transition ${action.type} from ${state.kind}`);
  }
  return handler(state, action);
}
"#;

    // 100% alpha-renamed equivalent with zero domain words
    let renamed_ts = r#"
export type Z0 =
  | { tag: "a0" }
  | { tag: "a1"; p0: string }
  | { tag: "a2"; p1: string }
  | { tag: "a3"; p2: string };

export type Z1 =
  | { op: "k0"; p0: string }
  | { op: "k1"; p1: string }
  | { op: "k2"; p2: string }
  | { op: "k3" };

const T_MAP: Record<
  Z1["op"],
  Partial<Record<Z0["tag"], (q: Z0, m: Z1) => Z0>>
> = {
  k0: {
    a0: (_q, m) => ({ tag: "a1", p0: m.p0 }),
  },
  k1: {
    a1: (_q, m) => ({ tag: "a2", p1: m.p1 }),
  },
  k2: {
    a0: (_q, m) => ({ tag: "a3", p2: m.p2 }),
    a1: (_q, m) => ({ tag: "a3", p2: m.p2 }),
    a2: (_q, m) => ({ tag: "a3", p2: m.p2 }),
  },
  k3: {
    a3: () => ({ tag: "a0" }),
  },
};

export function initZ0(): Z0 {
  return { tag: "a0" };
}

export function stepZ0(q: Z0, m: Z1): Z0 {
  const fn_ = T_MAP[m.op][q.tag];
  if (!fn_) {
    throw new Error("illegal");
  }
  return fn_(q, m);
}
"#;

    let fsms_orig = extract_all_stateful_fsms([("sandbox_state.ts", original_ts)]);
    assert_eq!(
        fsms_orig.len(),
        1,
        "expected exactly 1 pure TS FSM extracted, got {:?}",
        fsms_orig.iter().map(|f| &f.type_name).collect::<Vec<_>>()
    );
    let (_, rep_orig) = lint_graph_source(&fsms_orig[0].ilvm_source, &GraphLintConfig::default())
        .expect("original pure TS .ilvm must compile and BFS-check");
    assert_eq!(
        rep_orig.reachable_idle_states, 4,
        "all 4 union variants should be reachable:\n{}",
        fsms_orig[0].ilvm_source
    );
    assert!(
        rep_orig.violations.is_empty(),
        "clean 4-state cyclic table FSM should have 0 violations, got: {:?}",
        rep_orig.violations
    );

    let fsms_alpha = extract_all_stateful_fsms([("z0.ts", renamed_ts)]);
    assert_eq!(
        fsms_alpha.len(),
        1,
        "alpha-renamed pure TS FSM must extract identically"
    );
    let (_, rep_alpha) = lint_graph_source(&fsms_alpha[0].ilvm_source, &GraphLintConfig::default())
        .expect("alpha-renamed pure TS .ilvm must compile and BFS-check");
    assert_eq!(
        rep_alpha.reachable_idle_states, rep_orig.reachable_idle_states,
        "alpha-renamed FSM must have identical reachable state count"
    );
    assert_eq!(
        rep_alpha.violations.len(),
        rep_orig.violations.len(),
        "alpha-renamed FSM must have identical violation count"
    );
}

#[test]
fn test_ts_pure_reducer_cross_variant_field_leak_and_alpha_invariance() {
    let leaky_ts = r#"
export type ExecutionState =
  | { status: "idle"; updatedAt: number }
  | { status: "claimed"; updatedAt: number; leaseId: string; ownerId: string }
  | { status: "terminated"; updatedAt: number; exitCode: number };

export type ExecutionEvent =
  | { type: "claim"; leaseId: string; ownerId: string; at: number }
  | { type: "release"; at: number }
  | { type: "terminate"; exitCode: number; at: number };

export function transitionExecution(
  state: ExecutionState,
  event: ExecutionEvent,
): ExecutionState {
  if (event.type === "claim" && state.status === "idle") {
    return { status: "claimed", updatedAt: event.at, leaseId: event.leaseId, ownerId: event.ownerId };
  }
  if (event.type === "release" && state.status === "claimed") {
    // BUG: spreading `...state` leaks `leaseId` and `ownerId` into `idle`!
    return { ...state, status: "idle", updatedAt: event.at };
  }
  if (event.type === "terminate") {
    return { status: "terminated", updatedAt: event.at, exitCode: event.exitCode };
  }
  throw new Error("illegal");
}
"#;

    let leaky_alpha_ts = r#"
export type QState =
  | { tag: "v0"; common0: number }
  | { tag: "v1"; common0: number; xFieldA: string; xFieldB: string }
  | { tag: "v2"; common0: number; xFieldC: number };

export type QEvent =
  | { kind: "e0"; a: string; b: string; t: number }
  | { kind: "e1"; t: number }
  | { kind: "e2"; c: number; t: number };

export function stepQ(s: QState, ev: QEvent): QState {
  if (ev.kind === "e0" && s.tag === "v0") {
    return { tag: "v1", common0: ev.t, xFieldA: ev.a, xFieldB: ev.b };
  }
  if (ev.kind === "e1" && s.tag === "v1") {
    return { ...s, tag: "v0", common0: ev.t };
  }
  if (ev.kind === "e2") {
    return { tag: "v2", common0: ev.t, xFieldC: ev.c };
  }
  throw new Error("bad");
}
"#;

    let fixed_ts = leaky_ts.replace(
        r#"return { ...state, status: "idle", updatedAt: event.at };"#,
        r#"return { status: "idle", updatedAt: event.at };"#,
    );

    let rep_leaky = scan_sources([("exec.ts", leaky_ts)]);
    let leak_hits: Vec<_> = rep_leaky
        .findings
        .iter()
        .filter(|f| {
            f.kind == FindingKind::EarlyReturnStateTear
                && f.patterns.iter().any(|p| p == "cross_variant_field_leak")
        })
        .collect();
    assert_eq!(
        leak_hits.len(),
        1,
        "expected cross_variant_field_leak alert on spread across union variants, got: {:?}",
        rep_leaky.findings
    );
    assert!(
        leak_hits[0].signal_score() >= 85,
        "cross_variant_field_leak should rank high SNR (>=85), got {}",
        leak_hits[0].signal_score()
    );

    // Alpha-invariance check
    let rep_alpha = scan_sources([("q.ts", leaky_alpha_ts)]);
    let alpha_hits: Vec<_> = rep_alpha
        .findings
        .iter()
        .filter(|f| f.patterns.iter().any(|p| p == "cross_variant_field_leak"))
        .collect();
    assert_eq!(
        alpha_hits.len(),
        1,
        "alpha-renamed union spread leak must produce identical finding"
    );

    // Fixed version without spread must produce 0 leak alerts
    let rep_fixed = scan_sources([("exec_fixed.ts", fixed_ts.as_str())]);
    assert!(
        !rep_fixed
            .findings
            .iter()
            .any(|f| f.patterns.iter().any(|p| p == "cross_variant_field_leak")),
        "explicit object construction without spread must have 0 leak alerts, got: {:?}",
        rep_fixed.findings
    );
}

#[test]
fn test_multilang_purity_check_ts_py_go_java() {
    let pure_ts = r#"
import type { IncomingMessage } from "node:http";
import { createHash } from "node:crypto";

export function deterministicDigest(seed: string, tsMs: number): string {
  const d = new Date(tsMs);
  const n = Math.max(0, d.getUTCFullYear());
  return createHash("sha256").update(`${seed}:${n}`).digest("hex");
}
"#;
    let impure_ts = r#"
import fs from "node:fs";
import { randomUUID } from "node:crypto";

export async function impureCore(url: string) {
  const now = Date.now();
  const d = new Date();
  const r = Math.random();
  const env = process.env.SECRET;
  const id = randomUUID();
  const res = await fetch(url);
  return { fs, now, d, r, env, id, res };
}
"#;

    let pure_py = r#"
from dataclasses import dataclass
from typing import Literal
import hashlib

@dataclass(frozen=True)
class State:
    phase: Literal["idle", "done"]

def step(s: State, payload: bytes) -> tuple[State, str]:
    return State("done"), hashlib.sha256(payload).hexdigest()
"#;
    let impure_py = r#"
import os
import time
import random
import uuid

def bad_core(path: str):
    t = time.time()
    r = random.randint(1, 10)
    u = uuid.uuid4()
    f = open(path)
    return os.getenv("KEY"), t, r, u, f
"#;

    let pure_go = r#"
package core

import (
	"crypto/sha256"
	"strings"
)

func Step(s string) [32]byte {
	return sha256.Sum256([]byte(strings.TrimSpace(s)))
}
"#;
    let impure_go = r#"
package core

import (
	"net/http"
	"os"
	"time"
)

func Bad() any {
	_ = time.Now()
	_ = os.Getenv("X")
	_, _ = http.Get("https://example.com")
	return nil
}
"#;

    let pure_java = r#"
import java.util.List;
import java.util.Map;

public final class PureCore {
    public static int step(List<String> items, Map<String, Integer> weights) {
        return items.size() + weights.size();
    }
}
"#;
    let impure_java = r#"
import java.nio.file.Files;
import java.time.Instant;
import java.util.UUID;

public final class ImpureCore {
    public static Object bad() {
        long t = System.currentTimeMillis();
        Instant now = Instant.now();
        double r = Math.random();
        UUID id = UUID.randomUUID();
        return "" + t + now + r + id + Files.class.getName();
    }
}
"#;

    let pure_rep = check_multilang_purity([
        ("core/pure.ts", pure_ts),
        ("core/pure.py", pure_py),
        ("core/pure.go", pure_go),
        ("core/PureCore.java", pure_java),
    ]);
    assert_eq!(pure_rep.files_scanned, 4);
    assert!(
        pure_rep.violations.is_empty(),
        "clean pure cores across all 4 languages must have 0 violations, got: {:?}",
        pure_rep.violations
    );

    let impure_rep = check_multilang_purity([
        ("core/impure.ts", impure_ts),
        ("core/impure.py", impure_py),
        ("core/impure.go", impure_go),
        ("core/ImpureCore.java", impure_java),
    ]);
    assert_eq!(impure_rep.files_scanned, 4);
    for lang in [
        Language::TypeScript,
        Language::Python,
        Language::Go,
        Language::Java,
    ] {
        let count = impure_rep
            .violations
            .iter()
            .filter(|v| v.language == lang)
            .count();
        assert!(
            count >= 3,
            "expected >=3 purity violations for {:?}, got {} ({:?})",
            lang,
            count,
            impure_rep.violations
        );
    }
}

#[test]
fn test_ts_finally_conditional_cleanup_and_promise_settlement_zero_fp() {
    // 1. `finally { if (!this.#destroyed) this.#destroyPromise = null; }` (CloudflareBridgeRuntime pattern)
    let bridge_ts = r#"
export class BridgeRuntime {
  #destroyed = false;
  #destroyPromise: Promise<void> | null = null;

  async status(): Promise<string> {
    if (this.#destroyed) return "stopped";
    return "running";
  }

  async destroy(): Promise<void> {
    if (this.#destroyed) return;
    if (this.#destroyPromise !== null) return this.#destroyPromise;
    const op = Promise.resolve();
    this.#destroyPromise = op;
    try {
      await op;
      this.#destroyed = true;
    } finally {
      if (!this.#destroyed) this.#destroyPromise = null;
    }
  }
}
"#;
    let bridge_fsm =
        extract_fsm_from_sources([("bridge.ts", bridge_ts)], "BridgeRuntime").expect("extract");
    assert!(
        bridge_fsm
            .ilvm_source
            .contains("if !(destroyed) { has_destroypromise = false; }")
            || bridge_fsm
                .ilvm_source
                .contains("if !(destroyed) { destroy_promise = false; }"),
        "render_inline_arm must preserve `if` inside Rejected/Ambiguous handlers:\n{}",
        bridge_fsm.ilvm_source
    );
    let (_, bridge_rep) =
        lint_graph_source(&bridge_fsm.ilvm_source, &GraphLintConfig::default()).expect("BFS bridge");
    assert!(
        !bridge_rep
            .violations
            .iter()
            .any(|v| v.id.starts_with("INV_CANCEL_SAFE_")),
        "conditional finally cleanup must NOT trigger false INV_CANCEL_SAFE_*:\n{}\nviolations: {:?}",
        bridge_fsm.ilvm_source,
        bridge_rep.violations
    );

    // 2. `this.#polling = this.poll().finally(() => { this.#polling = null; });` (SqlReplicatedSessionEventStream)
    let poller_ts = r#"
export class EventPoller {
  #polling: Promise<void> | null = null;
  #timer: { stop(): void } | null = null;

  pollOnce(): Promise<void> {
    if (this.#polling) return this.#polling;
    this.#polling = this.poll().finally(() => {
      this.#polling = null;
    });
    return this.#polling;
  }

  stop(): void {
    this.#timer?.stop();
    this.#timer = null;
  }

  private async poll(): Promise<void> {
    await Promise.resolve();
  }
}
"#;
    let poller_fsm =
        extract_fsm_from_sources([("poller.ts", poller_ts)], "EventPoller").expect("extract");
    let (_, poller_rep) =
        lint_graph_source(&poller_fsm.ilvm_source, &GraphLintConfig::default()).expect("BFS poller");
    assert!(
        !poller_rep
            .violations
            .iter()
            .any(|v| v.id.starts_with("DEADLOCK")),
        "Promise .finally() cleanup must NOT trigger false DEADLOCK:\n{}\nviolations: {:?}",
        poller_fsm.ilvm_source,
        poller_rep.violations
    );

    // 3. `const settled = () => { if (this.maintaining === pending) this.maintaining = undefined; }; void pending.then(settled, settled);` (CfE2BWorkLease)
    let lease_ts = r#"
export class WorkLease {
  private readonly held = new Map<string, object>();
  private maintaining: Promise<void> | undefined;

  register(k: string): void {
    if (!this.held.has(k)) this.held.set(k, {});
  }

  maintain(): Promise<void> {
    if (!this.maintaining) {
      const pending = this.tick();
      this.maintaining = pending;
      const settled = () => {
        if (this.maintaining === pending) this.maintaining = undefined;
      };
      void pending.then(settled, settled);
    }
    return this.maintaining;
  }

  private async tick(): Promise<void> {
    await Promise.resolve();
  }
}
"#;
    let lease_fsm =
        extract_fsm_from_sources([("lease.ts", lease_ts)], "WorkLease").expect("extract");
    let (_, lease_rep) =
        lint_graph_source(&lease_fsm.ilvm_source, &GraphLintConfig::default()).expect("BFS lease");
    assert!(
        !lease_rep
            .violations
            .iter()
            .any(|v| v.id.starts_with("DEADLOCK")),
        "void pending.then(settled, settled) with identity guard must NOT trigger false DEADLOCK:\n{}\nviolations: {:?}",
        lease_fsm.ilvm_source,
        lease_rep.violations
    );

    // 4. Closure factory identity-guarded Map finally cleanup (createNodeEnvironmentWorkWorker)
    let worker_ts = r#"
export function createWorkCoordinator() {
  const handoffs = new Map<string, Promise<void>>();
  const retiring = new Map<string, Promise<void>>();

  async function handoff(slot: string, action: () => Promise<void>) {
    const next = Promise.resolve().then(action);
    handoffs.set(slot, next);
    try {
      await next;
    } finally {
      if (handoffs.get(slot) === next) handoffs.delete(slot);
    }
  }

  async function retire(key: string) {
    const attempt = Promise.resolve();
    retiring.set(key, attempt);
    try {
      await attempt;
    } finally {
      if (retiring.get(key) === attempt) retiring.delete(key);
    }
  }

  return { handoff, retire };
}
"#;
    let worker_fsm = extract_fsm_from_sources([("worker.ts", worker_ts)], "createWorkCoordinator")
        .expect("extract closure factory");
    let (_, worker_rep) =
        lint_graph_source(&worker_fsm.ilvm_source, &GraphLintConfig::default()).expect("BFS worker");
    assert!(
        !worker_rep
            .violations
            .iter()
            .any(|v| v.id.starts_with("INV_CANCEL_SAFE_")),
        "identity-guarded finally Map.delete must NOT trigger false INV_CANCEL_SAFE_*:\n{}\nviolations: {:?}",
        worker_fsm.ilvm_source,
        worker_rep.violations
    );

    // 5. Recall preservation: a real missing cleanup across `await` MUST STILL fail `INV_CANCEL_SAFE_*`
    let buggy_ts = r#"
export class LeakyOp {
  private inflight: Promise<void> | null = null;
  private ready = false;

  async run(): Promise<void> {
    if (this.inflight) return;
    this.inflight = Promise.resolve();
    await this.inflight;
    this.ready = true;
    this.inflight = null;
  }
}
"#;
    let buggy_fsm =
        extract_fsm_from_sources([("leaky.ts", buggy_ts)], "LeakyOp").expect("extract leaky");
    let (_, buggy_rep) =
        lint_graph_source(&buggy_fsm.ilvm_source, &GraphLintConfig::default()).expect("BFS leaky");
    assert!(
        buggy_rep
            .violations
            .iter()
            .any(|v| v.id.starts_with("INV_CANCEL_SAFE_")),
        "real missing finally cleanup MUST still be caught:\n{}\nviolations: {:?}",
        buggy_fsm.ilvm_source,
        buggy_rep.violations
    );
}

#[test]
fn test_ts_closure_factory_repro_synthesizes_factory_call_and_options_object() {
    let factory_ts = r#"
export interface SupervisorOptions {
  heartbeatIntervalMs: number;
  sessionId: string;
  runTurn: () => Promise<void>;
  optionalFlag?: boolean;
}

export function createSupervisor(options: SupervisorOptions) {
  let running = false;
  let activeTurn: Promise<void> | null = null;

  return {
    async start() {
      if (running) return;
      running = true;
      activeTurn = options.runTurn();
      await activeTurn;
      activeTurn = null;
    },
    stop() {
      running = false;
    },
  };
}
"#;
    let fsm = extract_fsm_from_sources([("supervisor.ts", factory_ts)], "createSupervisor")
        .expect("extract factory");
    assert_eq!(fsm.ctor_name.as_deref(), Some("ts_factory"));
    assert_eq!(fsm.ctor_params.len(), 1);
    assert!(
        fsm.ctor_params[0].ty.contains("heartbeatIntervalMs: number"),
        "expected resolved interface schema, got: {}",
        fsm.ctor_params[0].ty
    );

    let plan = ReproViolationPlan {
        id: "INV_CANCEL_SAFE_HAS_ACTIVETURN".to_string(),
        kind: "INVARIANT_VIOLATION".to_string(),
        confidence: "MEDIUM".to_string(),
        message: "activeTurn leaked on error".to_string(),
        trace: vec![
            ReproTraceInputStep {
                event: "Init".to_string(),
                state_summary: "running=false".to_string(),
            },
            ReproTraceInputStep {
                event: "call start()".to_string(),
                state_summary: "running=true".to_string(),
            },
        ],
    };
    let opts = ReproEmitOptions {
        source_path: "supervisor.ts".to_string(),
        source_text: factory_ts.to_string(),
        runner: ReproRunnerKind::Standalone,
        ..ReproEmitOptions::default()
    };
    let emitted = emit_repro_harness(&fsm, std::slice::from_ref(&plan), &opts);
    assert!(
        emitted.content.contains("return TargetClass({")
            && !emitted.content.contains("new TargetClass("),
        "TS closure factory repro must call `TargetClass(...)` without `new`:\n{}",
        emitted.content
    );
    assert!(
        emitted.content.contains("heartbeatIntervalMs: 1")
            && emitted.content.contains("sessionId: \"ilvm\"")
            && emitted.content.contains("runTurn: async () => ({})"),
        "TS factory repro must synthesize required interface fields:\n{}",
        emitted.content
    );
}
