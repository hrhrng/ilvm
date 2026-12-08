//! High-SNR Radar Ranking, Alpha-Invariant FP Filtering, 0-Day Bug Patterns
//! (`catch_granularity_mismatch`, `sync_reentrant_arm_after_stop`, `sibling_teardown_omission`),
//! and Repo-Native Repro Harness Codegen Tests.

use ilvm_scan::extract::extract_fsm_from_sources;
use ilvm_scan::model::{FindingKind, Severity};
use ilvm_scan::repro::{
    ReproEmitOptions, ReproRunnerKind, ReproTraceInputStep, ReproViolationPlan, emit_repro_harness,
};
use ilvm_scan::scan_sources;
use oxc_allocator::Allocator;
use oxc_parser::Parser;
use oxc_span::SourceType;

#[test]
fn test_python_catch_granularity_mismatch_recall_fix_and_alpha_invariance() {
    // 1. Real-world pattern (pydantic/pydantic-ai#16643): sibling `_send_event` catches `BaseException`
    //    to roll back pre-send state across `await`, while `_solicit_response` only catches `self.transport_errors`.
    let buggy_py = r#"
class RealtimeSession:
    def __init__(self, ws, lifecycle):
        self._ws = ws
        self._lifecycle = lifecycle
        self._response_active: bool = False
        self._response_started: bool = False
        self.transport_errors = (ConnectionError,)

    async def _solicit_response(self):
        ws = self._ws
        try:
            await self._create_response()
        except self.transport_errors:
            if self._ws is ws and not self._response_started:
                self._response_active = False
            raise

    async def _create_response(self):
        self._response_active = True
        await self._send_event({"type": "response.create"})

    async def _send_event(self, event):
        commit = self._lifecycle.commit_sent()
        try:
            await self._ws.send(event)
        except BaseException:
            self._lifecycle.commit_failed(commit)
            raise
"#;

    let fixed_py = buggy_py.replace("except self.transport_errors:", "except BaseException:");

    let rep_bug = scan_sources([("realtime.py", buggy_py)]);
    let mismatch = rep_bug
        .findings
        .iter()
        .find(|f| {
            f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.patterns.iter().any(|p| p == "catch_granularity_mismatch")
        })
        .expect("must detect catch_granularity_mismatch on narrow except with sibling BaseException rollback");
    assert_eq!(mismatch.method_name.as_deref(), Some("_solicit_response"));
    assert!(
        mismatch.signal_score() >= 95,
        "catch_granularity_mismatch must carry top SNR score (>=95), got {}",
        mismatch.signal_score()
    );

    let rep_fix = scan_sources([("realtime.py", fixed_py.as_str())]);
    assert!(
        !rep_fix
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe),
        "widening to `except BaseException:` must eliminate finding: {:?}",
        rep_fix.findings
    );

    // 2. 100% Alpha-invariance: rename every user identifier to opaque tokens
    let alpha_py = r#"
class K0:
    def __init__(self, a0, b0):
        self.p0 = a0
        self.p1 = b0
        self.f0: bool = False
        self.f1: bool = False
        self.e0 = (OSError,)

    async def m0(self):
        v0 = self.p0
        try:
            await self.m1()
        except self.e0:
            if self.p0 is v0 and not self.f1:
                self.f0 = False
            raise

    async def m1(self):
        self.f0 = True
        await self.m2()

    async def m2(self):
        c0 = self.p1.z0()
        try:
            await self.p0.z1()
        except BaseException:
            self.p1.z2(c0)
            raise
"#;
    let rep_alpha = scan_sources([("opaque.py", alpha_py)]);
    assert!(
        rep_alpha.findings.iter().any(|f| {
            f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.patterns.iter().any(|p| p == "catch_granularity_mismatch")
        }),
        "alpha-renamed Python class must still fire catch_granularity_mismatch: {:?}",
        rep_alpha.findings
    );
}

#[test]
fn test_sync_reentrant_arm_after_stop_ts_py_rust_anti_fp_and_alpha_invariance() {
    // --- A. TypeScript callback-mediated re-entrancy (t3code voiceSession.ts:286-290) ---
    let ts_buggy = r#"
export class VoiceSession {
  private controller: any | null = null;
  private meteringTimer: ReturnType<typeof setInterval> | null = null;

  ensureController(): void {
    this.controller = new Controller({
      onStateChange: (s: any) => this.handleStateChange(s),
    });
  }

  private handleStateChange(s: any): void {
    if (s.phase !== 'recording') {
      this.stopRecordingActivity();
    }
  }

  private startRecordingActivity(): void {
    this.sampleRecording();
    this.meteringTimer = setInterval(() => this.sampleRecording(), 100);
  }

  private stopRecordingActivity(): void {
    if (this.meteringTimer !== null) {
      clearInterval(this.meteringTimer);
      this.meteringTimer = null;
    }
  }

  private sampleRecording(): void {
    void this.controller.handleRecorderStatus({ isFinished: true });
  }
}
"#;

    let rep_ts_bug = scan_sources([("voice.ts", ts_buggy)]);
    let reent_ts = rep_ts_bug
        .findings
        .iter()
        .find(|f| f.patterns.iter().any(|p| p == "sync_reentrant_arm_after_stop"))
        .expect("must detect sync_reentrant_arm_after_stop in TS callback-wired class");
    assert_eq!(reent_ts.method_name.as_deref(), Some("startRecordingActivity"));
    assert_eq!(reent_ts.fields, vec!["meteringTimer"]);
    assert!(reent_ts.signal_score() >= 90);

    // Fix 1: Re-check active state guard before arming `setInterval`
    let ts_fix_guard = ts_buggy.replace(
        "this.meteringTimer = setInterval(() => this.sampleRecording(), 100);",
        "if (this.controller?.phase !== 'recording') return;\n    this.meteringTimer = setInterval(() => this.sampleRecording(), 100);",
    );
    let rep_ts_fix1 = scan_sources([("voice.ts", ts_fix_guard.as_str())]);
    assert!(
        !rep_ts_fix1
            .findings
            .iter()
            .any(|f| f.patterns.iter().any(|p| p == "sync_reentrant_arm_after_stop")),
        "adding intervening guard check must clear sync_reentrant_arm_after_stop: {:?}",
        rep_ts_fix1.findings
    );

    // Fix 2: Arm `setInterval` BEFORE invoking `this.sampleRecording()`
    let ts_fix_order = ts_buggy.replace(
        "this.sampleRecording();\n    this.meteringTimer = setInterval(() => this.sampleRecording(), 100);",
        "this.meteringTimer = setInterval(() => this.sampleRecording(), 100);\n    this.sampleRecording();",
    );
    let rep_ts_fix2 = scan_sources([("voice.ts", ts_fix_order.as_str())]);
    assert!(
        !rep_ts_fix2
            .findings
            .iter()
            .any(|f| f.patterns.iter().any(|p| p == "sync_reentrant_arm_after_stop")),
        "arming timer before re-entrant call must clear sync_reentrant_arm_after_stop: {:?}",
        rep_ts_fix2.findings
    );

    // Anti-FP: benign unconditional reset-then-arm (`this.stop(); this.timer = setInterval(...)`)
    let ts_benign_reset = r#"
export class BenignRestarter {
  private timer: ReturnType<typeof setInterval> | null = null;
  stop(): void {
    if (this.timer !== null) {
      clearInterval(this.timer);
      this.timer = null;
    }
  }
  restart(): void {
    this.stop();
    this.timer = setInterval(() => {}, 250);
  }
}
"#;
    let rep_benign = scan_sources([("benign.ts", ts_benign_reset)]);
    assert!(
        !rep_benign
            .findings
            .iter()
            .any(|f| f.patterns.iter().any(|p| p == "sync_reentrant_arm_after_stop")),
        "benign unconditional `this.stop(); this.timer = setInterval(...)` must NOT trigger FP: {:?}",
        rep_benign.findings
    );

    // Alpha-invariance for TS callback re-entrancy (opaque identifiers)
    let ts_alpha = r#"
export class X0 {
  private p0: any | null = null;
  private p1: ReturnType<typeof setInterval> | null = null;
  f0(): void { this.p0 = new Z0({ k0: () => this.f1() }); }
  f1(): void { if (true) { this.f3(); } }
  f2(): void { this.f4(); this.p1 = setInterval(() => this.f4(), 50); }
  f3(): void { if (this.p1 !== null) { clearInterval(this.p1); this.p1 = null; } }
  f4(): void { void this.p0.z9(); }
}
"#;
    let rep_alpha_ts = scan_sources([("opaque.ts", ts_alpha)]);
    assert!(
        rep_alpha_ts
            .findings
            .iter()
            .any(|f| f.patterns.iter().any(|p| p == "sync_reentrant_arm_after_stop")),
        "alpha-renamed TS class must still trigger sync_reentrant_arm_after_stop: {:?}",
        rep_alpha_ts.findings
    );

    // --- B. Python conditional re-entry before task/timer arming ---
    let py_buggy = r#"
import asyncio

class Poller:
    def __init__(self):
        self.active: bool = False
        self.task: asyncio.Task | None = None

    def start(self):
        self.active = True
        self.probe()
        self.task = asyncio.create_task(self.run())

    def stop(self):
        self.active = False
        if self.task is not None:
            self.task.cancel()
            self.task = None

    def probe(self):
        if not self.active:
            self.stop()

    async def run(self):
        pass
"#;
    let rep_py_bug = scan_sources([("poller.py", py_buggy)]);
    assert!(
        rep_py_bug
            .findings
            .iter()
            .any(|f| f.patterns.iter().any(|p| p == "sync_reentrant_arm_after_stop")),
        "must detect Python sync_reentrant_arm_after_stop: {:?}",
        rep_py_bug.findings
    );

    // --- C. Rust conditional re-entry before handle arming ---
    let rs_buggy = r#"
pub struct Runner {
    stopped: bool,
    handle: Option<u32>,
}
impl Runner {
    pub fn start(&mut self) {
        self.stopped = false;
        self.step_once();
        self.handle = Some(1);
    }
    pub fn stop(&mut self) {
        self.stopped = true;
        self.handle = None;
    }
    fn step_once(&mut self) {
        if self.stopped {
            self.stop();
        }
    }
}
"#;
    let rep_rs_bug = scan_sources([("runner.rs", rs_buggy)]);
    assert!(
        rep_rs_bug
            .findings
            .iter()
            .any(|f| f.patterns.iter().any(|p| p == "sync_reentrant_arm_after_stop")),
        "must detect Rust sync_reentrant_arm_after_stop: {:?}",
        rep_rs_bug.findings
    );
}

#[test]
fn test_alpha_invariant_fp_filters_and_high_snr_ranking_order() {
    // 1. Effect / Result-discriminated `await` + workspace total async wrapper + `.unref()` one-shot timeout
    let runtime_ts = r#"
export async function opaqueTotalWrapper<T>(fn: () => Promise<T>) {
  try {
    return { _tag: "Success" as const, value: await fn() };
  } catch (e) {
    return { _tag: "Failure" as const, error: e };
  }
}

export function useOpaqueCommand(cmd: () => Promise<void>) {
  return () => opaqueTotalWrapper(cmd);
}
"#;

    let ui_and_timers_ts = r#"
import { useRef, useState } from 'react';
import { opaqueTotalWrapper, useOpaqueCommand } from './runtime';

export function CleanEffectComponent(op: () => Promise<void>) {
  const inFlight = useRef(false);
  const [busy, setBusy] = useState(false);
  const runCmd = useOpaqueCommand(op);

  const submitDiscriminated = async () => {
    inFlight.current = true;
    setBusy(true);
    const res = await runCmd();
    inFlight.current = false;
    setBusy(false);
    if (res._tag === "Failure") {
      return;
    }
  };

  const submitDiscardedTotal = async () => {
    inFlight.current = true;
    await opaqueTotalWrapper(op);
    inFlight.current = false;
  };

  const submitAllSettled = async () => {
    inFlight.current = true;
    await Promise.allSettled([op()]);
    inFlight.current = false;
  };

  return { submitDiscriminated, submitDiscardedTotal, submitAllSettled };
}

export class UnrefTimeoutHost {
  private active = false;
  kick(): void {
    this.active = true;
    setTimeout(() => { this.active = false; }, 5000).unref();
    const t = setTimeout(() => { this.active = false; }, 1000);
    t.unref?.();
  }
}

export class UnrefIntervalLeak {
  private active = false;
  start(): void {
    this.active = true;
    setInterval(() => {}, 1000).unref();
  }
}

export function SpinnerOnlyComponent(api: { save: () => Promise<void> }) {
  const [saving, setSaving] = useState(false);
  const onSave = async () => {
    setSaving(true);
    await api.save();
    setSaving(false);
  };
  return { onSave };
}

export class SiblingTeardownBug {
  private readonly a = new Map<string, number>();
  private readonly b = new Map<string, number>();
  private readonly c = new Map<string, number>();

  put(k: string): void {
    this.a.set(k, 1);
    this.b.set(k, 2);
    this.c.set(k, 3);
  }

  remove(k: string): void {
    this.c.delete(k);
  }

  clear(): void {
    this.a.clear();
    this.b.clear();
    // Bug: forgot `this.c.clear()` while clearing 2 sibling maps!
  }
}
"#;

    let rep = scan_sources([
        ("runtime.ts", runtime_ts),
        ("app.tsx", ui_and_timers_ts),
    ]);

    // CleanEffectComponent must have ZERO ASYNC_AWAIT_CANCEL_UNSAFE findings!
    assert!(
        !rep.findings.iter().any(|f| {
            f.type_name == "CleanEffectComponent" && f.kind == FindingKind::AsyncAwaitCancelUnsafe
        }),
        "Result-discriminated / workspace-total / Promise.allSettled awaits must produce 0 FPs: {:?}",
        rep.findings
    );

    // UnrefTimeoutHost must have ZERO ASYMMETRIC_CLEANUP findings!
    assert!(
        !rep.findings.iter().any(|f| {
            f.type_name == "UnrefTimeoutHost" && f.kind == FindingKind::AsymmetricCleanup
        }),
        ".unref() one-shot setTimeout must NOT trigger ASYMMETRIC_CLEANUP: {:?}",
        rep.findings
    );

    // UnrefIntervalLeak MUST still trigger ASYMMETRIC_CLEANUP (repeating interval leaks callbacks)!
    assert!(
        rep.findings.iter().any(|f| {
            f.type_name == "UnrefIntervalLeak" && f.kind == FindingKind::AsymmetricCleanup
        }),
        "setInterval().unref() must STILL trigger ASYMMETRIC_CLEANUP: {:?}",
        rep.findings
    );

    // SpinnerOnlyComponent must be downgraded to Severity::Medium with `ui_state_flag`!
    let spinner = rep
        .findings
        .iter()
        .find(|f| {
            f.type_name == "SpinnerOnlyComponent" && f.kind == FindingKind::AsyncAwaitCancelUnsafe
        })
        .expect("SpinnerOnlyComponent should still be reported at Medium severity");
    assert_eq!(spinner.severity, Severity::Medium);
    assert!(spinner.patterns.iter().any(|p| p == "ui_state_flag"));

    // SiblingTeardownBug must get `sibling_teardown_omission` and outrank SpinnerOnlyComponent!
    let sibling = rep
        .findings
        .iter()
        .find(|f| {
            f.type_name == "SiblingTeardownBug" && f.kind == FindingKind::AsymmetricCleanup
        })
        .expect("SiblingTeardownBug must trigger ASYMMETRIC_CLEANUP");
    assert!(sibling.patterns.iter().any(|p| p == "sibling_teardown_omission"));
    assert!(
        sibling.signal_score() > spinner.signal_score(),
        "sibling_teardown_omission ({}) must strictly outrank ui_state_flag ({})",
        sibling.signal_score(),
        spinner.signal_score()
    );

    // Prioritized ordering places highest score first, and JSON includes `signal_score`
    let ranked = rep.prioritized_findings();
    assert_eq!(ranked[0].type_name, "SiblingTeardownBug");
    for pair in ranked.windows(2) {
        assert!(pair[0].signal_score() >= pair[1].signal_score());
    }
    let json = rep.format_json();
    assert!(json.contains("\"signal_score\":"));
}

#[test]
fn test_repo_native_repro_harness_emitters_vitest_pytest_cargo_junit() {
    let sample_violation = ReproViolationPlan {
        kind: "INVARIANT_VIOLATION".to_string(),
        id: "INV_TEARDOWN_CLEAN".to_string(),
        confidence: "EXACT".to_string(),
        message: "Teardown left active handles".to_string(),
        trace: vec![
            ReproTraceInputStep {
                event: "Init".to_string(),
                state_summary: "closed=false".to_string(),
            },
            ReproTraceInputStep {
                event: "call open()".to_string(),
                state_summary: "closed=false".to_string(),
            },
            ReproTraceInputStep {
                event: "call teardown_close()".to_string(),
                state_summary: "closed=true".to_string(),
            },
        ],
    };

    // 1. Vitest TypeScript harness parses cleanly via `oxc_parser`
    let ts_src = r#"
export class DemoConn {
  private closed = false;
  private handles = new Map<string, number>();
  open(): void {
    if (this.closed) return;
    this.handles.set('a', 1);
  }
  close(): void {
    this.closed = true;
  }
}
"#;
    let ts_fsm = extract_fsm_from_sources([("demo_conn.ts", ts_src)], "DemoConn").unwrap();
    let vitest_h = emit_repro_harness(
        &ts_fsm,
        std::slice::from_ref(&sample_violation),
        &ReproEmitOptions {
            source_path: "/repo/src/demo_conn.ts".to_string(),
            source_text: ts_src.to_string(),
            runner: ReproRunnerKind::Vitest,
            import_specifier: Some("./demo_conn".to_string()),
            repo_root_hint: Some("/repo".to_string()),
            ..Default::default()
        },
    );
    assert_eq!(vitest_h.file_name, "demo_conn.ilvm_repro.test.ts");
    assert!(vitest_h.content.contains("from 'vitest'"));
    assert!(vitest_h.content.contains("from \"./demo_conn\""));
    assert!(vitest_h.content.contains("ILVM_CEGAR_VERDICT"));
    let alloc = Allocator::default();
    let parsed = Parser::new(
        &alloc,
        &vitest_h.content,
        SourceType::from_path(&vitest_h.file_name).unwrap(),
    )
    .parse();
    assert!(
        parsed.diagnostics.is_empty(),
        "emitted Vitest harness must have 0 syntax errors: {:?}",
        parsed.diagnostics
    );

    // 2. Pytest Python harness
    let py_src = r#"
class PyConn:
    def __init__(self):
        self.closed: bool = False
        self.handles: dict[str, int] = {}
    def open(self):
        if self.closed:
            return
        self.handles["a"] = 1
    def close(self):
        self.closed = True
"#;
    let py_fsm = extract_fsm_from_sources([("py_conn.py", py_src)], "PyConn").unwrap();
    let pytest_h = emit_repro_harness(
        &py_fsm,
        std::slice::from_ref(&sample_violation),
        &ReproEmitOptions {
            source_path: "/repo/pkg/py_conn.py".to_string(),
            source_text: py_src.to_string(),
            runner: ReproRunnerKind::Pytest,
            ..Default::default()
        },
    );
    assert_eq!(pytest_h.file_name, "test_ilvm_repro_py_conn.py");
    assert!(pytest_h.content.contains("def test_repro_1_inv_teardown_clean"));
    assert!(pytest_h.content.contains("ILVM_CEGAR_VERDICT"));

    // 3. Cargo integration test harness
    let rs_src = r#"
pub struct RsConn {
    pub closed: bool,
    pub handle: Option<u32>,
}
impl RsConn {
    pub fn new() -> Self { Self { closed: false, handle: None } }
    pub fn open(&mut self) { if !self.closed { self.handle = Some(1); } }
    pub fn close(&mut self) { self.closed = true; }
}
"#;
    let rs_fsm = extract_fsm_from_sources([("src/rs_conn.rs", rs_src)], "RsConn").unwrap();
    let cargo_h = emit_repro_harness(
        &rs_fsm,
        std::slice::from_ref(&sample_violation),
        &ReproEmitOptions {
            source_path: "/repo/src/rs_conn.rs".to_string(),
            source_text: rs_src.to_string(),
            runner: ReproRunnerKind::CargoTest,
            import_specifier: Some("my_crate; my_crate::rs_conn".to_string()),
            ..Default::default()
        },
    );
    assert_eq!(cargo_h.file_name, "ilvm_repro_rs_conn.rs");
    assert!(cargo_h.content.contains("use my_crate::*;"));
    assert!(cargo_h.content.contains("use my_crate::rs_conn::*;"));
    assert!(cargo_h.content.contains("#[test]"));

    // 4. JUnit 5 Java harness
    let java_src = r#"
package com.example.net;
import java.util.*;
public class JavaConn {
    private boolean closed = false;
    private final Map<String, Integer> handles = new HashMap<>();
    public JavaConn() {}
    public void open() { if (!closed) handles.put("k", 1); }
    public void close() { closed = true; }
}
"#;
    let java_fsm = extract_fsm_from_sources([("JavaConn.java", java_src)], "JavaConn").unwrap();
    let junit_h = emit_repro_harness(
        &java_fsm,
        std::slice::from_ref(&sample_violation),
        &ReproEmitOptions {
            source_path: "/repo/src/main/java/com/example/net/JavaConn.java".to_string(),
            source_text: java_src.to_string(),
            runner: ReproRunnerKind::Junit,
            ..Default::default()
        },
    );
    assert_eq!(junit_h.file_name, "IlvmReproJavaConnTest.java");
    assert!(junit_h.content.contains("package com.example.net;"));
    assert!(junit_h.content.contains("import org.junit.jupiter.api.Test;"));
    assert!(junit_h.content.contains("@Test"));
    assert!(junit_h.content.contains("ILVM_CEGAR_VERDICT"));
}
