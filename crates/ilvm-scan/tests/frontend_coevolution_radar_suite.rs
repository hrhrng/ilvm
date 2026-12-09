//! Co-evolution Frontend & Unified StateUnit Radar + Extraction Suite:
//! - TS `enum`, string-literal union `type`, `const State = { ... } as const` + getter/setter aliasing
//! - `.jsx`, `.cjs`, `.cts` extension recognition
//! - Unified Closure / React Hooks / Vue Composable `StateUnit` scanning + extraction
//! - Strict zero-wordlist alpha-invariance across closure/Hooks/Vue patterns
//! - Re-entrant lifecycle hibernation (`onUnsubscribe -> destroy`) vs irreversible `TERMINAL_RESURRECTION`
//! - `oxc_parser` zero-syntax-error check on emitted TS core + React & Effect adapters

use std::path::PathBuf;

use ilvm_core::compile_source;
use ilvm_core::emit::typescript::{TsAdapter, emit_ts_adapter, emit_typescript};
use ilvm_core::graph_lint::{GraphLintConfig, GraphLintKind};
use ilvm_core::lint_graph_source;
use ilvm_scan::extract::{extract_fsm_from_sources, extract_fsm_from_sources_with_options};
use ilvm_scan::model::{FindingKind, Language, ScanOptions};
use ilvm_scan::{detect_language, scan_sources, scan_sources_with_options};
use oxc_allocator::Allocator;
use oxc_parser::Parser;
use oxc_span::SourceType;

#[test]
fn test_js_ts_extension_recognition_includes_jsx_cjs_cts() {
    assert_eq!(detect_language("Widget.jsx"), Some(Language::TypeScript));
    assert_eq!(detect_language("worker.cjs"), Some(Language::TypeScript));
    assert_eq!(detect_language("bridge.cts"), Some(Language::TypeScript));
    assert_eq!(detect_language("App.tsx"), Some(Language::TypeScript));
    assert_eq!(detect_language("fsm.mts"), Some(Language::TypeScript));
    assert_eq!(detect_language("router.mjs"), Some(Language::TypeScript));
}

#[test]
fn test_ts_enum_union_and_as_const_extraction_with_getter_setter_aliasing() {
    // 1. Cross-file `const State = { ... } as const` + `(typeof State)[keyof typeof State]` + `get/set state()`
    let types_ts = r#"
export const PlayerState = {
  STOPPED: 'STOPPED',
  IDLE: 'IDLE',
  LOADING: 'LOADING',
  PARSING: 'PARSING',
} as const;

export type PlayerStateValue = (typeof PlayerState)[keyof typeof PlayerState];
"#;
    let controller_ts = r#"
import { PlayerState, type PlayerStateValue } from './types';

export class StreamController {
  protected _state: PlayerStateValue = PlayerState.STOPPED;
  protected buffering: boolean = true;
  protected currentFrag: object | null = null;

  get state(): PlayerStateValue {
    return this._state;
  }

  set state(next: PlayerStateValue) {
    this._state = next;
  }

  startLoad(): void {
    if (this.state === PlayerState.STOPPED) {
      this.state = PlayerState.IDLE;
      this.currentFrag = {};
    }
  }

  onDetaching(keepIdle: boolean): void {
    if (keepIdle && this.state !== PlayerState.STOPPED) {
      this.state = PlayerState.IDLE;
      this.currentFrag = null;
      return;
    }
    this.state = PlayerState.STOPPED;
    this.currentFrag = null;
    this.buffering = false;
  }
}
"#;
    let files = [
        ("src/types.ts", types_ts),
        ("src/controller.ts", controller_ts),
    ];
    let report = scan_sources(files);
    let mat = report
        .matrices
        .iter()
        .find(|m| m.type_name == "StreamController")
        .expect("StreamController matrix must be detected");
    let state_field = mat
        .state_fields
        .iter()
        .find(|f| f.name == "_state")
        .expect("_state field must be tracked");
    assert_eq!(
        state_field.kind, "enum",
        "`const ... as const` field must be classified as enum, got: {state_field:?}"
    );

    let extracted = extract_fsm_from_sources(files, "StreamController")
        .expect("extract StreamController FSM");
    assert!(
        extracted.enums.values().any(|vs| {
            vs.iter().any(|v| v == "STOPPED")
                && vs.iter().any(|v| v == "IDLE")
                && vs.iter().any(|v| v == "LOADING")
        }),
        "extracted ILVM must include PlayerState enum variants: {:?}",
        extracted.enums
    );
    assert!(
        extracted.ilvm_source.contains("f_state != STOPPED")
            || extracted.ilvm_source.contains("f_state == STOPPED"),
        "getter/setter aliasing must lower `this.state` conditions onto `_state`:\n{}",
        extracted.ilvm_source
    );

    // 2. String-literal union type + TS `enum` inside `.cts`
    let union_cts = r#"
export type FetchPhase = 'idle' | 'loading' | 'done';

export class FetchClient {
  private phase: FetchPhase = 'idle';
  private active: boolean = false;

  start(): void {
    if (this.phase === 'idle') {
      this.phase = 'loading';
      this.active = true;
    }
  }

  finish(): void {
    if (this.phase === 'loading') {
      this.phase = 'done';
      this.active = false;
    }
  }
}
"#;
    let ext_u = extract_fsm_from_sources([("src/client.cts", union_cts)], "FetchClient")
        .expect("extract FetchClient from .cts");
    assert!(
        ext_u.ilvm_source.contains("type FetchPhase = enum"),
        "string-literal union type must lower to ILVM enum:\n{}",
        ext_u.ilvm_source
    );
}

#[test]
fn test_closure_factory_react_hooks_vue_composables_and_alpha_invariance() {
    // --- A. Closure factory (AbortController armed before await without .aborted check) ---
    let router_buggy = r#"
export function createRouter(init: { getContext: () => Promise<void> }) {
  let pendingController: AbortController | null = null;
  let isNavigating = false;

  async function startNavigation() {
    pendingController = new AbortController();
    isNavigating = true;
    await init.getContext();
    pendingController = null;
    isNavigating = false;
  }

  function cancel() {
    if (pendingController) {
      pendingController.abort();
      pendingController = null;
    }
    isNavigating = false;
  }

  return { startNavigation, cancel };
}
"#;
    let router_fixed = r#"
export function createRouter(init: { getContext: () => Promise<void> }) {
  let pendingController: AbortController | null = null;
  let isNavigating = false;

  async function startNavigation() {
    const controller = new AbortController();
    pendingController = controller;
    isNavigating = true;
    try {
      await init.getContext();
      if (controller.signal.aborted) {
        return;
      }
    } finally {
      pendingController = null;
      isNavigating = false;
    }
  }

  function cancel() {
    if (pendingController) {
      pendingController.abort();
      pendingController = null;
    }
    isNavigating = false;
  }

  return { startNavigation, cancel };
}
"#;
    let r_bug = scan_sources([("router.ts", router_buggy)]);
    assert!(
        r_bug.findings.iter().any(|f| {
            f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.patterns.iter().any(|p| p == "unchecked_abort_after_await")
        }),
        "must catch unchecked AbortController after await in closure factory: {:?}",
        r_bug.findings
    );
    let r_fix = scan_sources([("router.ts", router_fixed)]);
    assert!(
        !r_fix
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe),
        "fixed router with signal.aborted + try/finally must clear ASYNC_AWAIT_CANCEL_UNSAFE: {:?}",
        r_fix.findings
    );

    // Alpha-invariance of closure AbortController detection (100% opaque identifiers)
    let router_alpha = r#"
export function fn_q1(arg_z: { op_k: () => Promise<void> }) {
  let slot_a: AbortController | null = null;
  let slot_b = false;

  async function tr_x1() {
    slot_a = new AbortController();
    slot_b = true;
    await arg_z.op_k();
    slot_a = null;
    slot_b = false;
  }

  function tr_x2() {
    if (slot_a) {
      slot_a.abort();
      slot_a = null;
    }
    slot_b = false;
  }

  return { tr_x1, tr_x2 };
}
"#;
    let r_alpha = scan_sources([("opaque.ts", router_alpha)]);
    assert!(
        r_alpha.findings.iter().any(|f| {
            f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.patterns.iter().any(|p| p == "unchecked_abort_after_await")
        }),
        "alpha-renamed closure factory must still trigger unchecked_abort_after_await: {:?}",
        r_alpha.findings
    );

    // --- B. React Hooks (Map disposers fetched & called without .delete() + re-entrant useEffect cleanup) ---
    let hook_buggy = r#"
import { useIsomorphicLayoutEffect } from 'react';

export function useSubscription(key: string, cache: Map<string, [Map<string, number>, Map<string, () => void>]>) {
  const [subscriptions, disposers] = cache.get(key)!;

  useIsomorphicLayoutEffect(() => {
    const count = subscriptions.get(key) || 0;
    subscriptions.set(key, count + 1);
    if (!disposers.has(key)) {
      disposers.set(key, () => {});
    }
    return () => {
      subscriptions.delete(key);
      const dispose = disposers.get(key);
      dispose?.();
    };
  }, [key]);
}
"#;
    let hook_fixed = r#"
import { useIsomorphicLayoutEffect } from 'react';

export function useSubscription(key: string, cache: Map<string, [Map<string, number>, Map<string, () => void>]>) {
  const [subscriptions, disposers] = cache.get(key)!;

  useIsomorphicLayoutEffect(() => {
    const count = subscriptions.get(key) || 0;
    subscriptions.set(key, count + 1);
    if (!disposers.has(key)) {
      disposers.set(key, () => {});
    }
    return () => {
      subscriptions.delete(key);
      const dispose = disposers.get(key);
      dispose?.();
      disposers.delete(key);
    };
  }, [key]);
}
"#;
    let h_bug = scan_sources([("sub.tsx", hook_buggy)]);
    assert!(
        h_bug
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::MissingTeardownCleanup),
        "must catch disposed Map entry without .delete() in React Hook: {:?}",
        h_bug.findings
    );
    let h_fix = scan_sources([("sub.tsx", hook_fixed)]);
    assert!(
        !h_fix
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::MissingTeardownCleanup),
        "adding disposers.delete(key) must clear MISSING_TEARDOWN_CLEANUP: {:?}",
        h_fix.findings
    );

    // Re-entrant useEffect cleanup on fixed hook must NOT produce false TERMINAL_RESURRECTION!
    let hook_fsm = extract_fsm_from_sources([("sub.tsx", hook_fixed)], "useSubscription")
        .expect("extract useSubscription");
    let (_, hook_lint) = lint_graph_source(&hook_fsm.ilvm_source, &GraphLintConfig::default())
        .expect("lint useSubscription");
    assert!(
        !hook_lint
            .violations
            .iter()
            .any(|f| f.kind == GraphLintKind::TerminalResurrection),
        "re-entrant React effect cleanup must NOT trigger false TERMINAL_RESURRECTION: {:?}",
        hook_lint.violations
    );

    // --- C. Vue composable (`shallowRef` + `AbortController` + `onScopeDispose`) ---
    let vue_src = r#"
import { shallowRef, onScopeDispose } from 'vue';

export function useFetchUnit() {
  const isFetching = shallowRef(false);
  const aborted = shallowRef(false);
  const controller = shallowRef<AbortController | null>(null);

  function execute() {
    if (isFetching.value) {
      return;
    }
    controller.value = new AbortController();
    isFetching.value = true;
    aborted.value = false;
  }

  function abort() {
    if (controller.value) {
      controller.value.abort();
      controller.value = null;
    }
    aborted.value = true;
    isFetching.value = false;
  }

  onScopeDispose(() => {
    abort();
  });

  return { isFetching, aborted, execute, abort };
}
"#;
    let v_rep = scan_sources([("useFetch.ts", vue_src)]);
    let v_mat = v_rep
        .matrices
        .iter()
        .find(|m| m.type_name == "useFetchUnit")
        .expect("Vue composable useFetchUnit must produce a StateUnit matrix");
    assert!(
        v_mat.state_fields.len() >= 3,
        "expected >= 3 Vue shallowRef state slots, got: {:?}",
        v_mat.state_fields
    );
}

#[test]
fn test_reentrant_hibernation_vs_irreversible_terminal_resurrection() {
    // 1. Reusable Observer hibernation pattern (`onUnsubscribe` calls `destroy()` conditionally when
    //    no listeners remain; no terminal latch bool/enum) -> MUST NOT fire false TERMINAL_RESURRECTION!
    let observer_ts = r#"
export class QueryObserverLike {
  #staleTimer: ReturnType<typeof setTimeout> | undefined;
  #refetchTimer: ReturnType<typeof setInterval> | undefined;

  onSubscribe(hasOne: boolean): void {
    if (hasOne) {
      this.#staleTimer = setTimeout(() => {}, 100);
      this.#refetchTimer = setInterval(() => {}, 1000);
    }
  }

  onUnsubscribe(hasAny: boolean): void {
    if (!hasAny) {
      this.destroy();
    }
  }

  destroy(): void {
    if (this.#staleTimer) {
      clearTimeout(this.#staleTimer);
      this.#staleTimer = undefined;
    }
    if (this.#refetchTimer) {
      clearInterval(this.#refetchTimer);
      this.#refetchTimer = undefined;
    }
  }
}
"#;
    let obs_fsm = extract_fsm_from_sources(
        [("observer.ts", observer_ts)],
        "QueryObserverLike",
    )
    .expect("extract QueryObserverLike");
    let (_, obs_lint) = lint_graph_source(&obs_fsm.ilvm_source, &GraphLintConfig::default())
        .expect("lint QueryObserverLike");
    assert!(
        !obs_lint
            .violations
            .iter()
            .any(|f| f.kind == GraphLintKind::TerminalResurrection),
        "reusable observer hibernation must NOT trigger false TERMINAL_RESURRECTION:\n{}\nviolations: {:?}",
        obs_fsm.ilvm_source,
        obs_lint.violations
    );

    // 2. Genuine irreversible Socket teardown where `send()` forgets a closed guard -> MUST STILL fire TERMINAL_RESURRECTION!
    let buggy_socket_ts = r#"
export class BuggySocket {
  private timer: ReturnType<typeof setTimeout> | undefined;
  private inflight: boolean = false;

  send(): void {
    this.inflight = true;
    this.timer = setTimeout(() => {}, 500);
  }

  close(): void {
    if (this.timer) {
      clearTimeout(this.timer);
      this.timer = undefined;
    }
    this.inflight = false;
  }
}
"#;
    let sock_fsm =
        extract_fsm_from_sources([("socket.ts", buggy_socket_ts)], "BuggySocket")
            .expect("extract BuggySocket");
    let (_, sock_lint) = lint_graph_source(&sock_fsm.ilvm_source, &GraphLintConfig::default())
        .expect("lint BuggySocket");
    assert!(
        sock_lint
            .violations
            .iter()
            .any(|f| f.kind == GraphLintKind::TerminalResurrection),
        "irreversible Socket.close() followed by unguarded send() MUST STILL detect TERMINAL_RESURRECTION:\n{}\nviolations: {:?}",
        sock_fsm.ilvm_source,
        sock_lint.violations
    );
}

#[test]
fn test_emitted_ts_core_and_adapters_parse_cleanly_with_oxc() {
    let examples_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let checkout_src =
        std::fs::read_to_string(examples_dir.join("frontend_checkout_flow.ilvm"))
            .expect("read frontend_checkout_flow.ilvm");
    let checkout_ir = compile_source(&checkout_src).expect("compile checkout");

    let mig_src = std::fs::read_to_string(examples_dir.join("sandbox_migrate_v2.ilvm"))
        .expect("read sandbox_migrate_v2.ilvm");
    let mig_ir = compile_source(&mig_src).expect("compile migrate v2");

    let outputs = [
        ("frontend_checkout_flow_v1.ts", emit_typescript(&checkout_ir)),
        (
            "frontend_checkout_flow_v1_react.ts",
            emit_ts_adapter(&checkout_ir, TsAdapter::React),
        ),
        (
            "frontend_checkout_flow_v1_effect.ts",
            emit_ts_adapter(&checkout_ir, TsAdapter::Effect),
        ),
        ("sandbox_migrate_v2.ts", emit_typescript(&mig_ir)),
    ];

    for (name, code) in outputs {
        let alloc = Allocator::default();
        let st = SourceType::from_path(name).expect("ts source type");
        let ret = Parser::new(&alloc, &code, st).parse();
        assert!(
            ret.diagnostics.is_empty(),
            "emitted `{name}` must parse with 0 oxc_parser syntax errors, got: {:?}\n--- CODE ---\n{code}",
            ret.diagnostics
        );
    }
}

#[test]
fn test_first_principles_timer_delay_once_listener_and_latch_dominance() {
    // 1. Zero-delay next-tick `setTimeout(fn, 0)` / `setTimeout(fn)` & `{ once: true }` / `{ signal }`
    //    listeners are self-terminating -> 0 false ASYMMETRIC_CLEANUP alerts.
    let clean_js = r#"
export function useZeroDelayAndAutoDispose(el: HTMLElement, ac: AbortController) {
  let busy = false;
  let active = false;

  function trigger() {
    busy = true;
    active = true;
    setTimeout(() => {
      busy = false;
    }, 0);
    setTimeout(() => {
      active = false;
    });
    el.addEventListener('custom', () => {}, { once: true });
    el.addEventListener('resize', () => {}, { signal: ac.signal });
  }

  return { trigger };
}
"#;
    let rep_clean = scan_sources([("clean.ts", clean_js)]);
    assert!(
        !rep_clean
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "0ms yield setTimeout and once/signal addEventListener must NOT trigger ASYMMETRIC_CLEANUP: {:?}",
        rep_clean.findings
    );

    // 2. Deferred `setTimeout(fn, delay)` / `setInterval` / persistent `addEventListener` STILL trigger!
    let leaky_js = r#"
export function useLeakyReconnect(el: HTMLElement, delayMs: number) {
  let active = false;
  let retries = false;

  function connect() {
    active = true;
    retries = true;
    setTimeout(() => connect(), delayMs);
    el.addEventListener('message', () => {});
  }

  return { connect };
}
"#;
    let rep_leaky = scan_sources([("leaky.ts", leaky_js)]);
    let asym_count = rep_leaky
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::AsymmetricCleanup)
        .count();
    assert!(
        asym_count >= 2,
        "deferred setTimeout(fn, delayMs) and persistent addEventListener MUST still trigger ASYMMETRIC_CLEANUP: {:?}",
        rep_leaky.findings
    );

    // 3. Latch dominance: class with explicit terminal `dispose()` setting `_isDisposed = true`
    //    and reusable sibling `cancel()` only clearing `_handle` must NOT produce false TERMINAL_RESURRECTION.
    let interval_timer_ts = r#"
export class ReusableIntervalTimer {
  private _handle: ReturnType<typeof setInterval> | undefined;
  private _isDisposed = false;

  public cancel(): void {
    if (this._handle) {
      clearInterval(this._handle);
      this._handle = undefined;
    }
  }

  public cancelAndSet(cb: () => void, ms: number): void {
    if (this._isDisposed) {
      throw new Error('disposed');
    }
    this.cancel();
    this._handle = setInterval(cb, ms);
  }

  public dispose(): void {
    this.cancel();
    this._isDisposed = true;
  }
}
"#;
    let timer_fsm = extract_fsm_from_sources(
        [("timer.ts", interval_timer_ts)],
        "ReusableIntervalTimer",
    )
    .expect("extract ReusableIntervalTimer");
    let (_, timer_lint) = lint_graph_source(&timer_fsm.ilvm_source, &GraphLintConfig::default())
        .expect("lint ReusableIntervalTimer");
    assert!(
        !timer_lint
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::TerminalResurrection),
        "latch-dominated reusable cancel() alongside terminal dispose() must NOT trigger false TERMINAL_RESURRECTION:\n{}\nviolations: {:?}",
        timer_fsm.ilvm_source,
        timer_lint.violations
    );
}

#[test]
fn test_v06_frontend_lifecycle_six_classes_off_vs_on_and_alpha_invariance() {
    let opts_off = ScanOptions {
        disable_v06_frontend_lifecycle: true,
        ..ScanOptions::default()
    };
    let opts_on = ScanOptions::default();

    // -----------------------------------------------------------------------
    // 1. Synchronous browser-spec throwing constructor (`new WebSocket(url)`)
    // -----------------------------------------------------------------------
    let ws_buggy = r#"
export class LiveWsClient {
  private connecting = false;
  private socket: WebSocket | null = null;

  // @ilvm-invariant: connecting => has_socket
  connect(url: string) {
    this.connecting = true;
    this.socket = new WebSocket(url);
  }

  close() {
    this.socket?.close();
    this.socket = null;
    this.connecting = false;
  }
}
"#;
    let ws_fixed = r#"
export class LiveWsClient {
  private connecting = false;
  private socket: WebSocket | null = null;

  // @ilvm-invariant: connecting => has_socket
  connect(url: string) {
    this.connecting = true;
    try {
      this.socket = new WebSocket(url);
    } catch (err) {
      this.connecting = false;
      throw err;
    }
  }

  close() {
    this.socket?.close();
    this.socket = null;
    this.connecting = false;
  }
}
"#;
    let ws_buggy_alpha = r#"
export class Q0 {
  private f0 = false;
  private f1: WebSocket | null = null;

  // @ilvm-invariant: f0 => has_f1
  m0(p0: string) {
    this.f0 = true;
    this.f1 = new WebSocket(p0);
  }

  m1() {
    this.f1?.close();
    this.f1 = null;
    this.f0 = false;
  }
}
"#;
    let rep_ws_off = scan_sources_with_options([("ws.ts", ws_buggy)], opts_off);
    assert!(
        !rep_ws_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "OFF must not flag sync WebSocket ctor throw: {:?}",
        rep_ws_off.findings
    );
    let rep_ws_on = scan_sources_with_options([("ws.ts", ws_buggy)], opts_on);
    assert!(
        rep_ws_on
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "ON must catch sync WebSocket ctor throw state tear: {:?}",
        rep_ws_on.findings
    );
    let rep_ws_fixed = scan_sources_with_options([("ws.ts", ws_fixed)], opts_on);
    assert!(
        !rep_ws_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "Fixed try/catch rollback must have 0 EarlyReturnStateTear FP: {:?}",
        rep_ws_fixed.findings
    );
    let rep_ws_alpha = scan_sources_with_options([("ws_a.ts", ws_buggy_alpha)], opts_on);
    assert!(
        rep_ws_alpha
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "Alpha-obfuscated sync WebSocket ctor throw must still fire: {:?}",
        rep_ws_alpha.findings
    );

    // Stage-2 fsm-check verifies `@ilvm-invariant: connecting => has_socket` on buggy (FAIL) vs fixed (PASS)
    let ws_fsm_buggy =
        extract_fsm_from_sources_with_options([("ws.ts", ws_buggy)], "LiveWsClient", opts_on)
            .expect("extract ws_buggy");
    let (_, ws_lint_buggy) =
        lint_graph_source(&ws_fsm_buggy.ilvm_source, &GraphLintConfig::default())
            .expect("lint ws_buggy");
    assert!(
        ws_lint_buggy
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::InvariantViolation && v.id.starts_with("INV_USER")),
        "ON fsm-check must refute `connecting => has_socket` via browser_ctor_throw:\n{}\nviolations: {:?}",
        ws_fsm_buggy.ilvm_source,
        ws_lint_buggy.violations
    );
    let ws_fsm_fixed =
        extract_fsm_from_sources_with_options([("ws.ts", ws_fixed)], "LiveWsClient", opts_on)
            .expect("extract ws_fixed");
    let (_, ws_lint_fixed) =
        lint_graph_source(&ws_fsm_fixed.ilvm_source, &GraphLintConfig::default())
            .expect("lint ws_fixed");
    assert!(
        !ws_lint_fixed
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::InvariantViolation && v.id.starts_with("INV_USER")),
        "Fixed try/catch rollback must satisfy `connecting => has_socket`:\n{}\nviolations: {:?}",
        ws_fsm_fixed.ilvm_source,
        ws_lint_fixed.violations
    );

    // -----------------------------------------------------------------------
    // 2. React useEffect inner async IIFE stale-closure race
    // -----------------------------------------------------------------------
    let react_stale_buggy = r#"
export function useProfileLoader(id: string) {
  const [data, setData] = useState<string | null>(null);
  const [loading, setLoading] = useState(false);

  useEffect(() => {
    setLoading(true);
    (async () => {
      const res = await fetch('/api/' + id);
      const body = await res.text();
      setData(body);
      setLoading(false);
    })();
  }, [id]);

  return { data, loading };
}
"#;
    let react_stale_fixed = r#"
export function useProfileLoader(id: string) {
  const [data, setData] = useState<string | null>(null);
  const [loading, setLoading] = useState(false);

  useEffect(() => {
    let active = true;
    setLoading(true);
    (async () => {
      const res = await fetch('/api/' + id);
      const body = await res.text();
      if (!active) return;
      setData(body);
      setLoading(false);
    })();
    return () => {
      active = false;
    };
  }, [id]);

  return { data, loading };
}
"#;
    let react_stale_alpha = r#"
export function u0(p0: string) {
  const [s0, f0] = useState<string | null>(null);
  const [s1, f1] = useState(false);

  useEffect(() => {
    f1(true);
    (async () => {
      const r0 = await fetch('/x/' + p0);
      const r1 = await r0.text();
      f0(r1);
      f1(false);
    })();
  }, [p0]);

  return { s0, s1 };
}
"#;
    let rep_rs_off = scan_sources_with_options([("hook.tsx", react_stale_buggy)], opts_off);
    assert!(
        !rep_rs_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe),
        "OFF must not flag useEffect inner async stale closure: {:?}",
        rep_rs_off.findings
    );
    let rep_rs_on = scan_sources_with_options([("hook.tsx", react_stale_buggy)], opts_on);
    assert!(
        rep_rs_on
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.patterns.iter().any(|p| p == "effect_async_stale_closure")),
        "ON must flag useEffect inner async stale closure race: {:?}",
        rep_rs_on.findings
    );
    let rep_rs_fixed = scan_sources_with_options([("hook.tsx", react_stale_fixed)], opts_on);
    assert!(
        !rep_rs_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe),
        "Fixed cleanup-toggled flag guard must have 0 AsyncAwaitCancelUnsafe FP: {:?}",
        rep_rs_fixed.findings
    );
    let rep_rs_alpha = scan_sources_with_options([("hook_a.tsx", react_stale_alpha)], opts_on);
    assert!(
        rep_rs_alpha
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.patterns.iter().any(|p| p == "effect_async_stale_closure")),
        "Alpha-obfuscated useEffect async stale closure must still fire: {:?}",
        rep_rs_alpha.findings
    );

    // -----------------------------------------------------------------------
    // 3. React StrictMode missing WebSocket cleanup in useEffect
    // -----------------------------------------------------------------------
    let strict_ws_buggy = r#"
export function useLiveTicker(url: string) {
  const [lastMsg, setLastMsg] = useState<string | null>(null);
  const wsRef = useRef<WebSocket | null>(null);

  useEffect(() => {
    const ws = new WebSocket(url);
    wsRef.current = ws;
    ws.onmessage = (e) => setLastMsg(String(e.data));
  }, [url]);

  return { lastMsg };
}
"#;
    let strict_ws_fixed = r#"
export function useLiveTicker(url: string) {
  const [lastMsg, setLastMsg] = useState<string | null>(null);
  const wsRef = useRef<WebSocket | null>(null);

  useEffect(() => {
    const ws = new WebSocket(url);
    wsRef.current = ws;
    ws.onmessage = (e) => setLastMsg(String(e.data));
    return () => {
      ws.close();
      wsRef.current = null;
    };
  }, [url]);

  return { lastMsg };
}
"#;
    let rep_sw_off = scan_sources_with_options([("ticker.tsx", strict_ws_buggy)], opts_off);
    assert!(
        !rep_sw_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "OFF must not flag uncleaned WebSocket in useEffect: {:?}",
        rep_sw_off.findings
    );
    let rep_sw_on = scan_sources_with_options([("ticker.tsx", strict_ws_buggy)], opts_on);
    assert!(
        rep_sw_on
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "ON must flag uncleaned WebSocket in useEffect: {:?}",
        rep_sw_on.findings
    );
    let rep_sw_fixed = scan_sources_with_options([("ticker.tsx", strict_ws_fixed)], opts_on);
    assert!(
        !rep_sw_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "Fixed useEffect WebSocket cleanup must have 0 AsymmetricCleanup FP: {:?}",
        rep_sw_fixed.findings
    );

    // -----------------------------------------------------------------------
    // 4. Vue 3 composable: watchEffect missing onScopeDispose vs onScopeDispose(stop) inlining
    // -----------------------------------------------------------------------
    let vue_buggy = r#"
export function useHeartbeatPoller() {
  const running = ref(false);
  const timer = ref<ReturnType<typeof setInterval> | null>(null);

  const stop = () => {
    if (timer.value !== null) {
      window.clearInterval(timer.value);
      timer.value = null;
    }
    running.value = false;
  };

  const start = () => {
    running.value = true;
    timer.value = window.setInterval(() => {}, 50);
  };

  watchEffect(() => {
    start();
  });

  return { running, start, stop };
}
"#;
    let vue_fixed = r#"
export function useHeartbeatPoller() {
  const running = ref(false);
  const timer = ref<ReturnType<typeof setInterval> | null>(null);

  const stop = () => {
    if (timer.value !== null) {
      window.clearInterval(timer.value);
      timer.value = null;
    }
    running.value = false;
  };

  const start = () => {
    running.value = true;
    timer.value = window.setInterval(() => {}, 50);
  };

  watchEffect(() => {
    start();
  });

  onScopeDispose(() => {
    stop();
  });

  return { running, start, stop };
}
"#;
    let rep_vue_off = scan_sources_with_options([("vue.ts", vue_buggy)], opts_off);
    assert!(
        !rep_vue_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "OFF misses watchEffect timer leak when manual stop() exists: {:?}",
        rep_vue_off.findings
    );
    let rep_vue_on = scan_sources_with_options([("vue.ts", vue_buggy)], opts_on);
    assert!(
        rep_vue_on
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup
                && f.patterns.iter().any(|p| p == "effect_missing_dispose_cleanup")),
        "ON must catch Vue watchEffect timer leak without onScopeDispose/onWatcherCleanup: {:?}",
        rep_vue_on.findings
    );
    let rep_vue_fixed = scan_sources_with_options([("vue.ts", vue_fixed)], opts_on);
    assert!(
        !rep_vue_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "ON must inline onScopeDispose(() => stop()) with 0 AsymmetricCleanup FP: {:?}",
        rep_vue_fixed.findings
    );
    // Stage-2 fsm-check verifies `onScopeDispose(() => stop())` lowers into a clean teardown flow!
    let vue_fsm_fixed = extract_fsm_from_sources_with_options(
        [("vue.ts", vue_fixed)],
        "useHeartbeatPoller",
        opts_on,
    )
    .expect("extract vue_fixed");
    assert!(
        vue_fsm_fixed
            .flows
            .iter()
            .any(|f| f.source_name.starts_with("onScopeDispose") && f.is_teardown),
        "ON must inline sibling `stop()` into `onScopeDispose` teardown flow:\n{}",
        vue_fsm_fixed.ilvm_source
    );

    // -----------------------------------------------------------------------
    // 5. React Class ErrorBoundary (`state = { ... }`, `this.setState`, `getDerivedStateFromError`)
    // -----------------------------------------------------------------------
    let eb_buggy = r#"
export class RecoveryBoundary extends React.Component {
  // @ilvm-invariant: haserror => has_lasterror
  // @ilvm-invariant: has_lasterror => haserror
  state = {
    hasError: false,
    lastError: null as Error | null,
    retryTimer: null as ReturnType<typeof setTimeout> | null,
  };

  static getDerivedStateFromError(error: Error) {
    return { hasError: true, lastError: error };
  }

  scheduleRetry() {
    this.setState({ retryTimer: window.setTimeout(() => this.reset(), 50) });
  }

  reset() {
    this.setState({ hasError: false });
  }

  componentWillUnmount() {
    if (this.state.retryTimer !== null) {
      window.clearTimeout(this.state.retryTimer);
      this.setState({ retryTimer: null });
    }
  }
}
"#;
    let eb_fixed = r#"
export class RecoveryBoundary extends React.Component {
  // @ilvm-invariant: haserror => has_lasterror
  // @ilvm-invariant: has_lasterror => haserror
  state = {
    hasError: false,
    lastError: null as Error | null,
    retryTimer: null as ReturnType<typeof setTimeout> | null,
  };

  static getDerivedStateFromError(error: Error) {
    return { hasError: true, lastError: error };
  }

  scheduleRetry() {
    this.setState({ retryTimer: window.setTimeout(() => this.reset(), 50) });
  }

  reset() {
    if (this.state.retryTimer !== null) {
      window.clearTimeout(this.state.retryTimer);
    }
    this.setState({ hasError: false, lastError: null, retryTimer: null });
  }

  componentWillUnmount() {
    if (this.state.retryTimer !== null) {
      window.clearTimeout(this.state.retryTimer);
      this.setState({ retryTimer: null });
    }
  }
}
"#;
    let rep_eb_off = scan_sources_with_options([("eb.tsx", eb_buggy)], opts_off);
    assert!(
        !rep_eb_off
            .matrices
            .iter()
            .any(|m| m.type_name == "RecoveryBoundary"),
        "OFF cannot flatten React Component state object literal"
    );
    let eb_fsm_buggy = extract_fsm_from_sources_with_options(
        [("eb.tsx", eb_buggy)],
        "RecoveryBoundary",
        opts_on,
    )
    .expect("extract React ErrorBoundary buggy");
    let (_, eb_lint_buggy) =
        lint_graph_source(&eb_fsm_buggy.ilvm_source, &GraphLintConfig::default())
            .expect("lint eb_buggy");
    assert!(
        eb_lint_buggy
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::InvariantViolation && v.id.starts_with("INV_USER")),
        "ON fsm-check must catch stale `lastError` after `reset()` clears only `hasError`:\n{}\nviolations: {:?}",
        eb_fsm_buggy.ilvm_source,
        eb_lint_buggy.violations
    );
    let eb_fsm_fixed = extract_fsm_from_sources_with_options(
        [("eb.tsx", eb_fixed)],
        "RecoveryBoundary",
        opts_on,
    )
    .expect("extract React ErrorBoundary fixed");
    let (_, eb_lint_fixed) =
        lint_graph_source(&eb_fsm_fixed.ilvm_source, &GraphLintConfig::default())
            .expect("lint eb_fixed");
    assert!(
        !eb_lint_fixed
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::InvariantViolation && v.id.starts_with("INV_USER")),
        "Fixed ErrorBoundary reset() must satisfy coupled error invariants:\n{}\nviolations: {:?}",
        eb_fsm_fixed.ilvm_source,
        eb_lint_fixed.violations
    );

    // -----------------------------------------------------------------------
    // 6. Async Browser Router Race (`const ac = new AbortController(); controller = ac;`)
    // -----------------------------------------------------------------------
    let router_buggy = r#"
interface RouteView { path: string; }
export function createBrowserRouter() {
  let controller: AbortController | null = null;
  let activeRoute: RouteView | null = null;
  let destroyed = false;

  // @ilvm-invariant: destroyed => !has_activeroute
  async function navigate(path: string, loader: (s: AbortSignal) => Promise<RouteView>) {
    if (destroyed) return;
    controller?.abort();
    const ac = new AbortController();
    controller = ac;
    const loaded = await loader(ac.signal);
    activeRoute = loaded;
    controller = null;
  }

  function destroy() {
    destroyed = true;
    controller?.abort();
    controller = null;
    activeRoute = null;
  }

  return { navigate, destroy };
}
"#;
    let router_fixed = r#"
interface RouteView { path: string; }
export function createBrowserRouter() {
  let controller: AbortController | null = null;
  let activeRoute: RouteView | null = null;
  let destroyed = false;

  // @ilvm-invariant: destroyed => !has_activeroute
  async function navigate(path: string, loader: (s: AbortSignal) => Promise<RouteView>) {
    if (destroyed) return;
    controller?.abort();
    const ac = new AbortController();
    controller = ac;
    try {
      const loaded = await loader(ac.signal);
      if (ac.signal.aborted || destroyed) return;
      activeRoute = loaded;
    } finally {
      if (controller === ac) {
        controller = null;
      }
    }
  }

  function destroy() {
    destroyed = true;
    controller?.abort();
    controller = null;
    activeRoute = null;
  }

  return { navigate, destroy };
}
"#;
    let rep_rt_off = scan_sources_with_options([("router.ts", router_buggy)], opts_off);
    assert!(
        !rep_rt_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.patterns.iter().any(|p| p == "unchecked_abort_after_await")),
        "OFF misses local `const ac = new AbortController(); controller = ac;` unchecked abort"
    );
    let rep_rt_on = scan_sources_with_options([("router.ts", router_buggy)], opts_on);
    assert!(
        rep_rt_on
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe
                && f.patterns.iter().any(|p| p == "unchecked_abort_after_await")),
        "ON must detect unchecked AbortController assigned via local var `ac`: {:?}",
        rep_rt_on.findings
    );
    let rep_rt_fixed = scan_sources_with_options([("router.ts", router_fixed)], opts_on);
    assert!(
        !rep_rt_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe),
        "Fixed `if (ac.signal.aborted || destroyed) return;` must have 0 AsyncAwaitCancelUnsafe FP: {:?}",
        rep_rt_fixed.findings
    );
    // Stage-2 fsm-check with concurrency=2 refutes `destroyed => !has_active_route` on buggy, proves fixed!
    let k2_cfg = GraphLintConfig {
        max_concurrent_frames: 2,
        ..GraphLintConfig::default()
    };
    let rt_fsm_buggy = extract_fsm_from_sources_with_options(
        [("router.ts", router_buggy)],
        "createBrowserRouter",
        opts_on,
    )
    .expect("extract router_buggy");
    let (_, rt_lint_buggy) =
        lint_graph_source(&rt_fsm_buggy.ilvm_source, &k2_cfg).expect("lint router_buggy");
    assert!(
        rt_lint_buggy
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::InvariantViolation && v.id.starts_with("INV_USER")),
        "ON k=2 fsm-check must catch concurrent navigate+destroy resurrection on buggy router:\n{}\nviolations: {:?}",
        rt_fsm_buggy.ilvm_source,
        rt_lint_buggy.violations
    );
    let rt_fsm_fixed = extract_fsm_from_sources_with_options(
        [("router.ts", router_fixed)],
        "createBrowserRouter",
        opts_on,
    )
    .expect("extract router_fixed");
    let (_, rt_lint_fixed) =
        lint_graph_source(&rt_fsm_fixed.ilvm_source, &k2_cfg).expect("lint router_fixed");
    assert!(
        !rt_lint_fixed
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::InvariantViolation && v.id.starts_with("INV_USER")),
        "Fixed router must pass k=2 `destroyed => !has_active_route`:\n{}\nviolations: {:?}",
        rt_fsm_fixed.ilvm_source,
        rt_lint_fixed.violations
    );
}
