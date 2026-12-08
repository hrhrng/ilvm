//! Integration & Alpha-Invariance Test Suite for Issue `#5` (`v0.6` Extractor Semantics):
//! 1. Returned closures & disposal callbacks (TS, Python, Rust) + `OFF vs ON` toggle + alpha-invariance.
//! 2. Inter-procedural `try/except/finally` unwinding & `ExternalParam` remapping on inlined helpers.
//! 3. Rust `Pin<&mut Self>` non-consuming receiver & returning `match`-arm guard.
//! 4. Multi-object cross-file coordination (`Controller + Store + Worker + Callback`) across
//!    TypeScript, Python, and Rust + strict alpha-invariance (renaming all user identifiers).

use ilvm_core::compile_source;
use ilvm_core::graph_lint::{GraphLintConfig, GraphLintKind, analyze_state_graph};
use ilvm_scan::extract::{
    extract_fsm_from_sources_with_options, extract_multi_object_fsm_with_options,
};
use ilvm_scan::model::ScanOptions;

fn check_ilvm_violations(ilvm_src: &str) -> Vec<(GraphLintKind, String)> {
    let ir = compile_source(ilvm_src)
        .unwrap_or_else(|e| panic!("extracted .ilvm failed validation:\n{ilvm_src}\nerrors: {e:?}"));
    let analysis =
        analyze_state_graph(&ir, &GraphLintConfig::default()).expect("BFS graph analysis");
    analysis
        .violations
        .into_iter()
        .map(|v| (v.kind, v.id))
        .collect()
}

#[test]
fn test_v06_returned_disposal_closure_ts_py_rust_off_vs_on_and_alpha_invariance() {
    // 1. TypeScript Playwright-style returned arrow disposer closure (`S2-11` pattern)
    let ts_healthy = r#"
// @ilvm-invariant INV_COUPLED: has_ready => has_watcher
class ServerRegistry {
  private _watcher: FSWatcher | undefined = undefined;
  private _watcherRefs = 0;
  private _ready: Promise<void> | undefined = undefined;

  watch(): () => void {
    this._watcherRefs++;
    if (!this._watcher) this._startWatcher();
    let disposed = false;
    return () => {
      if (disposed) return;
      disposed = true;
      this._watcherRefs--;
      if (this._watcherRefs === 0) this._stopWatcher();
    };
  }

  private _startWatcher() {
    this._watcher = {};
    this._ready = Promise.resolve();
  }

  private _stopWatcher() {
    this._watcher = undefined;
    this._ready = undefined;
  }
}
"#;
    let ts_buggy = ts_healthy.replace("this._ready = undefined;", "// BUG: forgot to clear _ready");

    // ON: healthy passes, buggy violates INV_COUPLED via `watch_ret`
    let on_opts = ScanOptions::default();
    let fsm_h =
        extract_fsm_from_sources_with_options([("reg.ts", ts_healthy)], "ServerRegistry", on_opts)
            .expect("extract healthy TS");
    let fsm_b =
        extract_fsm_from_sources_with_options([("reg.ts", ts_buggy.as_str())], "ServerRegistry", on_opts)
            .expect("extract buggy TS");
    assert!(
        fsm_b.flows.iter().any(|f| f.ilvm_name == "watch_ret"),
        "v0.6 ON must extract returned closure flow `watch_ret`: {:?}",
        fsm_b.flows.iter().map(|f| &f.ilvm_name).collect::<Vec<_>>()
    );
    let vh = check_ilvm_violations(&fsm_h.ilvm_source);
    let vb = check_ilvm_violations(&fsm_b.ilvm_source);
    assert!(
        !vh.iter().any(|(_, id)| id == "INV_COUPLED"),
        "healthy TS returned disposer must satisfy INV_COUPLED: {vh:?}"
    );
    assert!(
        vb.iter().any(|(_, id)| id == "INV_COUPLED"),
        "buggy TS returned disposer must violate INV_COUPLED: {vb:?}\n{}",
        fsm_b.ilvm_source
    );

    // OFF ablation toggle: returned closure is NOT extracted
    let off_opts = ScanOptions {
        disable_v06_extractor_semantics: true,
        ..ScanOptions::default()
    };
    let fsm_off =
        extract_fsm_from_sources_with_options([("reg.ts", ts_buggy.as_str())], "ServerRegistry", off_opts)
            .expect("extract buggy TS OFF");
    assert!(
        !fsm_off.flows.iter().any(|f| f.ilvm_name == "watch_ret"),
        "v0.6 OFF must NOT extract `watch_ret`"
    );
    assert!(
        !check_ilvm_violations(&fsm_off.ilvm_source)
            .iter()
            .any(|(_, id)| id == "INV_COUPLED"),
        "v0.6 OFF baseline misses the returned-closure bug"
    );

    // Alpha-invariance: rename every user identifier to opaque symbols (`X0`, `f_a`, `f_b`, `m_0`, `m_1`, `m_2`)
    let ts_alpha_buggy = r#"
// @ilvm-invariant INV_COUPLED: has_f_b => has_f_a
class X0 {
  private _f_a: HandleRef | undefined = undefined;
  private _f_n = 0;
  private _f_b: Promise<void> | undefined = undefined;

  m_0(): () => void {
    this._f_n++;
    if (!this._f_a) this._m_1();
    let d0 = false;
    return () => {
      if (d0) return;
      d0 = true;
      this._f_n--;
      if (this._f_n === 0) this._m_2();
    };
  }

  private _m_1() {
    this._f_a = {};
    this._f_b = Promise.resolve();
  }

  private _m_2() {
    this._f_a = undefined;
  }
}
"#;
    let fsm_alpha =
        extract_fsm_from_sources_with_options([("x0.ts", ts_alpha_buggy)], "X0", on_opts)
            .expect("extract alpha TS");
    let va = check_ilvm_violations(&fsm_alpha.ilvm_source);
    assert!(
        va.iter().any(|(_, id)| id == "INV_COUPLED"),
        "alpha-renamed TS returned disposer must yield identical INV_COUPLED violation: {va:?}"
    );

    // 2. Python returned nested `def` closure
    let py_buggy = r#"
# @ilvm-invariant INV_PY_COUPLED: has_b => has_a
class PySub:
    def __init__(self):
        self._a = None
        self._b = None

    def acquire(self):
        self._a = object()
        self._b = object()
        def drop_lease():
            self._a = None
        return drop_lease
"#;
    let fsm_py =
        extract_fsm_from_sources_with_options([("sub.py", py_buggy)], "PySub", on_opts)
            .expect("extract Python returned closure");
    assert!(
        fsm_py.flows.iter().any(|f| f.ilvm_name == "acquire_ret"),
        "Python returned `def` closure must lower to `acquire_ret`"
    );
    assert!(
        check_ilvm_violations(&fsm_py.ilvm_source)
            .iter()
            .any(|(_, id)| id == "INV_PY_COUPLED"),
        "buggy Python returned disposer must violate INV_PY_COUPLED"
    );

    // 3. Rust returned closure mutating `self`
    let rs_src = r#"
// @ilvm-invariant INV_RS_COUPLED: has_b => has_a
pub struct RsSub {
    pub a: Option<u32>,
    pub b: Option<u32>,
}
impl RsSub {
    pub fn arm(&mut self) -> impl FnMut() + '_ {
        self.a = Some(1);
        self.b = Some(2);
        move || {
            self.a = None;
        }
    }
}
"#;
    let fsm_rs =
        extract_fsm_from_sources_with_options([("sub.rs", rs_src)], "RsSub", on_opts)
            .expect("extract Rust returned closure");
    assert!(
        fsm_rs.flows.iter().any(|f| f.ilvm_name == "arm_ret"),
        "Rust returned closure must lower to `arm_ret`"
    );
    assert!(
        check_ilvm_violations(&fsm_rs.ilvm_source)
            .iter()
            .any(|(_, id)| id == "INV_RS_COUPLED"),
        "buggy Rust returned closure must violate INV_RS_COUPLED"
    );
}

#[test]
fn test_v06_interprocedural_try_unwinding_and_param_remapping_plus_rust_pin_match() {
    let on_opts = ScanOptions::default();
    let off_opts = ScanOptions {
        disable_v06_extractor_semantics: true,
        ..ScanOptions::default()
    };

    // 1. Python `S2-15` pattern: caller `try / except BaseException` wraps `await self._helper()`
    let py_healthy = r#"
# @ilvm-invariant INV_ENTERED_STACK: entered => has_stack
class AsyncClient:
    def __init__(self):
        self._entered = False
        self._stack = None

    async def _build(self):
        await connect_remote()

    async def enter(self):
        self._entered = True
        try:
            await self._build()
            self._stack = object()
        except BaseException:
            self._entered = False
            raise
"#;
    let py_buggy = r#"
# @ilvm-invariant INV_ENTERED_STACK: entered => has_stack
class AsyncClient:
    def __init__(self):
        self._entered = False
        self._stack = None

    async def _build(self):
        await connect_remote()

    async def enter(self):
        self._entered = True
        await self._build()
        self._stack = object()
"#;
    let fh_on =
        extract_fsm_from_sources_with_options([("c.py", py_healthy)], "AsyncClient", on_opts)
            .expect("extract healthy py ON");
    let fb_on =
        extract_fsm_from_sources_with_options([("c.py", py_buggy)], "AsyncClient", on_opts)
            .expect("extract buggy py ON");
    let fh_off =
        extract_fsm_from_sources_with_options([("c.py", py_healthy)], "AsyncClient", off_opts)
            .expect("extract healthy py OFF");

    assert!(
        !check_ilvm_violations(&fh_on.ilvm_source)
            .iter()
            .any(|(_, id)| id == "INV_ENTERED_STACK"),
        "v0.6 ON must propagate caller except BaseException into inlined `_build()` checkpoint:\n{}",
        fh_on.ilvm_source
    );
    assert!(
        check_ilvm_violations(&fb_on.ilvm_source)
            .iter()
            .any(|(_, id)| id == "INV_ENTERED_STACK"),
        "v0.6 ON must catch buggy missing rollback:\n{}",
        fb_on.ilvm_source
    );
    assert!(
        check_ilvm_violations(&fh_off.ilvm_source)
            .iter()
            .any(|(_, id)| id == "INV_ENTERED_STACK"),
        "v0.6 OFF demonstrates the pre-fix inter-procedural unwinding loss"
    );

    // 2. TypeScript helper with branched catch block (`ExternalParam` inside `IoCheckpoint`)
    //    must remap cleanly without `E_UNKNOWN_IDENT: cond_k` (`openai-node-2745` pattern).
    let ts_helper_cond = r#"
class ApiClient {
  private _pending: object | undefined;
  private _failed = false;

  private async _send() {
    try {
      await fetchRemote();
      this._pending = {};
    } catch (e) {
      if (isRetryable(e)) {
        this._failed = true;
      }
      throw e;
    }
  }

  async request() {
    if (checkAuth()) {
      await this._send();
    }
  }
}
"#;
    let fsm_ts =
        extract_fsm_from_sources_with_options([("api.ts", ts_helper_cond)], "ApiClient", on_opts)
            .expect("extract TS helper with catch cond");
    compile_source(&fsm_ts.ilvm_source).unwrap_or_else(|e| {
        panic!(
            "inlined TS helper checkpoint must remap cond_k cleanly:\n{}\nerrors: {e:?}",
            fsm_ts.ilvm_source
        )
    });

    // 3. Rust `Pin<&mut Self>` receiver is NOT consuming (`dropped = true`), and a returning
    //    `match` arm on an external scrutinee must not kill subsequent `self.ctx = Some(...)`!
    let rs_future = r#"
use std::pin::Pin;
use std::task::{Context, Poll};

pub struct Driver {
    pub ctx: Option<u64>,
}
impl Driver {
    pub fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<(), ()>> {
        match check_ready() {
            Ok(()) => (),
            Err(_) => {
                return Poll::Ready(Err(()));
            }
        }
        if let Some(_c) = self.ctx.take() {
            return Poll::Pending;
        }
        match try_send() {
            Poll::Pending => {
                self.ctx = Some(1);
                return Poll::Pending;
            }
            Poll::Ready(()) => Poll::Ready(Ok(())),
        }
    }
}
"#;
    let fsm_fut =
        extract_fsm_from_sources_with_options([("drv.rs", rs_future)], "Driver", on_opts)
            .expect("extract Rust Pin<&mut Self> Future");
    assert!(
        !fsm_fut.ilvm_source.contains("ghost dropped: bool"),
        "`self: Pin<&mut Self>` must NOT be misclassified as consuming `self`:\n{}",
        fsm_fut.ilvm_source
    );
    assert!(
        fsm_fut.ilvm_source.contains("has_ctx = true"),
        "returning `match` arm must not kill subsequent `self.ctx = Some(1)`:\n{}",
        fsm_fut.ilvm_source
    );
    compile_source(&fsm_fut.ilvm_source).expect("valid Rust Future .ilvm");
}

#[test]
fn test_v06_multi_object_cross_file_coordination_ts_py_rust_and_alpha_invariance() {
    let on_opts = ScanOptions::default();

    // -----------------------------------------------------------------------
    // 1. TypeScript 3-file workspace: Controller + Store + Worker + Callback
    // -----------------------------------------------------------------------
    let ts_store = r#"
export class Store {
  private _dirty = false;
  private _listeners: Array<() => void> = [];
  subscribe(cb: () => void) {
    this._listeners.push(cb);
  }
  markDirty() {
    this._dirty = true;
  }
  clear() {
    this._dirty = false;
    this._listeners = [];
  }
}
"#;
    let ts_worker = r#"
export class Worker {
  private _handle: TaskHandle | undefined = undefined;
  start() {
    this._handle = new TaskHandle();
  }
  stop() {
    this._handle = undefined;
  }
}
"#;
    let ts_controller_buggy = r#"
// @ilvm-invariant INV_SYS_CLEAN: controller_closed => !worker_has_handle
import { Store } from './store';
import { Worker } from './worker';

export class Controller {
  private _closed = false;
  private _store: Store;
  private _worker: Worker;

  constructor(store: Store, worker: Worker) {
    this._store = store;
    this._worker = worker;
  }

  init() {
    if (this._closed) return;
    this._store.subscribe(() => {
      this._worker.start();
    });
    this._worker.start();
    this._store.markDirty();
  }

  shutdown() {
    this._closed = true;
    this._store.clear();
    // BUG: forgot `this._worker.stop()` AND callback can still resurrect worker!
  }
}
"#;
    let ts_controller_fixed = r#"
// @ilvm-invariant INV_SYS_CLEAN: controller_closed => !worker_has_handle
import { Store } from './store';
import { Worker } from './worker';

export class Controller {
  private _closed = false;
  private _store: Store;
  private _worker: Worker;

  constructor(store: Store, worker: Worker) {
    this._store = store;
    this._worker = worker;
  }

  init() {
    if (this._closed) return;
    this._worker.start();
    this._store.markDirty();
  }

  shutdown() {
    this._closed = true;
    this._store.clear();
    this._worker.stop();
  }
}
"#;

    // Auto-discover Store + Worker starting only from root `Controller` across 3 files!
    let ts_sys_buggy = extract_multi_object_fsm_with_options(
        [
            ("src/store.ts", ts_store),
            ("src/worker.ts", ts_worker),
            ("src/controller.ts", ts_controller_buggy),
        ],
        &["Controller"],
        on_opts,
    )
    .expect("extract TS multi-object buggy");
    assert!(
        ts_sys_buggy
            .fields
            .iter()
            .any(|f| f.ilvm_name == "controller_closed")
            && ts_sys_buggy
                .fields
                .iter()
                .any(|f| f.ilvm_name == "worker_has_handle")
            && ts_sys_buggy
                .fields
                .iter()
                .any(|f| f.ilvm_name == "store_dirty"),
        "TS multi-object must compose Controller + Store + Worker fields across files: {:?}",
        ts_sys_buggy
            .fields
            .iter()
            .map(|f| &f.ilvm_name)
            .collect::<Vec<_>>()
    );
    assert!(
        ts_sys_buggy
            .flows
            .iter()
            .any(|f| f.ilvm_name.contains("init_cb")),
        "TS multi-object must lower cross-object Store->Worker callback:\n{}",
        ts_sys_buggy.ilvm_source
    );
    let ts_vb = check_ilvm_violations(&ts_sys_buggy.ilvm_source);
    assert!(
        ts_vb.iter().any(|(_, id)| id == "INV_SYS_CLEAN"),
        "buggy TS multi-object must violate INV_SYS_CLEAN: {ts_vb:?}\n{}",
        ts_sys_buggy.ilvm_source
    );

    // Alpha-invariance on TS 3-file multi-object: rename Controller->AlphaA, Store->AlphaB, Worker->AlphaC
    let ts_alpha_b = ts_store
        .replace("Store", "AlphaB")
        .replace("_dirty", "_p0")
        .replace("_listeners", "_p1")
        .replace("subscribe", "reg0")
        .replace("markDirty", "op0")
        .replace("clear", "op1");
    let ts_alpha_c = ts_worker
        .replace("Worker", "AlphaC")
        .replace("TaskHandle", "OpaqueRef")
        .replace("_handle", "_q0")
        .replace("start", "op2")
        .replace("stop", "op3");
    let ts_alpha_a = ts_controller_buggy
        .replace("controller_closed", "alpha_a_f0")
        .replace("worker_has_handle", "alpha_c_has_q0")
        .replace("Controller", "AlphaA")
        .replace("Store", "AlphaB")
        .replace("Worker", "AlphaC")
        .replace("_closed", "_f0")
        .replace("_store", "_f1")
        .replace("_worker", "_f2")
        .replace("subscribe", "reg0")
        .replace("markDirty", "op0")
        .replace("clear", "op1")
        .replace("start", "op2")
        .replace("stop", "op3")
        .replace("init", "m0")
        .replace("shutdown", "m1");
    let ts_sys_alpha = extract_multi_object_fsm_with_options(
        [
            ("src/b.ts", ts_alpha_b.as_str()),
            ("src/c.ts", ts_alpha_c.as_str()),
            ("src/a.ts", ts_alpha_a.as_str()),
        ],
        &["AlphaA"],
        on_opts,
    )
    .expect("extract alpha-renamed TS multi-object");
    let ts_va = check_ilvm_violations(&ts_sys_alpha.ilvm_source);
    assert!(
        ts_va.iter().any(|(_, id)| id == "INV_SYS_CLEAN"),
        "alpha-renamed TS multi-object must produce identical INV_SYS_CLEAN violation: {ts_va:?}\n{}",
        ts_sys_alpha.ilvm_source
    );

    // Fixed TS controller (explicit delegation `this._worker.stop()` inside `shutdown()`)
    let ts_sys_fixed = extract_multi_object_fsm_with_options(
        [
            ("src/store.ts", ts_store),
            ("src/worker.ts", ts_worker),
            ("src/controller.ts", ts_controller_fixed),
        ],
        &["Controller"],
        on_opts,
    )
    .expect("extract TS multi-object fixed");
    assert!(
        ts_sys_fixed.ilvm_source.contains("worker_has_handle = false"),
        "fixed TS controller must inline `this._worker.stop()` into `shutdown()`:\n{}",
        ts_sys_fixed.ilvm_source
    );

    // -----------------------------------------------------------------------
    // 2. Python 3-file workspace: Controller + Store + Worker + Callback
    // -----------------------------------------------------------------------
    let py_store = r#"
class DataStore:
    def __init__(self):
        self._dirty = False
        self._cbs = []
    def on_change(self, fn):
        self._cbs.append(fn)
    def touch(self):
        self._dirty = True
    def reset(self):
        self._dirty = False
        self._cbs.clear()
"#;
    let py_worker = r#"
class JobWorker:
    def __init__(self):
        self._task = None
    def launch(self):
        self._task = object()
    def halt(self):
        self._task = None
"#;
    let py_ctrl_buggy = r#"
# @ilvm-invariant INV_PY_SYS: coordinator_closed => !job_worker_has_task
class Coordinator:
    def __init__(self, store: DataStore, worker: JobWorker):
        self._closed = False
        self._store = store
        self._worker = worker

    def boot(self):
        if self._closed:
            return
        def on_tick():
            self._worker.launch()
        self._store.on_change(on_tick)
        self._worker.launch()
        self._store.touch()

    def close(self):
        self._closed = True
        self._store.reset()
        # BUG: forgot self._worker.halt()
"#;
    let py_sys = extract_multi_object_fsm_with_options(
        [
            ("pkg/store.py", py_store),
            ("pkg/worker.py", py_worker),
            ("pkg/coord.py", py_ctrl_buggy),
        ],
        &["Coordinator"],
        on_opts,
    )
    .expect("extract Python multi-object");
    assert!(
        py_sys.flows.iter().any(|f| f.ilvm_name.contains("boot_cb")),
        "Python multi-object must lower cross-object nested callback:\n{}",
        py_sys.ilvm_source
    );
    let py_vb = check_ilvm_violations(&py_sys.ilvm_source);
    assert!(
        py_vb.iter().any(|(_, id)| id == "INV_PY_SYS"),
        "buggy Python multi-object must violate INV_PY_SYS: {py_vb:?}\n{}",
        py_sys.ilvm_source
    );

    // -----------------------------------------------------------------------
    // 3. Rust 3-file workspace: Controller + Store + Worker + Delegation
    // -----------------------------------------------------------------------
    let rs_store = r#"
pub struct Store {
    pub dirty: bool,
}
impl Store {
    pub fn mark(&mut self) { self.dirty = true; }
    pub fn clear(&mut self) { self.dirty = false; }
}
"#;
    let rs_worker = r#"
pub struct Worker {
    pub handle: Option<u64>,
}
impl Worker {
    pub fn start(&mut self) { self.handle = Some(1); }
    pub fn stop(&mut self) { self.handle = None; }
}
"#;
    let rs_ctrl_buggy = r#"
// @ilvm-invariant INV_RS_SYS: controller_closed => !worker_has_handle
pub struct Controller {
    pub closed: bool,
    pub store: Store,
    pub worker: Worker,
}
impl Controller {
    pub fn activate(&mut self) {
        if self.closed { return; }
        self.store.mark();
        self.worker.start();
    }
    pub fn shutdown(&mut self) {
        self.closed = true;
        self.store.clear();
        // BUG: forgot `self.worker.stop()`
    }
}
"#;
    let rs_sys = extract_multi_object_fsm_with_options(
        [
            ("src/store.rs", rs_store),
            ("src/worker.rs", rs_worker),
            ("src/controller.rs", rs_ctrl_buggy),
        ],
        &["Controller"],
        on_opts,
    )
    .expect("extract Rust multi-object");
    let rs_vb = check_ilvm_violations(&rs_sys.ilvm_source);
    assert!(
        rs_vb.iter().any(|(_, id)| id == "INV_RS_SYS"),
        "buggy Rust multi-object must violate INV_RS_SYS: {rs_vb:?}\n{}",
        rs_sys.ilvm_source
    );

    // Also verify explicit `--types` ordering works identically across 3 files
    let rs_explicit = extract_multi_object_fsm_with_options(
        [
            ("src/store.rs", rs_store),
            ("src/worker.rs", rs_worker),
            ("src/controller.rs", rs_ctrl_buggy),
        ],
        &["Controller", "Store", "Worker"],
        on_opts,
    )
    .expect("extract Rust explicit multi-object");
    assert_eq!(rs_sys.ilvm_source, rs_explicit.ilvm_source);
}
