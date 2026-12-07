use ilvm_core::graph_lint::{GraphLintConfig, GraphLintKind, TraceConfidence};
use ilvm_core::{compile_source, lint_graph_source, sync_contract_sources};
use ilvm_scan::extract::extract_fsm_from_sources;

#[test]
fn test_code_first_impure_extract_and_bfs_lint_rust_python_ts_and_alpha_invariance() {
    // -----------------------------------------------------------------------
    // 1. Rust impure async/fallible struct with explicit enum + Drop leak
    // -----------------------------------------------------------------------
    let rust_buggy = r#"
pub enum WorkerPhase { Idle, Running, Closed }

pub struct JobRunner {
    phase: WorkerPhase,
    task: Option<JoinHandle<()>>,
    queue: HashMap<u64, String>,
}

impl JobRunner {
    pub fn new() -> Self {
        Self { phase: WorkerPhase::Idle, task: None, queue: HashMap::new() }
    }

    pub async fn start(&mut self, id: u64) -> Result<(), Error> {
        if self.phase == WorkerPhase::Closed {
            return Err(Error::Closed);
        }
        self.phase = WorkerPhase::Running;
        self.task = Some(spawn_bg());
        self.queue.insert(id, String::new());
        remote_handshake().await?;
        Ok(())
    }
}

impl Drop for JobRunner {
    fn drop(&mut self) {
        self.queue.clear();
        self.phase = WorkerPhase::Closed;
        // BUG: forgets to abort/take `self.task`!
    }
}
"#;

    let fsm_rs = extract_fsm_from_sources([("src/runner.rs", rust_buggy)], "JobRunner")
        .expect("extract Rust JobRunner");
    compile_source(&fsm_rs.ilvm_source).expect("extracted Rust .ilvm must compile cleanly");
    assert!(
        fsm_rs.enums.contains_key("WorkerPhase"),
        "must preserve explicit Rust enum variants"
    );

    let (_, rs_analysis) =
        lint_graph_source(&fsm_rs.ilvm_source, &GraphLintConfig::default()).expect("BFS Rust");
    let teardown_leak = rs_analysis
        .violations
        .iter()
        .find(|v| v.id == "INV_TEARDOWN_CLEAN")
        .expect("BFS must catch asymmetric Drop leaking `has_task`");
    assert_eq!(teardown_leak.confidence, TraceConfidence::Exact);

    // Fix Drop to also take/abort `self.task`: INV_TEARDOWN_CLEAN must clear!
    let rust_fixed = rust_buggy.replace(
        "// BUG: forgets to abort/take `self.task`!",
        "self.task.take();",
    );
    let fsm_rs_fixed =
        extract_fsm_from_sources([("src/runner.rs", rust_fixed.as_str())], "JobRunner")
        .expect("extract fixed Rust JobRunner");
    let (_, rs_fixed_analysis) =
        lint_graph_source(&fsm_rs_fixed.ilvm_source, &GraphLintConfig::default())
            .expect("BFS fixed Rust");
    assert!(
        !rs_fixed_analysis
            .violations
            .iter()
            .any(|v| v.id == "INV_TEARDOWN_CLEAN"),
        "INV_TEARDOWN_CLEAN must clear after fixing Drop; got: {:?}",
        rs_fixed_analysis.violations
    );

    // -----------------------------------------------------------------------
    // 2. Python impure `asyncio.CancelledError` bypasses `except Exception:`
    // -----------------------------------------------------------------------
    let py_buggy = r#"
class SessionClient:
    def __init__(self):
        self._connecting = False
        self._connected = False

    async def establish(self):
        if self._connecting:
            return
        self._connecting = True
        try:
            await self._dial()
            self._connected = True
            self._connecting = False
        except Exception:
            self._connecting = False
            raise
"#;

    let fsm_py = extract_fsm_from_sources([("client.py", py_buggy)], "SessionClient")
        .expect("extract Python SessionClient");
    compile_source(&fsm_py.ilvm_source).expect("extracted Python .ilvm must compile cleanly");
    assert!(
        fsm_py.ilvm_source.contains("INV_CANCEL_SAFE_CONNECTING"),
        "expected paired transient cancel-safety invariant in:\n{}",
        fsm_py.ilvm_source
    );

    let (_, py_analysis) =
        lint_graph_source(&fsm_py.ilvm_source, &GraphLintConfig::default()).expect("BFS Python");
    let cancel_vio = py_analysis
        .violations
        .iter()
        .find(|v| v.id == "INV_CANCEL_SAFE_CONNECTING")
        .expect("BFS must reproduce CancelledError bypassing `except Exception:`");
    assert_eq!(cancel_vio.confidence, TraceConfidence::Exact);
    assert!(
        cancel_vio
            .trace
            .iter()
            .any(|s| s.event.contains("-> Ambiguous")),
        "counterexample must traverse Ambiguous (CancelledError) edge: {:?}",
        cancel_vio.trace
    );

    // Fix Python by switching to `finally:` (runs on CancelledError too!)
    let py_fixed = r#"
class SessionClient:
    def __init__(self):
        self._connecting = False
        self._connected = False

    async def establish(self):
        if self._connecting:
            return
        self._connecting = True
        try:
            await self._dial()
            self._connected = True
        finally:
            self._connecting = False
"#;
    let fsm_py_fixed = extract_fsm_from_sources([("client.py", py_fixed)], "SessionClient")
        .expect("extract fixed Python SessionClient");
    let (_, py_fixed_analysis) =
        lint_graph_source(&fsm_py_fixed.ilvm_source, &GraphLintConfig::default())
            .expect("BFS fixed Python");
    assert!(
        !py_fixed_analysis
            .violations
            .iter()
            .any(|v| v.id == "INV_CANCEL_SAFE_CONNECTING"),
        "INV_CANCEL_SAFE_CONNECTING must clear with `finally:`; got: {:?}",
        py_fixed_analysis.violations
    );

    // -----------------------------------------------------------------------
    // 3. TypeScript cross-file `super.close()` + TERMINAL_RESURRECTION + `--sync` drift
    // -----------------------------------------------------------------------
    let ts_base = r#"
export class BaseChannel {
    timer: any = null;
    close() {
        clearTimeout(this.timer);
    }
}
"#;
    let ts_sub = r#"
import { BaseChannel } from "./base.js";

export class LiveChannel extends BaseChannel {
    closed = false;
    pending = new Map();

    open() {
        this.timer = setTimeout(() => {}, 1000);
        this.pending.set("k", 1);
    }

    close() {
        this.closed = true;
        this.pending.clear();
        super.close();
    }
}
"#;
    let fsm_ts = extract_fsm_from_sources(
        [("src/base.ts", ts_base), ("src/live.ts", ts_sub)],
        "LiveChannel",
    )
    .expect("extract TS LiveChannel");
    compile_source(&fsm_ts.ilvm_source).expect("extracted TS .ilvm must compile cleanly");

    let (_, ts_analysis) =
        lint_graph_source(&fsm_ts.ilvm_source, &GraphLintConfig::default()).expect("BFS TS");
    // Because super.close() cleared `timer` and close() cleared `pending`, INV_TEARDOWN_CLEAN passes!
    assert!(
        !ts_analysis
            .violations
            .iter()
            .any(|v| v.id == "INV_TEARDOWN_CLEAN"),
        "cross-file super.close() should satisfy INV_TEARDOWN_CLEAN: {:?}",
        ts_analysis.violations
    );
    // Calling open() after close() has no `if (this.closed) return;` guard -> EXACT TERMINAL_RESURRECTION!
    let res = ts_analysis
        .violations
        .iter()
        .find(|v| v.kind == GraphLintKind::TerminalResurrection)
        .expect("expected EXACT TERMINAL_RESURRECTION on unguarded open() after close()");
    assert_eq!(res.confidence, TraceConfidence::Exact);

    // Contract sync drift check: mutating TS code to add a new flag triggers drift!
    let ts_sub_drifted = ts_sub.replace(
        "    closed = false;",
        "    closed = false;\n    paused = false;",
    ).replace(
        "        this.pending.set(\"k\", 1);",
        "        this.pending.set(\"k\", 1);\n        this.paused = true;",
    );
    let fsm_ts_drifted = extract_fsm_from_sources(
        [("src/base.ts", ts_base), ("src/live.ts", ts_sub_drifted.as_str())],
        "LiveChannel",
    )
    .expect("extract drifted TS LiveChannel");
    let drifts =
        sync_contract_sources(&fsm_ts.ilvm_source, &fsm_ts_drifted.ilvm_source).expect("sync");
    assert!(
        drifts.iter().any(|d| d.contains("paused")),
        "expected contract sync drift for new field `paused`, got: {drifts:?}"
    );

    // -----------------------------------------------------------------------
    // 4. Alpha-invariance check (renaming every user identifier preserves verdict)
    // -----------------------------------------------------------------------
    let py_alpha = r#"
class Qux99:
    def __init__(self):
        self._aaa = False
        self._bbb = False

    async def zzz(self):
        if self._aaa:
            return
        self._aaa = True
        try:
            await self._io()
            self._bbb = True
            self._aaa = False
        except Exception:
            self._aaa = False
            raise
"#;
    let fsm_alpha = extract_fsm_from_sources([("q.py", py_alpha)], "Qux99")
        .expect("extract alpha-renamed Python class");
    let (_, alpha_analysis) =
        lint_graph_source(&fsm_alpha.ilvm_source, &GraphLintConfig::default()).expect("BFS alpha");
    assert_eq!(alpha_analysis.cartesian_states, py_analysis.cartesian_states);
    assert_eq!(
        alpha_analysis.reachable_idle_states,
        py_analysis.reachable_idle_states
    );
    assert!(
        alpha_analysis
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::InvariantViolation
                && v.confidence == TraceConfidence::Exact),
        "alpha-renamed Python class must produce identical EXACT cancel-safety violation"
    );
}
