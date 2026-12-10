use ilvm_scan::model::{FindingKind, ScanOptions};
use ilvm_scan::scan_sources_with_options;

fn opts_off() -> ScanOptions {
    ScanOptions {
        disable_cf_fp_refinement: true,
        ..ScanOptions::default()
    }
}

fn opts_on() -> ScanOptions {
    ScanOptions::default()
}

#[test]
fn filter1_rust_save_restore_before_try_suppresses_fp_but_catches_real_tear() {
    // Safe: saves pre-mutation snapshot (alpha-opaque names) and restores BEFORE `?`
    let safe_src = r#"
pub struct CfgZ {
    pub flag_a: bool,
    pub flag_b: bool,
}
pub struct EngineQ {
    cfg: CfgZ,
}
impl EngineQ {
    pub fn run_step(&mut self) -> Result<(), String> {
        let snap_a = self.cfg.flag_a;
        let snap_b = self.cfg.flag_b;
        self.cfg.flag_a = false;
        self.cfg.flag_b = true;
        let res = self.fallible();
        self.cfg.flag_a = snap_a;
        self.cfg.flag_b = snap_b;
        res?;
        Ok(())
    }
    fn fallible(&mut self) -> Result<(), String> { Ok(()) }
}
"#;

    // Buggy: `?` executes BEFORE restore — must STILL be flagged when filter is ON!
    let buggy_src = r#"
pub struct CfgZ {
    pub flag_a: bool,
    pub flag_b: bool,
}
pub struct EngineQ {
    cfg: CfgZ,
}
impl EngineQ {
    pub fn run_step(&mut self) -> Result<(), String> {
        let snap_a = self.cfg.flag_a;
        let snap_b = self.cfg.flag_b;
        self.cfg.flag_a = false;
        self.cfg.flag_b = true;
        self.fallible()?;
        self.cfg.flag_a = snap_a;
        self.cfg.flag_b = snap_b;
        Ok(())
    }
    fn fallible(&mut self) -> Result<(), String> { Ok(()) }
}
"#;

    let r_off = scan_sources_with_options([("engine.rs", safe_src)], opts_off());
    assert!(
        r_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "baseline OFF should emit EarlyReturnStateTear on save/restore"
    );

    let r_on = scan_sources_with_options([("engine.rs", safe_src)], opts_on());
    assert!(
        !r_on
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "ON should suppress EarlyReturnStateTear when snapshot is restored before `?`: {:?}",
        r_on.findings
    );

    let r_bug = scan_sources_with_options([("engine.rs", buggy_src)], opts_on());
    assert!(
        r_bug
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "ON must STILL flag EarlyReturnStateTear when `?` runs BEFORE restore"
    );
}

#[test]
fn filter2_ts_catch_interprocedural_rollback_helper_suppresses_fp_but_catches_noop_catch() {
    // Safe (alpha-opaque method/field names): `catch` invokes `this.zz_rollback()` which clears `this.slot_x`
    let safe_src = r#"
export class BoxK {
  private slot_x: object | null = null;
  private slot_y: number | null = null;

  async start(v: object) {
    this.slot_x = v;
    this.slot_y = 1;
    try {
      await Promise.resolve();
    } catch (err) {
      if (this.slot_x === v) this.zz_rollback();
      throw err;
    }
  }

  zz_rollback() {
    this.slot_x = null;
    this.slot_y = null;
  }
}
"#;

    // Buggy: `catch` calls a logging helper that does NOT clear `this.slot_x`
    let buggy_src = r#"
export class BoxK {
  private slot_x: object | null = null;
  private slot_y: number | null = null;

  async start(v: object) {
    this.slot_x = v;
    this.slot_y = 1;
    try {
      await Promise.resolve();
    } catch (err) {
      this.zz_log();
      throw err;
    }
  }

  zz_log() {
    console.error(this.slot_x);
  }

  zz_rollback() {
    this.slot_x = null;
    this.slot_y = null;
  }
}
"#;

    let r_off = scan_sources_with_options([("box.ts", safe_src)], opts_off());
    assert!(
        r_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "baseline OFF should emit EarlyReturnStateTear on catch helper rollback"
    );

    let r_on = scan_sources_with_options([("box.ts", safe_src)], opts_on());
    assert!(
        !r_on
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "ON should suppress EarlyReturnStateTear when catch helper clears torn fields: {:?}",
        r_on.findings
    );

    let r_bug = scan_sources_with_options([("box.ts", buggy_src)], opts_on());
    assert!(
        r_bug
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "ON must STILL flag EarlyReturnStateTear when catch helper does not clear torn fields"
    );
}

#[test]
fn filter3_ts_promise_satisfies_escape_suppresses_fp_but_catches_real_unsettled_return() {
    // Safe: `resolve` stored in object with `satisfies` type operator before queued early return
    let safe_src = r#"
type Entry = { settle: (v: boolean) => void };
const queue: Entry[] = [];
let busy = false;
export function ask(): Promise<boolean> {
  return new Promise<boolean>((z_res) => {
    const item = { settle: z_res } satisfies Entry;
    if (busy) {
      queue.push(item);
      return;
    }
    busy = true;
  });
}
"#;

    // Buggy: early return BEFORE `z_res` is called or escaped anywhere
    let buggy_src = r#"
export function askBad(skip: boolean): Promise<boolean> {
  return new Promise<boolean>((z_res) => {
    if (skip) {
      return;
    }
    z_res(true);
  });
}
"#;

    let r_off = scan_sources_with_options([("dialog.ts", safe_src)], opts_off());
    assert!(
        r_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "baseline OFF should emit SyncPrimitiveHazard on satisfies escape"
    );

    let r_on = scan_sources_with_options([("dialog.ts", safe_src)], opts_on());
    assert!(
        !r_on
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "ON should suppress SyncPrimitiveHazard when settler escapes via satisfies: {:?}",
        r_on.findings
    );

    let r_bug = scan_sources_with_options([("dialog.ts", buggy_src)], opts_on());
    assert!(
        r_bug
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "ON must STILL flag SyncPrimitiveHazard on genuinely unsettled early return"
    );
}

#[test]
fn filter4_ts_closure_terminal_latch_suppresses_dead_collection_but_keeps_unguarded_or_timer() {
    // Safe (alpha-opaque names): terminal bool `zz_done` set true in `zz_end`,
    // and pure collection `zz_seen` is ONLY accessed inside `zz_step` guarded by `if (zz_done) return;`.
    let safe_src = r#"
export function makeWorker() {
  let zz_done = false;
  let zz_seen = new Set<string>();
  const zz_jobs = new Map<string, () => void>();
  const zz_retries = new Map<string, number>();

  function zz_step(id: string) {
    if (zz_done) return;
    if (!zz_seen.has(id)) {
      zz_retries.delete(id);
    }
    zz_seen = new Set([id]);
    zz_jobs.set(id, () => {});
  }

  return {
    step: zz_step,
    end: () => {
      zz_done = true;
      for (const fn of zz_jobs.values()) fn();
      zz_jobs.clear();
      zz_retries.clear();
    },
  };
}
"#;

    // Buggy: `zz_seen` is ALSO read by an unguarded `peek()` after `end()` — must STILL flag!
    let buggy_unguarded_src = r#"
export function makeWorkerLeaky() {
  let zz_done = false;
  let zz_seen = new Set<string>();
  const zz_jobs = new Map<string, () => void>();
  const zz_retries = new Map<string, number>();

  function zz_step(id: string) {
    if (zz_done) return;
    if (!zz_seen.has(id)) {
      zz_retries.delete(id);
    }
    zz_seen = new Set([id]);
    zz_jobs.set(id, () => {});
  }

  function zz_peek(id: string): boolean {
    return zz_seen.has(id);
  }

  return {
    step: zz_step,
    peek: zz_peek,
    end: () => {
      zz_done = true;
      for (const fn of zz_jobs.values()) fn();
      zz_jobs.clear();
      zz_retries.clear();
    },
  };
}
"#;

    let r_off = scan_sources_with_options([("worker.ts", safe_src)], opts_off());
    assert!(
        r_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"zz_seen".to_string())),
        "baseline OFF should emit AsymmetricCleanup on zz_seen"
    );

    let r_on = scan_sources_with_options([("worker.ts", safe_src)], opts_on());
    assert!(
        !r_on
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"zz_seen".to_string())),
        "ON should suppress dead non-effectful collection guarded by terminal latch: {:?}",
        r_on.findings
    );

    let r_bug = scan_sources_with_options([("worker.ts", buggy_unguarded_src)], opts_on());
    assert!(
        r_bug
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"zz_seen".to_string())),
        "ON must STILL flag collection that remains reachable via unguarded reader after teardown"
    );
}

#[test]
fn filter5_py_stdlib_release_suppresses_fp_but_keeps_missing_release() {
    let safe_src = r#"
import asyncio

class ZzRunner:
    def __init__(self):
        self._zz_lock: object | None = None
        self._zz_task: asyncio.Task | None = None

    async def start(self):
        self._zz_lock = make_external_lock()
        self._zz_lock.acquire()
        self._zz_task = asyncio.create_task(self._bg())

    async def _bg(self):
        await asyncio.sleep(1)

    async def __aexit__(self, exc_type, exc_val, exc_tb):
        if self._zz_lock is not None:
            self._zz_lock.release()
        if self._zz_task is not None:
            self._zz_task.cancel()
            self._zz_task = None
"#;

    let buggy_src = r#"
import asyncio

class ZzRunnerLeaky:
    def __init__(self):
        self._zz_lock: object | None = None
        self._zz_task: asyncio.Task | None = None

    async def start(self):
        if self._zz_lock is None:
            self._zz_lock = make_external_lock()
        self._zz_lock.acquire()
        self._zz_task = asyncio.create_task(self._bg())

    async def _bg(self):
        await asyncio.sleep(1)

    async def __aexit__(self, exc_type, exc_val, exc_tb):
        if self._zz_task is not None:
            self._zz_task.cancel()
            self._zz_task = None
"#;

    let r_off = scan_sources_with_options([("runner.py", safe_src)], opts_off());
    assert!(
        r_off.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_zz_lock".to_string())
        }),
        "OFF should flag _zz_lock when .release() is not recognized"
    );

    let r_on = scan_sources_with_options([("runner.py", safe_src)], opts_on());
    assert!(
        !r_on.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_zz_lock".to_string())
        }),
        "ON should recognize standard .release() on _zz_lock: {:?}",
        r_on.findings
    );

    let r_bug = scan_sources_with_options([("runner_leaky.py", buggy_src)], opts_on());
    assert!(
        r_bug.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_zz_lock".to_string())
        }),
        "ON must STILL flag _zz_lock when teardown omits .release()"
    );
}

#[test]
fn filter6_py_workspace_release_effect_inference_is_alpha_invariant() {
    // 100% alpha-renamed custom lock class in another file: method name `blarg_op_99`
    // is arbitrary, but its body performs stdlib `fcntl.flock(..., LOCK_UN)` + `os.close` + `= None`.
    let custom_lock_src = r#"
import fcntl
import os

class AlphaGuard0:
    def __init__(self, path: str):
        self._p0 = path
        self._fd0: int | None = None

    def grab_op_11(self) -> bool:
        self._fd0 = os.open(self._p0, os.O_CREAT | os.O_RDWR)
        fcntl.flock(self._fd0, fcntl.LOCK_EX)
        return True

    def blarg_op_99(self) -> None:
        if self._fd0 is not None:
            fcntl.flock(self._fd0, fcntl.LOCK_UN)
            os.close(self._fd0)
            self._fd0 = None
"#;

    let safe_caller_src = r#"
import asyncio
from custom_lock import AlphaGuard0

class AlphaSvc0:
    def __init__(self):
        self._g0: AlphaGuard0 | None = None
        self._t0: asyncio.Task | None = None

    async def boot(self):
        self._g0 = AlphaGuard0("/tmp/x")
        self._g0.grab_op_11()
        self._t0 = asyncio.create_task(self._run())

    async def _run(self):
        await asyncio.sleep(1)

    async def __aexit__(self, exc_type, exc_val, exc_tb):
        if self._g0 is not None:
            self._g0.blarg_op_99()
        if self._t0 is not None:
            self._t0.cancel()
            self._t0 = None
"#;

    // Calling `grab_op_11` (an acquire method!) in teardown must NOT count as release!
    let buggy_caller_src = r#"
import asyncio
from custom_lock import AlphaGuard0

class AlphaSvcBad:
    def __init__(self):
        self._g0: AlphaGuard0 | None = None
        self._t0: asyncio.Task | None = None

    async def boot(self):
        self._g0 = AlphaGuard0("/tmp/x")
        self._g0.grab_op_11()
        self._t0 = asyncio.create_task(self._run())

    async def _run(self):
        await asyncio.sleep(1)

    async def __aexit__(self, exc_type, exc_val, exc_tb):
        if self._g0 is not None:
            self._g0.grab_op_11()
        if self._t0 is not None:
            self._t0.cancel()
            self._t0 = None
"#;

    let r_off = scan_sources_with_options(
        [("custom_lock.py", custom_lock_src), ("svc.py", safe_caller_src)],
        opts_off(),
    );
    assert!(
        r_off.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_g0".to_string())
        }),
        "OFF should flag _g0 when workspace release inference is disabled"
    );

    let r_on = scan_sources_with_options(
        [("custom_lock.py", custom_lock_src), ("svc.py", safe_caller_src)],
        opts_on(),
    );
    assert!(
        !r_on.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_g0".to_string())
        }),
        "ON should infer AlphaGuard0.blarg_op_99() as release purely from its AST effects: {:?}",
        r_on.findings
    );

    let r_bad = scan_sources_with_options(
        [("custom_lock.py", custom_lock_src), ("svc_bad.py", buggy_caller_src)],
        opts_on(),
    );
    assert!(
        r_bad.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_g0".to_string())
        }),
        "ON must NOT mistake acquire method grab_op_11() for a release method"
    );
}

#[test]
fn filter7_py_tuple_unpacking_and_multihop_teardown_closure() {
    // 2-hop teardown chain: `__aexit__` -> `teardown_mid` -> `_detach_and_close`
    // using Python parallel tuple unpacking `local_s, self._zz_sess = self._zz_sess, None`.
    let safe_src = r#"
import asyncio

class ZzClient:
    def __init__(self):
        self._zz_sess: aiohttp.ClientSession | None = None
        self._zz_task: asyncio.Task | None = None

    async def connect(self):
        self._zz_sess = aiohttp.ClientSession()
        self._zz_task = asyncio.create_task(self._loop())

    async def _loop(self):
        await asyncio.sleep(1)

    async def _detach_and_close(self):
        local_s, self._zz_sess = self._zz_sess, None
        if local_s is not None:
            await local_s.close()

    async def teardown_mid(self):
        if self._zz_task is not None:
            self._zz_task.cancel()
            self._zz_task = None
        await self._detach_and_close()

    async def __aexit__(self, exc_type, exc_val, exc_tb):
        await self.teardown_mid()
"#;

    let buggy_src = r#"
import asyncio

class ZzClientLeaky:
    def __init__(self):
        self._zz_sess: aiohttp.ClientSession | None = None
        self._zz_task: asyncio.Task | None = None

    async def connect(self):
        self._zz_sess = aiohttp.ClientSession()
        self._zz_task = asyncio.create_task(self._loop())

    async def _loop(self):
        await asyncio.sleep(1)

    async def teardown_mid(self):
        if self._zz_task is not None:
            self._zz_task.cancel()
            self._zz_task = None

    async def __aexit__(self, exc_type, exc_val, exc_tb):
        await self.teardown_mid()
"#;

    let r_off = scan_sources_with_options([("client.py", safe_src)], opts_off());
    assert!(
        r_off.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_zz_sess".to_string())
        }),
        "OFF should flag _zz_sess without tuple-unpacking + multi-hop closure"
    );

    let r_on = scan_sources_with_options([("client.py", safe_src)], opts_on());
    assert!(
        !r_on.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_zz_sess".to_string())
        }),
        "ON should track tuple-unpacking clear through 2-hop teardown chain: {:?}",
        r_on.findings
    );

    let r_bug = scan_sources_with_options([("client_leaky.py", buggy_src)], opts_on());
    assert!(
        r_bug.findings.iter().any(|f| {
            f.kind == FindingKind::AsymmetricCleanup && f.fields.contains(&"_zz_sess".to_string())
        }),
        "ON must STILL flag _zz_sess when teardown_mid omits _detach_and_close()"
    );
}

#[test]
fn filter8_py_teardown_drained_append_only_registry_is_not_a_raise_tear() {
    // Shape: spawn -> register in an append-only registry -> fail -> raise.
    // The registry only grows during the object's life and `__exit__` drains it,
    // so the append before `raise` is the same state the success path leaves.
    let mk_registry = |cls: &str, reg: &str, cur: &str| {
        format!(
            r#"
class {cls}:
    def __init__(self, t):
        self.t = t
        self.{cur} = None
        self.{reg} = []

    def _drop_current(self):
        if self.{cur} is not None:
            self.{cur}.terminate()
            self.{cur} = None

    def ensure(self, fn):
        if self.{cur} is None:
            self.{cur} = spawn(fn)
            self.{reg}.append(self.{cur})
            if not wait_ready(self.{cur}, self.t):
                self._drop_current()
                raise TimeoutError("not ready")

    def __exit__(self, a, b, c):
        self._drop_current()
        for p in self.{reg}:
            p.terminate()
        self.{reg}.clear()
"#
        )
    };

    // Negative A: same shape, but a normal method also removes entries
    // (pending-table semantics), so the append before `raise` IS a leaked entry.
    let pending_src = r#"
class QqPending:
    def __init__(self):
        self.qq_cur = None
        self.qq_pending = []

    def submit(self, req):
        if self.qq_cur is None:
            self.qq_cur = req
            self.qq_pending.append(req)
            if not validate(req):
                self.qq_cur = None
                raise ValueError("bad")

    def complete(self, req):
        self.qq_pending.remove(req)

    def __exit__(self, a, b, c):
        self.qq_pending.clear()
"#;

    // Negative B: append-only but never drained by teardown.
    let undrained_src = r#"
class WwUndrained:
    def __init__(self):
        self.ww_cur = None
        self.ww_reg = []

    def ensure(self, fn):
        if self.ww_cur is None:
            self.ww_cur = spawn(fn)
            self.ww_reg.append(self.ww_cur)
            if not wait_ready(self.ww_cur):
                self.ww_cur = None
                raise TimeoutError("not ready")

    def __exit__(self, a, b, c):
        self.ww_cur = None
"#;

    let torn = |r: &ilvm_scan::model::AstScanReport, field: &str| {
        r.findings.iter().any(|f| {
            f.kind == FindingKind::EarlyReturnStateTear && f.fields.contains(&field.to_string())
        })
    };

    // Alpha-invariance: two unrelated identifier spellings behave identically.
    for (cls, reg, cur) in [
        ("ExtractorSandbox", "all_processes", "process"),
        ("Kx9", "zz_q7", "yy_h2"),
    ] {
        let src = mk_registry(cls, reg, cur);
        let off = scan_sources_with_options([("sandbox.py", src.as_str())], opts_off());
        assert!(torn(&off, reg), "OFF should flag `{reg}` append before raise: {:?}", off.findings);
        let on = scan_sources_with_options([("sandbox.py", src.as_str())], opts_on());
        assert!(
            !torn(&on, reg),
            "ON should exempt teardown-drained append-only registry `{reg}`: {:?}",
            on.findings
        );
    }

    let on_pending = scan_sources_with_options([("pending.py", pending_src)], opts_on());
    assert!(
        torn(&on_pending, "qq_pending"),
        "ON must STILL flag a collection that normal methods remove from: {:?}",
        on_pending.findings
    );

    let on_undrained = scan_sources_with_options([("undrained.py", undrained_src)], opts_on());
    assert!(
        torn(&on_undrained, "ww_reg"),
        "ON must STILL flag an append-only collection that teardown never drains: {:?}",
        on_undrained.findings
    );
}
