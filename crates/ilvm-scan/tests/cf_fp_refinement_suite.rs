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
