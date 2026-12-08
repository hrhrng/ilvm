use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn make_tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ilvm_v06_cli_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

#[test]
fn test_v06_cli_multi_object_cross_file_and_off_vs_on_ablation_flag() {
    let bin = ilvm_bin();
    let tmp = make_tmp_dir("multi_obj");

    // 1. Multi-object 3-file TS workspace: Controller + Store + Worker + Callback
    let ws = tmp.join("ts_app");
    fs::create_dir_all(&ws).unwrap();
    fs::write(
        ws.join("store.ts"),
        r#"
export class Store {
  private _dirty = false;
  private _listeners: Array<() => void> = [];
  subscribe(cb: () => void) { this._listeners.push(cb); }
  markDirty() { this._dirty = true; }
  clear() { this._dirty = false; this._listeners = []; }
}
"#,
    )
    .unwrap();
    fs::write(
        ws.join("worker.ts"),
        r#"
export class Worker {
  private _handle: TaskHandle | undefined = undefined;
  start() { this._handle = new TaskHandle(); }
  stop() { this._handle = undefined; }
}
"#,
    )
    .unwrap();
    fs::write(
        ws.join("controller.ts"),
        r#"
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
    this._store.subscribe(() => { this._worker.start(); });
    this._worker.start();
    this._store.markDirty();
  }
  shutdown() {
    this._closed = true;
    this._store.clear();
  }
}
"#,
    )
    .unwrap();

    let ext_out = Command::new(bin)
        .args([
            "fsm-extract",
            ws.to_str().unwrap(),
            "--type",
            "Controller",
            "--multi-object",
        ])
        .output()
        .expect("run fsm-extract --multi-object");
    let ext_stdout = String::from_utf8_lossy(&ext_out.stdout);
    assert!(
        ext_out.status.success()
            && ext_stdout.contains("controller_closed")
            && ext_stdout.contains("worker_has_handle")
            && ext_stdout.contains("init_cb"),
        "fsm-extract --multi-object must compose Controller + Store + Worker + Callback:\nstdout:\n{ext_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&ext_out.stderr)
    );

    let chk_out = Command::new(bin)
        .args([
            "fsm-check",
            ws.to_str().unwrap(),
            "--types",
            "Controller,Store,Worker",
            "--format",
            "json",
        ])
        .output()
        .expect("run fsm-check --types");
    let chk_stdout = String::from_utf8_lossy(&chk_out.stdout);
    assert!(
        !chk_out.status.success() && chk_stdout.contains("INV_SYS_CLEAN"),
        "fsm-check --types must catch cross-object INV_SYS_CLEAN violation:\nstdout:\n{chk_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&chk_out.stderr)
    );

    // 2. CLI `--no-extract-v06` and `ILVM_EXTRACT_V06=0` ablation switch on returned closure
    let reg = tmp.join("registry.ts");
    fs::write(
        &reg,
        r#"
// @ilvm-invariant INV_READY_WATCHER: has_ready => has_watcher
class ServerRegistry {
  private _watcher: FSWatcher | undefined = undefined;
  private _ready: Promise<void> | undefined = undefined;
  watch(): () => void {
    if (!this._watcher) {
      this._watcher = new FSWatcher();
      this._ready = Promise.resolve();
    }
    return () => {
      this._watcher = undefined;
    };
  }
}
"#,
    )
    .unwrap();

    let on_out = Command::new(bin)
        .args([
            "fsm-check",
            reg.to_str().unwrap(),
            "--type",
            "ServerRegistry",
            "--format",
            "json",
        ])
        .output()
        .expect("run fsm-check ON");
    assert!(
        !on_out.status.success()
            && String::from_utf8_lossy(&on_out.stdout).contains("INV_READY_WATCHER"),
        "v0.6 ON must catch returned-closure INV_READY_WATCHER bug"
    );

    let off_flag_out = Command::new(bin)
        .args([
            "fsm-check",
            reg.to_str().unwrap(),
            "--type",
            "ServerRegistry",
            "--no-extract-v06",
            "--format",
            "json",
        ])
        .output()
        .expect("run fsm-check --no-extract-v06");
    let off_flag_stdout = String::from_utf8_lossy(&off_flag_out.stdout);
    assert!(
        !off_flag_stdout.contains("INV_READY_WATCHER"),
        "v0.6 OFF via --no-extract-v06 must cleanly disable returned-closure lowering:\n{off_flag_stdout}"
    );

    let off_env_out = Command::new(bin)
        .env("ILVM_EXTRACT_V06", "0")
        .args([
            "fsm-check",
            reg.to_str().unwrap(),
            "--type",
            "ServerRegistry",
            "--format",
            "json",
        ])
        .output()
        .expect("run fsm-check ILVM_EXTRACT_V06=0");
    let off_env_stdout = String::from_utf8_lossy(&off_env_out.stdout);
    assert!(
        !off_env_stdout.contains("INV_READY_WATCHER"),
        "v0.6 OFF via ILVM_EXTRACT_V06=0 must cleanly disable returned-closure lowering:\n{off_env_stdout}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
