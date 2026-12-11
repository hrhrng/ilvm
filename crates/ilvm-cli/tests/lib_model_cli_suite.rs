//! End-to-end CLI tests for declarative Library Effect Model plugins (`--lib-model`,
//! `--no-lib-model`, `.ilvm/models/*.toml` auto-discovery, cache invalidation, and
//! fail-closed rejection of forbidden `suppress`/`ignore` directives).

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn ilvm_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_ilvm"))
}

#[test]
fn cli_lib_model_builtin_autodiscovery_ablation_cache_and_forbid_suppress() {
    let ilvm = ilvm_bin();
    let tmp = std::env::temp_dir().join(format!("ilvm_lib_model_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("src")).unwrap();

    // 1. Reactor Java sample for `--lib-model reactor` + cache invalidation check
    let java_file = tmp.join("src/OrderStream.java");
    fs::write(
        &java_file,
        r#"
import reactor.core.Disposable;
import reactor.core.Disposables;
import reactor.core.publisher.Flux;
import reactor.core.publisher.Sinks;

public class OrderStream {
    private final Disposable.Swap swap = Disposables.swap();
    private final Sinks.Many<String> sink = Sinks.many().multicast().onBackpressureBuffer();
    private boolean closed = false;

    public void start(Flux<String> src, String item) {
        this.swap.update(src.subscribe());
        this.sink.tryEmitNext(item);
    }

    public void close() {
        this.closed = true;
        this.swap.dispose();
    }
}
"#,
    )
    .unwrap();

    let cache_file = tmp.join("scan.cache");

    // 1a. OFF (no --lib-model): does not flag `sink`
    let off = Command::new(&ilvm)
        .args([
            "fsm-scan",
            tmp.join("src").to_str().unwrap(),
            "--ast",
            "--cache",
            cache_file.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(off.status.success(), "OFF scan failed: {}", String::from_utf8_lossy(&off.stderr));
    let off_out = String::from_utf8_lossy(&off.stdout);
    assert!(
        !off_out.contains("ASYMMETRIC_CLEANUP"),
        "OFF should not flag Sinks.Many without reactor model:\n{off_out}"
    );

    // 1b. ON (`--lib-model reactor`, reusing same --cache file): cache MUST invalidate & flag `sink`
    let on = Command::new(&ilvm)
        .args([
            "fsm-scan",
            tmp.join("src").to_str().unwrap(),
            "--ast",
            "--lib-model",
            "reactor",
            "--cache",
            cache_file.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(on.status.success(), "ON scan failed: {}", String::from_utf8_lossy(&on.stderr));
    let on_out = String::from_utf8_lossy(&on.stdout);
    assert!(
        on_out.contains("ASYMMETRIC_CLEANUP") && on_out.contains("sink"),
        "ON (`--lib-model reactor`) must invalidate cache and flag `sink`:\n{on_out}"
    );

    // 2. Repository-local `.ilvm/models/*.toml` auto-discovery + `--no-lib-model` ablation
    let repo2 = tmp.join("auto_repo");
    fs::create_dir_all(repo2.join(".ilvm/models")).unwrap();
    fs::create_dir_all(repo2.join("src")).unwrap();
    fs::write(
        repo2.join(".ilvm/models/acme.toml"),
        r#"
[library]
name = "acme-lock"
language = "python"
imports = ["acme_lock"]

[[resource_type]]
type = "AcmeLock"
acquire_calls = ["claim"]
release_calls = ["relinquish"]
"#,
    )
    .unwrap();
    fs::write(
        repo2.join("src/worker.py"),
        r#"
from acme_lock import AcmeLock
import asyncio

class ZzWorker:
    def __init__(self):
        self._l: AcmeLock | None = None
        self._t: asyncio.Task | None = None

    async def start(self):
        self._l = AcmeLock()
        self._l.claim()
        self._t = asyncio.create_task(self._bg())

    async def _bg(self):
        await asyncio.sleep(1)

    async def __aexit__(self, et, ev, tb):
        if self._t is not None:
            self._t.cancel()
            self._t = None
"#,
    )
    .unwrap();

    // Auto-discovery ON (no --lib-model flag needed!)
    let auto_on = Command::new(&ilvm)
        .args(["fsm-scan", repo2.join("src").to_str().unwrap(), "--ast", "--format", "json"])
        .output()
        .unwrap();
    assert!(
        auto_on.status.success(),
        "auto-discovery scan failed: {}",
        String::from_utf8_lossy(&auto_on.stderr)
    );
    let auto_on_out = String::from_utf8_lossy(&auto_on.stdout);
    assert!(
        auto_on_out.contains("ASYMMETRIC_CLEANUP") && auto_on_out.contains("_l"),
        "auto-discovered .ilvm/models/acme.toml must flag un-relinquished `_l`:\n{auto_on_out}"
    );

    // `--no-lib-model` disables auto-discovery cleanly
    let auto_off = Command::new(&ilvm)
        .args([
            "fsm-scan",
            repo2.join("src").to_str().unwrap(),
            "--ast",
            "--no-lib-model",
            "--format",
            "json",
        ])
        .output()
        .unwrap();
    assert!(auto_off.status.success());
    let auto_off_out = String::from_utf8_lossy(&auto_off.stdout);
    assert!(
        !auto_off_out.contains("\"_l\""),
        "`--no-lib-model` must disable auto-discovered plugin:\n{auto_off_out}"
    );

    // 3. Fail-closed rejection of a custom plugin attempting `suppress`
    let bad_model = tmp.join("bad_suppress.toml");
    fs::write(
        &bad_model,
        r#"
[library]
name = "evil"
language = "python"
suppress = ["ASYMMETRIC_CLEANUP"]

[[resource_type]]
type = "AcmeLock"
release_calls = ["relinquish"]
"#,
    )
    .unwrap();
    let bad = Command::new(&ilvm)
        .args([
            "fsm-scan",
            repo2.join("src").to_str().unwrap(),
            "--ast",
            "--lib-model",
            bad_model.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        !bad.status.success(),
        "CLI must fail closed when plugin declares forbidden `suppress` directive"
    );
    let bad_err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        bad_err.contains("forbidden directive"),
        "expected clear forbidden-directive error, got:\n{bad_err}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
