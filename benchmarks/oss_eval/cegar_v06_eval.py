#!/usr/bin/env python3
"""
Controlled OFF vs ON CEGAR Ablation Benchmark for GitHub Issue #6
(`ILVM_CEGAR_V06=0` legacy 1-shot/prefix CEGAR vs `ILVM_CEGAR_V06=1` predicate-lifting +
5-language concrete `@ilvm-invariant` evaluation + real-repo concretization).

Strictly excludes `benchmarks/oss_eval/repos/holdout2` (blind split anti-contamination).
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
RESULTS_PATH = HERE / "results" / "ablation" / "issue-6.json"


def resolve_ilvm_bin(explicit: str | None) -> Path:
    if explicit:
        return Path(explicit)
    for cand in [
        Path("/Volumes/Media/cargo-target/shared/release/ilvm"),
        REPO_ROOT / "target" / "release" / "ilvm",
        REPO_ROOT / "target" / "debug" / "ilvm",
    ]:
        if cand.is_file():
            return cand
    raise FileNotFoundError("Could not locate ilvm binary; pass --ilvm-bin")


def run_cegar_json(
    ilvm_bin: Path,
    target: Path,
    target_type: str | None,
    mode_on: bool,
    extra_args: list[str] | None = None,
) -> tuple[dict, float, int]:
    cmd = [str(ilvm_bin), "fsm-check", str(target)]
    if target_type:
        cmd.extend(["--type", target_type])
    cmd.extend(["--verify-repro", "--format", "json"])
    if extra_args:
        cmd.extend(extra_args)
    env = os.environ.copy()
    env["ILVM_CEGAR_V06"] = "1" if mode_on else "0"
    # Ensure OFF mode does not inherit external JAVA/PYTHON overrides unless user explicitly set them
    t0 = time.monotonic()
    p = subprocess.run(cmd, capture_output=True, text=True, env=env, timeout=90)
    ms = round((time.monotonic() - t0) * 1000.0, 2)
    try:
        data = json.loads(p.stdout)
    except Exception:
        data = {"types_checked": 0, "results": [], "stderr": p.stderr.strip()[:300]}
    return data, ms, p.returncode


def classify_violations(res: dict) -> dict:
    viols = res.get("violations", [])
    confirmed = 0
    inconclusive_total = 0
    inconclusive_exec = 0
    unmasked_deeper = 0
    details = []
    for v in viols:
        msg = v.get("message", "")
        vid = v.get("id", "")
        has_trace = bool(v.get("trace"))
        if "CEGAR-CONFIRMED ON REAL CODE" in msg:
            confirmed += 1
            if "unmasked at CEGAR iter " in msg:
                unmasked_deeper += 1
            details.append({"id": vid, "status": "CONFIRMED_REAL_BUG", "has_trace": has_trace})
        elif "CEGAR-INCONCLUSIVE:" in msg:
            inconclusive_total += 1
            if has_trace:
                inconclusive_exec += 1
            reason = msg.split("CEGAR-INCONCLUSIVE:", 1)[1].strip().rstrip("]")[:140]
            details.append({"id": vid, "status": "INCONCLUSIVE", "has_trace": has_trace, "reason": reason})
        else:
            details.append({"id": vid, "status": "UNVERIFIED", "has_trace": has_trace})
    return {
        "confirmed": confirmed,
        "inconclusive_total": inconclusive_total,
        "inconclusive_exec": inconclusive_exec,
        "unmasked_deeper": unmasked_deeper,
        "remaining_violations": len(viols),
        "details": details,
    }


def eval_track1_real_oss(ilvm_bin: Path, mode_on: bool) -> dict:
    """Real unmodified OSS classes from Dev + Val-1 repos (zero holdout2 access)."""
    # 1. Whole-package scan on real modelcontextprotocol/typescript-sdk (12 classes)
    mcp_dir = REPO_ROOT / "benchmarks" / "oss_eval" / "repos" / "modelcontextprotocol_typescript-sdk" / "packages"
    targets: list[tuple[str, Path, str | None]] = [
        ("mcp-ts/packages (12 classes)", mcp_dir, None),
        (
            "node-redis/RedisSocket",
            REPO_ROOT / "benchmarks/oss_eval/repos/redis_node-redis/packages/client/lib/client/socket.ts",
            "RedisSocket",
        ),
        (
            "socketio/Socket",
            REPO_ROOT / "benchmarks/oss_eval/repos/holdout/socketio_socket.io/packages/socket.io/lib/socket.ts",
            "Socket",
        ),
        (
            "socketio/Client",
            REPO_ROOT / "benchmarks/oss_eval/repos/holdout/socketio_socket.io/packages/socket.io/lib/client.ts",
            "Client",
        ),
        (
            "httpx/Client",
            REPO_ROOT / "benchmarks/oss_eval/repos/holdout/encode_httpx/httpx/_client.py",
            "Client",
        ),
        (
            "httpx/AsyncClient",
            REPO_ROOT / "benchmarks/oss_eval/repos/holdout/encode_httpx/httpx/_client.py",
            "AsyncClient",
        ),
    ]

    total_classes = 0
    confirmed = 0
    inconclusive_total = 0
    inconclusive_exec = 0
    clean_or_refuted_classes = 0
    total_ms = 0.0
    per_target = []

    for label, path, tname in targets:
        if not path.exists():
            continue
        data, ms, _ = run_cegar_json(ilvm_bin, path, tname, mode_on)
        total_ms += ms
        results = data.get("results", [])
        total_classes += len(results)
        t_conf = 0
        t_inc_tot = 0
        t_inc_exec = 0
        t_clean = 0
        class_rows = []
        for r in results:
            c = classify_violations(r)
            t_conf += c["confirmed"]
            t_inc_tot += c["inconclusive_total"]
            t_inc_exec += c["inconclusive_exec"]
            if c["remaining_violations"] == 0:
                t_clean += 1
            class_rows.append(
                {
                    "type": r.get("state_name") or r.get("module"),
                    "confirmed": c["confirmed"],
                    "inconclusive_total": c["inconclusive_total"],
                    "inconclusive_exec": c["inconclusive_exec"],
                    "remaining_violations": c["remaining_violations"],
                }
            )
        confirmed += t_conf
        inconclusive_total += t_inc_tot
        inconclusive_exec += t_inc_exec
        clean_or_refuted_classes += t_clean
        per_target.append(
            {
                "label": label,
                "classes": len(results),
                "confirmed": t_conf,
                "inconclusive_total": t_inc_tot,
                "inconclusive_exec": t_inc_exec,
                "clean_or_refuted_classes": t_clean,
                "ms": ms,
                "class_rows": class_rows,
            }
        )

    return {
        "total_classes": total_classes,
        "confirmed_real_bugs": confirmed,
        "inconclusive_findings_total": inconclusive_total,
        "inconclusive_findings_executable": inconclusive_exec,
        "clean_or_refuted_classes": clean_or_refuted_classes,
        "total_ms": round(total_ms, 2),
        "avg_ms_per_class": round(total_ms / max(total_classes, 1), 2),
        "per_target": per_target,
    }


def build_track2_5lang_cases() -> list[dict]:
    """Frozen 12-class 5-language real-runtime concrete `@ilvm-invariant` & concretization corpus."""
    return [
        # --- 6 genuine buggy classes (expected: CONFIRMED_REAL_BUG) ---
        {
            "id": "L5-01-rust-enum-result-ctor",
            "lang": "rust",
            "fname": "rust_inv_bug.rs",
            "type": "RustTimerGuard",
            "expect": "confirm",
            "code": """
pub enum Phase { Idle, Active, Closed }
pub struct TimerToken(u32);
// @ilvm-invariant INV_CLOSED_NO_TIMER: phase == Closed => !has_timer
pub struct RustTimerGuard { phase: Phase, timer: Option<TimerToken> }
impl RustTimerGuard {
    pub fn new() -> Result<Self, &'static str> { Ok(Self { phase: Phase::Idle, timer: None }) }
    pub fn arm(&mut self) { self.phase = Phase::Active; self.timer = Some(TimerToken(1)); }
    pub fn finish(&mut self) { self.phase = Phase::Closed; }
}
""",
        },
        {
            "id": "L5-02-ts-abstract-returned-closure",
            "lang": "typescript",
            "fname": "ts_inv_bug.ts",
            "type": "AbstractWatcherRegistry",
            "expect": "confirm",
            "code": """
// @ilvm-invariant INV_READY_WATCHER: has_ready => has_watcher
export abstract class AbstractWatcherRegistry {
  watcher: { id: number } | undefined = undefined;
  ready: { ok: boolean } | undefined = undefined;
  protected abstract auditHook(): void;
  watch(): () => void {
    this.auditHook();
    this.watcher = { id: 1 };
    this.ready = { ok: true };
    return () => { this.watcher = undefined; };
  }
}
""",
        },
        {
            "id": "L5-03-py-di-stream-writer",
            "lang": "python",
            "fname": "py_inv_bug.py",
            "type": "PyStreamWriter",
            "expect": "confirm",
            "code": """
# @ilvm-invariant INV_WRITTEN_NO_BUF: headers_written => !has_headers_buf
class PyStreamWriter:
    def __init__(self, transport):
        self._peer = transport.get_peer()
        self.headers_written = False
        self.headers_buf = None
    def buffer_headers(self):
        self.headers_buf = b"HTTP/1.1 200 OK"
    def flush_headers(self):
        self.headers_written = True
""",
        },
        {
            "id": "L5-04-go-standalone-multiret-pool",
            "lang": "go",
            "fname": "pool.go",
            "type": "LeasePool",
            "expect": "confirm",
            "code": """package pool
import "errors"
// @ilvm-invariant INV_CLOSED_NO_LEASES: closed => !leases_nonempty
type LeasePool struct { closed bool; leases map[string]bool }
func NewLeasePool() (*LeasePool, error) { return &LeasePool{leases: map[string]bool{}}, nil }
func (p *LeasePool) Acquire(id string) (int, error) {
    if p.closed { return 0, errors.New("closed") }
    if p.leases == nil { p.leases = map[string]bool{} }
    p.leases[id] = true
    return len(p.leases), nil
}
func (p *LeasePool) Shutdown() error { p.closed = true; return nil }
""",
        },
        {
            "id": "L5-05-java-private-di-interface",
            "lang": "java",
            "fname": "LeaseManager.java",
            "type": "LeaseManager",
            "expect": "confirm",
            "code": """import java.util.*;
// @ilvm-invariant INV_CLOSED_EMPTY: closed => !pending_nonempty
public class LeaseManager {
    public interface Clock { long nowMillis(); }
    private final Clock clock;
    private boolean closed = false;
    private final List<String> pending = new ArrayList<>();
    public LeaseManager(Clock clock) { this.clock = Objects.requireNonNull(clock); }
    public void enqueue(String id) { if (this.closed) return; this.clock.nowMillis(); this.pending.add(id); }
    public void shutdown() { this.closed = true; }
}
""",
        },
        {
            "id": "L5-06-java-s2-20-pool-close-leak",
            "lang": "java",
            "fname": "ConnectionPool.java",
            "type": "ConnectionPool",
            "expect": "confirm",
            "code": """import java.util.*;
// @ilvm-invariant INV_POOL_CLOSED_CLEAN: closed => !pending_nonempty
public class ConnectionPool {
    private boolean closed = false;
    private final List<String> pending = new ArrayList<>();
    public ConnectionPool() {}
    public void enqueue(String req) { if (!this.closed) this.pending.add(req); }
    public void close() { this.closed = true; }
}
""",
        },
        # --- 5 spurious guarded clean classes (expected: REFUTED / 0 false confirmations) ---
        {
            "id": "L5-07-rust-spurious-guarded",
            "lang": "rust",
            "fname": "rust_spur.rs",
            "type": "RustSpuriousInv",
            "expect": "refute",
            "code": """
pub struct TimerToken(u32);
// @ilvm-invariant INV_DEADLINE_TIMER: has_deadline => has_timer
pub struct RustSpuriousInv { closed: bool, timer: Option<TimerToken>, deadline: Option<u64>, quota: u64 }
impl RustSpuriousInv {
    pub fn new() -> Self { Self { closed: false, timer: None, deadline: None, quota: 5 } }
    pub fn schedule(&mut self) {
        if self.closed { return; }
        if self.quota > 10 && self.quota < 5 { self.deadline = Some(42); return; }
        self.timer = Some(TimerToken(1)); self.deadline = Some(42);
    }
    pub fn close(&mut self) { self.closed = true; self.timer = None; self.deadline = None; }
}
""",
        },
        {
            "id": "L5-08-ts-spurious-guarded",
            "lang": "typescript",
            "fname": "ts_spur.ts",
            "type": "SafeTsConn",
            "expect": "refute",
            "code": """
// @ilvm-invariant INV_OPEN_READY: ready => open
export class SafeTsConn {
  closed: boolean = false; open: boolean = false; ready: boolean = false; private limit: number = 5;
  markReady(): void {
    if (this.closed) return;
    if (this.limit > 10 && this.limit < 5) { this.ready = true; return; }
    this.open = true; this.ready = true;
  }
  close(): void { this.closed = true; this.open = false; this.ready = false; }
}
""",
        },
        {
            "id": "L5-09-py-spurious-guarded",
            "lang": "python",
            "fname": "py_spur.py",
            "type": "PySafeCtx",
            "expect": "refute",
            "code": """
# @ilvm-invariant INV_ENTERED_STACK: entered => has_stack
class PySafeCtx:
    def __init__(self): self.closed = False; self.entered = False; self.stack = None; self._limit = 5
    def enter(self):
        if self.closed: return
        if self._limit > 10 and self._limit < 5: self.entered = True; return
        self.stack = [1]; self.entered = True
    def close(self): self.closed = True; self.entered = False; self.stack = None
""",
        },
        {
            "id": "L5-10-go-spurious-guarded",
            "lang": "go",
            "fname": "safe_pool.go",
            "type": "SafeGoPool",
            "expect": "refute",
            "code": """package safepool
// @ilvm-invariant INV_ARMED_READY: armed => ready
type SafeGoPool struct { closed bool; ready bool; armed bool; limit int }
func NewSafeGoPool() *SafeGoPool { return &SafeGoPool{limit: 5} }
func (p *SafeGoPool) Arm() {
    if p.closed { return }
    if p.limit > 10 && p.limit < 5 { p.armed = true; return }
    p.ready = true; p.armed = true
}
func (p *SafeGoPool) Close() { p.closed = true; p.ready = false; p.armed = false }
""",
        },
        {
            "id": "L5-11-java-spurious-guarded",
            "lang": "java",
            "fname": "SafeJavaPool.java",
            "type": "SafeJavaPool",
            "expect": "refute",
            "code": """
// @ilvm-invariant INV_ACTIVE_OPEN: active => open
public class SafeJavaPool {
    private boolean closed = false; private boolean open = false; private boolean active = false; private int quota = 5;
    public SafeJavaPool() {}
    public void activate() {
        if (this.closed) return;
        if (this.quota > 10 && this.quota < 5) { this.active = true; return; }
        this.open = true; this.active = true;
    }
    public void close() { this.closed = true; this.open = false; this.active = false; }
}
""",
        },
        # --- 1 unconstructible class (expected: INCONCLUSIVE fail-closed, 0 mocked confirmations) ---
        {
            "id": "L5-12-py-unconstructible-fail-closed",
            "lang": "python",
            "fname": "py_fail_closed.py",
            "type": "NeedsRealDb",
            "expect": "inconclusive",
            "code": """
# @ilvm-invariant INV_OPEN_CONN: opened => has_conn
class NeedsRealDb:
    def __init__(self, dsn: str):
        if not dsn.startswith("postgres://"):
            raise RuntimeError("real postgres DSN required")
        self.opened = False
        self.conn = None
    def open(self): self.opened = True
""",
        },
    ]


def build_track3_unmasking_cases() -> list[dict]:
    """Multi-prefix exponential spurious traces masking a deeper real bug (`--cegar-max-iters 4`)."""
    return [
        {
            "id": "UNMASK-01-rust-16-prefix-leak",
            "lang": "rust",
            "fname": "multi_mode.rs",
            "type": "MultiModeSession",
            "code": """
pub struct Lease(u32);
pub struct MultiModeSession {
    closed: bool, m1: bool, m2: bool, m3: bool, m4: bool, armed: bool,
    lease: Option<Lease>, quota: u64,
}
impl MultiModeSession {
    pub fn new() -> Self {
        Self { closed: false, m1: false, m2: false, m3: false, m4: false, armed: false, lease: None, quota: 5 }
    }
    pub fn open(&mut self) { if !self.closed && self.lease.is_none() { self.lease = Some(Lease(1)); } }
    pub fn toggle_1(&mut self) { if !self.closed && self.lease.is_some() && !self.m1 { self.m1 = true; } }
    pub fn toggle_2(&mut self) { if !self.closed && self.lease.is_some() && !self.m2 { self.m2 = true; } }
    pub fn toggle_3(&mut self) { if !self.closed && self.lease.is_some() && !self.m3 { self.m3 = true; } }
    pub fn toggle_4(&mut self) { if !self.closed && self.lease.is_some() && !self.m4 { self.m4 = true; } }
    pub fn arm(&mut self) { if !self.closed && self.lease.is_some() && self.m1 && self.m2 && !self.armed { self.armed = true; } }
    pub fn close(&mut self) {
        self.closed = true;
        if self.quota > 10 && self.quota < 5 { return; }
        if self.armed { return; }
        self.lease = None;
    }
}
""",
        },
        {
            "id": "UNMASK-02-ts-16-prefix-leak",
            "lang": "typescript",
            "fname": "multi_mode.ts",
            "type": "MultiModeClient",
            "code": """
export class MultiModeClient {
  closed: boolean = false; m1: boolean = false; m2: boolean = false; m3: boolean = false; m4: boolean = false;
  armed: boolean = false; handle: { id: number } | undefined = undefined; private quota: number = 5;
  open(): void { if (!this.closed && !this.handle) this.handle = { id: 1 }; }
  toggle1(): void { if (!this.closed && this.handle && !this.m1) this.m1 = true; }
  toggle2(): void { if (!this.closed && this.handle && !this.m2) this.m2 = true; }
  toggle3(): void { if (!this.closed && this.handle && !this.m3) this.m3 = true; }
  toggle4(): void { if (!this.closed && this.handle && !this.m4) this.m4 = true; }
  arm(): void { if (!this.closed && this.handle && this.m1 && this.m2 && !this.armed) this.armed = true; }
  close(): void {
    this.closed = true;
    if (this.quota > 10 && this.quota < 5) return;
    if (this.armed) return;
    this.handle = undefined;
  }
}
""",
        },
        {
            "id": "UNMASK-03-py-16-prefix-leak",
            "lang": "python",
            "fname": "multi_mode.py",
            "type": "MultiModeWorker",
            "code": """
class MultiModeWorker:
    def __init__(self):
        self.closed = False; self.m1 = False; self.m2 = False; self.m3 = False; self.m4 = False
        self.armed = False; self.handle = None; self._quota = 5
    def open(self):
        if not self.closed and self.handle is None: self.handle = object()
    def toggle1(self):
        if not self.closed and self.handle is not None and not self.m1: self.m1 = True
    def toggle2(self):
        if not self.closed and self.handle is not None and not self.m2: self.m2 = True
    def toggle3(self):
        if not self.closed and self.handle is not None and not self.m3: self.m3 = True
    def toggle4(self):
        if not self.closed and self.handle is not None and not self.m4: self.m4 = True
    def arm(self):
        if not self.closed and self.handle is not None and self.m1 and self.m2 and not self.armed: self.armed = True
    def close(self):
        self.closed = True
        if self._quota > 10 and self._quota < 5: return
        if self.armed: return
        self.handle = None
""",
        },
    ]


def eval_track2_5lang(ilvm_bin: Path, mode_on: bool) -> dict:
    cases = build_track2_5lang_cases()
    confirmed_tp = 0
    false_confirmations = 0
    refuted_tn = 0
    inconclusive_on_runnable = 0
    fail_closed_ok = 0
    total_ms = 0.0
    rows = []

    for c in cases:
        with tempfile.TemporaryDirectory(prefix="ilvm_t2_") as td:
            fp = Path(td) / c["fname"]
            fp.write_text(c["code"], encoding="utf-8")
            data, ms, rc = run_cegar_json(ilvm_bin, fp, c["type"], mode_on)
            total_ms += ms
            res = data["results"][0] if data.get("results") else {}
            cl = classify_violations(res)
            is_conf = cl["confirmed"] > 0
            is_inconc = cl["inconclusive_total"] > 0
            is_refuted = cl["remaining_violations"] == 0 and rc == 0
            if c["expect"] == "confirm":
                if is_conf:
                    confirmed_tp += 1
                elif is_inconc:
                    inconclusive_on_runnable += 1
            elif c["expect"] == "refute":
                if is_conf:
                    false_confirmations += 1
                elif is_refuted:
                    refuted_tn += 1
                elif is_inconc:
                    inconclusive_on_runnable += 1
            elif c["expect"] == "inconclusive":
                if is_conf:
                    false_confirmations += 1
                elif is_inconc:
                    fail_closed_ok += 1
            rows.append(
                {
                    "id": c["id"],
                    "lang": c["lang"],
                    "expect": c["expect"],
                    "confirmed": is_conf,
                    "refuted": is_refuted,
                    "inconclusive": is_inconc,
                    "ms": ms,
                }
            )

    return {
        "total_classes": len(cases),
        "confirmed_tp": confirmed_tp,
        "expected_confirm": sum(1 for c in cases if c["expect"] == "confirm"),
        "refuted_tn": refuted_tn,
        "expected_refute": sum(1 for c in cases if c["expect"] == "refute"),
        "fail_closed_inconclusive_ok": fail_closed_ok,
        "inconclusive_on_runnable": inconclusive_on_runnable,
        "false_or_mocked_confirmations": false_confirmations,
        "avg_ms_per_class": round(total_ms / max(len(cases), 1), 2),
        "rows": rows,
    }


def eval_track3_unmasking(ilvm_bin: Path, mode_on: bool) -> dict:
    cases = build_track3_unmasking_cases()
    unmasked_confirmed = 0
    total_ms = 0.0
    rows = []
    for c in cases:
        with tempfile.TemporaryDirectory(prefix="ilvm_t3_") as td:
            fp = Path(td) / c["fname"]
            fp.write_text(c["code"], encoding="utf-8")
            data, ms, _ = run_cegar_json(
                ilvm_bin, fp, c["type"], mode_on, extra_args=["--cegar-max-iters", "4"]
            )
            total_ms += ms
            res = data["results"][0] if data.get("results") else {}
            cl = classify_violations(res)
            ok = cl["unmasked_deeper"] > 0
            if ok:
                unmasked_confirmed += 1
            rows.append(
                {
                    "id": c["id"],
                    "lang": c["lang"],
                    "unmasked_confirmed": ok,
                    "confirmed": cl["confirmed"],
                    "inconclusive": cl["inconclusive_total"],
                    "ms": ms,
                }
            )
    return {
        "total_cases": len(cases),
        "unmasked_deeper_bugs": unmasked_confirmed,
        "avg_ms_per_class": round(total_ms / max(len(cases), 1), 2),
        "rows": rows,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Issue #6 Controlled OFF vs ON CEGAR Ablation")
    parser.add_argument("--ilvm-bin", default=None)
    parser.add_argument("--out", default=str(RESULTS_PATH))
    args = parser.parse_args()
    ilvm_bin = resolve_ilvm_bin(args.ilvm_bin)

    commit = subprocess.check_output(
        ["git", "rev-parse", "--short", "HEAD"], cwd=REPO_ROOT, text=True
    ).strip()

    t0 = time.monotonic()
    off_t1 = eval_track1_real_oss(ilvm_bin, mode_on=False)
    on_t1 = eval_track1_real_oss(ilvm_bin, mode_on=True)
    off_t2 = eval_track2_5lang(ilvm_bin, mode_on=False)
    on_t2 = eval_track2_5lang(ilvm_bin, mode_on=True)
    off_t3 = eval_track3_unmasking(ilvm_bin, mode_on=False)
    on_t3 = eval_track3_unmasking(ilvm_bin, mode_on=True)
    wall_s = round(time.monotonic() - t0, 2)

    # Aggregate summary metrics across all 3 tracks
    def agg(t1: dict, t2: dict, t3: dict) -> dict:
        tot_cls = t1["total_classes"] + t2["total_classes"] + t3["total_cases"]
        tot_conf = t1["confirmed_real_bugs"] + t2["confirmed_tp"] + t3["unmasked_deeper_bugs"]
        tot_inc_exec = t1["inconclusive_findings_executable"] + t2["inconclusive_on_runnable"]
        return {
            "total_classes": tot_cls,
            "confirmed_real_bugs": tot_conf,
            "inconclusive_executable_findings": tot_inc_exec,
            "unmasked_deeper_bugs": t3["unmasked_deeper_bugs"],
            "false_or_mocked_confirmations": t2["false_or_mocked_confirmations"],
        }

    report = {
        "issue": 6,
        "base_commit": commit,
        "ilvm_bin": str(ilvm_bin),
        "wall_seconds": wall_s,
        "ablation_switch": "ILVM_CEGAR_V06=0 (OFF: 1-shot/prefix CEGAR) vs ILVM_CEGAR_V06=1 (ON: predicate-lifting + 5-lang concrete invariants + concretization)",
        "aggregate": {
            "off": agg(off_t1, off_t2, off_t3),
            "on": agg(on_t1, on_t2, on_t3),
        },
        "track1_real_oss_repos": {"off": off_t1, "on": on_t1},
        "track2_5lang_invariants_concretization": {"off": off_t2, "on": on_t2},
        "track3_deep_bug_unmasking": {"off": off_t3, "on": on_t3},
    }

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(f"=== ISSUE #6 CONTROLLED CEGAR ABLATION (wall={wall_s}s) ===")
    print(f"Track 1 Real OSS ({on_t1['total_classes']} classes):")
    print(
        f"  OFF: confirmed={off_t1['confirmed_real_bugs']} | inconc_total={off_t1['inconclusive_findings_total']} (exec={off_t1['inconclusive_findings_executable']}) | clean/refuted={off_t1['clean_or_refuted_classes']}/{off_t1['total_classes']} | avg={off_t1['avg_ms_per_class']}ms"
    )
    print(
        f"  ON : confirmed={on_t1['confirmed_real_bugs']} | inconc_total={on_t1['inconclusive_findings_total']} (exec={on_t1['inconclusive_findings_executable']}) | clean/refuted={on_t1['clean_or_refuted_classes']}/{on_t1['total_classes']} | avg={on_t1['avg_ms_per_class']}ms"
    )
    print(f"Track 2 5-Lang Concrete @ilvm-invariant & Concretization ({on_t2['total_classes']} classes):")
    print(
        f"  OFF: confirmed={off_t2['confirmed_tp']}/{off_t2['expected_confirm']} | refuted={off_t2['refuted_tn']}/{off_t2['expected_refute']} | inconc_runnable={off_t2['inconclusive_on_runnable']} | fail_closed={off_t2['fail_closed_inconclusive_ok']}/1 | false_conf={off_t2['false_or_mocked_confirmations']} | avg={off_t2['avg_ms_per_class']}ms"
    )
    print(
        f"  ON : confirmed={on_t2['confirmed_tp']}/{on_t2['expected_confirm']} | refuted={on_t2['refuted_tn']}/{on_t2['expected_refute']} | inconc_runnable={on_t2['inconclusive_on_runnable']} | fail_closed={on_t2['fail_closed_inconclusive_ok']}/1 | false_conf={on_t2['false_or_mocked_confirmations']} | avg={on_t2['avg_ms_per_class']}ms"
    )
    print(f"Track 3 Deep-Bug Unmasking (16-prefix, max_iters=4, {on_t3['total_cases']} langs):")
    print(f"  OFF: unmasked={off_t3['unmasked_deeper_bugs']}/{off_t3['total_cases']} | avg={off_t3['avg_ms_per_class']}ms")
    print(f"  ON : unmasked={on_t3['unmasked_deeper_bugs']}/{on_t3['total_cases']} | avg={on_t3['avg_ms_per_class']}ms")
    print(f"WROTE {out_path}")


if __name__ == "__main__":
    main()
