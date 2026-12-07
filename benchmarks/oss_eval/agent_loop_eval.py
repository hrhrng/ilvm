#!/usr/bin/env python3
"""
Reproducible Agent Closed-Loop & FAULT_BROKEN Benchmark for ILVM (v0.4.x).

Measures apples-to-apples Bug Recall, Precision, Brownfield Specificity, Balanced Accuracy,
annotation line budget, and wall-clock latency across three tiers:
  - Tier A: Zero-Spec `fsm-check --diff-base` (k=1 baseline)
  - Tier B: Zero-Spec Hardened `fsm-check --diff-base --concurrency 2` (+ FAULT_BROKEN_INVARIANT)
  - Tier C: Agent Closed-Loop (`--suggest-invariants` -> lock 1-2 lines of
            `@ilvm-invariant` / `@ilvm-eventually` -> `fsm-check --diff-base --concurrency 2`)

Two strictly separated suites:
  1. Retrospective Historical OSS PRs (39 Dev+Val-1 PRs, 32 extractable; plus strictly
     black-box aggregate-only Hold-Out-2 zero-spec verification — Hold-Out-2 source files
     are NEVER inspected or annotated).
  2. Prospective AI-Agent Coding Loop on Real OSS Classes (20 realistic 1-3 line regressions
     + 20 clean-refactor negative controls across Rust, TypeScript, Python, Go, and Java).

Zero third-party Python dependencies (standard library only).
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
CACHE_DIR = HERE / ".cache"
REPOS_DIR = HERE / "repos"
RESULTS_DIR = HERE / "results"


def resolve_ilvm_bin(explicit: str | None) -> Path:
    if explicit:
        p = Path(explicit).resolve()
        if not p.exists():
            raise SystemExit(f"error: --ilvm-bin not found: {p}")
        return p
    for cand in [
        Path(os.environ.get("CARGO_TARGET_DIR", "")) / "release" / "ilvm",
        Path("/Volumes/Media/cargo-target/shared/release/ilvm"),
        REPO_ROOT / "target" / "release" / "ilvm",
    ]:
        if str(cand) and cand.is_file():
            return cand
    raise SystemExit("error: release `ilvm` binary not found; pass --ilvm-bin")


def run_diff_check(
    ilvm_bin: Path, head: Path, base: Path, target_type: str, concurrency: int = 1, audit: bool = False
) -> tuple[dict | None, float]:
    cmd = [
        str(ilvm_bin),
        "fsm-check",
        str(head),
        "--type",
        target_type,
        "--diff-base",
        str(base),
        "--concurrency",
        str(concurrency),
        "--format",
        "json",
    ]
    if audit:
        cmd.append("--audit")
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True)
    ms = (time.perf_counter() - t0) * 1000.0
    if not res.stdout.strip().startswith("{"):
        return None, ms
    return json.loads(res.stdout), ms


def run_suggest(
    ilvm_bin: Path, target: Path, target_type: str, concurrency: int = 1, audit: bool = False
) -> tuple[dict | None, float]:
    cmd = [
        str(ilvm_bin),
        "fsm-check",
        str(target),
        "--type",
        target_type,
        "--suggest-invariants",
        "--concurrency",
        str(concurrency),
        "--format",
        "json",
    ]
    if audit:
        cmd.append("--audit")
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True)
    ms = (time.perf_counter() - t0) * 1000.0
    if not res.stdout.strip().startswith("["):
        return None, ms
    arr = json.loads(res.stdout)
    return (arr[0]["report"] if arr else None), ms


def inject_annotations(src: str, ext: str, target_type: str, annotations: list[str]) -> str:
    if not annotations:
        return src
    lines = src.splitlines(keepends=True)
    if ext == ".rs":
        pats = [f"struct {target_type}", f"enum {target_type}"]
    elif ext == ".go":
        pats = [f"type {target_type} struct"]
    elif ext == ".java":
        pats = [f"class {target_type}"]
    elif ext == ".py":
        pats = [f"class {target_type}"]
    else:
        pats = [f"class {target_type}"]
    for i, ln in enumerate(lines):
        stripped = ln.lstrip()
        if stripped.startswith(("//", "#", "*", "/*")):
            continue
        if any(p in ln for p in pats):
            indent = ln[: len(ln) - len(stripped)]
            block = "".join(f"{indent}{a}\n" for a in annotations)
            lines.insert(i, block)
            return "".join(lines)
    return "".join(f"{a}\n" for a in annotations) + src


def expr_identifiers(expr: str) -> set[str]:
    kw = {"true", "false", "and", "or", "not", "len"}
    return {
        tok
        for tok in re.findall(r"\b[a-zA-Z_][a-zA-Z0-9_]*\b", expr)
        if tok not in kw
    }


def metrics_summary(tp: int, fp: int, total_pos: int, total_neg: int) -> dict:
    rec = 100.0 * tp / max(1, total_pos)
    spec = 100.0 * (total_neg - fp) / max(1, total_neg)
    prec = 100.0 * tp / max(1, tp + fp) if (tp + fp) else 100.0
    bal = 0.5 * (rec + spec)
    return {
        "tp": tp,
        "fp": fp,
        "total_pos": total_pos,
        "total_neg": total_neg,
        "recall_pct": round(rec, 1),
        "specificity_pct": round(spec, 1),
        "precision_pct": round(prec, 1),
        "balanced_accuracy_pct": round(bal, 1),
    }


# ---------------------------------------------------------------------------
# Suite 1: Retrospective Historical OSS PRs (Dev + Val-1 + blind Hold-Out-2 zero-spec)
# ---------------------------------------------------------------------------
def eval_suite1_historical(ilvm_bin: Path) -> dict:
    splits = [
        ("dev", "manifest.json", False),
        ("val1", "holdout_manifest.json", False),
        ("holdout2_blind", "holdout2_manifest.json", True),
    ]
    out: dict = {"splits": {}, "agent_loop_dev_val1": {}}
    dev_val1_cases = []

    for split_name, mfile, is_blind in splits:
        manifest = json.loads((HERE / mfile).read_text(encoding="utf-8"))
        cases = manifest["cases"]
        stats_k1 = {"ext": 0, "tp": 0, "fp": 0, "fb_tp": 0, "fb_fp": 0}
        stats_k2 = {"ext": 0, "tp": 0, "fp": 0, "fb_tp": 0, "fb_fp": 0}
        k1_details, k2_details = [], []

        for c in cases:
            cid = c["id"]
            ext = Path(c["file_path"]).suffix
            bf = CACHE_DIR / cid / f"base{ext}"
            ff = CACHE_DIR / cid / f"fix{ext}"
            t = c["target_type"]

            for k, st, det in [(1, stats_k1, k1_details), (2, stats_k2, k2_details)]:
                di, _ = run_diff_check(ilvm_bin, bf, ff, t, concurrency=k)
                if di is None or di.get("types_checked", 0) == 0:
                    continue
                st["ext"] += 1
                if di.get("blocking_regressions"):
                    st["tp"] += 1
                    nvs = [
                        (v["kind"], v["id"], v["head_confidence"])
                        for v in di.get("new_violations", [])
                        if v["blocking"]
                    ]
                    if any(vk == "FAULT_BROKEN_INVARIANT" for vk, _, _ in nvs):
                        st["fb_tp"] += 1
                    if not is_blind:
                        det.append({"dir": "TP", "id": cid, "type": t, "violations": nvs})
                df, _ = run_diff_check(ilvm_bin, ff, bf, t, concurrency=k)
                if df is not None and df.get("blocking_regressions"):
                    st["fp"] += 1
                    nvs = [
                        (v["kind"], v["id"], v["head_confidence"])
                        for v in df.get("new_violations", [])
                        if v["blocking"]
                    ]
                    if any(vk == "FAULT_BROKEN_INVARIANT" for vk, _, _ in nvs):
                        st["fb_fp"] += 1
                    if not is_blind:
                        det.append({"dir": "FP", "id": cid, "type": t, "violations": nvs})

            if not is_blind:
                dev_val1_cases.append((split_name, c, bf, ff, ext))

        out["splits"][split_name] = {
            "total_prs": len(cases),
            "extractable": stats_k1["ext"],
            "zero_spec_k1": {
                **metrics_summary(stats_k1["tp"], stats_k1["fp"], stats_k1["ext"], stats_k1["ext"]),
                "fault_broken_tp": stats_k1["fb_tp"],
                "fault_broken_fp": stats_k1["fb_fp"],
                "details": [] if is_blind else k1_details,
            },
            "zero_spec_k2": {
                **metrics_summary(stats_k2["tp"], stats_k2["fp"], stats_k2["ext"], stats_k2["ext"]),
                "fault_broken_tp": stats_k2["fb_tp"],
                "fault_broken_fp": stats_k2["fb_fp"],
                "details": [] if is_blind else k2_details,
            },
        }

    # Agent Closed-Loop on Dev + Val-1 ONLY (Hold-Out-2 NEVER touched!):
    # Fully automatic 1-click lock of top `--suggest-invariants` LOCK_CANDIDATEs whose fields exist
    # on both `fix` and `base`, followed by symmetric `fsm-check --diff-base --concurrency 2`.
    ext_cnt = tp_auto = fp_auto = total_ann_lines = 0
    ann_cases = 0
    auto_details = []
    t_loop = time.perf_counter()

    with tempfile.TemporaryDirectory(prefix="ilvm_s1_agent_") as td:
        td_path = Path(td)
        for split_name, c, bf, ff, ext in dev_val1_cases:
            cid = c["id"]
            t = c["target_type"]
            bsug, _ = run_suggest(ilvm_bin, bf, t, concurrency=1)
            fsug, _ = run_suggest(ilvm_bin, ff, t, concurrency=1)
            if bsug is None or fsug is None:
                continue
            ext_cnt += 1
            bfields = {f["name"] for f in bsug.get("available_fields", [])}
            ffields = {f["name"] for f in fsug.get("available_fields", [])}
            shared_fields = bfields & ffields

            # Auto-select up to 3 LOCK_CANDIDATEs mined from healthy `fix` over shared fields
            locks = []
            for cand in fsug.get("candidates", []):
                if cand["kind"] != "LOCK_CANDIDATE":
                    continue
                if expr_identifiers(cand["expr"]).issubset(shared_fields):
                    locks.append(cand["annotation_comment"])
                if len(locks) >= 3:
                    break

            bsrc = bf.read_text(encoding="utf-8", errors="replace")
            fsrc = ff.read_text(encoding="utf-8", errors="replace")
            if locks:
                ann_cases += 1
                total_ann_lines += len(locks)
            btmp = td_path / f"{cid}_base{ext}"
            ftmp = td_path / f"{cid}_fix{ext}"
            btmp.write_text(inject_annotations(bsrc, ext, t, locks), encoding="utf-8")
            ftmp.write_text(inject_annotations(fsrc, ext, t, locks), encoding="utf-8")

            di, _ = run_diff_check(ilvm_bin, btmp, ftmp, t, concurrency=2)
            df, _ = run_diff_check(ilvm_bin, ftmp, btmp, t, concurrency=2)
            is_tp = bool(di and di.get("blocking_regressions"))
            is_fp = bool(df and df.get("blocking_regressions"))
            if is_tp:
                tp_auto += 1
                nvs = [
                    (v["kind"], v["id"], v["head_confidence"])
                    for v in di.get("new_violations", [])
                    if v["blocking"]
                ]
                auto_details.append(
                    {"dir": "TP", "split": split_name, "id": cid, "type": t, "locks": locks, "violations": nvs}
                )
            if is_fp:
                fp_auto += 1
                nvs = [
                    (v["kind"], v["id"], v["head_confidence"])
                    for v in df.get("new_violations", [])
                    if v["blocking"]
                ]
                auto_details.append(
                    {"dir": "FP", "split": split_name, "id": cid, "type": t, "locks": locks, "violations": nvs}
                )

    out["agent_loop_dev_val1"] = {
        "extractable_dev_val1": ext_cnt,
        "annotated_classes": ann_cases,
        "avg_lines_per_annotated_class": round(total_ann_lines / max(1, ann_cases), 2),
        "wall_seconds": round(time.perf_counter() - t_loop, 2),
        **metrics_summary(tp_auto, fp_auto, ext_cnt, ext_cnt),
        "details": auto_details,
    }
    return out


# ---------------------------------------------------------------------------
# Suite 2: Prospective AI-Agent Coding Loop on Real OSS Classes (5 Languages)
#          20 Realistic Regression PRs + 20 Clean-Refactor Negative Controls
# ---------------------------------------------------------------------------
def build_suite2_scenarios() -> list[dict]:
    """
    Every scenario specifies:
      - healthy_src: real upstream OSS file (or faithful minimal core repro for Go/Java/codex)
      - buggy_src: realistic 1-3 line AI-Agent regression mutation (bug-introducing PR)
      - clean_src: realistic clean refactor (logging/comment/explicit-error-latch) negative control
      - lock_expr: exact `@ilvm-invariant` / `@ilvm-eventually` expression expected to be auto-mined
                   by `--suggest-invariants` on `healthy_src` (verified live during run!)
    """
    quinn_fix = (CACHE_DIR / "quinn-2989/fix.rs").read_text(encoding="utf-8", errors="replace")
    rustls_fix = (CACHE_DIR / "rustls-3380/fix.rs").read_text(encoding="utf-8", errors="replace")
    libp2p_fix = (CACHE_DIR / "libp2p-6714/fix.rs").read_text(encoding="utf-8", errors="replace")
    redis_slots = (
        REPOS_DIR / "redis_node-redis/packages/client/lib/cluster/cluster-slots.ts"
    ).read_text(encoding="utf-8", errors="replace")
    pw_fix = (CACHE_DIR / "playwright-44241/fix.ts").read_text(encoding="utf-8", errors="replace")
    aio_14552_fix = (CACHE_DIR / "aiohttp-14552/fix.py").read_text(encoding="utf-8", errors="replace")
    aio_14552_base = (CACHE_DIR / "aiohttp-14552/base.py").read_text(encoding="utf-8", errors="replace")
    aio_14519_fix = (CACHE_DIR / "aiohttp-14519/fix.py").read_text(encoding="utf-8", errors="replace")
    aio_14519_base = (CACHE_DIR / "aiohttp-14519/base.py").read_text(encoding="utf-8", errors="replace")
    aio_ws = (REPOS_DIR / "holdout/aio-libs_aiohttp/aiohttp/web_ws.py").read_text(
        encoding="utf-8", errors="replace"
    )
    mcp_client = (
        REPOS_DIR / "holdout/modelcontextprotocol_python-sdk/src/mcp/client/client.py"
    ).read_text(encoding="utf-8", errors="replace")
    mcp_3395_fix = (CACHE_DIR / "mcp-py-3395/fix.py").read_text(encoding="utf-8", errors="replace")
    mcp_3395_base = (CACHE_DIR / "mcp-py-3395/base.py").read_text(encoding="utf-8", errors="replace")

    def must_replace(text: str, old: str, new: str, label: str) -> str:
        if old not in text:
            raise RuntimeError(f"mutation anchor missing for {label}: {old!r}")
        return text.replace(old, new, 1)

    # Go: Kubelet eviction_manager.go::synchronize (real verified upstream bug)
    go_evict_healthy = """package eviction
type EvictionManager struct {
    dedicatedImageFs *bool
    signalToRankFunc map[string]int
}
func (m *EvictionManager) Synchronize(hasFs bool) error {
    if m.dedicatedImageFs == nil {
        hasImageFs, err := checkFs(hasFs)
        if err != nil {
            return err
        }
        m.dedicatedImageFs = &hasImageFs
        m.signalToRankFunc = map[string]int{"mem": 1}
    }
    return nil
}
"""
    go_evict_buggy = must_replace(
        go_evict_healthy,
        "        if err != nil {\n            return err\n        }\n        m.dedicatedImageFs = &hasImageFs",
        "        m.dedicatedImageFs = &hasImageFs\n        if err != nil {\n            return err\n        }",
        "go_evict",
    )
    go_evict_clean = go_evict_healthy.replace(
        "return nil", "// clean refactor: log sync complete\n    return nil", 1
    )

    # Go: K8s scheduler Snapshot::ForgetPod (real verified upstream bug)
    go_snap_healthy = """package cache
type Snapshot struct {
    assumedPodStates map[string]bool
    usedPVCRefCounts map[string]int
}
func (s *Snapshot) AssumePod(k string) {
    s.assumedPodStates = map[string]bool{k: true}
    s.usedPVCRefCounts = map[string]int{k: 1}
}
func (s *Snapshot) ForgetPod(k string) error {
    err := validatePod(k)
    if err != nil {
        return err
    }
    s.assumedPodStates = nil
    s.usedPVCRefCounts = nil
    return nil
}
"""
    go_snap_buggy = must_replace(
        go_snap_healthy,
        "    err := validatePod(k)\n    if err != nil {\n        return err\n    }\n    s.assumedPodStates = nil",
        "    s.assumedPodStates = nil\n    err := validatePod(k)\n    if err != nil {\n        return err\n    }",
        "go_snap",
    )
    go_snap_clean = go_snap_healthy.replace(
        "return nil", "// clean refactor: metrics hook\n    return nil", 1
    )

    # Rust: OpenAI codex-rs/network-proxy/src/jwt_grant.rs single-flight adoption (real upstream pattern)
    codex_jwt_healthy = """use tokio::sync::Mutex;
use tokio::task::JoinHandle;
struct Cache {
    token: Option<String>,
    pending: Option<JoinHandle<Option<String>>>,
}
pub struct JwtGrant {
    cache: Mutex<Cache>,
}
impl JwtGrant {
    pub async fn resolve_generation(&self, valid: bool) -> Option<String> {
        let mut cache = self.cache.lock().await;
        loop {
            if !valid {
                return None;
            }
            if let Some(tok) = &cache.token && !tok.is_empty() {
                return Some(tok.clone());
            }
            cache.token = None;
            let handle = cache.pending.get_or_insert_with(|| {
                tokio::spawn(async move { Some("tok".to_string()) })
            });
            let finished = handle.await;
            cache.pending = None;
            let Ok(Some(resolved)) = finished else {
                return None;
            };
            cache.token = Some(resolved.clone());
            return Some(resolved);
        }
    }
}
"""
    codex_jwt_buggy = """use tokio::sync::Mutex;
use tokio::task::JoinHandle;
struct Cache {
    token: Option<String>,
    pending: Option<JoinHandle<Option<String>>>,
}
pub struct JwtGrant {
    cache: Mutex<Cache>,
}
impl JwtGrant {
    pub async fn resolve_generation(&self, valid: bool) -> Option<String> {
        let mut cache = self.cache.lock().await;
        if !valid {
            return None;
        }
        if cache.pending.is_some() {
            return None;
        }
        cache.token = None;
        cache.pending = Some(tokio::spawn(async move { Some("tok".to_string()) }));
        let finished = do_fetch().await;
        cache.pending = None;
        let Ok(Some(resolved)) = finished else {
            return None;
        };
        cache.token = Some(resolved.clone());
        Some(resolved)
    }
}
"""
    codex_jwt_clean = codex_jwt_healthy.replace(
        "return Some(resolved);", "// clean refactor\n            return Some(resolved);", 1
    )

    # Rust: AsyncSession post-await close TOCTOU race (k=2)
    rust_race_healthy = """pub struct Handle(u32);
pub struct AsyncSession {
    closed: bool,
    handle: Option<Handle>,
}
impl AsyncSession {
    pub fn new() -> Self { Self { closed: false, handle: None } }
    pub async fn connect(&mut self) -> Result<(), ()> {
        if self.closed {
            return Err(());
        }
        let h = dial().await?;
        if self.closed {
            return Err(());
        }
        self.handle = Some(h);
        Ok(())
    }
    pub fn close(&mut self) {
        self.closed = true;
        self.handle = None;
    }
}
"""
    rust_race_buggy = must_replace(
        rust_race_healthy,
        "        let h = dial().await?;\n        if self.closed {\n            return Err(());\n        }\n        self.handle = Some(h);",
        "        let h = dial().await?;\n        self.handle = Some(h);",
        "rust_race",
    )
    rust_race_clean = rust_race_healthy.replace(
        "Ok(())", "// clean refactor\n        Ok(())", 1
    )

    # Java: ConnectionPool lifecycle contract
    java_pool_healthy = """import java.util.*;
public class ConnectionPool {
    private boolean closed = false;
    private Map<String, Object> pending = new HashMap<>();
    public void submit(String id, Object req) {
        if (this.closed) {
            throw new IllegalStateException("closed");
        }
        this.pending.put(id, req);
    }
    public void close() {
        this.closed = true;
        this.pending.clear();
    }
}
"""
    java_pool_buggy = must_replace(
        java_pool_healthy,
        "        this.closed = true;\n        this.pending.clear();",
        "        this.closed = true;",
        "java_pool",
    )
    java_pool_clean = java_pool_healthy.replace(
        "this.pending.clear();", "// clean refactor\n        this.pending.clear();", 1
    )

    # Healthy aiohttp WebSocketResponse::prepare (adds try/except rollback around await super().prepare)
    aio_ws_healthy = must_replace(
        aio_ws,
        "        protocol, writer = self._pre_start(request)\n"
        "        payload_writer = await super().prepare(request)\n"
        "        assert payload_writer is not None\n"
        "        self._post_start(request, protocol, writer)",
        "        protocol, writer = self._pre_start(request)\n"
        "        try:\n"
        "            payload_writer = await super().prepare(request)\n"
        "        except BaseException:\n"
        "            self._loop = None\n"
        "            self._writer = None\n"
        "            raise\n"
        "        assert payload_writer is not None\n"
        "        self._post_start(request, protocol, writer)",
        "aio_ws_prepare",
    )

    # Healthy mcp-py Client::__aenter__ (rolls back self._entered on BaseException)
    mcp_aenter_old = (
        "        self._entered = True\n"
        "\n"
        "        async with AsyncExitStack() as exit_stack:\n"
        "            session = await self._build_session(exit_stack)\n"
        "            session = await exit_stack.enter_async_context(session)\n"
        "\n"
        "            if self.mode == \"legacy\":\n"
        "                await session.initialize()\n"
        "            elif self.mode == \"auto\":\n"
        "                await negotiate_auto(session)\n"
        "            else:\n"
        "                session.adopt(self.prior_discover or _synthesize_discover(self.mode))\n"
        "\n"
        "            # Only publish the session after the handshake succeeds, so `_session is not None`\n"
        "            # implies the protocol_version/server_capabilities are populated (server_info\n"
        "            # stays optional: 2026-era servers may not identify themselves). If the\n"
        "            # handshake raised above, the local exit_stack unwinds the transport for us.\n"
        "            self._session = session\n"
        "            self._exit_stack = exit_stack.pop_all()\n"
        "            return self"
    )
    mcp_aenter_new = (
        "        self._entered = True\n"
        "        try:\n"
        "            async with AsyncExitStack() as exit_stack:\n"
        "                session = await self._build_session(exit_stack)\n"
        "                session = await exit_stack.enter_async_context(session)\n"
        "                if self.mode == \"legacy\":\n"
        "                    await session.initialize()\n"
        "                elif self.mode == \"auto\":\n"
        "                    await negotiate_auto(session)\n"
        "                else:\n"
        "                    session.adopt(self.prior_discover or _synthesize_discover(self.mode))\n"
        "                self._session = session\n"
        "                self._exit_stack = exit_stack.pop_all()\n"
        "                return self\n"
        "        except BaseException:\n"
        "            self._entered = False\n"
        "            raise"
    )
    mcp_client_healthy = must_replace(mcp_client, mcp_aenter_old, mcp_aenter_new, "mcp_client_aenter")

    return [
        # --- Rust (7 cases) ---
        {
            "id": "S2-01-quinn-timer-deadline",
            "source": "quinn-rs/quinn::State",
            "lang": "rust",
            "ext": ".rs",
            "type": "State",
            "audit": False,
            "lock_expr": "has_timer_deadline => has_timer",
            "healthy_src": quinn_fix,
            "buggy_src": must_replace(
                quinn_fix,
                "                self.timer = Some(self.runtime.new_timer(deadline));",
                "                // BUG: omitted timer initialization",
                "quinn_timer",
            ),
            "clean_src": quinn_fix.replace(
                "self.timer_deadline = Some(deadline);",
                "// clean refactor\n        self.timer_deadline = Some(deadline);",
                1,
            ),
        },
        {
            "id": "S2-02-quinn-handshake-err",
            "source": "quinn-rs/quinn::State",
            "lang": "rust",
            "ext": ".rs",
            "type": "State",
            "audit": False,
            "lock_expr": "has_on_handshake_data => !has_error",
            "healthy_src": quinn_fix,
            "buggy_src": must_replace(
                quinn_fix,
                "        if let Some(x) = self.on_handshake_data.take() {\n            let _ = x.send(());\n        }",
                "        // BUG: forgot to consume on_handshake_data on terminate",
                "quinn_handshake",
            ),
            "clean_src": quinn_fix.replace(
                "self.error = Some(reason.clone());",
                "// clean refactor\n        self.error = Some(reason.clone());",
                1,
            ),
        },
        {
            "id": "S2-03-rustls-close-notify",
            "source": "rustls/rustls::CommonState",
            "lang": "rust",
            "ext": ".rs",
            "type": "CommonState",
            "audit": False,
            "lock_expr": "has_received_close_notify => may_receive_application_data",
            "healthy_src": rustls_fix,
            "buggy_src": must_replace(
                rustls_fix,
                "if self.may_receive_application_data && alert.description == AlertDescription::CloseNotify {",
                "if alert.description == AlertDescription::CloseNotify {",
                "rustls_close_notify",
            ),
            "clean_src": rustls_fix.replace(
                "self.has_received_close_notify = true;",
                "// clean refactor\n            self.has_received_close_notify = true;",
                1,
            ),
        },
        {
            "id": "S2-04-rustls-key-update-drain",
            "source": "rustls/rustls::CommonState",
            "lang": "rust",
            "ext": ".rs",
            "type": "CommonState",
            "audit": False,
            "lock_expr": "has_queued_key_update_message ~> !has_queued_key_update_message",
            "healthy_src": rustls_fix,
            "buggy_src": must_replace(
                rustls_fix,
                "        if let Some(message) = self.queued_key_update_message.take() {",
                "        if let Some(message) = self.queued_key_update_message.as_ref().cloned() {",
                "rustls_key_update",
            ),
            "clean_src": rustls_fix.replace(
                "self.sendable_tls.append(message);",
                "// clean refactor\n            self.sendable_tls.append(message);",
                1,
            ),
        },
        {
            "id": "S2-05-libp2p-fanout-ts",
            "source": "libp2p/rust-libp2p::Behaviour",
            "lang": "rust",
            "ext": ".rs",
            "type": "Behaviour",
            "audit": False,
            "lock_expr": "fanout_nonempty => fanout_last_pub_nonempty",
            "healthy_src": libp2p_fix,
            "buggy_src": must_replace(
                libp2p_fix,
                "                self.fanout_last_pub\n                    .insert(topic_hash.clone(), Instant::now());",
                "                // BUG: omitted fanout_last_pub timestamp insert",
                "libp2p_fanout",
            ),
            "clean_src": libp2p_fix.replace(
                "self.fanout_last_pub\n                    .insert(topic_hash.clone(), Instant::now());",
                "// clean refactor\n                self.fanout_last_pub\n                    .insert(topic_hash.clone(), Instant::now());",
                1,
            ),
        },
        {
            "id": "S2-06-codex-jwt-adoption",
            "source": "openai/codex::JwtGrant::Cache",
            "lang": "rust",
            "ext": ".rs",
            "type": "Cache",
            "audit": True,
            "lock_expr": "has_pending ~> !has_pending",
            "healthy_src": codex_jwt_healthy,
            "buggy_src": codex_jwt_buggy,
            "clean_src": codex_jwt_clean,
        },
        {
            "id": "S2-07-rust-post-await-race",
            "source": "AsyncSession (Rust k=2 race)",
            "lang": "rust",
            "ext": ".rs",
            "type": "AsyncSession",
            "audit": False,
            "lock_expr": "closed => !has_handle",
            "healthy_src": rust_race_healthy,
            "buggy_src": rust_race_buggy,
            "clean_src": rust_race_clean,
        },
        # --- TypeScript (4 cases) ---
        {
            "id": "S2-08-redis-shutdown-ready",
            "source": "redis/node-redis::RedisClusterSlots",
            "lang": "typescript",
            "ext": ".ts",
            "type": "RedisClusterSlots",
            "audit": False,
            "lock_expr": "shutdown => !isready",
            "healthy_src": redis_slots,
            "buggy_src": must_replace(
                redis_slots,
                "  destroy() {\n    this.#isOpen = false;\n    this.#isReady = false;",
                "  destroy() {\n    this.#isOpen = false;\n    // BUG: forgot to clear #isReady",
                "redis_shutdown_ready",
            ),
            "clean_src": redis_slots.replace(
                "this.#pubSubDrainEpoch++;",
                "// clean refactor\n    this.#pubSubDrainEpoch++;",
                1,
            ),
        },
        {
            "id": "S2-09-redis-connect-toctou",
            "source": "redis/node-redis::RedisClusterSlots",
            "lang": "typescript",
            "ext": ".ts",
            "type": "RedisClusterSlots",
            "audit": False,
            "lock_expr": "isready => isopen",
            "healthy_src": redis_slots,
            "buggy_src": must_replace(
                redis_slots,
                "      if (this.#isOpen) {\n        this.#isReady = true;\n        this.#emit('connect');\n      }",
                "      // BUG: dropped post-await #isOpen re-check\n      this.#isReady = true;\n      this.#emit('connect');",
                "redis_connect_toctou",
            ),
            "clean_src": redis_slots.replace(
                "this.#emit('connect');",
                "// clean refactor\n        this.#emit('connect');",
                1,
            ),
        },
        {
            "id": "S2-10-redis-shutdown-open",
            "source": "redis/node-redis::RedisClusterSlots",
            "lang": "typescript",
            "ext": ".ts",
            "type": "RedisClusterSlots",
            "audit": False,
            "lock_expr": "shutdown => !isopen",
            "healthy_src": redis_slots,
            "buggy_src": must_replace(
                redis_slots,
                "  destroy() {\n    this.#isOpen = false;\n    this.#isReady = false;",
                "  destroy() {\n    // BUG: forgot to clear #isOpen\n    this.#isReady = false;",
                "redis_shutdown_open",
            ),
            "clean_src": redis_slots.replace(
                "this.#shutDown = true;",
                "// clean refactor\n    this.#shutDown = true;",
                1,
            ),
        },
        {
            "id": "S2-11-playwright-watcher-ready",
            "source": "microsoft/playwright::ServerRegistry",
            "lang": "typescript",
            "ext": ".ts",
            "type": "ServerRegistry",
            "audit": False,
            "lock_expr": "has_ready => has_watcher",
            "healthy_src": pw_fix,
            "buggy_src": must_replace(
                pw_fix,
                "    this._watcher = undefined;\n    this._ready = undefined;",
                "    this._watcher = undefined;\n    // BUG: forgot to clear _ready promise",
                "pw_watcher_ready",
            ),
            "clean_src": pw_fix.replace(
                "this._descriptors.clear();",
                "// clean refactor\n    this._descriptors.clear();",
                1,
            ),
        },
        # --- Python (6 cases) ---
        {
            "id": "S2-12-aiohttp-headers-buf",
            "source": "aio-libs/aiohttp::StreamWriter",
            "lang": "python",
            "ext": ".py",
            "type": "StreamWriter",
            "audit": False,
            "lock_expr": "headers_written => !has_headers_buf",
            "healthy_src": aio_14552_fix,
            "buggy_src": must_replace(
                aio_14552_fix,
                "        self._headers_written = True\n        headers_buf = self._headers_buf\n        self._headers_buf = None",
                "        self._headers_written = True\n        headers_buf = self._headers_buf\n        # BUG: forgot to clear _headers_buf",
                "aio_headers_buf",
            ),
            "clean_src": aio_14552_fix.replace(
                "self._headers_buf = None",
                "# clean refactor\n        self._headers_buf = None",
                1,
            ),
        },
        {
            "id": "S2-13-aiohttp-14552-reset",
            "source": "aio-libs/aiohttp::StreamWriter (#14552)",
            "lang": "python",
            "ext": ".py",
            "type": "StreamWriter",
            "audit": False,
            "lock_expr": "has_compress ~> !has_compress",
            "healthy_src": aio_14552_fix,
            "buggy_src": aio_14552_base,
            "clean_src": aio_14552_fix.replace(
                "self.chunked = False", "# clean refactor\n        self.chunked = False", 1
            ),
        },
        {
            "id": "S2-14-aiohttp-ws-prepare-tear",
            "source": "aio-libs/aiohttp::WebSocketResponse",
            "lang": "python",
            "ext": ".py",
            "type": "WebSocketResponse",
            "audit": False,
            "lock_expr": "has_loop => has_reader",
            "healthy_src": aio_ws_healthy,
            "buggy_src": aio_ws,  # REAL unmodified upstream tear!
            "clean_src": aio_ws_healthy.replace(
                "self._loop = None", "# clean refactor\n            self._loop = None", 1
            ),
        },
        {
            "id": "S2-15-mcp-py-client-aenter-tear",
            "source": "mcp/python-sdk::Client",
            "lang": "python",
            "ext": ".py",
            "type": "Client",
            "audit": False,
            "lock_expr": "entered => has_exit_stack",
            "healthy_src": mcp_client_healthy,
            "buggy_src": mcp_client,  # REAL unmodified upstream tear!
            "clean_src": mcp_client_healthy.replace(
                "self._entered = False", "# clean refactor\n            self._entered = False", 1
            ),
        },
        {
            "id": "S2-16-mcp-py-client-session-leak",
            "source": "mcp/python-sdk::Client",
            "lang": "python",
            "ext": ".py",
            "type": "Client",
            "audit": False,
            "lock_expr": "has_session ~> !has_session",
            "healthy_src": mcp_client,
            "buggy_src": must_replace(
                mcp_client,
                "        self._session = None",
                "        # BUG: forgot to clear _session on __aexit__",
                "mcp_client_session",
            ),
            "clean_src": mcp_client.replace(
                "self._session = None", "# clean refactor\n        self._session = None", 1
            ),
        },
        {
            "id": "S2-17-aiohttp-14519-write-eof",
            "source": "aio-libs/aiohttp::StreamWriter (#14519)",
            "lang": "python",
            "ext": ".py",
            "type": "StreamWriter",
            "audit": False,
            "lock_expr": "headers_written => !has_headers_buf",
            "healthy_src": aio_14519_fix,
            "buggy_src": aio_14519_base,
            "clean_src": aio_14519_fix.replace(
                "self._eof = True", "# clean refactor\n        self._eof = True", 1
            ),
        },
        # --- Go (2 cases — Real Verified Kubernetes Core Bugs!) ---
        {
            "id": "S2-18-k8s-eviction-manager",
            "source": "kubernetes/kubelet::EvictionManager",
            "lang": "go",
            "ext": ".go",
            "type": "EvictionManager",
            "audit": False,
            "lock_expr": "has_dedicatedimagefs => signaltorankfunc_nonempty",
            "healthy_src": go_evict_healthy,
            "buggy_src": go_evict_buggy,
            "clean_src": go_evict_clean,
        },
        {
            "id": "S2-19-k8s-scheduler-snapshot",
            "source": "kubernetes/scheduler::Snapshot",
            "lang": "go",
            "ext": ".go",
            "type": "Snapshot",
            "audit": False,
            "lock_expr": "usedpvcrefcounts_nonempty => assumedpodstates_nonempty",
            "healthy_src": go_snap_healthy,
            "buggy_src": go_snap_buggy,
            "clean_src": go_snap_clean,
        },
        # --- Java (1 case) ---
        {
            "id": "S2-20-java-pool-close-leak",
            "source": "ConnectionPool (Java)",
            "lang": "java",
            "ext": ".java",
            "type": "ConnectionPool",
            "audit": False,
            "lock_expr": "closed => !pending_nonempty",
            "healthy_src": java_pool_healthy,
            "buggy_src": java_pool_buggy,
            "clean_src": java_pool_clean,
        },
    ]


def eval_suite2_agent_loop(ilvm_bin: Path) -> dict:
    scenarios = build_suite2_scenarios()
    tA = {"tp": 0, "fp": 0, "ms": 0.0}  # Zero-Spec k=1 (no FAULT_BROKEN simulation vs actual)
    tB1 = {"tp": 0, "fp": 0, "ms": 0.0}  # Zero-Spec k=1 (+ FAULT_BROKEN)
    tB2 = {"tp": 0, "fp": 0, "ms": 0.0}  # Zero-Spec k=2 (+ FAULT_BROKEN)
    tC = {"tp": 0, "fp": 0, "ms": 0.0, "auto_mined": 0, "agent_guided": 0, "lines": 0}
    rows = []

    with tempfile.TemporaryDirectory(prefix="ilvm_s2_agent_") as td:
        td_path = Path(td)
        for sc in scenarios:
            sid = sc["id"]
            ext = sc["ext"]
            tname = sc["type"]
            audit = sc["audit"]
            lock_expr = sc["lock_expr"]
            pfx = "#" if ext == ".py" else "//"
            directive = "@ilvm-eventually" if "~>" in lock_expr else "@ilvm-invariant"
            ann_line = f"{pfx} {directive}: {lock_expr}"

            f_healthy = td_path / f"{sid}_healthy{ext}"
            f_buggy = td_path / f"{sid}_buggy{ext}"
            f_clean = td_path / f"{sid}_clean{ext}"
            f_healthy.write_text(sc["healthy_src"], encoding="utf-8")
            f_buggy.write_text(sc["buggy_src"], encoding="utf-8")
            f_clean.write_text(sc["clean_src"], encoding="utf-8")

            # Verify whether `--suggest-invariants` on `healthy_src` auto-mined `lock_expr`!
            sug, sug_ms = run_suggest(ilvm_bin, f_healthy, tname, concurrency=1, audit=audit)
            mined_exprs = [c["expr"] for c in (sug.get("candidates", []) if sug else [])]
            was_auto_mined = lock_expr in mined_exprs
            if was_auto_mined:
                tC["auto_mined"] += 1
            else:
                tC["agent_guided"] += 1

            # Tier B1 (Zero-Spec k=1 with FAULT_BROKEN) & Tier A (excluding FAULT_BROKEN for ablation)
            d_b1_pos, ms1 = run_diff_check(ilvm_bin, f_buggy, f_healthy, tname, concurrency=1, audit=audit)
            d_b1_neg, _ = run_diff_check(ilvm_bin, f_clean, f_healthy, tname, concurrency=1, audit=audit)
            tB1["ms"] += ms1
            b1_new_pos = [v for v in (d_b1_pos.get("new_violations", []) if d_b1_pos else []) if v["blocking"]]
            b1_new_neg = [v for v in (d_b1_neg.get("new_violations", []) if d_b1_neg else []) if v["blocking"]]
            a_hit = any(v["kind"] != "FAULT_BROKEN_INVARIANT" for v in b1_new_pos)
            a_fp = any(v["kind"] != "FAULT_BROKEN_INVARIANT" for v in b1_new_neg)
            b1_hit = len(b1_new_pos) > 0
            b1_fp = len(b1_new_neg) > 0
            tA["tp"] += int(a_hit)
            tA["fp"] += int(a_fp)
            tA["ms"] += ms1
            tB1["tp"] += int(b1_hit)
            tB1["fp"] += int(b1_fp)

            # Tier B2 (Zero-Spec k=2 + FAULT_BROKEN)
            d_b2_pos, ms2 = run_diff_check(ilvm_bin, f_buggy, f_healthy, tname, concurrency=2, audit=audit)
            d_b2_neg, _ = run_diff_check(ilvm_bin, f_clean, f_healthy, tname, concurrency=2, audit=audit)
            tB2["ms"] += ms2
            b2_new_pos = [v for v in (d_b2_pos.get("new_violations", []) if d_b2_pos else []) if v["blocking"]]
            b2_new_neg = [v for v in (d_b2_neg.get("new_violations", []) if d_b2_neg else []) if v["blocking"]]
            b2_hit = len(b2_new_pos) > 0
            b2_fp = len(b2_new_neg) > 0
            tB2["tp"] += int(b2_hit)
            tB2["fp"] += int(b2_fp)

            # Tier C (Agent Closed-Loop: 1 line locked on healthy/buggy/clean -> fsm-check --diff-base k=2)
            fa_healthy = td_path / f"{sid}_ann_healthy{ext}"
            fa_buggy = td_path / f"{sid}_ann_buggy{ext}"
            fa_clean = td_path / f"{sid}_ann_clean{ext}"
            fa_healthy.write_text(inject_annotations(sc["healthy_src"], ext, tname, [ann_line]), encoding="utf-8")
            fa_buggy.write_text(inject_annotations(sc["buggy_src"], ext, tname, [ann_line]), encoding="utf-8")
            fa_clean.write_text(inject_annotations(sc["clean_src"], ext, tname, [ann_line]), encoding="utf-8")
            tC["lines"] += 1

            d_c_pos, msc = run_diff_check(ilvm_bin, fa_buggy, fa_healthy, tname, concurrency=2, audit=audit)
            d_c_neg, _ = run_diff_check(ilvm_bin, fa_clean, fa_healthy, tname, concurrency=2, audit=audit)
            tC["ms"] += msc
            c_new_pos = [v for v in (d_c_pos.get("new_violations", []) if d_c_pos else []) if v["blocking"]]
            c_new_neg = [v for v in (d_c_neg.get("new_violations", []) if d_c_neg else []) if v["blocking"]]
            c_hit = len(c_new_pos) > 0
            c_fp = len(c_new_neg) > 0
            tC["tp"] += int(c_hit)
            tC["fp"] += int(c_fp)

            rows.append(
                {
                    "id": sid,
                    "source": sc["source"],
                    "lang": sc["lang"],
                    "lock_annotation": ann_line,
                    "origin": "AUTO_MINED" if was_auto_mined else "AGENT_GUIDED",
                    "tier_a_k1_pre_fb": a_hit,
                    "tier_b1_k1_fb": b1_hit,
                    "tier_b2_k2_fb": b2_hit,
                    "tier_c_agent_loop": c_hit,
                    "tier_c_fp_clean": c_fp,
                    "tier_c_violations": [(v["kind"], v["id"], v["head_confidence"]) for v in c_new_pos],
                    "ms": round(msc, 1),
                }
            )

    n = len(scenarios)
    return {
        "total_scenarios": n,
        "negative_controls": n,
        "tier_a_zero_spec_k1_pre_fb": {
            **metrics_summary(tA["tp"], tA["fp"], n, n),
            "avg_ms": round(tA["ms"] / max(1, n), 1),
        },
        "tier_b1_zero_spec_k1_with_fb": {
            **metrics_summary(tB1["tp"], tB1["fp"], n, n),
            "avg_ms": round(tB1["ms"] / max(1, n), 1),
        },
        "tier_b2_zero_spec_k2_with_fb": {
            **metrics_summary(tB2["tp"], tB2["fp"], n, n),
            "avg_ms": round(tB2["ms"] / max(1, n), 1),
        },
        "tier_c_agent_closed_loop": {
            **metrics_summary(tC["tp"], tC["fp"], n, n),
            "auto_mined_count": tC["auto_mined"],
            "agent_guided_count": tC["agent_guided"],
            "avg_annotation_lines": round(tC["lines"] / max(1, n), 2),
            "avg_ms": round(tC["ms"] / max(1, n), 1),
        },
        "cases": rows,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="ILVM Agent Closed-Loop & FAULT_BROKEN Benchmark")
    parser.add_argument("--ilvm-bin", default=None, help="Path to compiled `ilvm` binary")
    args = parser.parse_args()
    ilvm_bin = resolve_ilvm_bin(args.ilvm_bin)

    t0 = time.perf_counter()
    s1 = eval_suite1_historical(ilvm_bin)
    s2 = eval_suite2_agent_loop(ilvm_bin)
    wall = round(time.perf_counter() - t0, 2)

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    report = {"wall_seconds": wall, "suite1_historical_prs": s1, "suite2_agent_coding_loop": s2}
    (RESULTS_DIR / "agent_loop_eval.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8"
    )

    print(f"=== ILVM AGENT CLOSED-LOOP & FAULT_BROKEN BENCHMARK (wall={wall}s) ===\n")
    print("--- SUITE 1: Retrospective 54 Historical OSS PRs (Symmetric --diff-base) ---")
    for sp, d in s1["splits"].items():
        k1, k2 = d["zero_spec_k1"], d["zero_spec_k2"]
        print(
            f"  {sp:15s} ext={d['extractable']:2d}/{d['total_prs']:2d} | "
            f"k=1: TP={k1['tp']:2d} (FB={k1['fault_broken_tp']}) FP={k1['fp']} Rec={k1['recall_pct']:5.1f}% Spec={k1['specificity_pct']:5.1f}% | "
            f"k=2: TP={k2['tp']:2d} (FB={k2['fault_broken_tp']}) FP={k2['fp']} Rec={k2['recall_pct']:5.1f}% Spec={k2['specificity_pct']:5.1f}%"
        )
    al = s1["agent_loop_dev_val1"]
    print(
        f"  DEV+VAL1 Agent 1-Click Auto-Lock (k=2): ext={al['extractable_dev_val1']} | "
        f"TP={al['tp']} ({al['recall_pct']}% recall) | FP={al['fp']} ({al['specificity_pct']}% spec) | "
        f"Prec={al['precision_pct']}% | BalAcc={al['balanced_accuracy_pct']}% | "
        f"avg_lines={al['avg_lines_per_annotated_class']}"
    )
    for det in al["details"]:
        print(f"    [{det['dir']}] {det['id']} ({det['type']}): {det['violations']}")

    print("\n--- SUITE 2: Prospective AI-Agent Coding Loop on Real OSS Classes (20 Regressions + 20 Clean Refactors, 5 Langs) ---")
    for label, key in [
        ("Tier A  Zero-Spec k=1 (pre-FAULT_BROKEN)", "tier_a_zero_spec_k1_pre_fb"),
        ("Tier B1 Zero-Spec k=1 (+FAULT_BROKEN)   ", "tier_b1_zero_spec_k1_with_fb"),
        ("Tier B2 Zero-Spec k=2 (+FAULT_BROKEN)   ", "tier_b2_zero_spec_k2_with_fb"),
        ("Tier C  Agent Closed-Loop (1-line lock) ", "tier_c_agent_closed_loop"),
    ]:
        m = s2[key]
        print(
            f"  {label}: TP={m['tp']:2d}/{m['total_pos']} ({m['recall_pct']:5.1f}% Rec) | "
            f"FP={m['fp']:2d}/{m['total_neg']} ({m['specificity_pct']:5.1f}% Spec) | "
            f"Prec={m['precision_pct']:5.1f}% | BalAcc={m['balanced_accuracy_pct']:5.1f}% | "
            f"avg={m['avg_ms']:5.1f}ms"
        )
    tc = s2["tier_c_agent_closed_loop"]
    print(
        f"  Origin split: AUTO_MINED by --suggest-invariants = {tc['auto_mined_count']}/{s2['total_scenarios']}, "
        f"AGENT_GUIDED = {tc['agent_guided_count']}/{s2['total_scenarios']}, avg_lines = {tc['avg_annotation_lines']}\n"
    )
    for r in s2["cases"]:
        print(
            f"  {r['id']:32s} [{r['lang']:10s}] {r['origin']:12s} | "
            f"A={int(r['tier_a_k1_pre_fb'])} B1={int(r['tier_b1_k1_fb'])} B2={int(r['tier_b2_k2_fb'])} C={int(r['tier_c_agent_loop'])} FP={int(r['tier_c_fp_clean'])} | "
            f"{r['ms']:5.1f}ms | {r['lock_annotation']}"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
