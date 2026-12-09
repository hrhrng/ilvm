#!/usr/bin/env python3
"""
Reproducible Project-Wide Multi-File `ilvm lsp` Latency, Memory & Usability Benchmark (Issue #9).

Measures controlled single-commit `OFF` (`--single-file`) vs `ON` (`workspace.rs` multi-file) metrics:
  1. Real multi-file repository (`ilvm` workspace): cold index latency, incremental save-to-diagnostic
     latency (mean / p50 / p95 / max), peak RSS memory (MB), and 10x didChange debounce coalescing.
  2. 5-language cross-file + compiled ledger usability checks (`OFF` vs `ON`) and real CodeAction
     edit-apply-and-recheck validity rate.

Persists raw JSON snapshot to `benchmarks/oss_eval/results/ablation/issue-9.json`.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent


def resolve_ilvm_bin(explicit: str | None) -> Path:
    if explicit:
        p = Path(explicit)
        if p.is_file():
            return p
    for cand in [
        REPO_ROOT / "target/release/ilvm",
        Path("/Volumes/Media/cargo-target/shared/release/ilvm"),
        REPO_ROOT / "target/debug/ilvm",
    ]:
        if cand.is_file():
            return cand
    raise SystemExit("error: ilvm binary not found; build with `cargo build --release -p ilvm-cli`")


def path_to_uri(p: Path) -> str:
    return "file://" + str(p.resolve()).replace("\\", "/")


def rss_mb(pid: int) -> float:
    try:
        out = subprocess.check_output(["ps", "-o", "rss=", "-p", str(pid)], text=True).strip()
        return round(int(out) / 1024.0, 2)
    except Exception:
        return 0.0


class LspClient:
    def __init__(self, ilvm_bin: Path, extra_args: list[str]) -> None:
        self.proc = subprocess.Popen(
            [str(ilvm_bin), "lsp", *extra_args],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.next_id = 1
        self.peak_rss = 0.0

    def sample_rss(self) -> float:
        cur = rss_mb(self.proc.pid)
        if cur > self.peak_rss:
            self.peak_rss = cur
        return cur

    def send(self, obj: dict) -> None:
        body = json.dumps(obj).encode("utf-8")
        hdr = f"Content-Length: {len(body)}\r\n\r\n".encode("ascii")
        assert self.proc.stdin is not None
        self.proc.stdin.write(hdr + body)
        self.proc.stdin.flush()

    def recv(self) -> dict:
        assert self.proc.stdout is not None
        content_len = None
        while True:
            line = self.proc.stdout.readline()
            if not line:
                raise RuntimeError("unexpected EOF from ilvm lsp")
            s = line.decode("ascii", errors="replace").strip()
            if not s:
                break
            if ":" in s:
                k, v = s.split(":", 1)
                if k.strip().lower() == "content-length":
                    content_len = int(v.strip())
        assert content_len is not None
        data = self.proc.stdout.read(content_len)
        return json.loads(data.decode("utf-8"))

    def request(self, method: str, params: object) -> dict:
        req_id = self.next_id
        self.next_id += 1
        self.send({"jsonrpc": "2.0", "id": req_id, "method": method, "params": params})
        while True:
            msg = self.recv()
            if msg.get("id") == req_id:
                return msg

    def notify(self, method: str, params: object) -> None:
        self.send({"jsonrpc": "2.0", "method": method, "params": params})

    def initialize(self, root: Path) -> tuple[dict, float]:
        t0 = time.perf_counter()
        resp = self.request(
            "initialize",
            {"processId": None, "rootUri": path_to_uri(root), "capabilities": {}},
        )
        self.notify("initialized", {})
        ms = (time.perf_counter() - t0) * 1000.0
        self.sample_rss()
        return resp, ms

    def did_open(self, p: Path, lang: str, text: str) -> tuple[dict, float]:
        uri = path_to_uri(p)
        t0 = time.perf_counter()
        self.notify(
            "textDocument/didOpen",
            {
                "textDocument": {
                    "uri": uri,
                    "languageId": lang,
                    "version": 1,
                    "text": text,
                }
            },
        )
        while True:
            notif = self.recv()
            if notif.get("method") == "textDocument/publishDiagnostics" and notif.get("params", {}).get("uri") == uri:
                break
        ms = (time.perf_counter() - t0) * 1000.0
        self.sample_rss()
        return notif, ms

    def did_save(self, p: Path, text: str) -> tuple[dict, float]:
        uri = path_to_uri(p)
        t0 = time.perf_counter()
        self.notify(
            "textDocument/didSave",
            {"textDocument": {"uri": uri}, "text": text},
        )
        while True:
            notif = self.recv()
            if notif.get("method") == "textDocument/publishDiagnostics" and notif.get("params", {}).get("uri") == uri:
                break
        ms = (time.perf_counter() - t0) * 1000.0
        self.sample_rss()
        return notif, ms

    def close(self) -> None:
        self.sample_rss()
        try:
            self.request("shutdown", None)
            self.notify("exit", None)
        finally:
            if self.proc.stdin:
                self.proc.stdin.close()
            self.proc.wait(timeout=5)


def bench_real_repo_latency(ilvm_bin: Path, workspace_on: bool) -> dict:
    extra = ["--debounce-ms", "0"] if workspace_on else ["--single-file", "--debounce-ms", "0"]
    cli = LspClient(ilvm_bin, extra)
    _, init_wall_ms = cli.initialize(REPO_ROOT)
    ws_status = cli.request("workspace/executeCommand", {"command": "ilvm.workspaceStatus", "arguments": []})["result"]

    sample_files = [
        (REPO_ROOT / "crates/ilvm-core/src/checker.rs", "rust"),
        (REPO_ROOT / "crates/ilvm-core/src/graph_lint.rs", "rust"),
        (REPO_ROOT / "crates/ilvm-scan/src/workspace.rs", "rust"),
        (REPO_ROOT / "crates/ilvm-scan/src/go_ast.rs", "rust"),
        (REPO_ROOT / "crates/ilvm-scan/src/java_ast.rs", "rust"),
        (REPO_ROOT / "crates/ilvm-cli/src/lsp.rs", "rust"),
        (REPO_ROOT / "spec/cegar_verifier.ilvm", "ilvm"),
        (REPO_ROOT / "examples/sandbox_migrate_v1.ilvm", "ilvm"),
    ]

    open_ms_list = []
    save_ms_list = []
    per_file = []
    for p, lang in sample_files:
        txt = p.read_text(encoding="utf-8")
        _, oms = cli.did_open(p, lang, txt)
        open_ms_list.append(oms)
        # Measure incremental save-to-diagnostic latency (3 repeats per file)
        f_saves = []
        for _ in range(3):
            _, sms = cli.did_save(p, txt)
            f_saves.append(sms)
            save_ms_list.append(sms)
        per_file.append({
            "file": str(p.relative_to(REPO_ROOT)),
            "open_ms": round(oms, 2),
            "save_mean_ms": round(statistics.mean(f_saves), 2),
        })

    # Debounce burst test (separate 80ms session)
    cli.close()

    deb_cli = LspClient(
        ilvm_bin,
        ["--debounce-ms", "80"] if workspace_on else ["--single-file", "--debounce-ms", "80"],
    )
    deb_cli.initialize(REPO_ROOT)
    spec_p = REPO_ROOT / "spec/cegar_verifier.ilvm"
    spec_txt = spec_p.read_text(encoding="utf-8")
    deb_cli.did_open(spec_p, "ilvm", spec_txt)
    for v in range(2, 12):
        deb_cli.notify(
            "textDocument/didChange",
            {
                "textDocument": {"uri": path_to_uri(spec_p), "version": v},
                "contentChanges": [{"text": spec_txt}],
            },
        )
    time.sleep(0.18)
    deb_status = deb_cli.request(
        "workspace/executeCommand", {"command": "ilvm.workspaceStatus", "arguments": []}
    )["result"]
    deb_cli.close()

    sorted_saves = sorted(save_ms_list)
    p95_idx = min(len(sorted_saves) - 1, int(0.95 * len(sorted_saves)))
    return {
        "workspace_enabled": workspace_on,
        "indexed_source_files": ws_status["indexed_source_files"],
        "indexed_ilvm_files": ws_status["indexed_ilvm_files"],
        "cold_index_ms": round(ws_status["cold_index_ms"], 2),
        "initialize_wall_ms": round(init_wall_ms, 2),
        "open_mean_ms": round(statistics.mean(open_ms_list), 2),
        "save_to_diag_p50_ms": round(statistics.median(sorted_saves), 2),
        "save_to_diag_p95_ms": round(sorted_saves[p95_idx], 2),
        "save_to_diag_mean_ms": round(statistics.mean(sorted_saves), 2),
        "save_to_diag_max_ms": round(max(sorted_saves), 2),
        "peak_rss_mb": cli.peak_rss,
        "debounce_10x_burst_coalesced": deb_status["debounced_coalesced"],
        "per_file": per_file,
    }


def apply_edit(text: str, edit: dict) -> str:
    rng = edit["range"]
    s_line, s_col = rng["start"]["line"], rng["start"]["character"]
    e_line, e_col = rng["end"]["line"], rng["end"]["character"]
    new_text = edit["newText"]

    def to_off(t_line: int, t_col: int) -> int:
        line = col = 0
        for idx, ch in enumerate(text):
            if line == t_line and col == t_col:
                return idx
            if ch == "\n":
                if line == t_line:
                    return idx
                line += 1
                col = 0
            else:
                col += 1
        return len(text)

    so = to_off(s_line, s_col)
    eo = to_off(e_line, e_col)
    return text[:so] + new_text + text[eo:]


def bench_cross_file_usability(ilvm_bin: Path, workspace_on: bool) -> dict:
    tmp = Path(tempfile.mkdtemp(prefix="ilvm_lsp_bench_"))
    try:
        # 5-language multi-file workspace + compiled ledger + CodeAction targets
        (tmp / "src/conn").mkdir(parents=True)
        rs_state = tmp / "src/conn/state.rs"
        rs_state_src = (
            "pub trait CleanCloseContract {}\n"
            "pub struct Handle(u32);\n"
            "pub struct SplitConn { pub closed: bool, pub active: bool, pub handle: Option<Handle> }\n"
            "impl CleanCloseContract for SplitConn {}\n"
        )
        rs_state.write_text(rs_state_src, encoding="utf-8")
        (tmp / "src/conn/ops.rs").write_text(
            "use super::state::{Handle, SplitConn};\n"
            "impl SplitConn { pub fn open(&mut self) { if self.closed { return; } self.active = true; self.handle = Some(Handle(1)); } }\n",
            encoding="utf-8",
        )
        (tmp / "src/conn/close.rs").write_text(
            "use super::state::SplitConn;\n"
            "impl SplitConn { pub fn close(&mut self) { self.closed = true; self.active = false; } }\n",
            encoding="utf-8",
        )

        (tmp / "spec").mkdir()
        (tmp / "spec/clean_close.ilvm").write_text(
            'module clean_close version 1\nstate CleanCloseContract { closed: bool = false, has_handle: bool = false }\n'
            'invariant INV_CLEAN "no leak" { closed => !has_handle }\nflow close() { closed = true; has_handle = false; return Ok(); }\n',
            encoding="utf-8",
        )
        ledger = tmp / "spec/ledger.ilvm"
        ledger_src = (
            'ledger demo version 1\nobligation INV-D-1 {\n  category: Subtyping,\n  description: "clean close",\n'
            '  contract: "spec/clean_close.ilvm",\n  bind: implements CleanCloseContract,\n  mode: subtyping,\n'
            '  anti_vacuity: "bench",\n}\n'
        )
        ledger.write_text(ledger_src, encoding="utf-8")

        (tmp / "ts").mkdir()
        ts_base = tmp / "ts/base.ts"
        ts_base_src = "export class BaseT { protected timer: ReturnType<typeof setInterval> | null = null; public close(): void { if (this.timer) { clearInterval(this.timer); this.timer = null; } } }\n"
        ts_base.write_text(ts_base_src, encoding="utf-8")
        ts_sub = tmp / "ts/sub.ts"
        ts_sub_src = 'import { BaseT } from "./base";\nexport class SubT extends BaseT { private open = false; private pending = new Map<string, number>(); public start(k: string) { if (this.open) return; this.open = true; this.timer = setInterval(() => {}, 1000); this.pending.set(k, 1); } public close() { this.open = false; this.pending.clear(); super.close(); } }\n'
        ts_sub.write_text(ts_sub_src, encoding="utf-8")

        (tmp / "py").mkdir()
        (tmp / "py/base.py").write_text(
            "class BaseP:\n    def __init__(self):\n        self._task = None\n    def close(self):\n        if self._task is not None:\n            self._task.cancel()\n            self._task = None\n",
            encoding="utf-8",
        )
        py_sub = tmp / "py/sub.py"
        py_sub_src = "from .base import BaseP\nclass SubP(BaseP):\n    def __init__(self):\n        super().__init__()\n        self._active = False\n        self._pending = {}\n    def start(self, k):\n        if self._active: return\n        self._active = True\n        self._task = object()\n        self._pending[k] = 1\n    def close(self):\n        self._active = False\n        self._pending.clear()\n        super().close()\n"
        py_sub.write_text(py_sub_src, encoding="utf-8")

        (tmp / "go_pkg").mkdir()
        go_state = tmp / "go_pkg/state.go"
        go_state_src = 'package conn\nimport "time"\ntype GoConn struct { closed bool; active bool; timer *time.Timer; pending map[string]int }\n'
        go_state.write_text(go_state_src, encoding="utf-8")
        (tmp / "go_pkg/ops.go").write_text(
            'package conn\nimport "time"\nfunc (c *GoConn) Open(k string) { if c.closed { return }; c.active = true; c.timer = time.NewTimer(1); c.pending[k] = 1 }\n',
            encoding="utf-8",
        )
        (tmp / "go_pkg/close.go").write_text(
            "package conn\nfunc (c *GoConn) Close() { c.closed = true; c.active = false; clear(c.pending) }\n",
            encoding="utf-8",
        )

        (tmp / "java/com/demo").mkdir(parents=True)
        (tmp / "java/com/demo/BaseJ.java").write_text(
            "package com.demo;\nimport java.util.Timer;\npublic class BaseJ { protected Timer hb; public void close() { if (hb != null) { hb.cancel(); hb = null; } } }\n",
            encoding="utf-8",
        )
        java_sub = tmp / "java/com/demo/SubJ.java"
        java_sub_src = "package com.demo;\nimport java.util.*;\npublic class SubJ extends BaseJ { private boolean open = false; private final Map<String, Object> m = new HashMap<>(); public void start(String k) { if (open) return; open = true; hb = new Timer(); m.put(k, new Object()); } public void close() { open = false; m.clear(); super.close(); } }\n"
        java_sub.write_text(java_sub_src, encoding="utf-8")

        extra = ["--debounce-ms", "0"] if workspace_on else ["--single-file", "--debounce-ms", "0"]
        cli = LspClient(ilvm_bin, extra)
        cli.initialize(tmp)

        checks: dict[str, bool] = {}

        d_rs, _ = cli.did_open(rs_state, "rust", rs_state_src)
        rs_codes = {d["code"] for d in d_rs["params"]["diagnostics"]}
        checks["rust_split_file_fsm"] = "IMPLICIT_FSM" in rs_codes
        checks["rust_ledger_subtyping"] = "E_SUBTYPE_CONTRACT_VIOLATION" in rs_codes

        d_led, _ = cli.did_open(ledger, "ilvm", ledger_src)
        led_codes = {d["code"] for d in d_led["params"]["diagnostics"]}
        checks["ledger_live_subtyping"] = "E_SUBTYPE_CONTRACT_VIOLATION" in led_codes

        d_ts, _ = cli.did_open(ts_sub, "typescript", ts_sub_src)
        h_ts = cli.request("textDocument/hover", {"textDocument": {"uri": path_to_uri(ts_sub)}, "position": {"line": 0, "character": 0}})["result"]["contents"]["value"]
        checks["ts_cross_file_super_close"] = ("supers=1" in h_ts) and ("ASYMMETRIC_CLEANUP" not in {d["code"] for d in d_ts["params"]["diagnostics"]})

        d_py, _ = cli.did_open(py_sub, "python", py_sub_src)
        h_py = cli.request("textDocument/hover", {"textDocument": {"uri": path_to_uri(py_sub)}, "position": {"line": 0, "character": 0}})["result"]["contents"]["value"]
        checks["py_cross_file_super_close"] = ("supers=1" in h_py) and ("ASYMMETRIC_CLEANUP" not in {d["code"] for d in d_py["params"]["diagnostics"]})

        d_go, _ = cli.did_open(go_state, "go", go_state_src)
        go_codes = {d["code"] for d in d_go["params"]["diagnostics"]}
        checks["go_split_file_package"] = ("IMPLICIT_FSM" in go_codes) and ("ASYMMETRIC_CLEANUP" in go_codes)

        d_java, _ = cli.did_open(java_sub, "java", java_sub_src)
        h_java = cli.request("textDocument/hover", {"textDocument": {"uri": path_to_uri(java_sub)}, "position": {"line": 0, "character": 0}})["result"]["contents"]["value"]
        checks["java_cross_file_super_close"] = ("supers=1" in h_java) and ("ASYMMETRIC_CLEANUP" not in {d["code"] for d in d_java["params"]["diagnostics"]})

        # CodeAction edit-apply-and-recheck validity (3 core actions)
        ca_passed = 0
        ca_total = 3

        # 1. Ambiguous quickfix on single-line .ilvm
        bad_ilvm = tmp / "amb.ilvm"
        bad_src = 'module t version 1\nstate S { x: bool = false }\neffects { mutating w() -> (); }\nflow f() { @c perform w() on { Rejected => { return Err("r"); } }; return Ok(); }\n'
        cli.did_open(bad_ilvm, "ilvm", bad_src)
        acts = cli.request("textDocument/codeAction", {"textDocument": {"uri": path_to_uri(bad_ilvm)}, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 10, "character": 0}}, "context": {"diagnostics": []}})["result"]
        amb_act = next((a for a in acts if "Ambiguous" in a["title"]), None)
        if amb_act:
            edit = list(amb_act["edit"]["changes"].values())[0][0]
            fixed = apply_edit(bad_src, edit)
            d_after, _ = cli.did_save(bad_ilvm, fixed)
            if len(d_after["params"]["diagnostics"]) == 0:
                ca_passed += 1

        # 2. Mined @ilvm-invariant + 3. ADT refactor preview on Rust
        ch_rs = tmp / "chan.rs"
        ch_src = "pub struct Chan { a: bool, b: bool, closed: bool }\nimpl Chan {\n  pub fn new() -> Self { Self { a: false, b: false, closed: false } }\n  pub fn start(&mut self) { if self.closed || self.b { return; } self.a = true; }\n  pub fn ready(&mut self) { if !self.a || self.closed { return; } self.a = false; self.b = true; }\n  pub fn close(&mut self) { self.a = false; self.b = false; self.closed = true; }\n}\n"
        cli.did_open(ch_rs, "rust", ch_src)
        acts_rs = cli.request("textDocument/codeAction", {"textDocument": {"uri": path_to_uri(ch_rs)}, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 10, "character": 0}}, "context": {"diagnostics": []}})["result"]
        inv_act = next((a for a in acts_rs if "Insert @ilvm-invariant" in a["title"]), None)
        if inv_act:
            edit = list(inv_act["edit"]["changes"].values())[0][0]
            with_inv = apply_edit(ch_src, edit)
            cli.did_save(ch_rs, with_inv)
            hv = cli.request("textDocument/hover", {"textDocument": {"uri": path_to_uri(ch_rs)}, "position": {"line": 0, "character": 0}})["result"]["contents"]["value"]
            if "1 invariant(s)" in hv or "2 invariant(s)" in hv:
                ca_passed += 1
        adt_act = next((a for a in acts_rs if "Preview ADT_" in a["title"]), None)
        if adt_act:
            edit = list(adt_act["edit"]["changes"].values())[0][0]
            with_adt = apply_edit(ch_src, edit)
            d_adt, _ = cli.did_save(ch_rs, with_adt)
            if not any("parse" in d["message"].lower() for d in d_adt["params"]["diagnostics"]):
                ca_passed += 1

        cli.close()
        passed = sum(1 for v in checks.values() if v)
        return {
            "cross_file_checks_passed": passed,
            "cross_file_checks_total": len(checks),
            "checks": checks,
            "codeaction_verified_passed": ca_passed,
            "codeaction_verified_total": ca_total,
        }
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main() -> None:
    parser = argparse.ArgumentParser(description="ILVM Project-Wide Multi-File LSP Benchmark (Issue #9)")
    parser.add_argument("--ilvm-bin", default=None)
    parser.add_argument("--out", default=str(HERE / "results/ablation/issue-9.json"))
    args = parser.parse_args()

    ilvm_bin = resolve_ilvm_bin(args.ilvm_bin)
    t0 = time.perf_counter()

    off_lat = bench_real_repo_latency(ilvm_bin, workspace_on=False)
    on_lat = bench_real_repo_latency(ilvm_bin, workspace_on=True)
    off_use = bench_cross_file_usability(ilvm_bin, workspace_on=False)
    on_use = bench_cross_file_usability(ilvm_bin, workspace_on=True)

    commit = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=REPO_ROOT, text=True).strip()
    snapshot = {
        "issue": 9,
        "base_commit": commit,
        "wall_seconds": round(time.perf_counter() - t0, 2),
        "ablation": {
            "off_single_file": {"real_repo_latency": off_lat, "cross_file_usability": off_use},
            "on_workspace": {"real_repo_latency": on_lat, "cross_file_usability": on_use},
        },
    }

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(snapshot, indent=2) + "\n", encoding="utf-8")

    print("=== ILVM PROJECT-WIDE MULTI-FILE LSP BENCHMARK (Issue #9) ===")
    for label, lat, use in [
        ("OFF (--single-file)", off_lat, off_use),
        ("ON  (workspace.rs) ", on_lat, on_use),
    ]:
        print(
            f"  {label} | indexed={lat['indexed_source_files']}src+{lat['indexed_ilvm_files']}ilvm | "
            f"cold_idx={lat['cold_index_ms']}ms | save_p50={lat['save_to_diag_p50_ms']}ms "
            f"p95={lat['save_to_diag_p95_ms']}ms | RSS={lat['peak_rss_mb']}MB | "
            f"10x_coalesced={lat['debounce_10x_burst_coalesced']} | "
            f"cross_file={use['cross_file_checks_passed']}/{use['cross_file_checks_total']} | "
            f"codeactions={use['codeaction_verified_passed']}/{use['codeaction_verified_total']}"
        )
    print(f"Wrote {out_path} (wall={snapshot['wall_seconds']}s)")


if __name__ == "__main__":
    main()
