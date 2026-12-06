#!/usr/bin/env python3
"""
Executable Baseline Comparison Harness for the Frozen 25-PR OSS Benchmark (`manifest.json`).

Compares on the exact same 25 pre-fix files across 13 repositories:
  1. `clippy_bools`   — Rust Clippy `clippy::struct_excessive_bools` exact rule
                        (>=4 plain `bool` fields in a struct without `#[allow]`).
  2. `semgrep_pat`    — Syntactic pattern-matching baseline mirroring `semgrep_baseline.yml`
                        (runs real `semgrep` CLI if installed, otherwise executes exact equivalent
                        syntactic regex/block matchers per file).
  3. `ilvm_l1_lexer`  — `ilvm fsm-scan` L1 lexer-only ablation (no AST, no CFG, no TS).
  4. `ilvm_v022_pure` — `ilvm fsm-scan --ast` v0.2.2 zero-wordlist alpha-invariant pure
                        data-flow + path-sensitive CFG.

Zero third-party Python dependencies.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
MANIFEST = json.loads((HERE / "manifest.json").read_text(encoding="utf-8"))
CACHE_DIR = HERE / ".cache"
RESULTS_DIR = HERE / "results"


def ensure_ilvm() -> Path:
    target_dir = Path(os.environ.get("CARGO_TARGET_DIR", str(REPO_ROOT / "target")))
    p = target_dir / "release" / "ilvm"
    if not p.exists():
        raise SystemExit(f"release binary not found at {p}; run fetch_and_eval.py eval first")
    return p


def extract_struct_body(src: str, target_type: str) -> tuple[bool, str]:
    """Extract Rust struct body & whether `#[allow(clippy::struct_excessive_bools)]` precedes it."""
    m = re.search(
        rf"((?:#\[[^\]]*\]\s*)*)(?:pub(?:\([^)]*\))?\s+)?struct\s+{re.escape(target_type)}\b[^{{;]*\{{",
        src,
    )
    if not m:
        return False, ""
    attrs = m.group(1) or ""
    suppressed = "struct_excessive_bools" in attrs
    start = m.end()
    depth = 1
    i = start
    while i < len(src) and depth > 0:
        if src[i] == "{":
            depth += 1
        elif src[i] == "}":
            depth -= 1
        i += 1
    return suppressed, src[start : max(start, i - 1)]


def baseline_clippy_excessive_bools(src: str, lang: str, target_type: str) -> tuple[bool, str]:
    """Exact semantics of `clippy::struct_excessive_bools` (Rust pedantic lint, threshold = 4)."""
    if lang != "rust":
        return False, "N/A (Rust-only)"
    suppressed, body = extract_struct_body(src, target_type)
    if not body:
        return False, "no struct body"
    plain_bools = re.findall(r":\s*bool\b", body)
    if len(plain_bools) >= 4 and not suppressed:
        return True, f"HIT ({len(plain_bools)} plain bools)"
    if suppressed:
        return False, f"SUPPRESSED ({len(plain_bools)} bools + #[allow])"
    return False, f"MISS ({len(plain_bools)} plain bools < 4)"


def baseline_semgrep_patterns(path: Path, src: str, lang: str, target_type: str) -> tuple[bool, str]:
    """Runs real `semgrep` CLI if installed; otherwise executes exact syntactic rules from semgrep_baseline.yml."""
    if shutil.which("semgrep"):
        res = subprocess.run(
            ["semgrep", "--config", str(HERE / "semgrep_baseline.yml"), "--json", str(path)],
            capture_output=True,
            text=True,
        )
        if res.returncode in (0, 1):
            data = json.loads(res.stdout)
            hits = data.get("results", [])
            return bool(hits), f"semgrep({len(hits)})"

    if lang == "rust":
        suppressed, _ = extract_struct_body(src, target_type)
        if suppressed:
            return True, "HIT (allow-bools attr)"
        # Check `impl Future for TargetType` containing unguarded `)?`
        m = re.search(rf"impl[^{{]*Future\s+for\s+{re.escape(target_type)}\b", src)
        if m:
            tail = src[m.start() : m.start() + 3000]
            if re.search(r"\.\w+\([^)]*\)\?", tail) and "inspect_err" not in tail:
                return True, "HIT (Future::poll ?)"
        return False, "MISS"

    # TypeScript / JS: syntactic `setInterval(` without `clearInterval` in same class
    if "setInterval(" in src and "clearInterval(" not in src:
        return True, "HIT (unmatched setInterval)"
    return False, "MISS"


def main() -> int:
    ilvm = ensure_ilvm()
    cases = MANIFEST["cases"]
    eval_data = json.loads((RESULTS_DIR / "latest_eval.json").read_text(encoding="utf-8"))
    eval_by_id = {c["id"]: c for c in eval_data["cases"]}

    rows = []
    t_clippy = t_semgrep = t_l1 = t_ilvm = 0.0

    for c in cases:
        cid = c["id"]
        lang = c["language"]
        ext = Path(c["file_path"]).suffix
        base_file = CACHE_DIR / cid / f"base{ext}"
        src = base_file.read_text(encoding="utf-8")

        t0 = time.perf_counter()
        c_hit, c_note = baseline_clippy_excessive_bools(src, lang, c["target_type"])
        t_clippy += (time.perf_counter() - t0) * 1000.0

        t0 = time.perf_counter()
        s_hit, s_note = baseline_semgrep_patterns(base_file, src, lang, c["target_type"])
        t_semgrep += (time.perf_counter() - t0) * 1000.0

        ev = eval_by_id[cid]
        l1_hit = ev["l1_ablation_hit"]
        ilvm_hit = ev["pre_hit"]
        t_ilvm += ev["pre_ms"]

        rows.append(
            {
                "id": cid,
                "repo": c["repo"],
                "pr": c["pr"],
                "lang": lang,
                "target": c["target_type"],
                "clippy_hit": c_hit,
                "clippy_note": c_note,
                "semgrep_hit": s_hit,
                "semgrep_note": s_note,
                "l1_hit": l1_hit,
                "ilvm_hit": ilvm_hit,
                "ilvm_kinds": ev["pre_matched_kinds"],
            }
        )

    n = len(rows)
    n_rs = sum(1 for r in rows if r["lang"] == "rust")
    n_ts = sum(1 for r in rows if r["lang"] == "typescript")

    def stats(key: str) -> dict:
        tot = sum(1 for r in rows if r[key])
        rs = sum(1 for r in rows if r["lang"] == "rust" and r[key])
        ts = sum(1 for r in rows if r["lang"] == "typescript" and r[key])
        return {
            "total": tot,
            "pct": round(100.0 * tot / n, 1),
            "rust": rs,
            "rust_pct": round(100.0 * rs / n_rs, 1),
            "ts": ts,
            "ts_pct": round(100.0 * ts / n_ts, 1),
        }

    summary = {
        "n": n,
        "n_rust": n_rs,
        "n_ts": n_ts,
        "clippy_struct_excessive_bools": stats("clippy_hit"),
        "semgrep_syntactic_patterns": stats("semgrep_hit"),
        "ilvm_l1_lexer_ablation": stats("l1_hit"),
        "ilvm_v022_pure_dataflow": stats("ilvm_hit"),
        "avg_ilvm_ms": round(t_ilvm / n, 2),
    }

    (RESULTS_DIR / "baseline_comparison.json").write_text(
        json.dumps({"summary": summary, "cases": rows}, indent=2) + "\n", encoding="utf-8"
    )

    lines = [
        "# Baseline Comparison on Frozen 25-PR Open-Source Corpus (13 Repositories)",
        "",
        "| Tool / Configuration | Languages | Wordlists | Overall Recall (25 PRs) | Rust (15 PRs) | TS/JS (10 PRs) |",
        "|---|---|---:|---:|---:|---:|",
        f"| `clippy::struct_excessive_bools` (Rust pedantic) | Rust only | N/A | `{summary['clippy_struct_excessive_bools']['total']}/25` (**{summary['clippy_struct_excessive_bools']['pct']}%**) | `{summary['clippy_struct_excessive_bools']['rust']}/15` ({summary['clippy_struct_excessive_bools']['rust_pct']}%) | N/A (0/10) |",
        f"| Syntactic Pattern Baseline (`semgrep_baseline.yml`) | Rust + TS | Patterns | `{summary['semgrep_syntactic_patterns']['total']}/25` (**{summary['semgrep_syntactic_patterns']['pct']}%**) | `{summary['semgrep_syntactic_patterns']['rust']}/15` ({summary['semgrep_syntactic_patterns']['rust_pct']}%) | `{summary['semgrep_syntactic_patterns']['ts']}/10` ({summary['semgrep_syntactic_patterns']['ts_pct']}%) |",
        f"| `ilvm` L1 Lexer Ablation (`fsm-scan`) | Rust only | Yes | `{summary['ilvm_l1_lexer_ablation']['total']}/25` (**{summary['ilvm_l1_lexer_ablation']['pct']}%**) | `{summary['ilvm_l1_lexer_ablation']['rust']}/15` ({summary['ilvm_l1_lexer_ablation']['rust_pct']}%) | N/A (0/10) |",
        f"| **`ilvm v0.2.2` Pure Data-Flow + Path-Sensitive CFG** | **Rust + TS/JS** | **0 words** | **`{summary['ilvm_v022_pure_dataflow']['total']}/25` ({summary['ilvm_v022_pure_dataflow']['pct']}%)** | **`{summary['ilvm_v022_pure_dataflow']['rust']}/15` ({summary['ilvm_v022_pure_dataflow']['rust_pct']}%)** | **`{summary['ilvm_v022_pure_dataflow']['ts']}/10` ({summary['ilvm_v022_pure_dataflow']['ts_pct']}%)** |",
        "",
        "## Per-PR Breakdown",
        "",
        "| ID | Repo | Lang | Target | Clippy Bools | Semgrep Patterns | ILVM L1 Lexer | ILVM v0.2.2 Pure |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for r in rows:
        lines.append(
            f"| `{r['id']}` | `{r['repo']}` | {r['lang']} | `{r['target']}` | "
            f"{r['clippy_note']} | {r['semgrep_note']} | "
            f"{'HIT' if r['l1_hit'] else 'MISS'} | "
            f"{'HIT (' + ','.join(r['ilvm_kinds']) + ')' if r['ilvm_hit'] else 'MISS'} |"
        )
    out_md = HERE / "BASELINE_COMPARISON.md"
    out_md.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
