#!/usr/bin/env python3
"""
Reproducible Open-Source Evaluation Harness for `ilvm fsm-scan` (v0.2.1+).

Capabilities:
  1. `eval` — Downloads exact pre-fix (`base_sha`) and post-fix (`fix_sha`) files for
     every real merged PR in `manifest.json`, runs both L2/L3 AST+CFG (`--ast`) and L1
     lexer ablation, and reports Recall, Fix-Sensitivity, L1-vs-AST ablation, and latency.
  2. `audit-repo <dir> --name <label>` — Runs whole-repo AST+CFG scan on an open-source
     checkout, computes throughput & finding breakdown, and emits a precision-audit sheet.

Zero third-party Python dependencies (standard library only).
"""

from __future__ import annotations

import argparse
import difflib
import json
import os
import re
import subprocess
import sys
import time
import urllib.error
import urllib.request
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
MANIFEST_PATH = HERE / "manifest.json"
CACHE_DIR = HERE / ".cache"
RESULTS_DIR = HERE / "results"


def ensure_ilvm_bin(explicit_bin: str | None) -> Path:
    if explicit_bin:
        p = Path(explicit_bin).resolve()
        if not p.exists():
            raise SystemExit(f"error: --ilvm-bin not found: {p}")
        return p

    target_dir = Path(os.environ.get("CARGO_TARGET_DIR", str(REPO_ROOT / "target")))
    bin_path = target_dir / "release" / "ilvm"
    if not bin_path.exists():
        print(f"[build] compiling release `ilvm` into {target_dir} ...", file=sys.stderr)
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = str(target_dir)
        subprocess.run(
            ["cargo", "build", "--release", "-p", "ilvm-cli"],
            cwd=REPO_ROOT,
            env=env,
            check=True,
        )
    return bin_path


def fetch_github_file(repo: str, sha: str, file_path: str, dest: Path) -> Path:
    if dest.exists() and dest.stat().st_size > 0:
        return dest
    dest.parent.mkdir(parents=True, exist_ok=True)
    url = f"https://raw.githubusercontent.com/{repo}/{sha}/{file_path}"
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "ilvm-oss-eval/0.2.1"})
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = resp.read()
        dest.write_bytes(data)
        return dest
    except urllib.error.URLError:
        # Fallback to `gh api` when authenticated
        res = subprocess.run(
            [
                "gh",
                "api",
                "-H",
                "Accept: application/vnd.github.raw",
                f"repos/{repo}/contents/{file_path}?ref={sha}",
            ],
            capture_output=True,
            check=True,
        )
        dest.write_bytes(res.stdout)
        return dest


def run_ast_scan(ilvm_bin: Path, target: Path) -> tuple[dict, float]:
    t0 = time.perf_counter()
    res = subprocess.run(
        [str(ilvm_bin), "fsm-scan", str(target), "--ast", "--format", "json"],
        capture_output=True,
        text=True,
        check=True,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return json.loads(res.stdout), elapsed_ms


def run_l1_scan(ilvm_bin: Path, target: Path) -> tuple[dict, float]:
    t0 = time.perf_counter()
    res = subprocess.run(
        [str(ilvm_bin), "fsm-scan", str(target), "--format", "json"],
        capture_output=True,
        text=True,
        check=True,
    )
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return json.loads(res.stdout), elapsed_ms


def matches_target(finding: dict, target_type: str, target_method: str | None) -> bool:
    if finding.get("type_name") != target_type:
        return False
    if target_method:
        f_method = finding.get("method_name")
        if f_method is not None:
            parts = [p.strip() for p in f_method.split(",")]
            if target_method not in parts and target_method != f_method:
                return False
    return True


def cmd_eval(args: argparse.Namespace) -> int:
    ilvm_bin = ensure_ilvm_bin(args.ilvm_bin)
    manifest_path = Path(args.manifest).resolve() if args.manifest else MANIFEST_PATH
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    cases = manifest["cases"]

    rows = []
    for case in cases:
        cid = case["id"]
        repo = case["repo"]
        file_path = case["file_path"]
        ext = Path(file_path).suffix
        base_file = fetch_github_file(
            repo, case["base_sha"], file_path, CACHE_DIR / cid / f"base{ext}"
        )
        fix_file = fetch_github_file(
            repo, case["fix_sha"], file_path, CACHE_DIR / cid / f"fix{ext}"
        )

        pre_rep, pre_ms = run_ast_scan(ilvm_bin, base_file)
        post_rep, post_ms = run_ast_scan(ilvm_bin, fix_file)

        target_type = case["target_type"]
        target_method = case.get("target_method")
        expected_kinds = set(case["expected_kinds"])
        cfg_or_cleanup_kinds = {
            "EARLY_RETURN_STATE_TEAR",
            "ASYNC_AWAIT_CANCEL_UNSAFE",
            "ASYMMETRIC_CLEANUP",
            "MISSING_TEARDOWN_CLEANUP",
        }

        pre_target_findings = [
            f for f in pre_rep["findings"] if matches_target(f, target_type, target_method)
        ]
        post_target_findings = [
            f for f in post_rep["findings"] if matches_target(f, target_type, target_method)
        ]

        pre_expected_hits = [
            f for f in pre_target_findings if f["kind"] in expected_kinds
        ]
        pre_hit = len(pre_expected_hits) > 0

        # Compute exact PR diff changed lines (+/- only, excluding headers/context) and changed base hunks
        base_lines = base_file.read_text(encoding="utf-8", errors="replace").splitlines()
        fix_lines = fix_file.read_text(encoding="utf-8", errors="replace").splitlines()
        diff_lines = list(difflib.unified_diff(base_lines, fix_lines, n=0))
        changed_code_lines = [
            dl[1:]
            for dl in diff_lines
            if (dl.startswith("+") or dl.startswith("-"))
            and not dl.startswith("+++")
            and not dl.startswith("---")
        ]
        changed_code_text = "\n".join(changed_code_lines)
        touched_base_lines: set[int] = set()
        for dl in diff_lines:
            m = re.match(r"^@@ -(\d+)(?:,(\d+))?", dl)
            if m:
                start = int(m.group(1))
                cnt = int(m.group(2)) if m.group(2) else 1
                for ln in range(max(1, start - 3), start + max(1, cnt) + 4):
                    touched_base_lines.add(ln)

        # Check fix sensitivity and strict PR-diff causality on localized CFG/cleanup findings
        pre_cfg_hits = [
            f for f in pre_expected_hits if f["kind"] in cfg_or_cleanup_kinds
        ]
        post_cfg_hits = [
            f
            for f in post_target_findings
            if f["kind"] in {h["kind"] for h in pre_cfg_hits}
        ]
        causal_matched_fields: set[str] = set()
        causal_line_hit = False
        field_cleared_fields: set[str] = set()
        for pf in pre_cfg_hits:
            if pf.get("line") in touched_base_lines:
                causal_line_hit = True
            post_same_kind_fields = {
                fld
                for qf in post_cfg_hits
                if qf["kind"] == pf["kind"]
                for fld in qf.get("fields", [])
            }
            for fld in pf.get("fields", []):
                clean_fld = fld.split(":")[0].lstrip("#")
                if clean_fld and re.search(r"\b" + re.escape(clean_fld) + r"\b", changed_code_text):
                    causal_matched_fields.add(fld)
                    if fld not in post_same_kind_fields:
                        field_cleared_fields.add(fld)
        causal_field_hit = len(causal_matched_fields) > 0
        causal_field_or_line_hit = causal_field_hit or causal_line_hit
        field_level_cleared = len(field_cleared_fields) > 0

        if pre_cfg_hits:
            if not post_cfg_hits:
                fix_status = "CLEARED"
            elif field_level_cleared:
                fix_status = "PARTIAL_CLEARED"
            else:
                fix_status = "STILL_PRESENT"
        elif pre_hit:
            # Structural IMPLICIT_FSM hit — check whether the patch removed the implicit FSM
            post_struct = [
                f for f in post_target_findings if f["kind"] == "IMPLICIT_FSM"
            ]
            fix_status = "REFACTORED" if not post_struct else "STRUCTURAL_REMAINS"
        else:
            fix_status = "MISSED"

        # L1 lexer ablation (Rust only; L1 does not support TypeScript)
        l1_hit = False
        if case["language"] == "rust":
            l1_rep, _ = run_l1_scan(ilvm_bin, base_file)
            l1_hit = any(
                s.get("struct_name") == target_type
                for s in l1_rep.get("implicit_suspects", [])
            )

        rows.append(
            {
                "id": cid,
                "repo": repo,
                "pr": case["pr"],
                "language": case["language"],
                "domain": case["domain"],
                "bug_class": case["bug_class"],
                "target_type": target_type,
                "target_method": target_method,
                "expected_kinds": sorted(expected_kinds),
                "pre_hit": pre_hit,
                "pre_matched_kinds": sorted({f["kind"] for f in pre_expected_hits}),
                "pre_matched_patterns": sorted(
                    {p for f in pre_expected_hits for p in f.get("patterns", [])}
                ),
                "localized_cfg_hit": len(pre_cfg_hits) > 0,
                "causal_field_hit": causal_field_hit,
                "causal_field_or_line_hit": causal_field_or_line_hit,
                "causal_matched_fields": sorted(causal_matched_fields),
                "field_level_cleared": field_level_cleared,
                "field_cleared_fields": sorted(field_cleared_fields),
                "pre_all_file_findings": len(pre_rep["findings"]),
                "post_all_file_findings": len(post_rep["findings"]),
                "fix_status": fix_status,
                "l1_ablation_hit": l1_hit,
                "pre_ms": round(pre_ms, 2),
                "post_ms": round(post_ms, 2),
                "parse_errors": pre_rep.get("parse_errors", [])
                + post_rep.get("parse_errors", []),
            }
        )

    total = len(rows)
    hits = sum(1 for r in rows if r["pre_hit"])
    rust_rows = [r for r in rows if r["language"] == "rust"]
    ts_rows = [r for r in rows if r["language"] == "typescript"]
    py_rows = [r for r in rows if r["language"] == "python"]
    rust_hits = sum(1 for r in rust_rows if r["pre_hit"])
    ts_hits = sum(1 for r in ts_rows if r["pre_hit"])
    py_hits = sum(1 for r in py_rows if r["pre_hit"])
    l1_hits = sum(1 for r in rows if r["l1_ablation_hit"])
    cfg_rows = [r for r in rows if r["localized_cfg_hit"]]
    cfg_cleared = sum(1 for r in cfg_rows if r["fix_status"] == "CLEARED")
    causal_field_hits = sum(1 for r in rows if r["causal_field_hit"])
    causal_field_or_line_hits = sum(1 for r in rows if r["causal_field_or_line_hit"])
    field_cleared_hits = sum(1 for r in rows if r["field_level_cleared"])
    repos_covered = sorted({r["repo"] for r in rows})
    avg_ms = sum(r["pre_ms"] for r in rows) / max(1, total)

    summary = {
        "total_cases": total,
        "repos_covered": len(repos_covered),
        "repo_list": repos_covered,
        "ast_cfg_hits": hits,
        "ast_cfg_recall_pct": round(100.0 * hits / max(1, total), 1),
        "localized_cfg_total": len(cfg_rows),
        "localized_cfg_recall_pct": round(100.0 * len(cfg_rows) / max(1, total), 1),
        "causal_field_hits": causal_field_hits,
        "causal_field_recall_pct": round(100.0 * causal_field_hits / max(1, total), 1),
        "causal_field_or_line_hits": causal_field_or_line_hits,
        "causal_field_or_line_recall_pct": round(
            100.0 * causal_field_or_line_hits / max(1, total), 1
        ),
        "field_level_cleared_hits": field_cleared_hits,
        "field_level_cleared_pct": round(100.0 * field_cleared_hits / max(1, total), 1),
        "rust_hits": rust_hits,
        "rust_total": len(rust_rows),
        "ts_hits": ts_hits,
        "ts_total": len(ts_rows),
        "py_hits": py_hits,
        "py_total": len(py_rows),
        "l1_lexer_ablation_hits": l1_hits,
        "l1_lexer_ablation_recall_pct": round(100.0 * l1_hits / max(1, total), 1),
        "localized_cfg_fix_cleared": cfg_cleared,
        "avg_scan_ms": round(avg_ms, 2),
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    stem = args.out_prefix or "latest_eval"
    out_json = RESULTS_DIR / f"{stem}.json"
    out_json.write_text(
        json.dumps({"summary": summary, "cases": rows}, indent=2) + "\n",
        encoding="utf-8",
    )

    md_lines = [
        f"# ILVM v0.2.5 Open-Source Historical Bug Evaluation ({stem})",
        "",
        f"- **Repositories**: {summary['repos_covered']} ({', '.join(repos_covered)})",
        f"- **Denominator (Total Real Merged Bug-Fix PRs)**: {total} (Rust={len(rust_rows)}, TypeScript={len(ts_rows)}, Python={len(py_rows)})",
        f"- **Tier 1 — Class Radar Recall (`IMPLICIT_FSM` + CFG)**: **{hits}/{total} ({summary['ast_cfg_recall_pct']}%)** "
        f"(Rust={rust_hits}/{len(rust_rows)}, TypeScript={ts_hits}/{len(ts_rows)}, Python={py_hits}/{len(py_rows)})",
        f"- **Tier 2 — Localized CFG/Cleanup Recall (excl. `IMPLICIT_FSM`)**: **{len(cfg_rows)}/{total} ({summary['localized_cfg_recall_pct']}%)**",
        f"- **Tier 3 — Causal PR-Diff Overlap Recall**: field-exact **{causal_field_hits}/{total} ({summary['causal_field_recall_pct']}%)** | "
        f"field-or-line **{causal_field_or_line_hits}/{total} ({summary['causal_field_or_line_recall_pct']}%)**",
        f"- **Tier 4 — Field-Level Fix-Cleared Recall**: **{field_cleared_hits}/{total} ({summary['field_level_cleared_pct']}%)** "
        f"(whole-alert cleared: {cfg_cleared}/{len(cfg_rows)})",
        f"- **L1 Lexer Ablation Recall**: {l1_hits}/{total} ({summary['l1_lexer_ablation_recall_pct']}%)",
        f"- **Average Scan Latency**: {summary['avg_scan_ms']} ms/file",
        "",
        "| ID | Repo | PR | Lang | Target | Expected | Pre-Fix | Causal Diff | Post-Fix | L1 | Time |",
        "|---|---|---:|---|---|---|---|---|---|---|---|",
    ]
    for r in rows:
        tgt = (
            f"`{r['target_type']}::{r['target_method']}`"
            if r["target_method"]
            else f"`{r['target_type']}`"
        )
        matched = (
            "HIT (" + ",".join(r["pre_matched_kinds"]) + ")"
            if r["pre_hit"]
            else "MISS"
        )
        if r["field_level_cleared"]:
            causal = f"CLEARED ({','.join(r['field_cleared_fields'])})"
        elif r["causal_field_hit"]:
            causal = f"FIELD ({','.join(r['causal_matched_fields'])})"
        elif r["causal_field_or_line_hit"]:
            causal = "LINE_NEAR"
        elif r["localized_cfg_hit"]:
            causal = "UNRELATED"
        elif r["pre_hit"]:
            causal = "RADAR_ONLY"
        else:
            causal = "-"
        l1 = "HIT" if r["l1_ablation_hit"] else "MISS"
        md_lines.append(
            f"| `{r['id']}` | `{r['repo']}` | #{r['pr']} | {r['language']} | {tgt} | "
            f"{','.join(r['expected_kinds'])} | {matched} | {causal} | {r['fix_status']} | {l1} | {r['pre_ms']}ms |"
        )
    out_md = RESULTS_DIR / f"{stem}.md"
    out_md.write_text("\n".join(md_lines) + "\n", encoding="utf-8")

    print("\n".join(md_lines))
    return 0


def cmd_audit_repo(args: argparse.Namespace) -> int:
    ilvm_bin = ensure_ilvm_bin(args.ilvm_bin)
    repo_dir = Path(args.repo_dir).resolve()
    if not repo_dir.exists():
        raise SystemExit(f"error: repo dir does not exist: {repo_dir}")

    rep, elapsed_ms = run_ast_scan(ilvm_bin, repo_dir)
    findings = rep["findings"]
    by_kind = Counter(f["kind"] for f in findings)
    by_pat = Counter(p for f in findings for p in f.get("patterns", []))
    files_scanned = rep["files_scanned"]
    fps = files_scanned / max(elapsed_ms / 1000.0, 1e-6)

    audit = {
        "name": args.name,
        "path": str(repo_dir),
        "files_scanned": files_scanned,
        "rust_files": rep["rust_files"],
        "ts_files": rep["ts_files"],
        "py_files": rep.get("py_files", 0),
        "parse_errors": len(rep["parse_errors"]),
        "elapsed_ms": round(elapsed_ms, 2),
        "files_per_sec": round(fps, 1),
        "total_findings": len(findings),
        "high_findings": rep["high_finding_count"],
        "by_kind": dict(sorted(by_kind.items())),
        "by_pattern": dict(sorted(by_pat.items())),
        "findings": findings,
    }

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    safe_name = args.name.replace("/", "__")
    (RESULTS_DIR / f"repo_{safe_name}.json").write_text(
        json.dumps(audit, indent=2) + "\n", encoding="utf-8"
    )

    print(
        f"[{args.name}] files={files_scanned} (rs={rep['rust_files']}, ts={rep['ts_files']}, py={rep.get('py_files', 0)}), "
        f"parse_err={len(rep['parse_errors'])}, time={audit['elapsed_ms']}ms ({audit['files_per_sec']} files/s), "
        f"findings={len(findings)} (HIGH={rep['high_finding_count']}), "
        f"by_kind={audit['by_kind']}, by_pattern={audit['by_pattern']}"
    )
    for f in findings[: args.top]:
        meth = f"::{f['method_name']}" if f.get("method_name") else ""
        print(
            f"  - [{f['severity']}][{f['kind']}] {f['file']}:{f['line']} `{f['type_name']}{meth}` — {f['summary'][:120]}"
        )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="ILVM OSS Benchmark & Repo Audit Harness")
    parser.add_argument("--ilvm-bin", default=None, help="Path to compiled `ilvm` binary")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_eval = sub.add_parser("eval", help="Evaluate pre-fix/post-fix historical PR corpus")
    p_eval.add_argument("--manifest", default=None, help="Path to manifest JSON")
    p_eval.add_argument("--out-prefix", default=None, help="Output filename prefix in results/")

    p_repo = sub.add_parser("audit-repo", help="Scan a full open-source repository checkout")
    p_repo.add_argument("repo_dir", help="Path to checked-out repo or src directory")
    p_repo.add_argument("--name", required=True, help="Repository label (e.g. quinn-rs/quinn)")
    p_repo.add_argument("--top", type=int, default=20, help="Show top N findings")

    args = parser.parse_args()
    if args.cmd == "eval":
        return cmd_eval(args)
    return cmd_audit_repo(args)


if __name__ == "__main__":
    raise SystemExit(main())
