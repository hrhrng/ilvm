#!/usr/bin/env python3
"""
Reproducible Go & Java Real-OSS Benchmark & Blind Hold-Out Evaluation Harness (Issue #8).

Evaluates 4 verification layers across strictly separated Go & Java Dev and Permanently Blind
Hold-Out splits (6 Dev repos + 24 Dev PRs; 6 Blind Hold-Out repos + 24 Blind Hold-Out PRs):
  1. Whole-repo sweep (`L1` lexer vs `AST+CFG --ast`): files, parse errors, files/sec, alert counts.
  2. Historical merged PR recall (`L1` vs `AST+CFG --ast`): pre-fix hit rate, fix-sensitivity, parse errors.
  3. Tier 2 BFS (`fsm-check --diff-base --concurrency 2` + `--suggest-invariants`): extractability,
     symmetric TP/FP/Specificity, auto-mined invariant counts.
  4. Tier 2.8 CEGAR (`fsm-check --verify-repro`): live confirmation / refutation / inconclusive counts.

Strict Blind Hold-Out Anti-Contamination:
  - When running on the Blind Hold-Out split, NEVER prints source snippets, file-level findings,
    or per-case diagnostics — emits aggregate integer counts ONLY.

Zero third-party Python dependencies (standard library only).
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import time
import urllib.error
import urllib.request
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
CACHE_DIR = HERE / ".cache"
REPOS_DIR = HERE / "repos"
ABLATION_OUT = HERE / "results" / "ablation" / "issue-8.json"

DEV_REPOS = [
    ("nats-io/nats.go", "go_java_dev/nats_go", "go"),
    ("hashicorp/raft", "go_java_dev/hashicorp_raft", "go"),
    ("quic-go/quic-go", "go_java_dev/quic_go", "go"),
    ("brettwooldridge/HikariCP", "go_java_dev/hikaricp", "java"),
    ("lettuce-io/lettuce-core", "go_java_dev/lettuce_core", "java"),
    ("resilience4j/resilience4j", "go_java_dev/resilience4j", "java"),
]

HOLDOUT_REPOS = [
    ("redis/go-redis", "go_java_holdout/go_redis", "go"),
    ("grpc/grpc-go", "go_java_holdout/grpc_go", "go"),
    ("hashicorp/yamux", "go_java_holdout/yamux", "go"),
    ("redis/jedis", "go_java_holdout/jedis", "java"),
    ("apache/httpcomponents-client", "go_java_holdout/httpcomponents_client", "java"),
    ("eclipse-vertx/vert.x", "go_java_holdout/vertx", "java"),
]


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
    raise SystemExit("error: release `ilvm` binary not found; build with `cargo build --release -p ilvm-cli`")


def ensure_cloned(repos: list[tuple[str, str, str]]) -> None:
    for repo, rel_dir, _ in repos:
        dest = REPOS_DIR / rel_dir
        if (dest / ".git").exists():
            continue
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            ["git", "clone", "--depth", "1", "--quiet", f"https://github.com/{repo}.git", str(dest)],
            check=True,
        )


def fetch_github_file(repo: str, sha: str, file_path: str, dest: Path) -> Path:
    if dest.exists() and dest.stat().st_size > 0:
        return dest
    dest.parent.mkdir(parents=True, exist_ok=True)
    url = f"https://raw.githubusercontent.com/{repo}/{sha}/{file_path}"
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "ilvm-go-java-eval/0.6.0"})
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = resp.read()
        dest.write_bytes(data)
        return dest
    except urllib.error.URLError:
        res = subprocess.run(
            [
                "gh", "api", "-H", "Accept: application/vnd.github.raw",
                f"repos/{repo}/contents/{file_path}?ref={sha}",
            ],
            capture_output=True,
            check=True,
        )
        dest.write_bytes(res.stdout)
        return dest


def run_scan(ilvm_bin: Path, target: Path, ast: bool, env: dict[str, str]) -> tuple[dict, float]:
    cmd = [str(ilvm_bin), "fsm-scan", str(target), "--format", "json"]
    if ast:
        cmd.append("--ast")
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True, env=env)
    ms = (time.perf_counter() - t0) * 1000.0
    if res.returncode != 0 or not res.stdout.strip().startswith("{"):
        return {"files_scanned": 0, "parse_errors": ["CLI_ERROR"], "findings": []}, ms
    return json.loads(res.stdout), ms


def run_diff_check(
    ilvm_bin: Path, head: Path, base: Path, target_type: str, env: dict[str, str]
) -> tuple[dict | None, float]:
    cmd = [
        str(ilvm_bin), "fsm-check", str(head), "--type", target_type,
        "--diff-base", str(base), "--concurrency", "2", "--format", "json",
    ]
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True, env=env)
    ms = (time.perf_counter() - t0) * 1000.0
    if not res.stdout.strip().startswith("{"):
        return None, ms
    return json.loads(res.stdout), ms


def run_suggest(
    ilvm_bin: Path, target: Path, target_type: str, env: dict[str, str]
) -> dict | None:
    cmd = [
        str(ilvm_bin), "fsm-check", str(target), "--type", target_type,
        "--suggest-invariants", "--format", "json",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, env=env)
    if not res.stdout.strip().startswith("["):
        return None
    arr = json.loads(res.stdout)
    return arr[0]["report"] if arr else None


def run_verify_repro(
    ilvm_bin: Path, target: Path, target_type: str, env: dict[str, str]
) -> dict:
    cmd = [
        str(ilvm_bin), "fsm-check", str(target), "--type", target_type, "--verify-repro",
    ]
    c_env = env.copy()
    c_env["ILVM_CEGAR_TIMEOUT_SECS"] = "15"
    t0 = time.perf_counter()
    res = subprocess.run(cmd, capture_output=True, text=True, env=c_env)
    ms = round((time.perf_counter() - t0) * 1000.0, 1)
    out = res.stdout
    return {
        "confirmed": out.count("CEGAR-CONFIRMED ON REAL CODE"),
        "refuted": out.count("[CEGAR-REFUTED]"),
        "inconclusive": out.count("[CEGAR-INCONCLUSIVE]"),
        "ms": ms,
    }


def eval_repo_sweep(
    ilvm_bin: Path, repos: list[tuple[str, str, str]], env: dict[str, str]
) -> dict:
    rows = []
    tot_files = tot_perr = tot_l1 = tot_ast = 0
    tot_ms_ast = tot_ms_l1 = 0.0
    tot_by_kind: Counter = Counter()

    for label, rel_dir, lang in repos:
        path = REPOS_DIR / rel_dir
        l1_rep, l1_ms = run_scan(ilvm_bin, path, ast=False, env=env)
        ast_rep, ast_ms = run_scan(ilvm_bin, path, ast=True, env=env)
        files = int(ast_rep.get("files_scanned", 0))
        perr_raw = ast_rep.get("parse_errors", [])
        perr = len(perr_raw) if isinstance(perr_raw, list) else int(perr_raw)
        l1_cnt = len(l1_rep.get("findings", []))
        findings = ast_rep.get("findings", [])
        by_kind = Counter(f["kind"] for f in findings)
        fps = round(files / max(ast_ms / 1000.0, 1e-6), 1)
        density = round(100.0 * len(findings) / max(1, files), 2)

        tot_files += files
        tot_perr += perr
        tot_l1 += l1_cnt
        tot_ast += len(findings)
        tot_ms_ast += ast_ms
        tot_ms_l1 += l1_ms
        tot_by_kind.update(by_kind)

        rows.append({
            "repo": label,
            "language": lang,
            "files_scanned": files,
            "parse_errors": perr,
            "l1_findings": l1_cnt,
            "ast_findings": len(findings),
            "ast_ms": round(ast_ms, 1),
            "l1_ms": round(l1_ms, 1),
            "files_per_sec": fps,
            "alerts_per_100_files": density,
            "by_kind": dict(sorted(by_kind.items())),
        })

    return {
        "total_files": tot_files,
        "total_parse_errors": tot_perr,
        "total_l1_findings": tot_l1,
        "total_ast_findings": tot_ast,
        "total_ast_ms": round(tot_ms_ast, 1),
        "aggregate_files_per_sec": round(tot_files / max(tot_ms_ast / 1000.0, 1e-6), 1),
        "alerts_per_100_files": round(100.0 * tot_ast / max(1, tot_files), 2),
        "by_kind": dict(sorted(tot_by_kind.items())),
        "repos": rows,
    }


def eval_pr_manifest(
    ilvm_bin: Path, manifest_path: Path, env: dict[str, str], is_blind: bool
) -> dict:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    cases = manifest["cases"]

    l1_hits = ast_hits = ast_any_target_hits = ast_fix_cleared = 0
    ast_parse_errs = 0
    bfs_ext = bfs_tp = bfs_fp = 0
    suggest_total_candidates = suggest_extractable = 0
    cegar_confirmed = cegar_refuted = cegar_inconclusive = 0

    by_lang: dict[str, dict] = {
        "go": {"total": 0, "l1_hits": 0, "ast_hits": 0, "bfs_ext": 0, "bfs_tp": 0, "bfs_fp": 0},
        "java": {"total": 0, "l1_hits": 0, "ast_hits": 0, "bfs_ext": 0, "bfs_tp": 0, "bfs_fp": 0},
    }
    details = []

    for c in cases:
        cid = c["id"]
        lang = c["language"]
        ext = Path(c["file_path"]).suffix
        bf = fetch_github_file(c["repo"], c["base_sha"], c["file_path"], CACHE_DIR / cid / f"base{ext}")
        ff = fetch_github_file(c["repo"], c["fix_sha"], c["file_path"], CACHE_DIR / cid / f"fix{ext}")
        ttype = c["target_type"]
        expected = set(c.get("expected_kinds", ["IMPLICIT_FSM"]))

        l1_pre, _ = run_scan(ilvm_bin, bf, ast=False, env=env)
        ast_pre, _ = run_scan(ilvm_bin, bf, ast=True, env=env)
        ast_post, _ = run_scan(ilvm_bin, ff, ast=True, env=env)

        perr_pre = ast_pre.get("parse_errors", [])
        perr_post = ast_post.get("parse_errors", [])
        ast_parse_errs += (len(perr_pre) if isinstance(perr_pre, list) else int(perr_pre))
        ast_parse_errs += (len(perr_post) if isinstance(perr_post, list) else int(perr_post))

        l1_t = [f for f in l1_pre.get("findings", []) if f.get("type_name") == ttype]
        ast_t_pre = [f for f in ast_pre.get("findings", []) if f.get("type_name") == ttype]
        ast_t_post = [f for f in ast_post.get("findings", []) if f.get("type_name") == ttype]

        l1_hit = len(l1_t) > 0
        ast_any = len(ast_t_pre) > 0
        ast_hit = any(f["kind"] in expected for f in ast_t_pre)
        fix_cleared = ast_hit and (len(ast_t_post) < len(ast_t_pre))

        if l1_hit:
            l1_hits += 1
        if ast_any:
            ast_any_target_hits += 1
        if ast_hit:
            ast_hits += 1
        if fix_cleared:
            ast_fix_cleared += 1

        # Tier 2 BFS symmetric diff-base (k=2) + --suggest-invariants
        di, _ = run_diff_check(ilvm_bin, bf, ff, ttype, env=env)
        df, _ = run_diff_check(ilvm_bin, ff, bf, ttype, env=env)
        extracted = di is not None and di.get("types_checked", 0) > 0
        tp_i = fp_i = False
        if extracted:
            bfs_ext += 1
            if di.get("blocking_regressions"):
                bfs_tp += 1
                tp_i = True
            if df is not None and df.get("blocking_regressions"):
                bfs_fp += 1
                fp_i = True
            sug = run_suggest(ilvm_bin, ff, ttype, env=env)
            if sug is not None:
                suggest_extractable += 1
                suggest_total_candidates += len(sug.get("candidates", []))
            ceg = run_verify_repro(ilvm_bin, bf, ttype, env=env)
            cegar_confirmed += ceg["confirmed"]
            cegar_refuted += ceg["refuted"]
            cegar_inconclusive += ceg["inconclusive"]

        bl = by_lang[lang]
        bl["total"] += 1
        bl["l1_hits"] += int(l1_hit)
        bl["ast_hits"] += int(ast_hit)
        bl["bfs_ext"] += int(extracted)
        bl["bfs_tp"] += int(tp_i)
        bl["bfs_fp"] += int(fp_i)

        if not is_blind:
            details.append({
                "id": cid,
                "language": lang,
                "target_type": ttype,
                "l1_hit": l1_hit,
                "ast_hit": ast_hit,
                "ast_kinds_pre": sorted({f["kind"] for f in ast_t_pre}),
                "ast_kinds_post": sorted({f["kind"] for f in ast_t_post}),
                "bfs_extracted": extracted,
                "bfs_tp": tp_i,
                "bfs_fp": fp_i,
            })

    n = len(cases)
    bfs_spec = round(100.0 * (bfs_ext - bfs_fp) / max(1, bfs_ext), 1)
    bfs_rec = round(100.0 * bfs_tp / max(1, bfs_ext), 1)
    bfs_prec = round(100.0 * bfs_tp / max(1, bfs_tp + bfs_fp), 1) if (bfs_tp + bfs_fp) else 100.0

    return {
        "total_prs": n,
        "parse_errors": ast_parse_errs,
        "l1_recall": {"hits": l1_hits, "total": n, "pct": round(100.0 * l1_hits / max(1, n), 1)},
        "ast_recall": {
            "expected_hits": ast_hits,
            "any_target_hits": ast_any_target_hits,
            "fix_cleared": ast_fix_cleared,
            "total": n,
            "pct": round(100.0 * ast_hits / max(1, n), 1),
        },
        "bfs_diff_k2": {
            "extractable": bfs_ext,
            "tp": bfs_tp,
            "fp": bfs_fp,
            "recall_pct": bfs_rec,
            "specificity_pct": bfs_spec,
            "precision_pct": bfs_prec,
            "suggest_extractable": suggest_extractable,
            "suggest_total_candidates": suggest_total_candidates,
        },
        "cegar_verify_repro": {
            "confirmed": cegar_confirmed,
            "refuted": cegar_refuted,
            "inconclusive": cegar_inconclusive,
        },
        "by_language": by_lang,
        "details": [] if is_blind else details,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="ILVM Go & Java Real-OSS Benchmark (Issue #8)")
    parser.add_argument("--ilvm-bin", default=None)
    parser.add_argument("--split", choices=["dev", "holdout", "all"], default="dev")
    parser.add_argument("--mode", choices=["off", "on", "ablation"], default="on")
    parser.add_argument("--out", default=None)
    args = parser.parse_args()

    ilvm_bin = resolve_ilvm_bin(args.ilvm_bin)
    t0 = time.perf_counter()

    splits_to_run = ["dev", "holdout"] if args.split == "all" else [args.split]
    modes_to_run = ["off", "on"] if args.mode == "ablation" else [args.mode]

    if "dev" in splits_to_run:
        ensure_cloned(DEV_REPOS)
    if "holdout" in splits_to_run:
        ensure_cloned(HOLDOUT_REPOS)

    commit = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], cwd=REPO_ROOT, text=True).strip()
    out_data: dict = {
        "issue": 8,
        "commit": commit,
        "splits": {},
    }

    for sp in splits_to_run:
        is_blind = sp == "holdout"
        repos = HOLDOUT_REPOS if is_blind else DEV_REPOS
        mpath = HERE / ("go_java_holdout_manifest.json" if is_blind else "go_java_dev_manifest.json")
        out_data["splits"][sp] = {}
        for md in modes_to_run:
            env = os.environ.copy()
            env["ILVM_GO_JAVA_V06"] = "0" if md == "off" else "1"
            sweep = eval_repo_sweep(ilvm_bin, repos, env)
            prs = eval_pr_manifest(ilvm_bin, mpath, env, is_blind=is_blind)
            out_data["splits"][sp][md] = {
                "repo_sweep": sweep,
                "pr_benchmark": prs,
            }
            tag = f"{sp.upper()}/{md.upper()}"
            print(
                f"[{tag:12s}] Sweep: {sweep['total_files']} files, {sweep['total_parse_errors']} parse_err, "
                f"{sweep['aggregate_files_per_sec']:.0f} f/s, L1={sweep['total_l1_findings']}, "
                f"AST={sweep['total_ast_findings']} ({sweep['alerts_per_100_files']}/100f) {sweep['by_kind']}"
            )
            print(
                f"[{tag:12s}] PRs ({prs['total_prs']}): parse_err={prs['parse_errors']} | "
                f"L1={prs['l1_recall']['hits']}/{prs['total_prs']} ({prs['l1_recall']['pct']}%) | "
                f"AST={prs['ast_recall']['expected_hits']}/{prs['total_prs']} ({prs['ast_recall']['pct']}%, any={prs['ast_recall']['any_target_hits']}) | "
                f"BFS k=2 ext={prs['bfs_diff_k2']['extractable']} TP={prs['bfs_diff_k2']['tp']} FP={prs['bfs_diff_k2']['fp']} Spec={prs['bfs_diff_k2']['specificity_pct']}% sug={prs['bfs_diff_k2']['suggest_total_candidates']} | "
                f"CEGAR conf={prs['cegar_verify_repro']['confirmed']} ref={prs['cegar_verify_repro']['refuted']} inc={prs['cegar_verify_repro']['inconclusive']}"
            )
            if not is_blind:
                for d in prs["details"]:
                    print(
                        f"    {d['id']:26s} [{d['language']:4s}] {d['target_type']:26s} "
                        f"L1={int(d['l1_hit'])} AST={int(d['ast_hit'])} {d['ast_kinds_pre']} "
                        f"BFS(ext={int(d['bfs_extracted'])},tp={int(d['bfs_tp'])},fp={int(d['bfs_fp'])})"
                    )

    out_data["wall_seconds"] = round(time.perf_counter() - t0, 2)
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(out_data, indent=2) + "\n", encoding="utf-8")
        print(f"\nWrote benchmark snapshot: {out_path} (wall={out_data['wall_seconds']}s)")


if __name__ == "__main__":
    main()
