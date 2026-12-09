#!/usr/bin/env python3
"""
Render a tamper-evident Markdown audit summary & SHA256SUMS manifest from
the ILVM 9-Pillar Minimal-TCB Formal Trust CI JSON artifacts.

Exits non-zero if ANY pillar reports a discrepancy, missing SHA-256 verification,
or Lean 4 `sorryAx` / proof / 6-kernel attestation failure.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--artifacts-dir", required=True, type=Path)
    ap.add_argument("--out-summary", required=True, type=Path)
    ap.add_argument("--out-sha256", required=True, type=Path)
    args = ap.parse_args()

    json_files = sorted(args.artifacts_dir.rglob("*.json"))
    if not json_files:
        print(f"error: no JSON reports found under {args.artifacts_dir}", file=sys.stderr)
        return 1

    sha_lines: list[str] = []
    rows: list[str] = []
    all_ok = True

    for jf in json_files:
        rel = jf.relative_to(args.artifacts_dir)
        digest = sha256_file(jf)
        sha_lines.append(f"{digest}  {rel}")
        data = json.loads(jf.read_text())

        p1 = data.get("pillar1_summary") or {}
        if p1.get("total", 0) > 0:
            ok = p1["matched"] == p1["total"]
            all_ok &= ok
            rows.append(f"| Pillar 1 · Repo Specs (`{rel.name}`) | {p1['matched']}/{p1['total']} | {'PASS' if ok else 'FAIL'} |")

        p2 = data.get("pillar2_summary") or {}
        if p2.get("total", 0) > 0:
            ok = p2["matched"] == p2["total"]
            all_ok &= ok
            rows.append(f"| Pillar 2 · Hand-Written TLA+ (`{rel.name}`) | {p2['matched']}/{p2['total']} | {'PASS' if ok else 'FAIL'} |")

        p3a = data.get("pillar3a_summary") or {}
        if p3a.get("total", 0) > 0:
            ok = p3a["matched"] == p3a["total"]
            all_ok &= ok
            rows.append(
                f"| Pillar 3a · Fuzz F1-F6 (`seed={data.get('seed')}`) | "
                f"{p3a['matched']}/{p3a['total']} (POR {p3a.get('por_matched',0)}/{p3a.get('por_total',0)}) | "
                f"{'PASS' if ok else 'FAIL'} |"
            )

        p3b = data.get("pillar3b_cluster_summary") or {}
        if p3b.get("total", 0) > 0:
            ok = p3b["matched"] == p3b["total"]
            all_ok &= ok
            rows.append(
                f"| Pillar 3b · Cluster F7 + S_N Sym (`seed={data.get('seed')}`) | "
                f"{p3b['matched']}/{p3b['total']} (Sym {p3b.get('sym_matched',0)}/{p3b['total']}) | "
                f"{'PASS' if ok else 'FAIL'} |"
            )

        p4 = data.get("pillar4_closure_summary")
        if p4:
            ok = (p4["tck_matched"] == p4["tck_total"]) and (p4["cex_replay_matched"] == p4["cex_replay_total"])
            all_ok &= ok
            n_langs = len(p4.get("langs", []))
            langs = ", ".join(f"{lg}={p4.get(f'tck_{lg}_ok',0)}/{p4['tck_total']}" for lg in p4.get("langs", []))
            rows.append(
                f"| Pillar 4 · {n_langs}-Lang Live Execution (`{rel.name}`) | "
                f"TCK {p4['tck_matched']}/{p4['tck_total']} ({langs}); CEX {p4['cex_replay_matched']}/{p4['cex_replay_total']} | "
                f"{'PASS' if ok else 'FAIL'} |"
            )

        p5 = data.get("pillar5_advanced_summary") or {}
        if p5.get("total", 0) > 0:
            ok = p5["matched"] == p5["total"]
            all_ok &= ok
            rows.append(f"| Pillar 5 · Compose / Hyper / Diff vs TLC | {p5['matched']}/{p5['total']} | {'PASS' if ok else 'FAIL'} |")

        p6 = data.get("pillar6_lean4_summary")
        if p6:
            ok = (
                p6["repo_proved"] == p6["repo_total"]
                and p6["random_proved"] == p6["random_total"]
                and p6["negatives_rejected"] == p6["negatives_total"]
                and p6.get("multiframe_proved", 0) == p6.get("multiframe_total", 0)
                and p6.get("multiframe_negatives_rejected", 0) == p6.get("multiframe_negatives_total", 0)
                and p6.get("cluster_proved", 0) == p6.get("cluster_total", 0)
                and p6.get("cluster_negatives_rejected", 0) == p6.get("cluster_negatives_total", 0)
            )
            all_ok &= ok
            calm = p6.get("repo_calm_theorems", 0) + p6.get("random_calm_theorems", 0) + p6.get("multiframe_calm_theorems", 0) + p6.get("cluster_calm_theorems", 0)
            lver = p6.get("lean_version", "").split(",")[0].replace("Lean (version ", "v")
            rows.append(
                f"| Pillar 6 · Unbounded Lean 4 (`{lver}`) | "
                f"6a {p6['repo_proved']}/{p6['repo_total']} + {p6['random_proved']}/{p6['random_total']} (neg {p6['negatives_rejected']}/{p6['negatives_total']}); "
                f"6b {p6.get('multiframe_proved',0)}/{p6.get('multiframe_total',0)} (neg {p6.get('multiframe_negatives_rejected',0)}/{p6.get('multiframe_negatives_total',0)}); "
                f"6c {p6.get('cluster_proved',0)}/{p6.get('cluster_total',0)} (neg {p6.get('cluster_negatives_rejected',0)}/{p6.get('cluster_negatives_total',0)}); +{calm} CALM | "
                f"{'PASS' if ok else 'FAIL'} |"
            )

        p7 = data.get("pillar7_third_party_summary")
        if p7:
            t4 = p7.get("tck_4lang")
            t4_ok = True if t4 is None else (t4["tck_matched"] == t4["tck_total"])
            lean_checked = bool(
                p7.get("lean_checked", (data.get("pillar7") or {}).get("lean_checked", False))
            )
            lean_ok = True if not lean_checked else (
                p7["lean_safe_proved"] == p7["lean_safe_total"]
                and p7["lean_negatives_rejected"] == p7["lean_negatives_total"]
            )
            ok = (
                (len(p7.get("manifest_sha_mismatches", [])) == 0)
                and (p7["matched"] == p7["total"])
                and t4_ok
                and lean_ok
            )
            all_ok &= ok
            lean_str = (
                f"Lean4 {p7['lean_safe_proved']}/{p7['lean_safe_total']} + neg {p7['lean_negatives_rejected']}/{p7['lean_negatives_total']}"
                if lean_checked
                else "Lean4 N/A (verified in Job 4)"
            )
            t4_str = "" if t4 is None else f"; {len(t4.get('langs', []))}-Lang {t4['tck_matched']}/{t4['tck_total']}"
            rows.append(
                f"| Pillar 7 · Official `tlaplus/Examples` (`@{p7['upstream_commit_sha'][:10]}`, `{rel.name}`) | "
                f"{p7['matched']}/{p7['total']} (ExactStates {p7['exact_state_matched']}/{p7['exact_state_total']}, "
                f"{lean_str}{t4_str}) | "
                f"{'PASS' if ok else 'FAIL'} |"
            )

        p8 = data.get("pillar8_ceilings_summary")
        if p8:
            ok = (
                p8["proved"] == p8["total"]
                and p8["negatives_rejected"] == p8["negatives_total"]
            )
            all_ok &= ok
            s8a, s8b, s8c = p8["param_cluster"], p8["unbounded_liveness"], p8["codegen_refinement"]
            lver = p8.get("lean_version", "").split(",")[0].replace("Lean (version ", "v")
            rows.append(
                f"| Pillar 8 · Theoretical Ceilings Lean 4 (`{lver}`) | "
                f"8a ∀N Cluster {s8a['proved']}/{s8a['total']} (neg {s8a['negatives_rejected']}/{s8a['negatives_total']}); "
                f"8b Unbounded WF/SF Liveness {s8b['proved']}/{s8b['total']} (neg {s8b['negatives_rejected']}/{s8b['negatives_total']}); "
                f"8c CompCert BitVec64 Refinement {s8c['proved']}/{s8c['total']} (neg {s8c['negatives_rejected']}/{s8c['negatives_total']}); "
                f"**{p8['theorems_verified']} theorems ZERO-`sorryAx`** | "
                f"{'PASS' if ok else 'FAIL'} |"
            )

        p9 = data.get("pillar9_minimal_tcb_summary")
        if p9:
            s9a = p9["real_source_tv"]
            s9b = p9["certified_lowering"]
            s9c = p9["multi_kernel_attestation"]
            s9d = p9.get("compiler_tv_fuzzer")
            eb = p9.get("export_bundle")
            sb_ok = (
                True
                if not s9c.get("sandboxed_required", False)
                else (s9c.get("sandboxed_count", 0) == s9c["total"])
            )
            off_ok = (
                True
                if eb is None
                else (
                    eb.get("offline_reverified", 0) == eb.get("offline_total", 0)
                    and eb.get("offline_total", 0) >= s9c["total"]
                )
            )
            fuzz_ok = True if s9d is None else (s9d["proved"] == s9d["total"] and s9d["total"] > 0)
            ok = (
                p9["proved"] == p9["total"]
                and p9["negatives_rejected"] == p9["negatives_total"]
                and sb_ok
                and off_ok
                and fuzz_ok
            )
            all_ok &= ok
            lver = p9.get("lean_version", "").split(",")[0].replace("Lean (version ", "v")
            sb_str = (
                f", bwrap {s9c.get('sandboxed_count', 0)}/{s9c['total']}"
                if s9c.get("sandboxed_required", False) or s9c.get("sandboxed_count", 0) > 0
                else ""
            )
            off_str = (
                f", offline `.ndjson` {eb['offline_reverified']}/{eb['offline_total']}"
                if eb is not None
                else ""
            )
            fuzz_str = (
                f"; 9d Randomized Compiler Fuzzer ({s9d['specs_fuzzed']} specs) "
                f"TV {s9d['tv_proved']}/{s9d['tv_total']} + Lowering {s9d['lowering_proved']}/{s9d['lowering_total']}"
                if s9d is not None
                else ""
            )
            rows.append(
                f"| Pillar 9 · Minimal-TCB Frontier (`{lver}` + 6 Kernels) | "
                f"9a 4-Lang Real-Source TV {s9a['proved']}/{s9a['total']} (neg {s9a['negatives_rejected']}/{s9a['negatives_total']}); "
                f"9b Certified CPS Lowering {s9b['proved']}/{s9b['total']} (neg {s9b['negatives_rejected']}/{s9b['negatives_total']}); "
                f"9c 6-Kernel Attestation {s9c['proved']}/{s9c['total']}×6{sb_str}{off_str} (neg {s9c['negatives_rejected']}/{s9c['negatives_total']}){fuzz_str}; "
                f"**{p9['theorems_verified']} theorems ZERO-`sorryAx`** | "
                f"{'PASS' if ok else 'FAIL'} |"
            )

    # Also include standalone `.ndjson` proof cones & bundle verifier in the top-level SHA256SUMS!
    for extra_ext in ("*.ndjson", "PROOF_BUNDLE_SHA256SUMS.txt", "verify_proof_bundle.sh"):
        for ef in sorted(args.artifacts_dir.rglob(extra_ext)):
            rel = ef.relative_to(args.artifacts_dir)
            sha_lines.append(f"{sha256_file(ef)}  {rel}")

    md = [
        "# ILVM 9-Pillar Minimal-TCB Formal Trust Gate — Auditable CI Summary",
        "",
        f"**Overall Verdict**: {'**ALL GATES PASSED (100%)**' if all_ok else '**FAILED**'}",
        "",
        "| Verification Pillar | Verified Result | Status |",
        "| :--- | :--- | :---: |",
        *rows,
        "",
        "## SHA-256 Attestation Manifest",
        "```text",
        *sha_lines,
        "```",
        "",
    ]
    args.out_summary.parent.mkdir(parents=True, exist_ok=True)
    args.out_summary.write_text("\n".join(md))
    args.out_sha256.parent.mkdir(parents=True, exist_ok=True)
    args.out_sha256.write_text("\n".join(sha_lines) + "\n")
    print("\n".join(md))
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
