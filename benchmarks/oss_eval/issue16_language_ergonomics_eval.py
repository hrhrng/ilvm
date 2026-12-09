#!/usr/bin/env python3
"""Issue #16 Metric Gate Benchmark:
Measures (1) Canonical `ilvm fmt` 100% idempotency, comment preservation, semantic equivalence & latency
across all `examples/*.ilvm` + `spec/*.ilvm`, (2) Multi-file `.ilvm` import resolution accuracy & scaling
latency (1-file, 4-file diamond, 20-file chain + 4 negative controls), and (3) Static error-span &
actionable-hint coverage across all `ilvm-core` compiler/ledger modules (`Before b959a94 -> After #16`).
"""

import glob
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT_JSON = REPO_ROOT / "benchmarks/oss_eval/results/ablation/issue-16.json"


def find_ilvm_bin() -> str:
    candidates = [
        "/Volumes/Media/cargo-target/shared/release/ilvm",
        str(REPO_ROOT / "target/release/ilvm"),
        "/Volumes/Media/cargo-target/shared/debug/ilvm",
        str(REPO_ROOT / "target/debug/ilvm"),
    ]
    for c in candidates:
        if os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    raise SystemExit("ilvm binary not found; build with `cargo build --release --bin ilvm`")


def split_call_args(s: str, start: int) -> list[str]:
    args, cur, depth = [], [], 0
    in_str, esc = False, False
    i = start
    while i < len(s):
        ch = s[i]
        if in_str:
            cur.append(ch)
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
                cur.append(ch)
            elif ch in "({[":
                depth += 1
                cur.append(ch)
            elif ch in ")}]":
                if depth == 0:
                    args.append("".join(cur).strip())
                    return args
                depth -= 1
                cur.append(ch)
            elif ch == "," and depth == 0:
                args.append("".join(cur).strip())
                cur = []
            else:
                cur.append(ch)
        i += 1
    return args


def audit_static_diagnostics() -> dict:
    files = [
        "crates/ilvm-core/src/lexer.rs",
        "crates/ilvm-core/src/parser.rs",
        "crates/ilvm-core/src/validate.rs",
        "crates/ilvm-core/src/lower.rs",
        "crates/ilvm-core/src/imports.rs",
        "crates/ilvm-core/src/ledger_ilvm.rs",
    ]
    diag_src = (REPO_ROOT / "crates/ilvm-core/src/diagnostics.rs").read_text()
    hint_codes = set(re.findall(r'"(E_[A-Z0-9_]+)"', diag_src))

    per_file = {}
    total = with_span = with_hint = 0
    for rel in files:
        src = (REPO_ROOT / rel).read_text()
        idx = src.find("#[cfg(test)]")
        if idx != -1:
            src = src[:idx]
        ftotal = fspan = fhint = 0
        for m in re.finditer(r"Diagnostic::new\s*\(", src):
            args = split_call_args(src, m.end())
            ftotal += 1
            if args and args[0] != "None":
                fspan += 1
            code_arg = args[1] if len(args) > 1 else ""
            codes = re.findall(r'"(E_[A-Z0-9_]+)"', code_arg)
            if codes and all(c in hint_codes for c in codes):
                fhint += 1
        per_file[rel] = {
            "total": ftotal,
            "with_span": fspan,
            "with_hint": fhint,
            "span_pct": round(100.0 * fspan / ftotal, 1) if ftotal else 100.0,
            "hint_pct": round(100.0 * fhint / ftotal, 1) if ftotal else 100.0,
        }
        total += ftotal
        with_span += fspan
        with_hint += fhint

    return {
        "before_b959a94": {
            "total_sites": 201,
            "with_span": 152,
            "span_coverage_pct": 75.6,
            "with_hint": 0,
            "hint_coverage_pct": 0.0,
            "rustc_style_snippet_renderer": False,
        },
        "after_issue16": {
            "total_sites": total,
            "with_span": with_span,
            "span_coverage_pct": round(100.0 * with_span / total, 1),
            "with_hint": with_hint,
            "hint_coverage_pct": round(100.0 * with_hint / total, 1),
            "rustc_style_snippet_renderer": True,
            "per_module": per_file,
        },
        "delta": {
            "span_coverage_pp": round(100.0 * with_span / total - 75.6, 1),
            "hint_coverage_pp": round(100.0 * with_hint / total, 1),
        },
    }


def eval_formatter(bin_path: str) -> dict:
    files = sorted(
        glob.glob(str(REPO_ROOT / "examples/*.ilvm"))
        + glob.glob(str(REPO_ROOT / "spec/*.ilvm"))
    )
    cases = []
    idempotent_ok = 0
    comment_ok = 0
    semantic_ok = 0
    total_ms = 0.0

    for fp in files:
        rel = os.path.relpath(fp, REPO_ROOT)
        orig = pathlib.Path(fp).read_text()
        orig_comments = [l.strip() for l in orig.splitlines() if l.strip().startswith("//")]

        t0 = time.perf_counter()
        r1 = subprocess.run([bin_path, "fmt", "--stdout", fp], capture_output=True, text=True)
        ms1 = (time.perf_counter() - t0) * 1000.0
        total_ms += ms1

        ok_p1 = r1.returncode == 0
        with tempfile.NamedTemporaryFile("w", suffix=".ilvm", delete=False) as tf:
            tf.write(r1.stdout)
            tpath = tf.name
        try:
            r2 = subprocess.run([bin_path, "fmt", "--stdout", tpath], capture_output=True, text=True)
            is_idemp = ok_p1 and r2.returncode == 0 and (r1.stdout == r2.stdout)
            new_comments = [l.strip() for l in r1.stdout.splitlines() if l.strip().startswith("//")]
            is_comm = new_comments == orig_comments

            if rel.endswith("ledger.ilvm"):
                v1 = subprocess.run([bin_path, "inspect", fp], capture_output=True, text=True)
                v2 = subprocess.run([bin_path, "inspect", tpath], capture_output=True, text=True)
                is_sem = v1.returncode == 0 and v2.returncode == 0 and v1.stdout == v2.stdout
            elif rel.endswith("distributed_leader_lease.ilvm"):
                v1 = subprocess.run([bin_path, "validate", fp], capture_output=True, text=True)
                v2 = subprocess.run([bin_path, "validate", tpath], capture_output=True, text=True)
                is_sem = v1.returncode == 0 and v2.returncode == 0 and v1.stdout == v2.stdout
            else:
                v1 = subprocess.run([bin_path, "check", fp, "--format", "json"], capture_output=True, text=True)
                v2 = subprocess.run([bin_path, "check", tpath, "--format", "json"], capture_output=True, text=True)
                is_sem = v1.returncode == v2.returncode and v1.stdout == v2.stdout

            idempotent_ok += int(is_idemp)
            comment_ok += int(is_comm)
            semantic_ok += int(is_sem)
            cases.append({
                "file": rel,
                "idempotent": is_idemp,
                "comments_preserved": is_comm,
                "comment_count": len(orig_comments),
                "semantic_equivalent": is_sem,
                "fmt_ms": round(ms1, 2),
            })
        finally:
            os.unlink(tpath)

    n = len(files)
    return {
        "files_tested": n,
        "idempotent_passed": idempotent_ok,
        "idempotent_pct": round(100.0 * idempotent_ok / n, 1),
        "comments_preserved_passed": comment_ok,
        "comments_preserved_pct": round(100.0 * comment_ok / n, 1),
        "semantic_equivalent_passed": semantic_ok,
        "semantic_equivalent_pct": round(100.0 * semantic_ok / n, 1),
        "avg_fmt_ms": round(total_ms / n, 2),
        "max_fmt_ms": round(max(c["fmt_ms"] for c in cases), 2),
        "cases": cases,
    }


def eval_multifile_imports(bin_path: str) -> dict:
    results = {}
    with tempfile.TemporaryDirectory(prefix="ilvm_imp_bench_") as tmp:
        root = pathlib.Path(tmp)

        # 1. 4-file diamond import
        d4 = root / "diamond4"
        d4.mkdir()
        (d4 / "base.ilvm").write_text(
            "module base version 1\ntype Mode = enum { Idle, Run }\nfn is_run(m: Mode) -> bool { m == Run }\n"
        )
        (d4 / "a.ilvm").write_text(
            "module a version 1\nimport \"base.ilvm\"\neffects { readonly ping(m: Mode) -> bool; }\n"
        )
        (d4 / "b.ilvm").write_text(
            "module b version 1\nimport \"./base.ilvm\"\neffects { mutating commit(x: u64) -> (); }\n"
        )
        entry4 = d4 / "app.ilvm"
        entry4.write_text(
            "module app version 1\nimport \"a.ilvm\"\nimport \"b.ilvm\"\n"
            "state S { mode: Mode = Idle, monotonic seq: u64 = 0, }\n"
            "invariant INV_SEQ \"Run requires seq >= 1\" { is_run(mode) => seq >= 1 }\n"
            "flow start() requires mode == Idle {\n"
            "  seq = seq + 1;\n"
            "  @p let ok = perform ping(mode) on { Rejected => { return Err(\"r\"); } };\n"
            "  if ok { @c perform commit(seq) on { Rejected | Ambiguous => { return Err(\"c\"); } }; mode = Run; }\n"
            "  return Ok();\n}\n"
        )
        t0 = time.perf_counter()
        r4 = subprocess.run([bin_path, "check", str(entry4)], capture_output=True, text=True)
        ms4 = (time.perf_counter() - t0) * 1000.0
        results["diamond_4_files"] = {"ok": r4.returncode == 0, "wall_ms": round(ms4, 2)}

        # 2. 20-file transitive chain
        d20 = root / "chain20"
        d20.mkdir()
        for k in range(19):
            imp_line = f'import "m{k+1}.ilvm"\n' if k < 18 else ""
            (d20 / f"m{k}.ilvm").write_text(
                f"module m{k} version 1\n{imp_line}type T{k} = enum {{ V{k}a, V{k}b }}\n"
            )
        entry20 = d20 / "entry.ilvm"
        entry20.write_text(
            'module chain_entry version 1\nimport "m0.ilvm"\n'
            "state S { x: T0 = V0a, y: T18 = V18a, }\n"
            "flow step() requires x == V0a { x = V0b; y = V18b; return Ok(); }\n"
        )
        t0 = time.perf_counter()
        r20 = subprocess.run([bin_path, "validate", str(entry20)], capture_output=True, text=True)
        ms20 = (time.perf_counter() - t0) * 1000.0
        results["transitive_chain_20_files"] = {"ok": r20.returncode == 0, "wall_ms": round(ms20, 2)}

        # 3. Negative controls: cycle, conflict, shadow, missing
        neg = {}
        # Cycle
        dc = root / "cycle"
        dc.mkdir()
        (dc / "a.ilvm").write_text('module a version 1\nimport "b.ilvm"\nstate S { ok: bool = false, }\n')
        (dc / "b.ilvm").write_text('module b version 1\nimport "a.ilvm"\ntype X = enum { A }\n')
        rc = subprocess.run([bin_path, "validate", str(dc / "a.ilvm")], capture_output=True, text=True)
        neg["cycle_rejected"] = rc.returncode != 0 and "E_IMPORT_CYCLE" in rc.stderr

        # Conflict
        df = root / "conflict"
        df.mkdir()
        (df / "l.ilvm").write_text("module l version 1\ntype Dup = enum { A }\n")
        (df / "r.ilvm").write_text("module r version 1\ntype Dup = enum { B }\n")
        (df / "e.ilvm").write_text('module e version 1\nimport "l.ilvm"\nimport "r.ilvm"\nstate S { d: Dup = A, }\n')
        rf = subprocess.run([bin_path, "validate", str(df / "e.ilvm")], capture_output=True, text=True)
        neg["conflict_rejected"] = rf.returncode != 0 and "E_IMPORT_CONFLICT" in rf.stderr

        # Shadow
        ds = root / "shadow"
        ds.mkdir()
        (ds / "lib.ilvm").write_text("module lib version 1\nfn f(x: bool) -> bool { x }\n")
        (ds / "e.ilvm").write_text('module e version 1\nimport "lib.ilvm"\nfn f(x: bool) -> bool { !x }\nstate S { ok: bool = false, }\n')
        rs = subprocess.run([bin_path, "validate", str(ds / "e.ilvm")], capture_output=True, text=True)
        neg["shadow_rejected"] = rs.returncode != 0 and "E_IMPORT_SHADOW" in rs.stderr

        # Missing
        dm = root / "missing"
        dm.mkdir()
        (dm / "e.ilvm").write_text('module e version 1\nimport "nope.ilvm"\nstate S { ok: bool = false, }\n')
        rm = subprocess.run([bin_path, "validate", str(dm / "e.ilvm")], capture_output=True, text=True)
        neg["missing_rejected"] = rm.returncode != 0 and "E_IMPORT_NOT_FOUND" in rm.stderr

        results["negative_controls"] = neg
        results["negative_controls_passed"] = sum(int(v) for v in neg.values())
        results["negative_controls_total"] = len(neg)

    return results


def eval_purity(bin_path: str) -> dict:
    r = subprocess.run(
        [bin_path, "fsm-scan", str(REPO_ROOT / "crates/ilvm-core/src"), "--purity-check"],
        capture_output=True,
        text=True,
    )
    return {
        "ilvm_core_purity_ok": r.returncode == 0,
        "output": r.stdout.strip() or r.stderr.strip(),
    }


def main() -> None:
    bin_path = find_ilvm_bin()
    # Warm up OS dynamic loader / macOS code-signature cache once before timing
    subprocess.run([bin_path, "--version"], capture_output=True, text=True)
    report = {
        "issue": 16,
        "title": "Multi-File .ilvm Imports, Canonical ilvm fmt (+ LSP) & Rich Source-Span Diagnostics",
        "binary": bin_path,
        "pillar1_multifile_imports": eval_multifile_imports(bin_path),
        "pillar2_canonical_formatter": eval_formatter(bin_path),
        "pillar3_static_diagnostics_coverage": audit_static_diagnostics(),
        "pillar4_core_purity_guardrail": eval_purity(bin_path),
    }
    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Wrote {OUT_JSON}")
    print(
        f"Imports: diamond4={report['pillar1_multifile_imports']['diamond_4_files']['ok']} "
        f"({report['pillar1_multifile_imports']['diamond_4_files']['wall_ms']} ms), "
        f"chain20={report['pillar1_multifile_imports']['transitive_chain_20_files']['ok']} "
        f"({report['pillar1_multifile_imports']['transitive_chain_20_files']['wall_ms']} ms), "
        f"neg={report['pillar1_multifile_imports']['negative_controls_passed']}/{report['pillar1_multifile_imports']['negative_controls_total']}"
    )
    frep = report["pillar2_canonical_formatter"]
    print(
        f"Formatter: {frep['idempotent_passed']}/{frep['files_tested']} idempotent ({frep['idempotent_pct']}%), "
        f"{frep['comments_preserved_passed']}/{frep['files_tested']} comments preserved, "
        f"{frep['semantic_equivalent_passed']}/{frep['files_tested']} semantic eq, avg {frep['avg_fmt_ms']} ms"
    )
    drep = report["pillar3_static_diagnostics_coverage"]
    print(
        f"Diagnostics: span {drep['before_b959a94']['span_coverage_pct']}% -> {drep['after_issue16']['span_coverage_pct']}% "
        f"({drep['after_issue16']['with_span']}/{drep['after_issue16']['total_sites']}), "
        f"hint {drep['before_b959a94']['hint_coverage_pct']}% -> {drep['after_issue16']['hint_coverage_pct']}%"
    )
    print(f"Purity: {report['pillar4_core_purity_guardrail']['ilvm_core_purity_ok']}")


if __name__ == "__main__":
    main()
