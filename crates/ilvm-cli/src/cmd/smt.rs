use std::fs;
use std::io::Write;
use std::process::{Command, ExitCode, Stdio};
use std::time::Instant;

use ilvm_core::compile_source;
use ilvm_core::emit::smt::{SmtMode, emit_smt2};

use super::read_src;

fn json_esc(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

pub(crate) fn cmd_smt(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm smt <spec.ilvm> [--mode bmc|kinduction] [--depth K] [--solver z3|cvc5] [--no-strengthen] [--emit-only] [--out <file.smt2>] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };

    let mut mode_str = "bmc".to_string();
    let mut depth: Option<usize> = None;
    let mut solver = "z3".to_string();
    let mut strengthen = true;
    let mut emit_only = false;
    let mut out_path: Option<String> = None;
    let mut json_output = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--smt" => {
                i += 1;
            }
            "--mode" => {
                if let Some(v) = args.get(i + 1) {
                    mode_str = v.to_ascii_lowercase();
                    i += 2;
                    continue;
                }
                eprintln!("error: --mode requires 'bmc' or 'kinduction'");
                return ExitCode::FAILURE;
            }
            "--depth" | "-k" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    depth = Some(n);
                    i += 2;
                    continue;
                }
                eprintln!("error: {} requires a non-negative integer", args[i]);
                return ExitCode::FAILURE;
            }
            "--solver" => {
                if let Some(v) = args.get(i + 1) {
                    solver = v.clone();
                    i += 2;
                    continue;
                }
                eprintln!("error: --solver requires 'z3' or 'cvc5' (or path to solver binary)");
                return ExitCode::FAILURE;
            }
            "--no-strengthen" => {
                strengthen = false;
                i += 1;
            }
            "--emit-only" => {
                emit_only = true;
                i += 1;
            }
            "--out" => {
                if let Some(p) = args.get(i + 1) {
                    out_path = Some(p.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --out requires a file path");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(fmt) = args.get(i + 1) {
                    match fmt.as_str() {
                        "json" => json_output = true,
                        "text" => json_output = false,
                        other => {
                            eprintln!("error: unknown --format '{other}' (expected text or json)");
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires 'text' or 'json'");
                return ExitCode::FAILURE;
            }
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    let mode = match mode_str.as_str() {
        "bmc" => SmtMode::Bmc {
            depth: depth.unwrap_or(8),
        },
        "kinduction" | "k-induction" | "ind" => SmtMode::KInduction {
            depth: depth.unwrap_or(4).max(1),
            strengthen,
        },
        other => {
            eprintln!("error: unknown --mode '{other}' (expected bmc or kinduction)");
            return ExitCode::FAILURE;
        }
    };

    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    let ir = match compile_source(&src) {
        Ok(ir) => ir,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };

    let t0 = Instant::now();
    let smt2 = emit_smt2(&ir, mode);
    let emit_ms = t0.elapsed().as_secs_f64() * 1000.0;

    if let Some(dest) = &out_path
        && let Err(e) = fs::write(dest, &smt2)
    {
        eprintln!("error: failed to write '{dest}': {e}");
        return ExitCode::FAILURE;
    }

    if emit_only {
        if out_path.is_none() {
            print!("{smt2}");
        } else if !json_output {
            println!(
                "OK emitted SMT-LIB 2.6 for `{}` v{} -> {}",
                ir.name,
                ir.version,
                out_path.as_deref().unwrap_or("")
            );
        }
        return ExitCode::SUCCESS;
    }

    let t_solve = Instant::now();
    let mut cmd = Command::new(&solver);
    if solver.contains("cvc5") {
        cmd.args(["--lang", "smt2", "--produce-models"]);
    } else {
        // Z3 reads SMT-LIB 2.6 from stdin with `-in`
        cmd.arg("-in");
    }
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: failed to spawn SMT solver '{solver}': {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(smt2.as_bytes());
    }
    let output = match child.wait_with_output() {
        Ok(o) => o,
        Err(e) => {
            eprintln!("error: failed waiting for SMT solver '{solver}': {e}");
            return ExitCode::FAILURE;
        }
    };
    let solve_ms = t_solve.elapsed().as_secs_f64() * 1000.0;
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();

    if !output.status.success() || stdout.contains("(error ") || stderr.contains("error") {
        if json_output {
            println!(
                "{{\"module\":\"{}\",\"version\":{},\"solver\":\"{}\",\"status\":\"SOLVER_ERROR\",\"emit_ms\":{:.2},\"solve_ms\":{:.2},\"stdout\":\"{}\",\"stderr\":\"{}\"}}",
                json_esc(&ir.name),
                ir.version,
                json_esc(&solver),
                emit_ms,
                solve_ms,
                json_esc(stdout.trim()),
                json_esc(stderr.trim())
            );
        } else {
            eprintln!("FAIL smt `{}` v{} ({solver}): solver error", ir.name, ir.version);
            if !stdout.trim().is_empty() {
                eprintln!("  stdout: {}", stdout.trim());
            }
            if !stderr.trim().is_empty() {
                eprintln!("  stderr: {}", stderr.trim());
            }
        }
        return ExitCode::FAILURE;
    }

    let verdicts: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| matches!(*l, "sat" | "unsat" | "unknown"))
        .collect();

    let (status, exit_ok, detail) = match mode {
        SmtMode::Bmc { depth: d } => match verdicts.first().copied() {
            Some("unsat") => (
                "SAFE_BOUNDED",
                true,
                format!("no invariant or monotonicity violation within depth {d} (unbounded u64)"),
            ),
            Some("sat") => (
                "COUNTEREXAMPLE_FOUND",
                false,
                format!("real SMT counterexample found within depth {d}"),
            ),
            other => (
                "INCONCLUSIVE",
                false,
                format!("solver returned {:?}", other),
            ),
        },
        SmtMode::KInduction { depth: k, .. } => match (verdicts.first().copied(), verdicts.get(1).copied()) {
            (Some("sat"), _) => (
                "COUNTEREXAMPLE_FOUND",
                false,
                format!("base case SAT: real invariant/monotonicity violation within {k} steps"),
            ),
            (Some("unsat"), Some("unsat")) => (
                "PROVED_UNBOUNDED",
                true,
                format!(
                    "base case UNSAT + {k}-inductive step UNSAT: mathematically proved for ALL steps t >= 0 and ALL unbounded u64!"
                ),
            ),
            (Some("unsat"), Some("sat")) => (
                "INDUCTIVE_STEP_SPURIOUS",
                false,
                format!(
                    "base case UNSAT up to {k} steps, but inductive step SAT (increase --depth K or strengthen invariant)"
                ),
            ),
            other => (
                "INCONCLUSIVE",
                false,
                format!("solver returned {:?}", other),
            ),
        },
    };

    if json_output {
        println!(
            "{{\"module\":\"{}\",\"version\":{},\"mode\":\"{}\",\"solver\":\"{}\",\"status\":\"{}\",\"verdicts\":[{}],\"emit_ms\":{:.2},\"solve_ms\":{:.2},\"detail\":\"{}\"}}",
            json_esc(&ir.name),
            ir.version,
            json_esc(&mode_str),
            json_esc(&solver),
            status,
            verdicts
                .iter()
                .map(|v| format!("\"{v}\""))
                .collect::<Vec<_>>()
                .join(","),
            emit_ms,
            solve_ms,
            json_esc(&detail)
        );
    } else if exit_ok {
        println!(
            "OK smt `{}` v{} [{} via {}, emit={:.1}ms, solve={:.1}ms]: {} — {}",
            ir.name, ir.version, mode_str, solver, emit_ms, solve_ms, status, detail
        );
    } else {
        eprintln!(
            "FAIL smt `{}` v{} [{} via {}, emit={:.1}ms, solve={:.1}ms]: {} — {}",
            ir.name, ir.version, mode_str, solver, emit_ms, solve_ms, status, detail
        );
    }

    if exit_ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
