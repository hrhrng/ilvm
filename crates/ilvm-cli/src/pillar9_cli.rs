//! Pillar 9 Minimal-TCB Frontier CLI Commands:
//! - `ilvm tv-check <spec.ilvm> --target-file <code.rs|.ts|.go|.java> [--emit-lean <dir>] [--lang rust|ts|go|java] [--format text|json]`
//! - `ilvm attest-lean <proof.lean> --theorems <NS.t1,NS.t2,...> [--paranoid] [--lean-bin <path>] [--format text|json]`

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use ilvm_core::checker::CheckConfig;
use ilvm_core::compile_source;
use ilvm_core::emit::lean_tv::emit_lean_translation_validation;
use ilvm_core::tv::{TvLanguage, TvTypeSchema};
use ilvm_scan::tv_extract::{detect_tv_language, extract_target_tv};

use crate::read_src;

const ALLOWED_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = std::fmt::Write::write_fmt(&mut out, format_args!("\\u{:04x}", c as u32));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn parse_tv_lang(s: &str) -> Option<TvLanguage> {
    match s.to_ascii_lowercase().as_str() {
        "rs" | "rust" => Some(TvLanguage::Rust),
        "ts" | "typescript" => Some(TvLanguage::TypeScript),
        "go" | "golang" => Some(TvLanguage::Go),
        "java" => Some(TvLanguage::Java),
        _ => None,
    }
}

pub(crate) fn cmd_tv_check(args: &[String]) -> ExitCode {
    let Some(spec_path) = args.first() else {
        eprintln!(
            "usage: ilvm tv-check <spec.ilvm> --target-file <emitted.rs|.ts|.go|.java> [--emit-lean <dir>] [--lang rust|ts|go|java] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };

    let mut target_file: Option<PathBuf> = None;
    let mut emit_lean_dir: Option<PathBuf> = None;
    let mut explicit_lang: Option<TvLanguage> = None;
    let mut json_output = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--target-file" => {
                if let Some(p) = args.get(i + 1) {
                    target_file = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --target-file requires a path");
                return ExitCode::FAILURE;
            }
            "--emit-lean" => {
                if let Some(p) = args.get(i + 1) {
                    emit_lean_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --emit-lean requires an output directory path");
                return ExitCode::FAILURE;
            }
            "--lang" => {
                if let Some(v) = args.get(i + 1)
                    && let Some(l) = parse_tv_lang(v)
                {
                    explicit_lang = Some(l);
                    i += 2;
                    continue;
                }
                eprintln!("error: --lang requires 'rust', 'ts', 'go', or 'java'");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    match v.as_str() {
                        "json" => json_output = true,
                        "text" => json_output = false,
                        other => {
                            eprintln!("error: unknown --format '{other}' (expected text|json)");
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

    let Some(target_path) = target_file else {
        eprintln!("error: --target-file <emitted.rs|.ts|.go|.java> is required");
        return ExitCode::FAILURE;
    };

    let target_path_str = target_path.to_string_lossy().to_string();
    let Some(lang) = explicit_lang.or_else(|| detect_tv_language(&target_path_str)) else {
        eprintln!(
            "error: cannot infer target language from '{}' (use --lang rust|ts|go|java)",
            target_path.display()
        );
        return ExitCode::FAILURE;
    };

    let Ok(spec_src) = read_src(spec_path) else {
        return ExitCode::FAILURE;
    };
    let Ok(target_src) = read_src(&target_path_str) else {
        return ExitCode::FAILURE;
    };

    let ir = match compile_source(&spec_src) {
        Ok(ir) => ir,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };

    let schema = TvTypeSchema::from_ir(&ir);
    let extracted = match extract_target_tv(lang, &target_path_str, &target_src, &schema) {
        Ok(m) => m,
        Err(err) => {
            eprintln!("error: target AST extraction failed for '{}': {err}", target_path.display());
            return ExitCode::FAILURE;
        }
    };

    let cfg = CheckConfig::default();
    let lean_src = emit_lean_translation_validation(&ir, &cfg, &extracted);
    let mut lean_file_written: Option<PathBuf> = None;

    if let Some(dir) = &emit_lean_dir {
        if let Err(e) = fs::create_dir_all(dir) {
            eprintln!("error: cannot create output dir '{}': {e}", dir.display());
            return ExitCode::FAILURE;
        }
        let stem = format!("{}_v{}_{}_tv", ir.name, ir.version, lang.as_str());
        let dest = dir.join(format!("{stem}.lean"));
        if let Err(e) = fs::write(&dest, &lean_src) {
            eprintln!("error: failed to write '{}': {e}", dest.display());
            return ExitCode::FAILURE;
        }
        lean_file_written = Some(dest);
    }

    if json_output {
        let lean_json = match &lean_file_written {
            Some(p) => json_escape(&p.to_string_lossy()),
            None => "null".to_string(),
        };
        let warns: Vec<String> = extracted
            .parse_warnings
            .iter()
            .map(|w| json_escape(w))
            .collect();
        println!(
            "{{\n\
             \x20 \"module\": {},\n\
             \x20 \"version\": {},\n\
             \x20 \"language\": {},\n\
             \x20 \"target_file\": {},\n\
             \x20 \"lean_file\": {lean_json},\n\
             \x20 \"bitmask_sets\": {},\n\
             \x20 \"initial_fields\": {},\n\
             \x20 \"invariants\": {},\n\
             \x20 \"flow_arms\": {},\n\
             \x20 \"resume_arms\": {},\n\
             \x20 \"quorum_arms\": {},\n\
             \x20 \"interrupt_arms\": {},\n\
             \x20 \"effect_applies\": {},\n\
             \x20 \"warnings\": [{}]\n\
             }}",
            json_escape(&ir.name),
            ir.version,
            json_escape(lang.pascal_name()),
            json_escape(&target_path_str),
            extracted.bitmask_sets.len(),
            extracted.initial_fields.len(),
            extracted.invariants.len(),
            extracted.flow_arms.len(),
            extracted.resume_arms.len(),
            extracted.quorum_arms.len(),
            extracted.interrupt_arms.len(),
            extracted.effect_applies.len(),
            warns.join(", ")
        );
    } else {
        println!(
            "OK tv-check `{}` v{} ({}) <- `{}`: {} bitmask set(s), {} flow(s), {} resume arm(s), {} quorum arm(s), {} interrupt arm(s), {} effect-apply(s), {} invariant(s).",
            ir.name,
            ir.version,
            lang.pascal_name(),
            target_path.display(),
            extracted.bitmask_sets.len(),
            extracted.flow_arms.len(),
            extracted.resume_arms.len(),
            extracted.quorum_arms.len(),
            extracted.interrupt_arms.len(),
            extracted.effect_applies.len(),
            extracted.invariants.len(),
        );
        if let Some(p) = &lean_file_written {
            println!("  emitted real-source TV proof: {}", p.display());
        }
    }

    ExitCode::SUCCESS
}

fn resolve_lean_bin(explicit: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = explicit {
        return Some(p.to_path_buf());
    }
    if let Ok(env_p) = std::env::var("ILVM_LEAN_BIN")
        && !env_p.trim().is_empty()
    {
        return Some(PathBuf::from(env_p));
    }
    if let Ok(home) = std::env::var("HOME") {
        let cand = PathBuf::from(home).join(".elan/bin/lean");
        if cand.is_file() {
            return Some(cand);
        }
    }
    Some(PathBuf::from("lean"))
}

fn bwrap_usable() -> bool {
    Command::new("bwrap")
        .args(["--ro-bind", "/", "/", "true"])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

pub(crate) fn cmd_attest_lean(args: &[String]) -> ExitCode {
    let Some(proof_path_str) = args.first() else {
        eprintln!(
            "usage: ilvm attest-lean <proof.lean> --theorems <NS.thm1,NS.thm2,...> [--paranoid] [--lean-bin <path>] [--format text|json]"
        );
        return ExitCode::FAILURE;
    };

    let mut theorems: Vec<String> = Vec::new();
    let mut paranoid = false;
    let mut explicit_lean_bin: Option<PathBuf> = None;
    let mut json_output = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--theorems" => {
                if let Some(v) = args.get(i + 1) {
                    for part in v.split(',') {
                        let t = part.trim();
                        if !t.is_empty() {
                            theorems.push(t.to_string());
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --theorems requires a comma-separated list of theorem names");
                return ExitCode::FAILURE;
            }
            "--paranoid" => {
                paranoid = true;
                i += 1;
            }
            "--lean-bin" => {
                if let Some(p) = args.get(i + 1) {
                    explicit_lean_bin = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --lean-bin requires a path");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(v) = args.get(i + 1) {
                    match v.as_str() {
                        "json" => json_output = true,
                        "text" => json_output = false,
                        other => {
                            eprintln!("error: unknown --format '{other}' (expected text|json)");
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

    if theorems.is_empty() {
        eprintln!("error: --theorems <NS.thm1,...> is required");
        return ExitCode::FAILURE;
    }

    let Ok(proof_src) = read_src(proof_path_str) else {
        return ExitCode::FAILURE;
    };
    let Some(lean_bin) = resolve_lean_bin(explicit_lean_bin.as_deref()) else {
        eprintln!("error: could not locate `lean` binary");
        return ExitCode::FAILURE;
    };

    // Resolve toolchain bin directory via `lean --print-prefix`
    let prefix_out = match Command::new(&lean_bin).arg("--print-prefix").output() {
        Ok(o) if o.status.success() => String::from_utf8_lossy(&o.stdout).trim().to_string(),
        Ok(o) => {
            eprintln!(
                "error: `lean --print-prefix` failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            return ExitCode::FAILURE;
        }
        Err(e) => {
            eprintln!("error: failed to invoke '{}': {e}", lean_bin.display());
            return ExitCode::FAILURE;
        }
    };
    let tc_bin = PathBuf::from(&prefix_out).join("bin");
    let leanexport_bin = tc_bin.join("leanexport");
    let lake_bin = lean_bin
        .parent()
        .map(|p| p.join("lake"))
        .filter(|p| p.is_file())
        .unwrap_or_else(|| tc_bin.join("lake"));

    if !leanexport_bin.is_file() {
        eprintln!(
            "error: `leanexport` not found at '{}' (Lean >= 4.36.0 toolchain required)",
            leanexport_bin.display()
        );
        return ExitCode::FAILURE;
    }

    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_dir = std::env::temp_dir().join(format!(
        "ilvm_attest_{}_{}",
        std::process::id(),
        nonce
    ));
    if let Err(e) = fs::create_dir_all(&tmp_dir) {
        eprintln!("error: cannot create temp dir '{}': {e}", tmp_dir.display());
        return ExitCode::FAILURE;
    }

    let result = run_attest_pipeline(
        &tmp_dir,
        proof_path_str,
        &proof_src,
        &theorems,
        paranoid,
        &lean_bin,
        &leanexport_bin,
        &lake_bin,
        json_output,
    );

    let _ = fs::remove_dir_all(&tmp_dir);
    result
}

#[allow(clippy::too_many_arguments)]
fn run_attest_pipeline(
    tmp_dir: &Path,
    proof_path_str: &str,
    proof_src: &str,
    theorems: &[String],
    paranoid: bool,
    lean_bin: &Path,
    leanexport_bin: &Path,
    lake_bin: &Path,
    json_output: bool,
) -> ExitCode {
    let mod_name = "IlvmAttestMod";
    let mod_lean = tmp_dir.join(format!("{mod_name}.lean"));
    let mod_olean = tmp_dir.join(format!("{mod_name}.olean"));
    let export_path = tmp_dir.join("proof_export.ndjson");

    if let Err(e) = fs::write(&mod_lean, proof_src) {
        eprintln!("error: failed to write temp module: {e}");
        return ExitCode::FAILURE;
    }

    // Step 1: Compile proof `.lean` -> `.olean` via official `lean`
    let t0 = Instant::now();
    let compile_out = match Command::new(lean_bin)
        .arg("-R")
        .arg(tmp_dir)
        .arg("-o")
        .arg(&mod_olean)
        .arg(&mod_lean)
        .output()
    {
        Ok(o) => o,
        Err(e) => {
            eprintln!("error: failed to execute lean: {e}");
            return ExitCode::FAILURE;
        }
    };
    let compile_ms = t0.elapsed().as_millis();
    if !compile_out.status.success() {
        let diag = format!(
            "{}\n{}",
            String::from_utf8_lossy(&compile_out.stdout),
            String::from_utf8_lossy(&compile_out.stderr)
        );
        emit_attest_result(
            json_output,
            false,
            proof_path_str,
            paranoid,
            theorems,
            0,
            &[],
            &[],
            &[],
            compile_ms,
            0,
            0,
            false,
            Some(&format!("lean compilation failed: {}", diag.trim())),
        );
        return ExitCode::FAILURE;
    }

    // Step 2: Export minimal transitive theorem cone via `leanexport <mod> -- <theorems...>`
    let t1 = Instant::now();
    let mut exp_cmd = Command::new(leanexport_bin);
    exp_cmd.arg(mod_name).arg("--");
    for thm in theorems {
        exp_cmd.arg(thm);
    }
    exp_cmd.env("LEAN_PATH", tmp_dir);
    let exp_out = match exp_cmd.output() {
        Ok(o) => o,
        Err(e) => {
            eprintln!("error: failed to execute leanexport: {e}");
            return ExitCode::FAILURE;
        }
    };
    let export_ms = t1.elapsed().as_millis();
    if !exp_out.status.success() || exp_out.stdout.is_empty() {
        let diag = String::from_utf8_lossy(&exp_out.stderr).trim().to_string();
        emit_attest_result(
            json_output,
            false,
            proof_path_str,
            paranoid,
            theorems,
            exp_out.stdout.len(),
            &[],
            &[],
            &[],
            compile_ms,
            export_ms,
            0,
            false,
            Some(&format!("leanexport failed: {diag}")),
        );
        return ExitCode::FAILURE;
    }
    if let Err(e) = fs::write(&export_path, &exp_out.stdout) {
        eprintln!("error: failed to write NDJSON export: {e}");
        return ExitCode::FAILURE;
    }
    let export_bytes = exp_out.stdout.len();

    // Step 3: Run independent multi-kernel checker (`lake check --from-export=... [--paranoid]`)
    let t2 = Instant::now();
    let sandboxed = bwrap_usable();
    let mut chk_cmd = Command::new(lake_bin);
    chk_cmd.arg("check");
    chk_cmd.arg(format!("--from-export={}", export_path.display()));
    if paranoid {
        chk_cmd.arg("--paranoid");
    }
    if !sandboxed {
        chk_cmd.arg("--inadvisably-no-sandbox");
    }
    let chk_out = match chk_cmd.output() {
        Ok(o) => o,
        Err(e) => {
            eprintln!("error: failed to execute lake check: {e}");
            return ExitCode::FAILURE;
        }
    };
    let check_ms = t2.elapsed().as_millis();

    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&chk_out.stdout),
        String::from_utf8_lossy(&chk_out.stderr)
    );

    let mut kernels_accepted: Vec<String> = Vec::new();
    let mut axioms: Vec<String> = Vec::new();

    for line in combined.lines() {
        let l = line.trim();
        if let Some(k) = l.strip_suffix(" kernel accepts the solution") {
            let kname = k.trim().to_string();
            if !kernels_accepted.contains(&kname) {
                kernels_accepted.push(kname);
            }
        }
        if let Some(rest) = l.strip_prefix("Uses axioms:") {
            for ax in rest.split(',') {
                let a = ax.trim();
                if !a.is_empty() && a != "none" && !axioms.iter().any(|x| x == a) {
                    axioms.push(a.to_string());
                }
            }
        }
    }

    let forbidden_axioms: Vec<String> = axioms
        .iter()
        .filter(|a| !ALLOWED_AXIOMS.contains(&a.as_str()))
        .cloned()
        .collect();

    let min_kernels = if paranoid { 6 } else { 1 };
    let mut err_reason: Option<String> = None;
    if !chk_out.status.success() {
        err_reason = Some(format!(
            "lake check exited non-zero: {}",
            combined.trim()
        ));
    } else if !forbidden_axioms.is_empty() {
        err_reason = Some(format!(
            "forbidden axioms detected: {}",
            forbidden_axioms.join(", ")
        ));
    } else if kernels_accepted.len() < min_kernels {
        err_reason = Some(format!(
            "expected at least {min_kernels} accepting kernel(s), got {} ({:?})",
            kernels_accepted.len(),
            kernels_accepted
        ));
    }

    let passed = err_reason.is_none();
    emit_attest_result(
        json_output,
        passed,
        proof_path_str,
        paranoid,
        theorems,
        export_bytes,
        &kernels_accepted,
        &axioms,
        &forbidden_axioms,
        compile_ms,
        export_ms,
        check_ms,
        sandboxed,
        err_reason.as_deref(),
    );

    if passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_attest_result(
    json_output: bool,
    passed: bool,
    proof_path: &str,
    paranoid: bool,
    theorems: &[String],
    export_bytes: usize,
    kernels_accepted: &[String],
    axioms: &[String],
    forbidden_axioms: &[String],
    compile_ms: u128,
    export_ms: u128,
    check_ms: u128,
    sandboxed: bool,
    error: Option<&str>,
) {
    if json_output {
        let thm_j: Vec<String> = theorems.iter().map(|s| json_escape(s)).collect();
        let kern_j: Vec<String> = kernels_accepted.iter().map(|s| json_escape(s)).collect();
        let ax_j: Vec<String> = axioms.iter().map(|s| json_escape(s)).collect();
        let forb_j: Vec<String> = forbidden_axioms.iter().map(|s| json_escape(s)).collect();
        let err_j = match error {
            Some(e) => json_escape(e),
            None => "null".to_string(),
        };
        println!(
            "{{\n\
             \x20 \"passed\": {passed},\n\
             \x20 \"proof_file\": {},\n\
             \x20 \"paranoid\": {paranoid},\n\
             \x20 \"sandboxed\": {sandboxed},\n\
             \x20 \"theorems\": [{}],\n\
             \x20 \"export_bytes\": {export_bytes},\n\
             \x20 \"kernels_count\": {},\n\
             \x20 \"kernels_accepted\": [{}],\n\
             \x20 \"axioms\": [{}],\n\
             \x20 \"forbidden_axioms\": [{}],\n\
             \x20 \"compile_ms\": {compile_ms},\n\
             \x20 \"export_ms\": {export_ms},\n\
             \x20 \"check_ms\": {check_ms},\n\
             \x20 \"error\": {err_j}\n\
             }}",
            json_escape(proof_path),
            thm_j.join(", "),
            kernels_accepted.len(),
            kern_j.join(", "),
            ax_j.join(", "),
            forb_j.join(", "),
        );
    } else if passed {
        println!(
            "OK attest-lean `{proof_path}` ({} independent kernel(s) accepted: [{}]; axioms: [{}]; export: {} bytes; {}ms compile / {}ms export / {}ms check).",
            kernels_accepted.len(),
            kernels_accepted.join(", "),
            axioms.join(", "),
            export_bytes,
            compile_ms,
            export_ms,
            check_ms,
        );
    } else {
        eprintln!(
            "FAIL attest-lean `{proof_path}`: {}",
            error.unwrap_or("unknown failure")
        );
    }
}
