use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use ilvm_core::checker::CheckConfig;
use ilvm_core::emit::mermaid::emit_mermaid;
use ilvm_core::emit::rust::{RustEmitOptions, emit_rust_fvdd_layout, emit_rust_with_options};
use ilvm_core::emit::test_harness::HarnessLang;
use ilvm_core::emit::tla::emit_tla_cfg;
use ilvm_core::emit::typescript::{TsAdapter, emit_ts_adapter};
use ilvm_core::emit::{Target, emit_target};
use ilvm_core::{check_source, compile_source, test_harness_from_source};
use super::read_src;

pub(crate) fn cmd_test_harness(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm test-harness <file.ilvm> [--lang rust|ts|go|java] [--out <dir>] [--run]");
        return ExitCode::FAILURE;
    };
    let mut lang = HarnessLang::Rust;
    let mut out_dir = PathBuf::from("out_harness");
    let mut run_now = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--lang" => {
                if let Some(v) = args.get(i + 1)
                    && let Some(l) = HarnessLang::parse(v)
                {
                    lang = l;
                    i += 2;
                    continue;
                }
                eprintln!("error: --lang requires 'rust', 'ts', 'go', or 'java'");
                return ExitCode::FAILURE;
            }
            "--out" => {
                if let Some(v) = args.get(i + 1) {
                    out_dir = PathBuf::from(v);
                    i += 2;
                    continue;
                }
                eprintln!("error: --out requires a directory path");
                return ExitCode::FAILURE;
            }
            "--run" => {
                run_now = true;
                i += 1;
            }
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    let (ir, files, cex) = match test_harness_from_source(&src, lang, &CheckConfig::default()) {
        Ok(r) => r,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = fs::create_dir_all(&out_dir) {
        eprintln!("error: cannot create '{}': {e}", out_dir.display());
        return ExitCode::FAILURE;
    }
    let mut harness_entry = None;
    for (fname, content) in &files {
        let dest = out_dir.join(fname);
        if let Err(e) = fs::write(&dest, content) {
            eprintln!("error: failed to write '{}': {e}", dest.display());
            return ExitCode::FAILURE;
        }
        println!("emitted {}", dest.display());
        if fname.contains("_harness.")
            || fname.ends_with("_harness_test.go")
            || fname.ends_with("Harness.java")
        {
            harness_entry = Some(dest);
        }
    }
    if let Some(c) = cex {
        println!(
            "  note: exported BFS counterexample regression test for [{}] ({} steps)",
            c.invariant_id,
            c.trace.len()
        );
    }
    if run_now && let Some(entry) = harness_entry {
        match lang {
            HarnessLang::Rust => {
                let bin = out_dir.join(format!(
                    "{}_v{}_harness_bin{}",
                    ir.name,
                    ir.version,
                    std::env::consts::EXE_SUFFIX
                ));
                let comp = Command::new("rustc")
                    .args([
                        "--edition",
                        "2021",
                        entry.to_str().unwrap_or_default(),
                        "-o",
                        bin.to_str().unwrap_or_default(),
                    ])
                    .output();
                let Ok(comp) = comp else {
                    eprintln!("error: failed to invoke rustc");
                    return ExitCode::FAILURE;
                };
                if !comp.status.success() {
                    eprintln!(
                        "error: generated Rust harness failed to compile:\n{}",
                        String::from_utf8_lossy(&comp.stderr)
                    );
                    return ExitCode::FAILURE;
                }
                let run = Command::new(&bin).output();
                let _ = fs::remove_file(&bin);
                match run {
                    Ok(out) if out.status.success() => {
                        print!("{}", String::from_utf8_lossy(&out.stdout));
                    }
                    Ok(out) => {
                        eprintln!(
                            "FAIL generated Rust harness failed:\nstdout:\n{}\nstderr:\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        );
                        return ExitCode::FAILURE;
                    }
                    Err(e) => {
                        eprintln!("error: failed to run harness: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            HarnessLang::TypeScript => {
                let run = Command::new("node").arg(&entry).output();
                match run {
                    Ok(out) if out.status.success() => {
                        print!("{}", String::from_utf8_lossy(&out.stdout));
                    }
                    Ok(out) => {
                        eprintln!(
                            "FAIL generated TS harness failed:\nstdout:\n{}\nstderr:\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        );
                        return ExitCode::FAILURE;
                    }
                    Err(e) => {
                        eprintln!("error: failed to invoke node: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            HarnessLang::Go => {
                let go_bin = env::var("ILVM_CEGAR_GO").unwrap_or_else(|_| "go".to_string());
                let run = Command::new(&go_bin)
                    .args(["test", "-vet=off", "-v", "./..."])
                    .current_dir(&out_dir)
                    .output();
                match run {
                    Ok(out) if out.status.success() => {
                        print!("{}", String::from_utf8_lossy(&out.stdout));
                    }
                    Ok(out) => {
                        eprintln!(
                            "FAIL generated Go harness failed:\nstdout:\n{}\nstderr:\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        );
                        return ExitCode::FAILURE;
                    }
                    Err(e) => {
                        eprintln!("error: failed to invoke `{go_bin}`: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
            HarnessLang::Java => {
                let javac_bin = env::var("ILVM_CEGAR_JAVAC").unwrap_or_else(|_| "javac".to_string());
                let java_bin = env::var("ILVM_CEGAR_JAVA").unwrap_or_else(|_| "java".to_string());
                let java_files: Vec<String> = files
                    .iter()
                    .filter(|(n, _)| n.ends_with(".java"))
                    .map(|(n, _)| out_dir.join(n).to_string_lossy().into_owned())
                    .collect();
                let comp = Command::new(&javac_bin).args(&java_files).output();
                let Ok(comp) = comp else {
                    eprintln!("error: failed to invoke `{javac_bin}`");
                    return ExitCode::FAILURE;
                };
                if !comp.status.success() {
                    eprintln!(
                        "error: generated Java harness failed to compile:\n{}",
                        String::from_utf8_lossy(&comp.stderr)
                    );
                    return ExitCode::FAILURE;
                }
                let main_cls = entry
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or_default();
                let run = Command::new(&java_bin)
                    .args(["-cp", out_dir.to_str().unwrap_or("."), main_cls])
                    .output();
                match run {
                    Ok(out) if out.status.success() => {
                        print!("{}", String::from_utf8_lossy(&out.stdout));
                    }
                    Ok(out) => {
                        eprintln!(
                            "FAIL generated Java harness failed:\nstdout:\n{}\nstderr:\n{}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr)
                        );
                        return ExitCode::FAILURE;
                    }
                    Err(e) => {
                        eprintln!("error: failed to invoke `{java_bin}`: {e}");
                        return ExitCode::FAILURE;
                    }
                }
            }
        }
    }
    ExitCode::SUCCESS
}


pub(crate) fn cmd_inspect(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm inspect <file.ilvm>");
        return ExitCode::FAILURE;
    };
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    match compile_source(&src) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok(ir) => {
            println!("module {} v{}", ir.name, ir.version);
            println!("state {} ({} fields):", ir.state_name, ir.fields.len());
            for f in &ir.fields {
                let mut flags = Vec::new();
                if f.monotonic {
                    flags.push("monotonic");
                }
                if f.ghost {
                    flags.push("ghost");
                }
                let flag_str = if flags.is_empty() {
                    String::new()
                } else {
                    format!(" [{}]", flags.join(", "))
                };
                println!("  - {}: {}{}", f.name, f.ty, flag_str);
            }
            println!("invariants ({}):", ir.invariants.len());
            for inv in &ir.invariants {
                println!("  - {}: {}", inv.id, inv.description);
            }
            println!("lowered checkpoints ({}):", ir.all_checkpoints().len());
            for (flow, cp) in ir.all_checkpoints() {
                let caps: Vec<String> = cp
                    .live_locals
                    .iter()
                    .map(|(n, t)| format!("{n}: {t}"))
                    .collect();
                if let Some(qspec) = &cp.quorum {
                    println!(
                        "  - flow `{}` @{} (v{}_{}) -> quorum({} of {}) | captured: [{}]",
                        flow.name,
                        cp.label,
                        ir.version,
                        cp.variant_name,
                        qspec.required,
                        qspec.branches.len(),
                        caps.join(", ")
                    );
                } else {
                    println!(
                        "  - flow `{}` @{} (v{}_{}) -> effect `{}` | captured: [{}]",
                        flow.name,
                        cp.label,
                        ir.version,
                        cp.variant_name,
                        cp.effect,
                        caps.join(", ")
                    );
                }
            }
            ExitCode::SUCCESS
        }
    }
}

pub(crate) fn cmd_build(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!(
            "usage: ilvm build <file.ilvm> --emit rust,ts,go,java,quint,tla,lean,mermaid [--adapter react,effect] [--layout single|fvdd] [--no-std] [--out <dir>]"
        );
        return ExitCode::FAILURE;
    };
    let mut targets = Vec::new();
    let mut ts_adapters = Vec::new();
    let mut out_dir = PathBuf::from("out");
    let mut fvdd_layout = false;
    let mut no_std = false;
    let mut shadow_probe = false;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--emit"
            && let Some(list) = args.get(i + 1)
        {
            for item in list.split(',') {
                match Target::parse(item) {
                    Some(t) => targets.push(t),
                    None => {
                        eprintln!("error: unknown emit target '{item}' (expected rust, ts, go, java, quint, tla, lean, mermaid)");
                        return ExitCode::FAILURE;
                    }
                }
            }
            i += 2;
            continue;
        }
        if args[i] == "--adapter"
            && let Some(list) = args.get(i + 1)
        {
            for item in list.split(',') {
                match TsAdapter::parse(item) {
                    Some(a) => ts_adapters.push(a),
                    None => {
                        eprintln!("error: unknown --adapter '{item}' (expected react, effect)");
                        return ExitCode::FAILURE;
                    }
                }
            }
            i += 2;
            continue;
        }
        if args[i] == "--layout"
            && let Some(layout) = args.get(i + 1)
        {
            match layout.as_str() {
                "single" => fvdd_layout = false,
                "fvdd" => fvdd_layout = true,
                other => {
                    eprintln!("error: unknown --layout '{other}' (expected single or fvdd)");
                    return ExitCode::FAILURE;
                }
            }
            i += 2;
            continue;
        }
        if args[i] == "--no-std" {
            no_std = true;
            i += 1;
            continue;
        }
        if args[i] == "--shadow-probe" {
            shadow_probe = true;
            i += 1;
            continue;
        }
        if args[i] == "--out"
            && let Some(dir) = args.get(i + 1)
        {
            out_dir = PathBuf::from(dir);
            i += 2;
            continue;
        }
        i += 1;
    }
    if targets.is_empty() {
        targets.push(Target::Rust);
    }

    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    // Always verify safety invariants & liveness before emitting production artifacts (Fail-Closed)
    let (ir, report) = match check_source(&src, &CheckConfig::default()) {
        Ok(res) => res,
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            return ExitCode::FAILURE;
        }
    };
    if let Some(cex) = report.violation {
        eprintln!(
            "REFUSED TO BUILD: invariant [{}] violated — {}",
            cex.invariant_id, cex.business_description
        );
        return ExitCode::FAILURE;
    }
    if let Some(lv) = report.liveness_violation {
        eprintln!(
            "REFUSED TO BUILD: liveness [{} | {}] violated — {}",
            lv.property_id, lv.kind, lv.business_description
        );
        return ExitCode::FAILURE;
    }

    if let Err(e) = fs::create_dir_all(&out_dir) {
        eprintln!("error: cannot create output directory '{}': {e}", out_dir.display());
        return ExitCode::FAILURE;
    }

    let rust_opts = RustEmitOptions {
        no_std,
        shadow_probe,
    };
    for target in targets {
        if target == Target::Rust && fvdd_layout {
            let sub_dir = out_dir.join(format!("{}_v{}", ir.name, ir.version));
            if let Err(e) = fs::create_dir_all(&sub_dir) {
                eprintln!("error: cannot create FVDD output dir '{}': {e}", sub_dir.display());
                return ExitCode::FAILURE;
            }
            for (fname, code) in emit_rust_fvdd_layout(&ir, rust_opts) {
                let dest = sub_dir.join(&fname);
                if let Err(e) = fs::write(&dest, code) {
                    eprintln!("error: failed to write '{}': {e}", dest.display());
                    return ExitCode::FAILURE;
                }
                println!("emitted {}", dest.display());
            }
            continue;
        }
        let code = if target == Target::Rust {
            emit_rust_with_options(&ir, rust_opts)
        } else {
            emit_target(&ir, target)
        };
        let file_name = target.output_file_name(&ir);
        let dest = Path::new(&out_dir).join(&file_name);
        if let Err(e) = fs::write(&dest, code) {
            eprintln!("error: failed to write '{}': {e}", dest.display());
            return ExitCode::FAILURE;
        }
        println!("emitted {}", dest.display());
        if target == Target::TypeScript {
            for adapter in &ts_adapters {
                let ad_name = adapter.output_file_name(&ir);
                let ad_dest = Path::new(&out_dir).join(&ad_name);
                if let Err(e) = fs::write(&ad_dest, emit_ts_adapter(&ir, *adapter)) {
                    eprintln!("error: failed to write '{}': {e}", ad_dest.display());
                    return ExitCode::FAILURE;
                }
                println!("emitted {}", ad_dest.display());
            }
        }
        if target == Target::Tla {
            let cfg_name = format!("{}_v{}.cfg", ir.name, ir.version);
            let cfg_dest = Path::new(&out_dir).join(&cfg_name);
            if let Err(e) = fs::write(&cfg_dest, emit_tla_cfg(&ir)) {
                eprintln!("error: failed to write '{}': {e}", cfg_dest.display());
                return ExitCode::FAILURE;
            }
            println!("emitted {}", cfg_dest.display());
        }
    }

    ExitCode::SUCCESS
}

pub(crate) fn cmd_graph(args: &[String]) -> ExitCode {
    let Some(path) = args.first() else {
        eprintln!("usage: ilvm graph <file.ilvm> [--out <file.mmd>]");
        return ExitCode::FAILURE;
    };
    let mut out_path: Option<String> = None;
    let mut i = 1;
    while i < args.len() {
        if args[i] == "--out"
            && let Some(p) = args.get(i + 1)
        {
            out_path = Some(p.clone());
            i += 2;
            continue;
        }
        i += 1;
    }
    let Ok(src) = read_src(path) else {
        return ExitCode::FAILURE;
    };
    match check_source(&src, &CheckConfig::default()) {
        Err(diags) => {
            for d in diags {
                eprintln!("{d}");
            }
            ExitCode::FAILURE
        }
        Ok((ir, report)) => {
            let mmd = emit_mermaid(&ir, report.violation.as_ref());
            if let Some(dest) = out_path {
                if let Err(e) = fs::write(&dest, mmd) {
                    eprintln!("error: failed to write '{dest}': {e}");
                    return ExitCode::FAILURE;
                }
                println!("emitted Mermaid graph to {dest}");
            } else {
                print!("{mmd}");
            }
            ExitCode::SUCCESS
        }
    }
}

