use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use ilvm_core::compile_source;
use ilvm_core::contract_diff::canonical_fingerprint;
use ilvm_core::fsm_scan::{format_fsm_scan_json, scan_rust_files};
use ilvm_scan::extract::{
    extract_fsm_from_sources_with_options, extract_multi_object_fsm_with_options,
    inject_cli_invariants,
};
use ilvm_scan::model::{FindingKind, ScanOptions, Severity};
use ilvm_scan::scaffold::scaffold_ilvm_from_matrix;
use ilvm_scan::scan_sources_with_options;
use super::sarif::{SarifLevel, SarifLogBuilder, SarifResult, SarifRule, rule_name_from_code};
use super::{
    collect_rust_and_ts_prod_files, collect_rust_prod_files, env_disable_sync_primitive_fsm,
    env_disable_v06_extractor, env_disable_v06_frontend_lifecycle,
    env_disable_v06_go_java_precision, load_workspace_sources,
};

pub(crate) fn cmd_fsm_scan(args: &[String]) -> ExitCode {
    let Some(target_path_str) = args.first() else {
        eprintln!(
            "usage: ilvm fsm-scan <file_or_dir> [--ast] [--core <pure_dir>] [--purity-check] [--scaffold <Type>] [--max-suspects N] [--format text|json|sarif]"
        );
        return ExitCode::FAILURE;
    };
    let target_path = PathBuf::from(target_path_str);
    let mut core_dir: Option<PathBuf> = None;
    let mut purity_check = false;
    let mut use_ast = false;
    let mut scaffold_type: Option<String> = None;
    let mut max_suspects: usize = 25;
    let mut min_score: u16 = 0;
    let mut json_output = false;
    let mut sarif_output = false;
    let mut disable_v06_go_java = env_disable_v06_go_java_precision();
    let mut disable_v06_frontend = env_disable_v06_frontend_lifecycle();
    let mut disable_sync_fsm = env_disable_sync_primitive_fsm();

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--ast" => {
                use_ast = true;
                i += 1;
            }
            "--scaffold" => {
                if let Some(name) = args.get(i + 1) {
                    scaffold_type = Some(name.clone());
                    use_ast = true;
                    i += 2;
                    continue;
                }
                eprintln!("error: --scaffold requires a struct/class name");
                return ExitCode::FAILURE;
            }
            "--core" => {
                if let Some(p) = args.get(i + 1) {
                    core_dir = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --core requires a directory path");
                return ExitCode::FAILURE;
            }
            "--purity-check" => {
                purity_check = true;
                i += 1;
            }
            "--max-suspects" | "--top" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(n) = v.parse::<usize>()
                {
                    max_suspects = n;
                    i += 2;
                    continue;
                }
                eprintln!("error: {} requires an integer", args[i]);
                return ExitCode::FAILURE;
            }
            "--min-score" => {
                if let Some(v) = args.get(i + 1)
                    && let Ok(s) = v.parse::<u16>()
                {
                    min_score = s;
                    i += 2;
                    continue;
                }
                eprintln!("error: --min-score requires an integer (0..=100)");
                return ExitCode::FAILURE;
            }
            "--format" => {
                if let Some(fmt) = args.get(i + 1) {
                    match fmt.as_str() {
                        "json" => {
                            json_output = true;
                            sarif_output = false;
                        }
                        "sarif" => {
                            json_output = false;
                            sarif_output = true;
                        }
                        "text" => {
                            json_output = false;
                            sarif_output = false;
                        }
                        other => {
                            eprintln!(
                                "error: unknown --format '{other}' (expected text, json, or sarif)"
                            );
                            return ExitCode::FAILURE;
                        }
                    }
                    i += 2;
                    continue;
                }
                eprintln!("error: --format requires 'text', 'json', or 'sarif'");
                return ExitCode::FAILURE;
            }
            "--no-go-java-v06" => {
                disable_v06_go_java = true;
                i += 1;
            }
            "--no-frontend-v06" => {
                disable_v06_frontend = true;
                i += 1;
            }
            "--no-sync-fsm" => {
                disable_sync_fsm = true;
                i += 1;
            }
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    // Automatically activate real AST+CFG mode when pointing directly at a TS/JS or Python file
    if target_path.is_file()
        && let Some(ext) = target_path.extension().and_then(|e| e.to_str())
        && matches!(ext, "ts" | "tsx" | "mts" | "cts" | "js" | "jsx" | "mjs" | "cjs" | "py")
    {
        use_ast = true;
    }

    let Ok(target_canon) = fs::canonicalize(&target_path) else {
        eprintln!("error: path '{}' does not exist", target_path.display());
        return ExitCode::FAILURE;
    };

    // Real AST + intra-procedural CFG mode (Rust `syn` + TypeScript `oxc_parser`)
    if use_ast {
        let core_canon = match &core_dir {
            Some(p) => match fs::canonicalize(p) {
                Ok(c) => Some(c),
                Err(e) => {
                    eprintln!("error: --core '{}' not accessible: {e}", p.display());
                    return ExitCode::FAILURE;
                }
            },
            None => None,
        };

        let mut source_files: Vec<PathBuf> = Vec::new();
        if target_canon.is_file() {
            source_files.push(target_canon.clone());
        } else {
            collect_rust_and_ts_prod_files(&target_canon, &mut source_files);
            source_files.sort();
        }

        let mut loaded: Vec<(String, String, bool)> = Vec::new();
        for path in &source_files {
            let Ok(content) = fs::read_to_string(path) else {
                continue;
            };
            let rel = if target_canon.is_file() {
                path.file_name()
                    .map(|n| n.to_string_lossy().to_string())
                    .unwrap_or_else(|| path.to_string_lossy().to_string())
            } else {
                path.strip_prefix(&target_canon)
                    .unwrap_or(path)
                    .to_string_lossy()
                    .replace('\\', "/")
            };
            let is_core = core_canon
                .as_ref()
                .is_some_and(|cc| path.starts_with(cc));
            loaded.push((rel, content, is_core));
        }

        let ast_input = loaded
            .iter()
            .filter(|(_, _, is_core)| !*is_core)
            .map(|(p, s, _)| (p.as_str(), s.as_str()));
        let mut ast_report = scan_sources_with_options(
            ast_input,
            ScanOptions {
                audit_outer_enums: core_canon.is_some(),
                heuristic_audit: false,
                disable_v06_extractor_semantics: env_disable_v06_extractor(),
                disable_v06_go_java_precision: disable_v06_go_java,
                disable_v06_frontend_lifecycle: disable_v06_frontend,
                disable_sync_primitive_fsm: disable_sync_fsm,
            },
        );
        if min_score > 0 {
            ast_report
                .findings
                .retain(|f| f.signal_score() >= min_score);
        }

        if let Some(target_type) = &scaffold_type {
            if let Some(matrix) = ast_report
                .matrices
                .iter()
                .find(|m| &m.type_name == target_type)
            {
                print!("{}", scaffold_ilvm_from_matrix(matrix));
                return ExitCode::SUCCESS;
            }
            eprintln!(
                "error: type '{target_type}' not found among discovered state matrices ({} matrices discovered)",
                ast_report.matrices.len()
            );
            return ExitCode::FAILURE;
        }

        // Optionally run pure-core Sans-I/O purity gate across Rust + TS/Python/Go/Java core files
        let mut purity_failed = false;
        if purity_check {
            let rust_core_input = loaded
                .iter()
                .filter(|(p, _, _)| p.ends_with(".rs"))
                .map(|(p, s, c)| (p.as_str(), s.as_str(), *c || core_canon.is_none()));
            let rust_purity_rep = scan_rust_files(rust_core_input, true);
            let multilang_core_input = loaded
                .iter()
                .filter(|(p, _, c)| !p.ends_with(".rs") && (*c || core_canon.is_none()))
                .map(|(p, s, _)| (p.as_str(), s.as_str()));
            let ml_purity_rep = ilvm_scan::purity::check_multilang_purity(multilang_core_input);
            let total_core_files =
                rust_purity_rep.core_files_scanned + ml_purity_rep.files_scanned;
            let total_violations =
                rust_purity_rep.purity_violations.len() + ml_purity_rep.violations.len();
            if total_core_files == 0 {
                purity_failed = true;
                if !json_output && !sarif_output {
                    eprintln!(
                        "FAIL purity-check: 0 supported pure-core source files found under `{}` (fail-closed).",
                        target_path.display()
                    );
                }
            } else if total_violations > 0 {
                purity_failed = true;
                if !json_output && !sarif_output {
                    eprintln!(
                        "FAIL purity-check: {} violation(s) found across {} pure-core file(s):",
                        total_violations, total_core_files
                    );
                    for v in &rust_purity_rep.purity_violations {
                        eprintln!("  {}:{}: forbidden {} (`{}`)", v.file, v.line, v.rule, v.token);
                    }
                    for v in &ml_purity_rep.violations {
                        eprintln!("  {}:{}: forbidden {} (`{}`)", v.file, v.line, v.rule, v.token);
                    }
                }
            } else if !json_output && !sarif_output {
                println!(
                    "OK purity-check: 0 forbidden impure constructs across {} pure-core file(s).",
                    total_core_files
                );
            }
        }

        if sarif_output {
            let mut sarif = SarifLogBuilder::new();
            for f in ast_report.prioritized_findings() {
                let code = f.kind.as_str();
                let rule_id = format!("ILVM/{code}");
                let level = match f.kind {
                    FindingKind::ImplicitFsm | FindingKind::OuterStatefulEnum => SarifLevel::Note,
                    _ => match f.severity {
                        Severity::High => SarifLevel::Error,
                        Severity::Medium => SarifLevel::Warning,
                    },
                };
                sarif.ensure_rule(SarifRule {
                    id: rule_id.clone(),
                    name: rule_name_from_code(code),
                    short_description: format!("ILVM AST+CFG check: {code}"),
                    full_description: f.fix_hint.clone(),
                    default_level: level,
                    tags: vec![
                        "state-machine".to_string(),
                        "static-analysis".to_string(),
                        f.language.as_str().to_string(),
                    ],
                });
                let fp_id = f
                    .method_name
                    .as_deref()
                    .map(|m| format!("{}:{m}", f.line))
                    .unwrap_or_else(|| format!("L{}", f.line));
                let fp = canonical_fingerprint(&f.type_name, code, &fp_id);
                let msg = format!("{} Fix hint: {}", f.summary, f.fix_hint);
                sarif.push_result(SarifResult {
                    rule_id,
                    level,
                    message: msg,
                    uri: f.file.clone(),
                    start_line: f.line,
                    fingerprint: fp,
                });
            }
            print!("{}", sarif.to_json());
            return if purity_failed {
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            };
        }

        if json_output {
            print!("{}", ast_report.format_json());
            return if purity_failed {
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            };
        }

        println!(
            "fsm-scan --ast `{}`: {} file(s) scanned (Rust={}, TypeScript={}, Python={}, Go={}, Java={})",
            target_path.display(),
            ast_report.files_scanned,
            ast_report.rust_files,
            ast_report.ts_files,
            ast_report.py_files,
            ast_report.go_files,
            ast_report.java_files
        );
        let bug_class_count = ast_report
            .findings
            .iter()
            .filter(|f| {
                !matches!(
                    f.kind,
                    ilvm_scan::model::FindingKind::ImplicitFsm
                        | ilvm_scan::model::FindingKind::OuterStatefulEnum
                )
            })
            .count();
        println!(
            "  AST+CFG findings: {} total ({} HIGH; {} bug-class alerts, {} structural), {} state matrices",
            ast_report.findings.len(),
            ast_report.high_count(),
            bug_class_count,
            ast_report.findings.len().saturating_sub(bug_class_count),
            ast_report.matrices.len()
        );
        let wl = &ast_report.workspace_links;
        if wl.total_links() > 0 {
            println!(
                "  workspace index links: {} total (rust_cross_impls={}, rust_wrapper_inners={}, cross_file_superclasses={}, cross_file_super_calls={})",
                wl.total_links(),
                wl.cross_file_impls,
                wl.wrapper_inner_links,
                wl.cross_file_superclasses,
                wl.cross_file_super_calls,
            );
        }
        let prioritized_findings = ast_report.prioritized_findings();
        for f in prioritized_findings.iter().take(max_suspects) {
            let meth = f
                .method_name
                .as_deref()
                .map(|m| format!("::{m}"))
                .unwrap_or_default();
            let scope = f
                .caller_scope
                .as_deref()
                .filter(|s| *s != "public")
                .map(|s| format!(" [{s}]"))
                .unwrap_or_default();
            let pat_tag = if !f.patterns.is_empty()
                && !matches!(f.kind, ilvm_scan::model::FindingKind::ImplicitFsm)
            {
                format!(" [{}]", f.patterns.join("+"))
            } else {
                String::new()
            };
            println!(
                "    - [score={}][{}][{}]{}{} {}:{} `{}{}` — {}",
                f.signal_score(),
                f.severity.as_str(),
                f.kind.as_str(),
                pat_tag,
                scope,
                f.file,
                f.line,
                f.type_name,
                meth,
                f.summary
            );
        }
        if ast_report.findings.len() > max_suspects {
            println!(
                "    ... ({} more; pass --max-suspects {} to see all)",
                ast_report.findings.len() - max_suspects,
                ast_report.findings.len()
            );
        }
        if !ast_report.parse_errors.is_empty() {
            println!("  parse warnings: {}", ast_report.parse_errors.len());
        }
        return if purity_failed {
            ExitCode::FAILURE
        } else {
            ExitCode::SUCCESS
        };
    }

    // Fast L1 lexer mode (zero-dep Rust scanner + multi-language pure-core gate)
    if purity_check && core_dir.is_none() {
        core_dir = Some(target_path.clone());
    }
    let core_canon = match &core_dir {
        Some(p) => match fs::canonicalize(p) {
            Ok(c) => Some(c),
            Err(e) => {
                eprintln!("error: --core '{}' not accessible: {e}", p.display());
                return ExitCode::FAILURE;
            }
        },
        None => None,
    };

    if purity_check {
        let mut all_source_files: Vec<PathBuf> = Vec::new();
        if target_canon.is_file() {
            all_source_files.push(target_canon.clone());
        } else {
            collect_rust_and_ts_prod_files(&target_canon, &mut all_source_files);
            all_source_files.sort();
        }
        let has_non_rust = all_source_files
            .iter()
            .any(|p| p.extension().and_then(|e| e.to_str()) != Some("rs"));
        if has_non_rust || all_source_files.is_empty() {
            let mut loaded_all: Vec<(String, String, bool)> = Vec::new();
            for path in &all_source_files {
                let Ok(content) = fs::read_to_string(path) else {
                    continue;
                };
                let rel = if target_canon.is_file() {
                    path.file_name()
                        .map(|n| n.to_string_lossy().to_string())
                        .unwrap_or_else(|| path.to_string_lossy().to_string())
                } else {
                    path.strip_prefix(&target_canon)
                        .unwrap_or(path)
                        .to_string_lossy()
                        .replace('\\', "/")
                };
                let is_core = core_canon
                    .as_ref()
                    .is_some_and(|cc| path.starts_with(cc));
                loaded_all.push((rel, content, is_core));
            }
            let rust_rep = scan_rust_files(
                loaded_all
                    .iter()
                    .filter(|(p, _, _)| p.ends_with(".rs"))
                    .map(|(p, s, c)| (p.as_str(), s.as_str(), *c)),
                true,
            );
            let ml_rep = ilvm_scan::purity::check_multilang_purity(
                loaded_all
                    .iter()
                    .filter(|(p, _, c)| !p.ends_with(".rs") && *c)
                    .map(|(p, s, _)| (p.as_str(), s.as_str())),
            );
            let total_core_files = rust_rep.core_files_scanned + ml_rep.files_scanned;
            let total_violations =
                rust_rep.purity_violations.len() + ml_rep.violations.len();
            if sarif_output {
                let mut sarif = SarifLogBuilder::new();
                sarif.ensure_rule(SarifRule {
                    id: "ILVM/PURITY_VIOLATION".to_string(),
                    name: "PurityViolation".to_string(),
                    short_description: "Forbidden impure construct inside Sans-I/O pure core".to_string(),
                    full_description: "Move I/O, clock, randomness, or external side effects out of the pure functional core into an explicit shell adapter.".to_string(),
                    default_level: SarifLevel::Error,
                    tags: vec!["purity".to_string(), "sans-io".to_string()],
                });
                for v in &rust_rep.purity_violations {
                    let fp = canonical_fingerprint(&v.file, "PURITY_VIOLATION", &format!("{}:{}", v.rule, v.line));
                    sarif.push_result(SarifResult {
                        rule_id: "ILVM/PURITY_VIOLATION".to_string(),
                        level: SarifLevel::Error,
                        message: format!("forbidden {} (`{}`)", v.rule, v.token),
                        uri: v.file.clone(),
                        start_line: v.line,
                        fingerprint: fp,
                    });
                }
                for v in &ml_rep.violations {
                    let fp = canonical_fingerprint(&v.file, "PURITY_VIOLATION", &format!("{}:{}", v.rule, v.line));
                    sarif.push_result(SarifResult {
                        rule_id: "ILVM/PURITY_VIOLATION".to_string(),
                        level: SarifLevel::Error,
                        message: format!("forbidden {} (`{}`)", v.rule, v.token),
                        uri: v.file.clone(),
                        start_line: v.line,
                        fingerprint: fp,
                    });
                }
                print!("{}", sarif.to_json());
                return if total_core_files == 0 || total_violations > 0 {
                    ExitCode::FAILURE
                } else {
                    ExitCode::SUCCESS
                };
            }
            if json_output {
                let mut viol_json = Vec::new();
                for v in &rust_rep.purity_violations {
                    viol_json.push(format!(
                        "{{\"file\":\"{}\",\"line\":{},\"language\":\"rust\",\"rule\":\"{}\",\"token\":\"{}\"}}",
                        v.file.replace('\\', "\\\\").replace('"', "\\\""),
                        v.line,
                        v.rule.replace('"', "\\\""),
                        v.token.replace('\\', "\\\\").replace('"', "\\\""),
                    ));
                }
                for v in &ml_rep.violations {
                    viol_json.push(format!(
                        "{{\"file\":\"{}\",\"line\":{},\"language\":\"{}\",\"rule\":\"{}\",\"token\":\"{}\"}}",
                        v.file.replace('\\', "\\\\").replace('"', "\\\""),
                        v.line,
                        v.language.as_str(),
                        v.rule.replace('"', "\\\""),
                        v.token.replace('\\', "\\\\").replace('"', "\\\""),
                    ));
                }
                println!(
                    "{{\"files_scanned\":{},\"core_files_scanned\":{},\"rust_files\":{},\"ts_files\":{},\"py_files\":{},\"go_files\":{},\"java_files\":{},\"purity_violations\":[{}]}}",
                    loaded_all.len(),
                    total_core_files,
                    rust_rep.core_files_scanned,
                    ml_rep.ts_files,
                    ml_rep.py_files,
                    ml_rep.go_files,
                    ml_rep.java_files,
                    viol_json.join(","),
                );
                return if total_core_files == 0 || total_violations > 0 {
                    ExitCode::FAILURE
                } else {
                    ExitCode::SUCCESS
                };
            }
            println!(
                "fsm-scan `{}`: {} pure-core file(s) scanned (Rust={}, TypeScript={}, Python={}, Go={}, Java={})",
                target_path.display(),
                total_core_files,
                rust_rep.core_files_scanned,
                ml_rep.ts_files,
                ml_rep.py_files,
                ml_rep.go_files,
                ml_rep.java_files
            );
            if total_core_files == 0 {
                eprintln!(
                    "FAIL purity-check: 0 supported pure-core source files found under `{}` (fail-closed).",
                    target_path.display()
                );
                return ExitCode::FAILURE;
            }
            if total_violations == 0 {
                println!(
                    "OK purity-check: 0 forbidden impure constructs across {} pure-core file(s).",
                    total_core_files
                );
                return ExitCode::SUCCESS;
            }
            eprintln!(
                "FAIL purity-check: {} violation(s) found inside pure core:",
                total_violations
            );
            for v in &rust_rep.purity_violations {
                eprintln!("  {}:{}: forbidden {} (`{}`)", v.file, v.line, v.rule, v.token);
            }
            for v in &ml_rep.violations {
                eprintln!("  {}:{}: forbidden {} (`{}`)", v.file, v.line, v.rule, v.token);
            }
            return ExitCode::FAILURE;
        }
    }

    let mut rust_files: Vec<PathBuf> = Vec::new();
    if target_canon.is_file() {
        rust_files.push(target_canon.clone());
    } else {
        collect_rust_prod_files(&target_canon, &mut rust_files);
        rust_files.sort();
    }

    let mut loaded: Vec<(String, String, bool)> = Vec::new();
    for path in &rust_files {
        let Ok(content) = fs::read_to_string(path) else {
            continue;
        };
        let rel = if target_canon.is_file() {
            path.file_name()
                .map(|n| n.to_string_lossy().to_string())
                .unwrap_or_else(|| path.to_string_lossy().to_string())
        } else {
            path.strip_prefix(&target_canon)
                .unwrap_or(path)
                .to_string_lossy()
                .replace('\\', "/")
        };
        let is_core = core_canon
            .as_ref()
            .is_some_and(|cc| path.starts_with(cc));
        loaded.push((rel, content, is_core));
    }

    let scan_input = loaded
        .iter()
        .map(|(p, s, c)| (p.as_str(), s.as_str(), *c));
    let report = scan_rust_files(scan_input, purity_check);

    if sarif_output {
        let mut sarif = SarifLogBuilder::new();
        for v in &report.purity_violations {
            sarif.ensure_rule(SarifRule {
                id: "ILVM/PURITY_VIOLATION".to_string(),
                name: "PurityViolation".to_string(),
                short_description: "Forbidden impure construct inside Sans-I/O pure core".to_string(),
                full_description: "Move I/O, clock, randomness, or external side effects out of the pure functional core into an explicit shell adapter.".to_string(),
                default_level: SarifLevel::Error,
                tags: vec!["purity".to_string(), "sans-io".to_string()],
            });
            let fp = canonical_fingerprint(&v.file, "PURITY_VIOLATION", &format!("{}:{}", v.rule, v.line));
            sarif.push_result(SarifResult {
                rule_id: "ILVM/PURITY_VIOLATION".to_string(),
                level: SarifLevel::Error,
                message: format!("forbidden {} (`{}`)", v.rule, v.token),
                uri: v.file.clone(),
                start_line: v.line,
                fingerprint: fp,
            });
        }
        print!("{}", sarif.to_json());
        if purity_check && !report.purity_violations.is_empty() {
            return ExitCode::FAILURE;
        }
        return ExitCode::SUCCESS;
    }

    if json_output {
        print!("{}", format_fsm_scan_json(&report));
        if purity_check && !report.purity_violations.is_empty() {
            return ExitCode::FAILURE;
        }
        return ExitCode::SUCCESS;
    }

    println!(
        "fsm-scan `{}`: {} Rust prod file(s) scanned ({} in pure core)",
        target_path.display(),
        report.files_scanned,
        report.core_files_scanned
    );
    println!(
        "  explicit state-machine enums: {} total ({} in pure core, {} in shell/outer)",
        report.explicit_enums.len(),
        report.core_enum_count(),
        report.shell_enum_count()
    );
    if !report.enums_by_group.is_empty() {
        let mut groups: Vec<(&String, &usize)> = report.enums_by_group.iter().collect();
        groups.sort_by(|a, b| b.1.cmp(a.1).then_with(|| a.0.cmp(b.0)));
        let summary: Vec<String> = groups
            .iter()
            .take(10)
            .map(|(g, c)| format!("{g}={c}"))
            .collect();
        println!("  by group: {}", summary.join(", "));
    }

    let shell_suspects: Vec<_> = report
        .implicit_suspects
        .iter()
        .filter(|s| !s.in_core)
        .collect();
    println!(
        "  implicit state-machine suspects outside pure core: {} ({} HIGH confirmed-mutated)",
        shell_suspects.len(),
        report.shell_high_suspect_count()
    );
    for s in shell_suspects.iter().take(max_suspects) {
        let clippy_tag = if s.suppressed_clippy_bools {
            " [allow(struct_excessive_bools)]"
        } else {
            ""
        };
        let field_details: Vec<String> = s
            .fields
            .iter()
            .map(|f| {
                if f.write_lines.is_empty() {
                    format!("{}: {}", f.name, f.ty)
                } else {
                    let preview: Vec<String> = f
                        .write_lines
                        .iter()
                        .take(3)
                        .map(|l| format!("L{l}"))
                        .collect();
                    let extra = if f.write_lines.len() > 3 { "+…" } else { "" };
                    format!("{}: {} (writes:{}{})", f.name, f.ty, preview.join(","), extra)
                }
            })
            .collect();
        println!(
            "    - [{}] {}:{} struct `{}` (~{} states, {} mutated){} -> [{}]",
            s.severity.as_str(),
            s.file,
            s.line,
            s.struct_name,
            s.combo_states,
            s.mutated_flag_count,
            clippy_tag,
            field_details.join("; ")
        );
    }
    if shell_suspects.len() > max_suspects {
        println!(
            "    ... ({} more; pass --max-suspects {} to see all)",
            shell_suspects.len() - max_suspects,
            shell_suspects.len()
        );
    }

    if purity_check {
        if report.purity_violations.is_empty() {
            println!(
                "OK purity-check: 0 forbidden impure constructs across {} pure-core file(s).",
                report.core_files_scanned
            );
        } else {
            eprintln!(
                "FAIL purity-check: {} violation(s) found inside pure core:",
                report.purity_violations.len()
            );
            for v in &report.purity_violations {
                eprintln!(
                    "  {}:{}: forbidden {} (`{}`)",
                    v.file, v.line, v.rule, v.token
                );
            }
            return ExitCode::FAILURE;
        }
    }

    ExitCode::SUCCESS
}


pub(crate) fn cmd_fsm_extract(args: &[String]) -> ExitCode {
    let Some(target) = args.first() else {
        eprintln!(
            "usage: ilvm fsm-extract <file_or_dir> --type <Type> [--audit] [--invariant <expr>] [--out <file.ilvm>]"
        );
        return ExitCode::FAILURE;
    };
    let mut target_type: Option<String> = None;
    let mut multi_types: Vec<String> = Vec::new();
    let mut multi_object = false;
    let mut out_path: Option<String> = None;
    let mut audit_locate = false;
    let mut disable_v06_extract = env_disable_v06_extractor();
    let mut disable_v06_go_java = env_disable_v06_go_java_precision();
    let mut disable_v06_frontend = env_disable_v06_frontend_lifecycle();
    let mut disable_sync_fsm = env_disable_sync_primitive_fsm();
    let mut cli_invariants: Vec<String> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--type" => {
                if let Some(v) = args.get(i + 1) {
                    target_type = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --type requires a struct or class name");
                return ExitCode::FAILURE;
            }
            "--types" => {
                if let Some(v) = args.get(i + 1) {
                    multi_types = v
                        .split(',')
                        .map(|s| s.trim().to_string())
                        .filter(|s| !s.is_empty())
                        .collect();
                    if multi_types.len() >= 2 {
                        multi_object = true;
                        i += 2;
                        continue;
                    }
                }
                eprintln!("error: --types requires comma-separated types (e.g. Controller,Store,Worker)");
                return ExitCode::FAILURE;
            }
            "--multi-object" => {
                multi_object = true;
                i += 1;
            }
            "--out" => {
                if let Some(v) = args.get(i + 1) {
                    out_path = Some(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --out requires a file path");
                return ExitCode::FAILURE;
            }
            "--invariant" => {
                if let Some(v) = args.get(i + 1) {
                    cli_invariants.push(v.clone());
                    i += 2;
                    continue;
                }
                eprintln!("error: --invariant requires an expression (e.g. \"closed => !has_timer\")");
                return ExitCode::FAILURE;
            }
            "--audit" => {
                audit_locate = true;
                i += 1;
            }
            "--no-extract-v06" => {
                disable_v06_extract = true;
                i += 1;
            }
            "--no-go-java-v06" => {
                disable_v06_go_java = true;
                i += 1;
            }
            "--no-frontend-v06" => {
                disable_v06_frontend = true;
                i += 1;
            }
            "--no-sync-fsm" => {
                disable_sync_fsm = true;
                i += 1;
            }
            other => {
                eprintln!("error: unknown fsm-extract option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    if target_type.is_none() && multi_types.is_empty() {
        eprintln!("error: --type <Type> or --types <A,B,...> is required for `ilvm fsm-extract`");
        return ExitCode::FAILURE;
    }

    let Ok(loaded) = load_workspace_sources(target) else {
        return ExitCode::FAILURE;
    };
    let refs: Vec<(&str, &str)> = loaded
        .iter()
        .map(|(p, c)| (p.as_str(), c.as_str()))
        .collect();

    let scan_opts = ScanOptions {
        audit_outer_enums: false,
        heuristic_audit: audit_locate,
        disable_v06_extractor_semantics: disable_v06_extract,
        disable_v06_go_java_precision: disable_v06_go_java,
        disable_v06_frontend_lifecycle: disable_v06_frontend,
        disable_sync_primitive_fsm: disable_sync_fsm,
    };
    let mut fsm = if multi_object {
        let owned: Vec<String> = if !multi_types.is_empty() {
            multi_types.clone()
        } else {
            vec![target_type.clone().unwrap_or_default()]
        };
        let t_refs: Vec<&str> = owned.iter().map(String::as_str).collect();
        match extract_multi_object_fsm_with_options(refs, &t_refs, scan_opts) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        }
    } else {
        let tname = target_type.unwrap_or_default();
        match extract_fsm_from_sources_with_options(refs, &tname, scan_opts) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::FAILURE;
            }
        }
    };
    if let Err(e) = inject_cli_invariants(&mut fsm, &cli_invariants) {
        eprintln!("error: {e}");
        return ExitCode::FAILURE;
    }

    // Soundness check: verify extracted `.ilvm` parses and validates cleanly via `ilvm-core`
    if let Err(diags) = compile_source(&fsm.ilvm_source) {
        eprintln!("error: extracted `.ilvm` failed internal validation:");
        for d in diags {
            eprintln!("  {d}");
        }
        return ExitCode::FAILURE;
    }

    if let Some(dest) = out_path {
        if let Err(e) = fs::write(&dest, &fsm.ilvm_source) {
            eprintln!("error: failed to write '{dest}': {e}");
            return ExitCode::FAILURE;
        }
        println!(
            "extracted `{}` ({}, {} fields, {} flows) -> {}",
            fsm.type_name,
            fsm.language.as_str(),
            fsm.fields.len(),
            fsm.flows.len(),
            dest
        );
    } else {
        print!("{}", fsm.ilvm_source);
    }
    ExitCode::SUCCESS
}

