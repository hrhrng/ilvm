pub(crate) mod build_inspect;
pub(crate) mod cegar;
pub(crate) mod distributed;
pub(crate) mod fsm_check;
pub(crate) mod fsm_diff;
pub(crate) mod fsm_scan;
pub(crate) mod replay;
pub(crate) mod sarif;
pub(crate) mod smt;
pub(crate) mod spec_check;
pub(crate) mod traces;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ilvm_core::compact_grammar_card;
use ilvm_scan::detect_language;

pub(crate) fn env_disable_v06_extractor() -> bool {
    env::var("ILVM_EXTRACT_V06").ok().as_deref() == Some("0")
}

pub(crate) fn env_disable_v06_cegar() -> bool {
    env::var("ILVM_CEGAR_V06").ok().as_deref() == Some("0")
}

pub(crate) fn env_disable_v06_replay_guided() -> bool {
    env::var("ILVM_REPLAY_GUIDED").ok().as_deref() == Some("0")
}

pub(crate) fn env_disable_v06_go_java_precision() -> bool {
    env::var("ILVM_GO_JAVA_V06").ok().as_deref() == Some("0")
}

pub(crate) fn env_disable_v06_frontend_lifecycle() -> bool {
    env::var("ILVM_FRONTEND_V06").ok().as_deref() == Some("0")
}

pub(crate) fn env_disable_sync_primitive_fsm() -> bool {
    env::var("ILVM_SYNC_FSM").ok().as_deref() == Some("0")
}

pub(crate) fn env_disable_lock_set_inference() -> bool {
    env::var("ILVM_LOCK_SET").ok().as_deref() == Some("0")
}

pub(crate) fn env_disable_diff_inferred_contracts() -> bool {
    env::var("ILVM_DIFF_INFERRED_CONTRACTS").ok().as_deref() == Some("0")
}

pub(crate) fn read_src(path: &str) -> Result<String, ExitCode> {
    fs::read_to_string(path).map_err(|e| {
        eprintln!("error: failed to read '{path}': {e}");
        ExitCode::FAILURE
    })
}


pub(crate) fn cmd_grammar() -> ExitCode {
    print!("{}", compact_grammar_card());
    ExitCode::SUCCESS
}

pub(crate) fn load_workspace_sources(target: &str) -> Result<Vec<(String, String)>, ExitCode> {
    let target_path = Path::new(target);
    let mut paths = Vec::new();
    if target_path.is_file() {
        paths.push(target_path.to_path_buf());
    } else if target_path.is_dir() {
        collect_rust_and_ts_prod_files(target_path, &mut paths);
    } else {
        eprintln!("error: path '{target}' does not exist");
        return Err(ExitCode::FAILURE);
    }

    let mut loaded = Vec::new();
    for p in paths {
        if let Ok(content) = fs::read_to_string(&p) {
            let rel = p
                .strip_prefix(target_path)
                .ok()
                .filter(|r| !r.as_os_str().is_empty())
                .map(|r| r.to_string_lossy().replace('\\', "/"))
                .unwrap_or_else(|| p.to_string_lossy().replace('\\', "/"));
            loaded.push((rel, content));
        }
    }
    Ok(loaded)
}


pub(crate) fn clean_tool_path(path: &Path) -> PathBuf {
    let s = path.to_string_lossy();
    if let Some(stripped) = s.strip_prefix(r"\\?\UNC\") {
        PathBuf::from(format!(r"\\{stripped}"))
    } else if let Some(stripped) = s.strip_prefix(r"\\?\") {
        PathBuf::from(stripped)
    } else {
        path.to_path_buf()
    }
}

pub(crate) fn json_escape_cli(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                out.push_str(&format!("\\u{:04x}", c as u32));
            }
            other => out.push(other),
        }
    }
    out
}


pub(crate) fn collect_rust_and_ts_prod_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut children: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|de| de.path()))
        .collect();
    children.sort();
    for path in children {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_dir() {
            if name.starts_with("build-")
                || matches!(
                    name,
                    "target"
                        | ".git"
                        | ".next"
                        | ".nuxt"
                        | ".astro"
                        | ".output"
                        | ".vercel"
                        | "coverage"
                        | "test"
                        | "tests"
                        | "test-utils"
                        | "testing"
                        | "__tests__"
                        | "__pycache__"
                        | ".venv"
                        | "venv"
                        | "benches"
                        | "examples"
                        | "docs"
                        | "docs_src"
                        | "node_modules"
                        | "dist"
                        | "build"
                        | "vendor"
                        | ".gradle"
                        | "out"
                        | "bin"
                )
            {
                continue;
            }
            collect_rust_and_ts_prod_files(&path, out);
        } else if !name.ends_with(".test.ts")
            && !name.ends_with(".spec.ts")
            && !name.ends_with(".d.ts")
            && !name.ends_with(".min.js")
            && !name.ends_with(".min.mjs")
            && !name.ends_with(".bundle.js")
            && !name.ends_with(".bundle.mjs")
            && !name.starts_with("test_")
            && !name.ends_with("_test.py")
            && !name.ends_with("_test.go")
            && !name.ends_with("Test.java")
            && !name.ends_with("Tests.java")
            && !name.ends_with("IT.java")
            && !name.contains("test-util")
            && !name.contains("test_util")
            && name != "testing.rs"
            && name != "conftest.py"
            && detect_language(name).is_some()
        {
            out.push(path);
        }
    }
}

pub(crate) fn collect_rust_prod_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let mut children: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|de| de.path()))
        .collect();
    children.sort();
    for path in children {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_dir() {
            if matches!(
                name,
                "target" | ".git" | "tests" | "benches" | "examples" | "node_modules"
            ) {
                continue;
            }
            collect_rust_prod_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

