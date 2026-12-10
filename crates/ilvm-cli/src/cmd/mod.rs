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

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ilvm_core::ast::Diagnostic;
use ilvm_core::checker::{CheckConfig, CheckReport, check_module};
use ilvm_core::compact_grammar_card;
use ilvm_core::diagnostics::render_diagnostics;
use ilvm_core::imports::{SourceResolver, normalize_virtual_path};
use ilvm_core::ir::IrModule;
use ilvm_core::compile_source_with_resolver;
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

pub(crate) fn env_disable_cf_fp_refinement() -> bool {
    env::var("ILVM_CF_FP_FILTER").ok().as_deref() == Some("0")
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

/// Thin OS-filesystem `SourceResolver` adapter for `ilvm-core`'s pure multi-file `.ilvm`
/// import engine (`Issue #16`). Keeps `ilvm-core` 100% zero-I/O while enabling transparent
/// multi-file `import "..."` resolution across CLI and LSP (with optional unsaved-buffer overrides).
pub(crate) struct FsSourceResolver {
    pub(crate) workspace_root: Option<PathBuf>,
    pub(crate) open_overrides: BTreeMap<String, String>,
    pub(crate) loaded_sources: RefCell<BTreeMap<String, String>>,
}

impl FsSourceResolver {
    pub(crate) fn new(workspace_root: Option<PathBuf>) -> Self {
        Self {
            workspace_root,
            open_overrides: BTreeMap::new(),
            loaded_sources: RefCell::new(BTreeMap::new()),
        }
    }

    pub(crate) fn with_overrides(
        workspace_root: Option<PathBuf>,
        open_overrides: BTreeMap<String, String>,
    ) -> Self {
        Self {
            workspace_root,
            open_overrides,
            loaded_sources: RefCell::new(BTreeMap::new()),
        }
    }

    pub(crate) fn into_loaded_sources(self) -> BTreeMap<String, String> {
        self.loaded_sources.into_inner()
    }
}

impl SourceResolver for FsSourceResolver {
    fn resolve(&self, from_path: &str, import_path: &str) -> Result<(String, String), String> {
        let virtual_target = normalize_virtual_path(from_path, import_path);
        // 1. Check in-memory unsaved buffer overrides (for live LSP editing)
        if let Some(src) = self.open_overrides.get(&virtual_target) {
            self.loaded_sources
                .borrow_mut()
                .insert(virtual_target.clone(), src.clone());
            return Ok((virtual_target, src.clone()));
        }

        // 2. Try relative to importing file on disk
        let candidate = PathBuf::from(&virtual_target);
        if candidate.is_file() {
            let src = fs::read_to_string(&candidate)
                .map_err(|e| format!("failed to read imported file '{}': {e}", candidate.display()))?;
            self.loaded_sources
                .borrow_mut()
                .insert(virtual_target.clone(), src.clone());
            return Ok((virtual_target, src));
        }

        // 3. Fallback: try relative to workspace root (if configured)
        if let Some(ref root) = self.workspace_root {
            let root_rel = root.join(import_path);
            let root_norm = normalize_virtual_path("", &root_rel.to_string_lossy());
            if let Some(src) = self.open_overrides.get(&root_norm) {
                self.loaded_sources
                    .borrow_mut()
                    .insert(root_norm.clone(), src.clone());
                return Ok((root_norm, src.clone()));
            }
            if root_rel.is_file() {
                let src = fs::read_to_string(&root_rel).map_err(|e| {
                    format!("failed to read imported file '{}': {e}", root_rel.display())
                })?;
                self.loaded_sources
                    .borrow_mut()
                    .insert(root_norm.clone(), src.clone());
                return Ok((root_norm, src));
            }
        }

        Err(format!(
            "imported file '{import_path}' (resolved to '{virtual_target}') not found"
        ))
    }
}

pub(crate) fn eprint_rendered_diagnostics(
    diags: &[Diagnostic],
    primary_src: Option<&str>,
    primary_file: Option<&str>,
    extra_sources: &BTreeMap<String, String>,
) {
    let mut sources = extra_sources.clone();
    if let (Some(f), Some(s)) = (primary_file, primary_src) {
        let norm = normalize_virtual_path("", f);
        sources.entry(norm).or_insert_with(|| s.to_string());
        sources.entry(f.to_string()).or_insert_with(|| s.to_string());
    }
    for d in diags {
        if let Some(f) = d.file()
            && !sources.contains_key(f)
            && let Ok(text) = fs::read_to_string(f)
        {
            sources.insert(f.to_string(), text);
        }
        for sec in d.secondary_spans() {
            if let Some(ref f) = sec.file
                && !sources.contains_key(f)
                && let Ok(text) = fs::read_to_string(f)
            {
                sources.insert(f.clone(), text);
            }
        }
    }
    eprint!("{}", render_diagnostics(diags, primary_src, primary_file, &sources));
}

pub(crate) type SourceMap = BTreeMap<String, String>;

pub(crate) fn compile_file_with_imports_raw(
    path: &str,
    src: &str,
) -> Result<(IrModule, SourceMap), (Vec<Diagnostic>, SourceMap)> {
    let resolver = FsSourceResolver::new(None);
    match compile_source_with_resolver(path, src, &resolver) {
        Ok((ir, sources)) => Ok((ir, sources)),
        Err(diags) => {
            let mut sources = resolver.into_loaded_sources();
            let norm = normalize_virtual_path("", path);
            sources.insert(norm, src.to_string());
            Err((diags, sources))
        }
    }
}

pub(crate) fn compile_file_with_imports(
    path: &str,
    src: &str,
) -> Result<(IrModule, BTreeMap<String, String>), ExitCode> {
    compile_file_with_imports_raw(path, src).map_err(|(diags, sources)| {
        eprint_rendered_diagnostics(&diags, Some(src), Some(path), &sources);
        ExitCode::FAILURE
    })
}

pub(crate) fn check_file_with_imports(
    path: &str,
    src: &str,
    cfg: &CheckConfig,
) -> Result<(IrModule, CheckReport, BTreeMap<String, String>), ExitCode> {
    let (ir, sources) = compile_file_with_imports(path, src)?;
    match check_module(&ir, cfg) {
        Ok(report) => Ok((ir, report, sources)),
        Err(d) => {
            eprint_rendered_diagnostics(&[d], Some(src), Some(path), &sources);
            Err(ExitCode::FAILURE)
        }
    }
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

    let is_dir_scan = target_path.is_dir();
    let mut loaded = Vec::new();
    for p in paths {
        if let Ok(content) = fs::read_to_string(&p) {
            // In directory scans, skip ILVM's own `@generated by ILVM` verified state-machine
            // artifacts (already proven against their source `.ilvm` specs) so heuristic
            // extraction does not emit double-abstraction noise on generated cores.
            if is_dir_scan
                && content
                    .lines()
                    .next()
                    .is_some_and(|l| l.starts_with("// @generated by ILVM") || l.starts_with("# @generated by ILVM"))
            {
                continue;
            }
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


fn is_skipped_prod_dir(name: &str) -> bool {
    name.starts_with("build-")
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
                | "benchmarks"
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
}

fn is_prod_source_file_name(name: &str) -> bool {
    !name.ends_with(".test.ts")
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
}

fn try_collect_git_unignored_prod_files(dir: &Path) -> Option<Vec<PathBuf>> {
    use std::process::Command;

    let inside = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["rev-parse", "--is-inside-work-tree"])
        .output()
        .ok()?;
    if !inside.status.success() || String::from_utf8_lossy(&inside.stdout).trim() != "true" {
        return None;
    }

    // If `dir` itself is inside a `.gitignore`d subtree (e.g. explicit scan of an ignored folder),
    // `git ls-files --exclude-standard` would skip everything under it; fall back to filesystem walk.
    if let Ok(ign) = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["check-ignore", "-q", "."])
        .status()
        && ign.success()
    {
        return None;
    }

    let listed = Command::new("git")
        .arg("-C")
        .arg(dir)
        .args(["ls-files", "-z", "--cached", "--others", "--exclude-standard"])
        .output()
        .ok()?;
    if !listed.status.success() {
        return None;
    }

    let mut out = Vec::new();
    for raw in listed.stdout.split(|&b| b == 0) {
        if raw.is_empty() {
            continue;
        }
        let Ok(rel_str) = std::str::from_utf8(raw) else {
            continue;
        };
        let rel = Path::new(rel_str);
        let Some(file_name) = rel.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if !is_prod_source_file_name(file_name) {
            continue;
        }
        let mut skip_dir = false;
        if let Some(parent) = rel.parent() {
            for comp in parent.components() {
                if let Some(seg) = comp.as_os_str().to_str()
                    && is_skipped_prod_dir(seg)
                {
                    skip_dir = true;
                    break;
                }
            }
        }
        if skip_dir {
            continue;
        }
        let full = dir.join(rel);
        if full.is_file() {
            out.push(full);
        }
    }
    out.sort();
    out.dedup();
    Some(out)
}

fn collect_rust_and_ts_prod_files_fs(dir: &Path, out: &mut Vec<PathBuf>) {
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
            if is_skipped_prod_dir(name) {
                continue;
            }
            collect_rust_and_ts_prod_files_fs(&path, out);
        } else if is_prod_source_file_name(name) {
            out.push(path);
        }
    }
}

pub(crate) fn collect_rust_and_ts_prod_files(dir: &Path, out: &mut Vec<PathBuf>) {
    if let Some(git_files) = try_collect_git_unignored_prod_files(dir) {
        out.extend(git_files);
        return;
    }
    collect_rust_and_ts_prod_files_fs(dir, out);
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
                "target" | ".git" | "tests" | "benches" | "benchmarks" | "examples" | "node_modules"
            ) {
                continue;
            }
            collect_rust_prod_files(&path, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
}

