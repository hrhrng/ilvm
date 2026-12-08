//! Repo-Native Test-Runner Auto-Detection & CEGAR Repro Execution (`--runner`).
//!
//! Bridges Tier 2.8 `--emit-repro` / `--verify-repro` with real-world repositories:
//! - TypeScript / JS: Vitest (`vitest.config.*` / `config/vitest.config.*` + `node_modules/.bin/vitest`)
//! - Python: pytest (repo `.venv`/`venv` `pytest` + `pyproject.toml`/`pytest.ini`/`conftest.py`)
//! - Rust: Cargo integration tests (`Cargo.toml` package/lib crate discovery)
//! - Go: native `go test -v -run TestIlvmCegar`
//! - Java: Maven (`pom.xml` -> `mvn test -Dtest=...`) or Gradle (`./gradlew test --tests ...`) with JUnit 5
//! - Clean fallback to Standalone single-file runners (`node`/`tsx`, `python3`, `rustc`, `javac+java`)
//!   whenever a target is outside a build project or `--runner standalone` is explicitly requested.

use std::env;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use ilvm_scan::model::Language;
use ilvm_scan::repro::{ReproEmitOptions, ReproRunnerKind, is_standalone_rust_source};

use crate::{
    CegarRunResult, discover_python_env, extract_concise_error, find_ancestor_file,
    parse_cegar_verdicts,
};

/// Concrete runner decision resolved for a specific target source file.
#[derive(Debug, Clone)]
pub(crate) struct ResolvedRepoRunner {
    pub kind: ReproRunnerKind,
    pub display_name: String,
    pub work_dir: Option<PathBuf>,
    pub binary: Option<PathBuf>,
    pub config_path: Option<PathBuf>,
    pub import_specifier: Option<String>,
    pub extra_paths: Vec<PathBuf>,
}

/// RAII cleanup guard for any temporary test file staged inside a target repository during `--verify-repro`.
struct StagedFileGuard {
    file: PathBuf,
    remove_dir_if_empty: Option<PathBuf>,
}

impl Drop for StagedFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.file);
        if let Some(ref dir) = self.remove_dir_if_empty {
            let _ = fs::remove_dir(dir); // succeeds only if empty
        }
    }
}

/// Detect the best test runner for `(lang, source_file)` honoring explicit `requested` overrides.
pub(crate) fn detect_repo_runner(
    lang: Language,
    source_file: &Path,
    source_text: &str,
    emit_dir: Option<&Path>,
    requested: ReproRunnerKind,
) -> ResolvedRepoRunner {
    if requested == ReproRunnerKind::Standalone {
        return ResolvedRepoRunner {
            kind: ReproRunnerKind::Standalone,
            display_name: standalone_runner_label(lang).to_string(),
            work_dir: source_file.parent().map(Path::to_path_buf),
            binary: None,
            config_path: None,
            import_specifier: None,
            extra_paths: Vec::new(),
        };
    }

    match lang {
        Language::TypeScript => detect_ts_runner(source_file, emit_dir, requested),
        Language::Python => detect_py_runner(source_file, requested),
        Language::Rust => detect_rust_runner(source_file, source_text, requested),
        Language::Go => ResolvedRepoRunner {
            kind: ReproRunnerKind::GoTest,
            display_name: "go test".to_string(),
            work_dir: source_file.parent().map(Path::to_path_buf),
            binary: Some(PathBuf::from(
                env::var("ILVM_CEGAR_GO").unwrap_or_else(|_| "go".to_string()),
            )),
            config_path: find_ancestor_file(source_file, "go.mod"),
            import_specifier: None,
            extra_paths: Vec::new(),
        },
        Language::Java => detect_java_runner(source_file, requested),
    }
}

/// Populate `ReproEmitOptions` with the resolved runner kind, import specifier, and repo root hint.
pub(crate) fn apply_resolved_runner(opts: &mut ReproEmitOptions, resolved: &ResolvedRepoRunner) {
    opts.runner = resolved.kind;
    opts.import_specifier = resolved.import_specifier.clone();
    opts.repo_root_hint = resolved
        .work_dir
        .as_ref()
        .map(|p| p.to_string_lossy().replace('\\', "/"));
}

/// Execute a repo-native runner (`Vitest`, `Pytest`, `CargoTest`, `Junit`).
/// Returns `None` for `Standalone` and `GoTest` so the existing standalone / Go harness runner executes directly.
pub(crate) fn run_repo_native_cegar_harness(
    lang: Language,
    resolved: &ResolvedRepoRunner,
    repro_file: &Path,
    source_file: &Path,
    source_text: &str,
) -> Option<CegarRunResult> {
    match (lang, resolved.kind) {
        (Language::TypeScript, ReproRunnerKind::Vitest) => {
            Some(run_vitest_harness(resolved, repro_file, source_file))
        }
        (Language::Python, ReproRunnerKind::Pytest) => {
            Some(run_pytest_harness(resolved, repro_file))
        }
        (Language::Rust, ReproRunnerKind::CargoTest) => {
            Some(run_cargo_test_harness(resolved, repro_file))
        }
        (Language::Java, ReproRunnerKind::Junit) => {
            Some(run_java_junit_harness(resolved, repro_file, source_file, source_text))
        }
        _ => None,
    }
}

fn standalone_runner_label(lang: Language) -> &'static str {
    match lang {
        Language::Rust => "rustc",
        Language::TypeScript => "node/tsx",
        Language::Python => "python3",
        Language::Go => "go test",
        Language::Java => "javac+java",
    }
}

// ---------------------------------------------------------------------------
// TypeScript / Vitest detection & execution
// ---------------------------------------------------------------------------

fn detect_ts_runner(
    source_file: &Path,
    emit_dir: Option<&Path>,
    requested: ReproRunnerKind,
) -> ResolvedRepoRunner {
    let mut vitest_bin: Option<PathBuf> = env::var_os("ILVM_CEGAR_VITEST")
        .map(PathBuf::from)
        .filter(|p| p.is_file());
    let mut vitest_config: Option<PathBuf> = None;
    let mut work_dir: Option<PathBuf> = None;
    let mut pkg_mentions_vitest = false;

    let mut cur = source_file.parent();
    let mut depth = 0usize;
    while let Some(dir) = cur {
        if depth > 12 {
            break;
        }
        depth += 1;

        if vitest_config.is_none() {
            for rel in [
                "vitest.config.ts",
                "vitest.config.mts",
                "vitest.config.mjs",
                "vitest.config.js",
                "vitest.config.cjs",
                "config/vitest.config.ts",
                "config/vitest.config.mts",
                "config/vitest.config.mjs",
                "config/vitest.config.js",
            ] {
                let cand = dir.join(rel);
                if cand.is_file() {
                    vitest_config = Some(cand);
                    if work_dir.is_none() {
                        work_dir = Some(dir.to_path_buf());
                    }
                    break;
                }
            }
        }

        let pkg_json = dir.join("package.json");
        if pkg_json.is_file() {
            if work_dir.is_none() {
                work_dir = Some(dir.to_path_buf());
            }
            if !pkg_mentions_vitest
                && let Ok(txt) = fs::read_to_string(&pkg_json)
                && txt.contains("\"vitest\"")
            {
                pkg_mentions_vitest = true;
                work_dir = Some(dir.to_path_buf());
            }
        }

        if vitest_bin.is_none() {
            let nm_bin = dir.join("node_modules").join(".bin");
            for name in ["vitest", "vitest.cmd"] {
                let cand = nm_bin.join(name);
                if cand.is_file() {
                    vitest_bin = Some(cand);
                    if work_dir.is_none() {
                        work_dir = Some(dir.to_path_buf());
                    }
                    break;
                }
            }
        }

        if dir.join(".git").exists() && (vitest_bin.is_some() || vitest_config.is_some()) {
            break;
        }
        cur = dir.parent();
    }

    let auto_match = vitest_bin.is_some() && (vitest_config.is_some() || pkg_mentions_vitest);
    let use_vitest = requested == ReproRunnerKind::Vitest
        || (requested == ReproRunnerKind::Auto && auto_match);

    if use_vitest {
        // Compute relative ESM import specifier from harness location (either user `--emit-repro` dir
        // or staged alongside `source_file`) to `source_file`, stripping `.ts`/`.tsx` for Vite/Vitest.
        let harness_dir = emit_dir.unwrap_or_else(|| source_file.parent().unwrap_or(Path::new(".")));
        let import_spec = compute_ts_import_specifier(harness_dir, source_file);
        ResolvedRepoRunner {
            kind: ReproRunnerKind::Vitest,
            display_name: "vitest".to_string(),
            work_dir,
            binary: vitest_bin,
            config_path: vitest_config,
            import_specifier: Some(import_spec),
            extra_paths: Vec::new(),
        }
    } else {
        ResolvedRepoRunner {
            kind: ReproRunnerKind::Standalone,
            display_name: "node/tsx".to_string(),
            work_dir,
            binary: None,
            config_path: None,
            import_specifier: None,
            extra_paths: Vec::new(),
        }
    }
}

fn canonicalize_best_effort(path: &Path) -> PathBuf {
    if let Ok(canon) = fs::canonicalize(path) {
        return canon;
    }
    let mut tail = Vec::new();
    let mut cur = path;
    while let Some(parent) = cur.parent() {
        if let Some(name) = cur.file_name() {
            tail.push(name.to_os_string());
        }
        if let Ok(mut base) = fs::canonicalize(parent) {
            for seg in tail.into_iter().rev() {
                base.push(seg);
            }
            return base;
        }
        cur = parent;
    }
    path.to_path_buf()
}

fn compute_ts_import_specifier(from_dir: &Path, target_file: &Path) -> String {
    let from_abs = canonicalize_best_effort(from_dir);
    let target_abs = canonicalize_best_effort(target_file);
    let rel = relative_path(&from_abs, &target_abs).unwrap_or(target_abs);
    let mut s = rel.to_string_lossy().replace('\\', "/");
    for ext in [".ts", ".tsx", ".mts", ".cts"] {
        if let Some(stripped) = s.strip_suffix(ext) {
            s = stripped.to_string();
            break;
        }
    }
    if !s.starts_with('.') && !s.starts_with('/') {
        s = format!("./{s}");
    }
    s
}

fn run_vitest_harness(
    resolved: &ResolvedRepoRunner,
    repro_file: &Path,
    source_file: &Path,
) -> CegarRunResult {
    let runner_desc = "vitest".to_string();
    let Some(ref bin) = resolved.binary else {
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(
                "vitest binary not found in `node_modules/.bin/vitest` (set ILVM_CEGAR_VITEST or install deps)"
                    .to_string(),
            ),
        };
    };

    let work_dir = resolved
        .work_dir
        .clone()
        .or_else(|| source_file.parent().map(Path::to_path_buf))
        .unwrap_or_else(|| PathBuf::from("."));

    // Stage the test file alongside `source_file` so relative imports (`./foo`) and Vitest's
    // repo `include` globs match cleanly, cleaning up unconditionally via RAII drop guard.
    let stage_dir = source_file
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let file_name = repro_file
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("ilvm_cegar.ilvm_repro.test.ts");
    // Avoid leading `.` so Vitest/Vite `**/*.test.ts` globs never skip the staged test file.
    let staged_name = format!("ilvm_cegar_tmp_{}_{file_name}", std::process::id());
    let staged_path = stage_dir.join(&staged_name);

    // Rewrite import specifier cleanly for the staged location next to `source_file`
    let raw_content = match fs::read_to_string(repro_file) {
        Ok(c) => c,
        Err(e) => {
            return CegarRunResult {
                verdicts: None,
                runner_desc,
                failure_reason: Some(format!("failed to read emitted vitest harness: {e}")),
            };
        }
    };
    let staged_import = compute_ts_import_specifier(&stage_dir, source_file);
    let content = if let Some(ref orig_spec) = resolved.import_specifier
        && orig_spec != &staged_import
    {
        raw_content.replace(
            &format!("from \"{orig_spec}\""),
            &format!("from \"{staged_import}\""),
        )
    } else {
        raw_content
    };
    if let Err(e) = fs::write(&staged_path, content) {
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(format!(
                "failed to stage temporary vitest file '{}': {e}",
                staged_path.display()
            )),
        };
    }
    let _guard = StagedFileGuard {
        file: staged_path.clone(),
        remove_dir_if_empty: None,
    };

    let test_arg = staged_path
        .strip_prefix(&work_dir)
        .unwrap_or(&staged_path)
        .to_string_lossy()
        .replace('\\', "/");

    let mut cmd = Command::new(bin);
    cmd.arg("run").current_dir(&work_dir);
    if let Some(ref cfg) = resolved.config_path {
        let cfg_arg = cfg
            .strip_prefix(&work_dir)
            .unwrap_or(cfg)
            .to_string_lossy()
            .replace('\\', "/");
        cmd.args(["--config", &cfg_arg]);
    }
    cmd.args(["--reporter=verbose", &test_arg]);

    let ran = match cmd.output() {
        Ok(out) => out,
        Err(e) => {
            return CegarRunResult {
                verdicts: None,
                runner_desc,
                failure_reason: Some(format!("failed to invoke `{}`: {e}", bin.display())),
            };
        }
    };
    let stdout = String::from_utf8_lossy(&ran.stdout);
    let stderr = String::from_utf8_lossy(&ran.stderr);
    let combined = format!("{stdout}\n{stderr}");
    let verdicts = parse_cegar_verdicts(&combined);
    if !ran.status.success() && verdicts.is_empty() {
        let err = extract_concise_error(&stderr, &stdout);
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(err),
        };
    }
    CegarRunResult {
        verdicts: Some(verdicts),
        runner_desc,
        failure_reason: None,
    }
}

// ---------------------------------------------------------------------------
// Python / pytest detection & execution
// ---------------------------------------------------------------------------

fn detect_py_runner(source_file: &Path, requested: ReproRunnerKind) -> ResolvedRepoRunner {
    let (_, extra_paths) = discover_python_env(source_file);
    let mut pytest_bin: Option<PathBuf> = env::var_os("ILVM_CEGAR_PYTEST")
        .map(PathBuf::from)
        .filter(|p| p.is_file());
    let mut work_dir: Option<PathBuf> = None;
    let mut has_pytest_marker = false;

    let mut cur = source_file.parent();
    let mut depth = 0usize;
    while let Some(dir) = cur {
        if depth > 12 {
            break;
        }
        depth += 1;

        if pytest_bin.is_none() {
            for rel in [
                ".venv/bin/pytest",
                "venv/bin/pytest",
                ".venv/Scripts/pytest.exe",
                "venv/Scripts/pytest.exe",
            ] {
                let cand = dir.join(rel);
                if cand.is_file() {
                    pytest_bin = Some(cand);
                    break;
                }
            }
        }
        if dir.join("pytest.ini").is_file()
            || dir.join("conftest.py").is_file()
            || dir.join("pyproject.toml").is_file()
        {
            has_pytest_marker = true;
            if work_dir.is_none() {
                work_dir = Some(dir.to_path_buf());
            }
        }
        if dir.join(".git").exists() && pytest_bin.is_some() {
            break;
        }
        cur = dir.parent();
    }

    if pytest_bin.is_none()
        && let Some(venv) = env::var_os("VIRTUAL_ENV")
    {
        let root = PathBuf::from(venv);
        pytest_bin = ["bin/pytest", "Scripts/pytest.exe"]
            .iter()
            .map(|r| root.join(r))
            .find(|p| p.is_file());
    }

    let auto_match = pytest_bin.is_some() && has_pytest_marker;
    let use_pytest = requested == ReproRunnerKind::Pytest
        || (requested == ReproRunnerKind::Auto && auto_match);

    if use_pytest {
        let bin = pytest_bin.unwrap_or_else(|| PathBuf::from("pytest"));
        ResolvedRepoRunner {
            kind: ReproRunnerKind::Pytest,
            display_name: format!("pytest ({})", bin.display()),
            work_dir,
            binary: Some(bin),
            config_path: None,
            import_specifier: None,
            extra_paths,
        }
    } else {
        ResolvedRepoRunner {
            kind: ReproRunnerKind::Standalone,
            display_name: "python3".to_string(),
            work_dir,
            binary: None,
            config_path: None,
            import_specifier: None,
            extra_paths,
        }
    }
}

fn run_pytest_harness(resolved: &ResolvedRepoRunner, repro_file: &Path) -> CegarRunResult {
    let bin = resolved
        .binary
        .clone()
        .unwrap_or_else(|| PathBuf::from("pytest"));
    let runner_desc = format!("pytest ({})", bin.display());

    let mut cmd = Command::new(&bin);
    cmd.args(["-q", "-s", "--no-header", "-o", "addopts="])
        .arg(repro_file);
    if let Some(ref wd) = resolved.work_dir {
        cmd.current_dir(wd);
    }
    if !resolved.extra_paths.is_empty() {
        let mut py_paths = resolved.extra_paths.clone();
        if let Some(existing) = env::var_os("PYTHONPATH") {
            py_paths.extend(env::split_paths(&existing));
        }
        if let Ok(joined) = env::join_paths(py_paths) {
            cmd.env("PYTHONPATH", joined);
        }
    }

    let ran = match cmd.output() {
        Ok(out) => out,
        Err(e) => {
            return CegarRunResult {
                verdicts: None,
                runner_desc,
                failure_reason: Some(format!("failed to invoke pytest (`{}`): {e}", bin.display())),
            };
        }
    };
    let stdout = String::from_utf8_lossy(&ran.stdout);
    let stderr = String::from_utf8_lossy(&ran.stderr);
    let combined = format!("{stdout}\n{stderr}");
    let verdicts = parse_cegar_verdicts(&combined);
    if !ran.status.success() && verdicts.is_empty() {
        let err = extract_concise_error(&stderr, &stdout);
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(err),
        };
    }
    CegarRunResult {
        verdicts: Some(verdicts),
        runner_desc,
        failure_reason: None,
    }
}

// ---------------------------------------------------------------------------
// Rust / Cargo integration test detection & execution
// ---------------------------------------------------------------------------

fn detect_rust_runner(
    source_file: &Path,
    source_text: &str,
    requested: ReproRunnerKind,
) -> ResolvedRepoRunner {
    let cargo_toml = find_ancestor_file(source_file, "Cargo.toml");
    let standalone_ok = is_standalone_rust_source(source_text);

    // Prefer fast standalone `rustc` for self-contained single files under `Auto`,
    // and upgrade automatically to `cargo test` whenever crate dependencies (`use crate::` / external crates) exist!
    let use_cargo = requested == ReproRunnerKind::CargoTest
        || (requested == ReproRunnerKind::Auto && !standalone_ok && cargo_toml.is_some());

    if use_cargo && let Some(manifest) = cargo_toml {
        let crate_dir = manifest.parent().unwrap_or(Path::new(".")).to_path_buf();
        let crate_name = parse_cargo_lib_name(&manifest);
        let import_spec = crate_name.map(|cname| {
            let mut specs = vec![cname.clone()];
            if let Some(submod) = infer_rust_submod_path(&crate_dir, source_file) {
                specs.push(format!("{cname}::{submod}"));
            }
            specs.join("; ")
        });
        return ResolvedRepoRunner {
            kind: ReproRunnerKind::CargoTest,
            display_name: "cargo test".to_string(),
            work_dir: Some(crate_dir),
            binary: Some(PathBuf::from(
                env::var("ILVM_CEGAR_CARGO").unwrap_or_else(|_| "cargo".to_string()),
            )),
            config_path: Some(manifest),
            import_specifier: import_spec,
            extra_paths: Vec::new(),
        };
    }

    ResolvedRepoRunner {
        kind: ReproRunnerKind::Standalone,
        display_name: "rustc".to_string(),
        work_dir: source_file.parent().map(Path::to_path_buf),
        binary: None,
        config_path: None,
        import_specifier: None,
        extra_paths: Vec::new(),
    }
}

fn parse_cargo_lib_name(cargo_toml: &Path) -> Option<String> {
    let txt = fs::read_to_string(cargo_toml).ok()?;
    let mut section = "";
    let mut pkg_name: Option<String> = None;
    let mut lib_name: Option<String> = None;
    for line in txt.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') && trimmed.ends_with(']') {
            section = trimmed;
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("name")
            && let Some((_, val)) = rest.split_once('=')
        {
            let clean = val.trim().trim_matches('"').trim_matches('\'').replace('-', "_");
            if !clean.is_empty() {
                if section == "[lib]" {
                    lib_name = Some(clean);
                } else if section == "[package]" && pkg_name.is_none() {
                    pkg_name = Some(clean);
                }
            }
        }
    }
    lib_name.or(pkg_name)
}

fn infer_rust_submod_path(crate_dir: &Path, source_file: &Path) -> Option<String> {
    let src_dir = crate_dir.join("src");
    let rel = source_file.strip_prefix(&src_dir).ok()?;
    let mut parts: Vec<String> = Vec::new();
    for comp in rel.components() {
        if let Component::Normal(os) = comp {
            let s = os.to_string_lossy();
            let stem = s.strip_suffix(".rs").unwrap_or(&s);
            if matches!(stem, "lib" | "main" | "mod") {
                continue;
            }
            parts.push(stem.to_string());
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("::"))
    }
}

fn run_cargo_test_harness(resolved: &ResolvedRepoRunner, repro_file: &Path) -> CegarRunResult {
    let cargo_bin = resolved
        .binary
        .clone()
        .unwrap_or_else(|| PathBuf::from("cargo"));
    let runner_desc = "cargo test".to_string();
    let Some(ref manifest) = resolved.config_path else {
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some("no ancestor Cargo.toml found for `--runner cargo`".to_string()),
        };
    };
    let crate_dir = manifest.parent().unwrap_or(Path::new("."));
    let tests_dir = crate_dir.join("tests");
    let created_tests_dir = !tests_dir.exists();
    if let Err(e) = fs::create_dir_all(&tests_dir) {
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(format!("failed to prepare `{}`: {e}", tests_dir.display())),
        };
    }

    let base_stem = repro_file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("ilvm_cegar_repro");
    let staged_stem = format!("{base_stem}_{}", std::process::id());
    let staged_path = tests_dir.join(format!("{staged_stem}.rs"));
    if let Err(e) = fs::copy(repro_file, &staged_path) {
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(format!(
                "failed to stage Cargo integration test '{}': {e}",
                staged_path.display()
            )),
        };
    }
    let _guard = StagedFileGuard {
        file: staged_path,
        remove_dir_if_empty: created_tests_dir.then_some(tests_dir),
    };

    let ran = match Command::new(&cargo_bin)
        .args([
            "test",
            "--manifest-path",
            manifest.to_str().unwrap_or("Cargo.toml"),
            "--test",
            &staged_stem,
            "--",
            "--nocapture",
        ])
        .current_dir(crate_dir)
        .output()
    {
        Ok(out) => out,
        Err(e) => {
            return CegarRunResult {
                verdicts: None,
                runner_desc,
                failure_reason: Some(format!("failed to invoke cargo: {e}")),
            };
        }
    };
    let stdout = String::from_utf8_lossy(&ran.stdout);
    let stderr = String::from_utf8_lossy(&ran.stderr);
    let combined = format!("{stdout}\n{stderr}");
    let verdicts = parse_cegar_verdicts(&combined);
    if !ran.status.success() && verdicts.is_empty() {
        let err = extract_concise_error(&stderr, &stdout);
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(err),
        };
    }
    CegarRunResult {
        verdicts: Some(verdicts),
        runner_desc,
        failure_reason: None,
    }
}

// ---------------------------------------------------------------------------
// Java / Maven + Gradle JUnit 5 detection & execution
// ---------------------------------------------------------------------------

fn detect_java_runner(source_file: &Path, requested: ReproRunnerKind) -> ResolvedRepoRunner {
    let pom = find_ancestor_file(source_file, "pom.xml");
    let gradle = find_ancestor_file(source_file, "build.gradle.kts")
        .or_else(|| find_ancestor_file(source_file, "build.gradle"));
    let src_norm = source_file.to_string_lossy().replace('\\', "/");
    let in_maven_layout = src_norm.contains("/src/main/java/");

    let use_junit = requested == ReproRunnerKind::Junit
        || (requested == ReproRunnerKind::Auto
            && in_maven_layout
            && (pom.is_some() || gradle.is_some()));

    if use_junit {
        if let Some(pom_path) = pom {
            let wd = pom_path.parent().map(Path::to_path_buf);
            return ResolvedRepoRunner {
                kind: ReproRunnerKind::Junit,
                display_name: "mvn test (junit5)".to_string(),
                work_dir: wd,
                binary: Some(PathBuf::from(
                    env::var("ILVM_CEGAR_MVN").unwrap_or_else(|_| "mvn".to_string()),
                )),
                config_path: Some(pom_path),
                import_specifier: None,
                extra_paths: Vec::new(),
            };
        }
        if let Some(gradle_path) = gradle {
            let wd = gradle_path.parent().map(Path::to_path_buf);
            let gradlew = wd
                .as_ref()
                .map(|d| d.join("gradlew"))
                .filter(|p| p.is_file())
                .unwrap_or_else(|| PathBuf::from("gradle"));
            return ResolvedRepoRunner {
                kind: ReproRunnerKind::Junit,
                display_name: "gradle test (junit5)".to_string(),
                work_dir: wd,
                binary: Some(gradlew),
                config_path: Some(gradle_path),
                import_specifier: None,
                extra_paths: Vec::new(),
            };
        }
        return ResolvedRepoRunner {
            kind: ReproRunnerKind::Junit,
            display_name: "junit5".to_string(),
            work_dir: source_file.parent().map(Path::to_path_buf),
            binary: None,
            config_path: None,
            import_specifier: None,
            extra_paths: Vec::new(),
        };
    }

    ResolvedRepoRunner {
        kind: ReproRunnerKind::Standalone,
        display_name: "javac+java".to_string(),
        work_dir: source_file.parent().map(Path::to_path_buf),
        binary: None,
        config_path: None,
        import_specifier: None,
        extra_paths: Vec::new(),
    }
}

fn run_java_junit_harness(
    resolved: &ResolvedRepoRunner,
    repro_file: &Path,
    source_file: &Path,
    source_text: &str,
) -> CegarRunResult {
    let runner_desc = resolved.display_name.clone();
    let Some(ref bin) = resolved.binary else {
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(
                "no ancestor pom.xml or build.gradle found for `--runner junit`".to_string(),
            ),
        };
    };
    let work_dir = resolved
        .work_dir
        .clone()
        .unwrap_or_else(|| PathBuf::from("."));
    let pkg = source_text.lines().find_map(|line| {
        let t = line.trim();
        t.strip_prefix("package ")
            .map(|r| r.trim_end_matches(';').trim().to_string())
    });
    let mut test_dir = work_dir.join("src").join("test").join("java");
    if let Some(ref p) = pkg {
        for seg in p.split('.') {
            if !seg.is_empty() {
                test_dir.push(seg);
            }
        }
    } else if let Some(parent) = source_file.parent() {
        test_dir = parent.to_path_buf();
    }
    let created_dir = !test_dir.exists();
    if let Err(e) = fs::create_dir_all(&test_dir) {
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(format!("failed to create test dir '{}': {e}", test_dir.display())),
        };
    }

    let cls_name = repro_file
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("IlvmReproTest");
    let staged_path = test_dir.join(format!("{cls_name}.java"));
    if let Err(e) = fs::copy(repro_file, &staged_path) {
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(format!("failed to stage JUnit file: {e}")),
        };
    }
    let _guard = StagedFileGuard {
        file: staged_path,
        remove_dir_if_empty: created_dir.then_some(test_dir),
    };

    let is_maven = resolved
        .config_path
        .as_ref()
        .and_then(|p| p.file_name())
        .and_then(|n| n.to_str())
        == Some("pom.xml");
    let fqcn = match pkg {
        Some(ref p) if !p.is_empty() => format!("{p}.{cls_name}"),
        _ => cls_name.to_string(),
    };

    let mut cmd = Command::new(bin);
    cmd.current_dir(&work_dir);
    if is_maven {
        cmd.args(["-q", "test", &format!("-Dtest={fqcn}")]);
    } else {
        cmd.args(["test", "--tests", &fqcn, "--info"]);
    }

    let ran = match cmd.output() {
        Ok(out) => out,
        Err(e) => {
            return CegarRunResult {
                verdicts: None,
                runner_desc,
                failure_reason: Some(format!("failed to invoke `{}`: {e}", bin.display())),
            };
        }
    };
    let stdout = String::from_utf8_lossy(&ran.stdout);
    let stderr = String::from_utf8_lossy(&ran.stderr);
    let combined = format!("{stdout}\n{stderr}");
    let verdicts = parse_cegar_verdicts(&combined);
    if !ran.status.success() && verdicts.is_empty() {
        let err = extract_concise_error(&stderr, &stdout);
        return CegarRunResult {
            verdicts: None,
            runner_desc,
            failure_reason: Some(err),
        };
    }
    CegarRunResult {
        verdicts: Some(verdicts),
        runner_desc,
        failure_reason: None,
    }
}

fn relative_path(from: &Path, to: &Path) -> Option<PathBuf> {
    let from_comps: Vec<Component<'_>> = from.components().collect();
    let to_comps: Vec<Component<'_>> = to.components().collect();
    let mut common = 0usize;
    while common < from_comps.len()
        && common < to_comps.len()
        && from_comps[common] == to_comps[common]
    {
        common += 1;
    }
    if common == 0 && from.is_absolute() && to.is_absolute() {
        return Some(to.to_path_buf());
    }
    let mut out = PathBuf::new();
    for _ in common..from_comps.len() {
        out.push("..");
    }
    for comp in &to_comps[common..] {
        out.push(comp.as_os_str());
    }
    Some(out)
}
