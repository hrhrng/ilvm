use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use crate::cegar_verifier_v1;

pub(crate) fn cegar_timeout() -> Duration {
    let secs = env::var("ILVM_CEGAR_TIMEOUT_SECS")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .filter(|&s| s >= 1)
        .unwrap_or(15);
    Duration::from_secs(secs)
}

/// Execute `cmd` with a hard wall-clock timeout and deadlock-free stdout/stderr draining.
/// Returns `Ok(None)` when the subprocess timed out (and was killed cleanly).
pub(crate) fn run_command_with_timeout(cmd: &mut Command, timeout: Duration) -> std::io::Result<Option<Output>> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn()?;
    let mut stdout_pipe = child.stdout.take();
    let mut stderr_pipe = child.stderr.take();
    let out_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut r) = stdout_pipe {
            let _ = r.read_to_end(&mut buf);
        }
        buf
    });
    let err_handle = thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(ref mut r) = stderr_pipe {
            let _ = r.read_to_end(&mut buf);
        }
        buf
    });
    let start = Instant::now();
    let status = loop {
        match child.try_wait()? {
            Some(st) => break Some(st),
            None => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                thread::sleep(Duration::from_millis(15));
            }
        }
    };
    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    Ok(status.map(|st| Output {
        status: st,
        stdout,
        stderr,
    }))
}

fn find_modern_python_bin() -> Option<PathBuf> {
    let candidates = [
        "/opt/homebrew/bin/python3",
        "/usr/local/bin/python3",
        "python3.14",
        "python3.13",
        "python3.12",
        "python3.11",
        "python3.10",
        "python3",
        "python",
    ];
    for cand in candidates {
        let p = PathBuf::from(cand);
        if cand.starts_with('/') && !p.is_file() {
            continue;
        }
        if let Ok(out) = Command::new(&p)
            .args([
                "-c",
                "import sys; print(1 if sys.version_info >= (3, 10) else 0)",
            ])
            .output()
            && out.status.success()
            && String::from_utf8_lossy(&out.stdout).trim() == "1"
        {
            return Some(p);
        }
    }
    None
}

fn find_global_tsx_bin() -> Option<PathBuf> {
    for cand in ["/opt/homebrew/bin/tsx", "/usr/local/bin/tsx"] {
        let p = PathBuf::from(cand);
        if p.is_file() {
            return Some(p);
        }
    }
    if let Ok(out) = Command::new("which").arg("tsx").output()
        && out.status.success()
    {
        let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
        if !s.is_empty() {
            let p = PathBuf::from(s);
            if p.is_file() {
                return Some(p);
            }
        }
    }
    None
}

pub(crate) fn discover_java_bins(disable_v06_cegar: bool) -> (String, String) {
    let explicit_javac = env::var("ILVM_CEGAR_JAVAC").ok().filter(|s| !s.is_empty());
    let explicit_java = env::var("ILVM_CEGAR_JAVA").ok().filter(|s| !s.is_empty());
    if disable_v06_cegar || explicit_javac.is_some() || explicit_java.is_some() {
        return (
            explicit_javac.unwrap_or_else(|| "javac".to_string()),
            explicit_java.unwrap_or_else(|| "java".to_string()),
        );
    }
    // 1. Prefer JAVA_HOME if set and valid.
    if let Ok(jh) = env::var("JAVA_HOME") {
        let exe = std::env::consts::EXE_SUFFIX;
        let jc = Path::new(&jh).join("bin").join(format!("javac{exe}"));
        let jv = Path::new(&jh).join("bin").join(format!("java{exe}"));
        if jc.is_file() && jv.is_file() {
            return (
                jc.to_string_lossy().into_owned(),
                jv.to_string_lossy().into_owned(),
            );
        }
    }
    // 2. Use PATH `javac` only if it actually runs cleanly (avoids macOS `/usr/bin/javac` stub).
    if let Ok(out) = Command::new("javac").arg("-version").output()
        && out.status.success()
    {
        return ("javac".to_string(), "java".to_string());
    }
    // 3. Probe standard Homebrew / keg-only OpenJDK installations on macOS/Linux.
    let jdk_bins = [
        "/opt/homebrew/opt/openjdk@21/bin",
        "/opt/homebrew/opt/openjdk/bin",
        "/opt/homebrew/opt/openjdk@17/bin",
        "/usr/local/opt/openjdk@21/bin",
        "/usr/local/opt/openjdk/bin",
        "/usr/lib/jvm/default-java/bin",
    ];
    for dir in jdk_bins {
        let jc = Path::new(dir).join("javac");
        let jv = Path::new(dir).join("java");
        if jc.is_file() && jv.is_file() {
            return (
                jc.to_string_lossy().into_owned(),
                jv.to_string_lossy().into_owned(),
            );
        }
    }
    ("javac".to_string(), "java".to_string())
}

/// Thin Port adapter connecting `ilvm-cli`'s live CEGAR execution to its own
/// self-hosted, formally verified pure core (`crates/ilvm-cli/src/cegar_verifier_v1/`).
pub(crate) struct CliCegarPort {
    pub(crate) harness_prepared: bool,
    /// `None` => compiler/runtime fault (`Ambiguous`); `Some(None)` => unobserved; `Some(Some((verdict, detail)))`.
    pub(crate) verdict_entry: Option<Option<(String, String)>>,
    pub(crate) observed_detail: String,
}

impl cegar_verifier_v1::CegarStatePort for CliCegarPort {
    fn execute(
        &mut self,
        effect: cegar_verifier_v1::Effect,
        state: &mut cegar_verifier_v1::CegarState,
    ) -> cegar_verifier_v1::EffectOutcome {
        match effect {
            cegar_verifier_v1::Effect::PrepareHarness => {
                if self.harness_prepared {
                    state.harness_ready = true;
                    cegar_verifier_v1::EffectOutcome::PrepareHarnessOk
                } else {
                    cegar_verifier_v1::EffectOutcome::Rejected
                }
            }
            cegar_verifier_v1::Effect::ExecuteHarness => match &self.verdict_entry {
                None => cegar_verifier_v1::EffectOutcome::Ambiguous,
                Some(None) => cegar_verifier_v1::EffectOutcome::ExecuteHarnessOk(
                    cegar_verifier_v1::HarnessVerdict::Unobserved,
                ),
                Some(Some((verdict, detail))) => {
                    self.observed_detail = detail.clone();
                    let hv = match verdict.as_str() {
                        "CONFIRMED_REAL_BUG" => {
                            cegar_verifier_v1::HarnessVerdict::ConfirmedRealBug
                        }
                        "SPURIOUS_ABSTRACT_PATH" => {
                            cegar_verifier_v1::HarnessVerdict::SpuriousAbstractPath
                        }
                        _ => cegar_verifier_v1::HarnessVerdict::Unobserved,
                    };
                    cegar_verifier_v1::EffectOutcome::ExecuteHarnessOk(hv)
                }
            },
        }
    }
}

/// Drive the self-hosted `cegar_verifier_v1` core with Online Runtime Verification (`FailFast`).
pub(crate) fn drive_cegar_verified<P: cegar_verifier_v1::CegarStatePort>(
    machine: &mut cegar_verifier_v1::Machine,
    start: cegar_verifier_v1::Input,
    port: &mut P,
) -> Result<Option<Result<(), &'static str>>, &'static str> {
    let mut pending: Option<cegar_verifier_v1::Effect> = None;
    let mut fin = machine.observe(
        start,
        cegar_verifier_v1::OnViolation::FailFast,
        |e| pending = Some(e),
        |ev| {
            eprintln!(
                "INTERNAL RV VIOLATION [{}]: {}",
                ev.invariant_id, ev.description
            );
        },
    )?;
    let mut steps = 0usize;
    while let Some(eff) = pending.take() {
        if steps >= 16 {
            return Err("max_steps exceeded");
        }
        steps += 1;
        let outcome = port.execute(eff, &mut machine.state);
        fin = machine.observe(
            cegar_verifier_v1::Input::Resume(outcome),
            cegar_verifier_v1::OnViolation::FailFast,
            |e| pending = Some(e),
            |ev| {
                eprintln!(
                    "INTERNAL RV VIOLATION [{}]: {}",
                    ev.invariant_id, ev.description
                );
            },
        )?;
    }
    Ok(fin)
}

pub(crate) struct CegarRunResult {
    pub(crate) verdicts: Option<BTreeMap<String, (String, String)>>,
    pub(crate) runner_desc: String,
    pub(crate) failure_reason: Option<String>,
}

pub(crate) fn extract_concise_error(stderr: &str, stdout: &str) -> String {
    let pick_from = |text: &str| -> Option<String> {
        let lines: Vec<&str> = text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .collect();
        // Prefer high-signal language error lines
        for line in lines.iter().rev() {
            if line.contains("ModuleNotFoundError")
                || line.contains("ImportError")
                || line.contains("SyntaxError")
                || line.contains("TypeError")
                || line.contains("ReferenceError")
                || line.contains("ERR_")
                || line.starts_with("Error:")
                || line.starts_with("error[E")
                || line.starts_with("error:")
            {
                return Some((*line).to_string());
            }
        }
        lines.last().map(|s| (*s).to_string())
    };
    let raw = pick_from(stderr)
        .or_else(|| pick_from(stdout))
        .unwrap_or_else(|| "non-zero exit with empty output".to_string());
    let cleaned = raw.replace(['\r', '\n', '\t'], " ");
    let mut out = String::new();
    for ch in cleaned.chars().take(160) {
        out.push(ch);
    }
    if cleaned.chars().count() > 160 {
        out.push_str("...");
    }
    out
}

pub(crate) fn discover_python_env(source_file: &Path) -> (PathBuf, Vec<PathBuf>) {
    discover_python_env_with_options(source_file, false)
}

pub(crate) fn discover_python_env_with_options(
    source_file: &Path,
    disable_v06_cegar: bool,
) -> (PathBuf, Vec<PathBuf>) {
    let mut extra_paths: Vec<PathBuf> = Vec::new();
    let mut discovered_venv_py: Option<PathBuf> = None;

    // 1. Outermost Python package parent (handles relative imports inside packages)
    if let Some(mut cur) = source_file.parent() {
        let mut inside_pkg = false;
        while cur.join("__init__.py").is_file() {
            inside_pkg = true;
            match cur.parent() {
                Some(p) if p != cur => cur = p,
                _ => break,
            }
        }
        if inside_pkg {
            extra_paths.push(cur.to_path_buf());
        }
    }

    // 2. Walk upward for project root & local virtualenvs (.venv / venv)
    let mut cur_opt = source_file.parent();
    let mut depth = 0usize;
    while let Some(dir) = cur_opt {
        if depth > 10 {
            break;
        }
        depth += 1;
        if discovered_venv_py.is_none() {
            for rel in [
                ".venv/bin/python",
                ".venv/bin/python3",
                "venv/bin/python",
                "venv/bin/python3",
                ".venv/Scripts/python.exe",
                "venv/Scripts/python.exe",
            ] {
                let cand = dir.join(rel);
                if cand.is_file() {
                    discovered_venv_py = Some(cand);
                    break;
                }
            }
        }
        let is_py_root = dir.join("pyproject.toml").is_file()
            || dir.join("setup.py").is_file()
            || dir.join("setup.cfg").is_file();
        if is_py_root {
            if !extra_paths.contains(&dir.to_path_buf()) {
                extra_paths.push(dir.to_path_buf());
            }
            let src_dir = dir.join("src");
            if src_dir.is_dir() && !extra_paths.contains(&src_dir) {
                extra_paths.push(src_dir);
            }
            if discovered_venv_py.is_some() {
                break;
            }
        }
        if dir.join(".git").exists() && discovered_venv_py.is_some() {
            break;
        }
        cur_opt = dir.parent();
    }

    // Priority: explicit ILVM_CEGAR_PYTHON > repo .venv/venv > active VIRTUAL_ENV > system python3
    let python_bin = env::var_os("ILVM_CEGAR_PYTHON")
        .map(PathBuf::from)
        .filter(|p| p.is_file())
        .or(discovered_venv_py)
        .or_else(|| {
            env::var_os("VIRTUAL_ENV").and_then(|v| {
                let root = PathBuf::from(v);
                ["bin/python", "bin/python3", "Scripts/python.exe"]
                    .iter()
                    .map(|rel| root.join(rel))
                    .find(|p| p.is_file())
            })
        })
        .unwrap_or_else(|| {
            if !disable_v06_cegar
                && let Some(modern) = find_modern_python_bin()
            {
                return modern;
            }
            if cfg!(windows) {
                PathBuf::from("python")
            } else {
                PathBuf::from("python3")
            }
        });

    (python_bin, extra_paths)
}

pub(crate) fn discover_js_env_with_options(
    source_file: &Path,
    disable_v06_cegar: bool,
) -> (PathBuf, Vec<String>, Option<PathBuf>, Option<PathBuf>) {
    let is_ts = matches!(
        source_file.extension().and_then(|e| e.to_str()),
        Some("ts" | "tsx" | "mts" | "cts" | "jsx")
    );
    let mut node_modules_dir: Option<PathBuf> = None;
    let mut pkg_root: Option<PathBuf> = None;
    let mut tsx_bin: Option<PathBuf> = None;

    let mut cur_opt = source_file.parent();
    let mut depth = 0usize;
    while let Some(dir) = cur_opt {
        if depth > 10 {
            break;
        }
        depth += 1;
        if pkg_root.is_none() && dir.join("package.json").is_file() {
            pkg_root = Some(dir.to_path_buf());
        }
        let nm = dir.join("node_modules");
        if nm.is_dir() {
            if node_modules_dir.is_none() {
                node_modules_dir = Some(nm.clone());
            }
            if tsx_bin.is_none() {
                for bin_name in ["tsx", "tsx.cmd"] {
                    let cand = nm.join(".bin").join(bin_name);
                    if cand.is_file() {
                        tsx_bin = Some(cand);
                        break;
                    }
                }
            }
        }
        if dir.join(".git").exists() && node_modules_dir.is_some() {
            break;
        }
        cur_opt = dir.parent();
    }

    if let Some(explicit) = env::var_os("ILVM_CEGAR_NODE")
        .map(PathBuf::from)
        .filter(|p| p.is_file())
    {
        return (explicit, Vec::new(), node_modules_dir, pkg_root);
    }

    if is_ts {
        if let Some(tsx) = tsx_bin {
            return (tsx, Vec::new(), node_modules_dir, pkg_root);
        }
        if !disable_v06_cegar
            && let Some(global_tsx) = find_global_tsx_bin()
        {
            return (global_tsx, Vec::new(), node_modules_dir, pkg_root);
        }
        return (
            PathBuf::from("node"),
            vec!["--experimental-strip-types".to_string()],
            node_modules_dir,
            pkg_root,
        );
    }

    (PathBuf::from("node"), Vec::new(), node_modules_dir, pkg_root)
}

pub(crate) fn find_ancestor_file(start: &Path, file_name: &str) -> Option<PathBuf> {
    let mut cur = start.parent();
    let mut depth = 0usize;
    while let Some(dir) = cur {
        if depth > 10 {
            break;
        }
        depth += 1;
        let cand = dir.join(file_name);
        if cand.is_file() {
            return Some(cand);
        }
        cur = dir.parent();
    }
    None
}

pub(crate) fn parse_cegar_verdicts(stdout: &str) -> BTreeMap<String, (String, String)> {
    let mut verdicts = BTreeMap::new();
    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix("ILVM_CEGAR_VERDICT ") else {
            continue;
        };
        let mut case_id = None;
        let mut verdict = None;
        let detail = rest
            .split_once(" detail=")
            .map(|(_, d)| d.trim().to_string())
            .unwrap_or_default();
        let head = rest.split_once(" detail=").map(|(h, _)| h).unwrap_or(rest);
        for tok in head.split_whitespace() {
            if let Some(v) = tok.strip_prefix("case=") {
                case_id = Some(v.to_string());
            } else if let Some(v) = tok.strip_prefix("verdict=") {
                verdict = Some(v.to_string());
            }
        }
        if let (Some(c), Some(v)) = (case_id, verdict) {
            verdicts.insert(c, (v, detail));
        }
    }
    verdicts
}

/// Live CEGAR concretization runner (`--verify-repro`): auto-discovers repo virtualenv /
/// `PYTHONPATH` / `node_modules` / `tsx` / `Cargo.toml` / standalone `go.mod` / JDK context,
/// executes the emitted concrete harness using the native host toolchain with timeout protection,
/// and returns either parsed `ILVM_CEGAR_VERDICT` records or an explicit Fail-Closed diagnostic reason.
#[allow(dead_code)]
pub(crate) fn run_live_cegar_harness(
    lang: ilvm_scan::model::Language,
    repro_file: &Path,
    source_file: &Path,
) -> CegarRunResult {
    run_live_cegar_harness_with_options(lang, repro_file, source_file, false)
}

pub(crate) fn run_live_cegar_harness_with_options(
    lang: ilvm_scan::model::Language,
    repro_file: &Path,
    source_file: &Path,
    disable_v06_cegar: bool,
) -> CegarRunResult {
    let timeout = cegar_timeout();
    match lang {
        ilvm_scan::model::Language::Rust => {
            let bin = repro_file.with_extension(if cfg!(windows) {
                "exe"
            } else {
                "cegar_bin"
            });
            let Some(repro_s) = repro_file.to_str() else {
                return CegarRunResult {
                    verdicts: None,
                    runner_desc: "rustc".to_string(),
                    failure_reason: Some("non-UTF-8 repro path".to_string()),
                };
            };
            let Some(bin_s) = bin.to_str() else {
                return CegarRunResult {
                    verdicts: None,
                    runner_desc: "rustc".to_string(),
                    failure_reason: Some("non-UTF-8 binary path".to_string()),
                };
            };
            let compiled = match Command::new("rustc")
                .args(["--edition", "2021", repro_s, "-o", bin_s])
                .output()
            {
                Ok(out) => out,
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc: "rustc".to_string(),
                        failure_reason: Some(format!("failed to invoke rustc: {e}")),
                    };
                }
            };
            if !compiled.status.success() {
                let _ = fs::remove_file(&bin);
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&compiled.stderr),
                    &String::from_utf8_lossy(&compiled.stdout),
                );
                let reason = if find_ancestor_file(source_file, "Cargo.toml").is_some() {
                    format!("Cargo crate dependencies required for standalone rustc ({err})")
                } else {
                    err
                };
                return CegarRunResult {
                    verdicts: None,
                    runner_desc: "rustc".to_string(),
                    failure_reason: Some(reason),
                };
            }
            let mut run_cmd = Command::new(&bin);
            let ran = match run_command_with_timeout(&mut run_cmd, timeout) {
                Ok(Some(out)) => out,
                Ok(None) => {
                    let _ = fs::remove_file(&bin);
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc: "rustc".to_string(),
                        failure_reason: Some(format!(
                            "compiled Rust harness timed out after {}s",
                            timeout.as_secs()
                        )),
                    };
                }
                Err(e) => {
                    let _ = fs::remove_file(&bin);
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc: "rustc".to_string(),
                        failure_reason: Some(format!("failed to run compiled harness: {e}")),
                    };
                }
            };
            let _ = fs::remove_file(&bin);
            if !ran.status.success() {
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&ran.stderr),
                    &String::from_utf8_lossy(&ran.stdout),
                );
                return CegarRunResult {
                    verdicts: None,
                    runner_desc: "rustc".to_string(),
                    failure_reason: Some(err),
                };
            }
            let stdout = String::from_utf8_lossy(&ran.stdout);
            CegarRunResult {
                verdicts: Some(parse_cegar_verdicts(&stdout)),
                runner_desc: "rustc".to_string(),
                failure_reason: None,
            }
        }
        ilvm_scan::model::Language::TypeScript => {
            let (runner_bin, runner_args, node_modules, pkg_root) =
                discover_js_env_with_options(source_file, disable_v06_cegar);
            let runner_desc = if runner_args.is_empty() {
                runner_bin.display().to_string()
            } else {
                format!("{} {}", runner_bin.display(), runner_args.join(" "))
            };
            let mut cmd = Command::new(&runner_bin);
            cmd.args(&runner_args).arg(repro_file);
            if let Some(ref root) = pkg_root {
                cmd.current_dir(root);
            }
            if let Some(ref nm) = node_modules {
                let mut paths = vec![nm.clone()];
                if let Some(existing) = env::var_os("NODE_PATH") {
                    paths.extend(env::split_paths(&existing));
                }
                if let Ok(joined) = env::join_paths(paths) {
                    cmd.env("NODE_PATH", joined);
                }
            }
            let ran = match run_command_with_timeout(&mut cmd, timeout) {
                Ok(Some(out)) => out,
                Ok(None) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!(
                            "JS/TS harness timed out after {}s",
                            timeout.as_secs()
                        )),
                    };
                }
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!("failed to spawn JS/TS runner: {e}")),
                    };
                }
            };
            let stdout = String::from_utf8_lossy(&ran.stdout);
            let verdicts = parse_cegar_verdicts(&stdout);
            if !ran.status.success() && (disable_v06_cegar || verdicts.is_empty()) {
                let err = extract_concise_error(&String::from_utf8_lossy(&ran.stderr), &stdout);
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
        ilvm_scan::model::Language::Python => {
            let (python_bin, mut py_paths) =
                discover_python_env_with_options(source_file, disable_v06_cegar);
            let runner_desc = python_bin.display().to_string();
            let mut cmd = Command::new(&python_bin);
            cmd.arg(repro_file);
            if !py_paths.is_empty() {
                if let Some(existing) = env::var_os("PYTHONPATH") {
                    py_paths.extend(env::split_paths(&existing));
                }
                if let Ok(joined) = env::join_paths(py_paths) {
                    cmd.env("PYTHONPATH", joined);
                }
            }
            let ran = match run_command_with_timeout(&mut cmd, timeout) {
                Ok(Some(out)) => out,
                Ok(None) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!(
                            "Python harness timed out after {}s",
                            timeout.as_secs()
                        )),
                    };
                }
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!("failed to spawn Python interpreter: {e}")),
                    };
                }
            };
            let stdout = String::from_utf8_lossy(&ran.stdout);
            let verdicts = parse_cegar_verdicts(&stdout);
            if !ran.status.success() && (disable_v06_cegar || verdicts.is_empty()) {
                let err = extract_concise_error(&String::from_utf8_lossy(&ran.stderr), &stdout);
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
        ilvm_scan::model::Language::Go => {
            let go_bin = env::var("ILVM_CEGAR_GO").unwrap_or_else(|_| "go".to_string());
            let runner_desc = format!("{go_bin} test");
            let work_dir = source_file
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf();
            let temp_test = work_dir.join(
                repro_file
                    .file_name()
                    .unwrap_or_else(|| std::ffi::OsStr::new("ilvm_cegar_repro_test.go")),
            );
            let copied = temp_test != repro_file;
            if copied && let Err(e) = fs::copy(repro_file, &temp_test) {
                return CegarRunResult {
                    verdicts: None,
                    runner_desc,
                    failure_reason: Some(format!("failed to stage Go CEGAR test: {e}")),
                };
            }
            // v0.6: stage a temporary `go.mod` for standalone `.go` files outside any Go module
            // so `go test` runs natively without requiring manual `go mod init`.
            let staged_go_mod = if !disable_v06_cegar
                && find_ancestor_file(source_file, "go.mod").is_none()
                && !work_dir.join("go.mod").exists()
            {
                let gm = work_dir.join("go.mod");
                if fs::write(&gm, "module ilvm_cegar_standalone\n\ngo 1.21\n").is_ok() {
                    Some(gm)
                } else {
                    None
                }
            } else {
                None
            };
            let mut cmd = Command::new(&go_bin);
            cmd.args(["test", "-v", "-run", "TestIlvmCegar"])
                .current_dir(&work_dir);
            let ran = run_command_with_timeout(&mut cmd, timeout);
            if copied {
                let _ = fs::remove_file(&temp_test);
            }
            if let Some(gm) = staged_go_mod {
                let _ = fs::remove_file(gm);
            }
            let ran = match ran {
                Ok(Some(out)) => out,
                Ok(None) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!(
                            "Go CEGAR test timed out after {}s",
                            timeout.as_secs()
                        )),
                    };
                }
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!(
                            "failed to invoke Go toolchain (`{go_bin}`): {e}"
                        )),
                    };
                }
            };
            let stdout = String::from_utf8_lossy(&ran.stdout);
            let verdicts = parse_cegar_verdicts(&stdout);
            if !ran.status.success() && (disable_v06_cegar || verdicts.is_empty()) {
                let err = extract_concise_error(&String::from_utf8_lossy(&ran.stderr), &stdout);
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
        ilvm_scan::model::Language::Java => {
            let (javac_bin, java_bin) = discover_java_bins(disable_v06_cegar);
            let runner_desc = format!("{javac_bin} + {java_bin}");
            let src_clean = super::clean_tool_path(source_file);
            let repro_clean = super::clean_tool_path(repro_file);
            let out_dir = repro_clean
                .parent()
                .unwrap_or_else(|| Path::new("."))
                .join("ilvm_java_classes");
            let _ = fs::create_dir_all(&out_dir);
            let compiled = match Command::new(&javac_bin)
                .args([
                    "-d",
                    out_dir.to_str().unwrap_or("."),
                    src_clean.to_str().unwrap_or_default(),
                    repro_clean.to_str().unwrap_or_default(),
                ])
                .output()
            {
                Ok(out) => out,
                Err(e) => {
                    let _ = fs::remove_dir_all(&out_dir);
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!("failed to invoke `{javac_bin}`: {e}")),
                    };
                }
            };
            if !compiled.status.success() {
                let _ = fs::remove_dir_all(&out_dir);
                let err = extract_concise_error(
                    &String::from_utf8_lossy(&compiled.stderr),
                    &String::from_utf8_lossy(&compiled.stdout),
                );
                return CegarRunResult {
                    verdicts: None,
                    runner_desc,
                    failure_reason: Some(err),
                };
            }
            let main_cls = repro_file
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or_default();
            let mut cmd = Command::new(&java_bin);
            cmd.args(["-ea", "-cp", out_dir.to_str().unwrap_or("."), main_cls]);
            let ran = run_command_with_timeout(&mut cmd, timeout);
            let _ = fs::remove_dir_all(&out_dir);
            let ran = match ran {
                Ok(Some(out)) => out,
                Ok(None) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!(
                            "Java harness timed out after {}s",
                            timeout.as_secs()
                        )),
                    };
                }
                Err(e) => {
                    return CegarRunResult {
                        verdicts: None,
                        runner_desc,
                        failure_reason: Some(format!("failed to invoke `{java_bin}`: {e}")),
                    };
                }
            };
            let stdout = String::from_utf8_lossy(&ran.stdout);
            let verdicts = parse_cegar_verdicts(&stdout);
            if !ran.status.success() && (disable_v06_cegar || verdicts.is_empty()) {
                let err = extract_concise_error(&String::from_utf8_lossy(&ran.stderr), &stdout);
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
    }
}

