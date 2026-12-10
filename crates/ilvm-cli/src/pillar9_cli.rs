//! Pillar 9 Minimal-TCB Frontier CLI Commands:
//! - `ilvm tv-check <spec.ilvm> --target-file <code.rs|.ts|.go|.java> [--emit-lean <dir>] [--lang rust|ts|go|java] [--format text|json]`
//! - `ilvm attest-lean <proof.lean> --theorems <NS.t1,NS.t2,...> [--paranoid] [--require-sandbox] [--export-out <path.ndjson>] [--lean-bin <path>] [--format text|json]`
//! - `ilvm attest-lean --from-export <proof.ndjson> [--paranoid] [--require-sandbox] [--lean-bin <path>] [--format text|json]`

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use ilvm_core::checker::CheckConfig;
use ilvm_core::compile_source;
use ilvm_core::emit::lean_tv::emit_lean_translation_validation;
use ilvm_core::tv::{TvLanguage, TvTypeSchema};
use ilvm_scan::tv_extract::{detect_tv_language, extract_target_tv};

use crate::attestation_gate_v1;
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

fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, word) in chunk.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(*word);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        let _ = std::fmt::Write::write_fmt(&mut out, format_args!("{word:08x}"));
    }
    out
}

fn bwrap_usable() -> bool {
    let bin = std::env::var("COMPARATOR_BWRAP")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "bwrap".to_string());
    Command::new(bin)
        .args(["--ro-bind", "/", "/", "true"])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

struct NdjsonExportSummary {
    decl_count: usize,
    theorem_names: Vec<String>,
}

/// Inspect a lean4export v3.x NDJSON proof cone without external dependencies:
/// resolves the `{"in":id,"str":{"pre":p,"str":"..."}}` name table and extracts
/// every exported `{"thm":{...,"name":id,...}}` declaration name + total declaration count.
fn inspect_ndjson_export(bytes: &[u8]) -> NdjsonExportSummary {
    use std::collections::BTreeMap;

    fn extract_u64_after(s: &str, pat: &str) -> Option<u64> {
        let idx = s.find(pat)?;
        let rest = &s[idx + pat.len()..];
        let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
        digits.parse::<u64>().ok()
    }

    fn extract_json_str_after(s: &str, pat: &str) -> Option<String> {
        let idx = s.find(pat)?;
        let mut chars = s[idx + pat.len()..].chars();
        let mut out = String::new();
        while let Some(c) = chars.next() {
            if c == '"' {
                return Some(out);
            }
            if c == '\\'
                && let Some(esc) = chars.next()
            {
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    other => out.push(other),
                }
            } else {
                out.push(c);
            }
        }
        None
    }

    let text = String::from_utf8_lossy(bytes);
    let mut name_table: BTreeMap<u64, String> = BTreeMap::new();
    let mut decl_count = 0usize;
    let mut theorem_names: Vec<String> = Vec::new();

    for raw_line in text.lines() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with("{\"in\":")
            && let Some(id) = extract_u64_after(line, "{\"in\":")
        {
            if let Some(pre) = extract_u64_after(line, "\"pre\":")
                && let Some(seg) = extract_json_str_after(line, "\"str\":\"")
            {
                let full = if pre == 0 {
                    seg
                } else if let Some(parent) = name_table.get(&pre) {
                    format!("{parent}.{seg}")
                } else {
                    seg
                };
                name_table.insert(id, full);
            } else if let Some(pre) = extract_u64_after(line, "\"pre\":")
                && let Some(num) = extract_u64_after(line, "\"i\":")
            {
                let full = if pre == 0 {
                    num.to_string()
                } else if let Some(parent) = name_table.get(&pre) {
                    format!("{parent}.{num}")
                } else {
                    num.to_string()
                };
                name_table.insert(id, full);
            }
        } else if line.starts_with("{\"thm\":") {
            decl_count += 1;
            if let Some(nid) = extract_u64_after(line, "\"name\":")
                && let Some(nm) = name_table.get(&nid)
            {
                theorem_names.push(nm.clone());
            }
        } else if line.starts_with("{\"def\":")
            || line.starts_with("{\"inductive\":")
            || line.starts_with("{\"axiom\":")
            || line.starts_with("{\"quot\":")
            || line.starts_with("{\"opaque\":")
        {
            decl_count += 1;
        }
    }

    NdjsonExportSummary {
        decl_count,
        theorem_names,
    }
}

struct LakeCheckOutcome {
    passed: bool,
    sandboxed: bool,
    kernels_accepted: Vec<String>,
    axioms: Vec<String>,
    forbidden_axioms: Vec<String>,
    declarations_checked: usize,
    check_ms: u128,
    error: Option<String>,
}

fn run_lake_check_on_export(
    lake_bin: &Path,
    export_path: &Path,
    paranoid: bool,
    require_sandbox: bool,
) -> Result<LakeCheckOutcome, String> {
    let sandboxed = bwrap_usable();
    if require_sandbox && !sandboxed {
        return Ok(LakeCheckOutcome {
            passed: false,
            sandboxed: false,
            kernels_accepted: Vec::new(),
            axioms: Vec::new(),
            forbidden_axioms: Vec::new(),
            declarations_checked: 0,
            check_ms: 0,
            error: Some(
                "--require-sandbox requested, but bubblewrap (`bwrap --ro-bind / / true`) is unavailable or blocked by user-namespace policy"
                    .to_string(),
            ),
        });
    }

    let t2 = Instant::now();
    let mut chk_cmd = Command::new(lake_bin);
    chk_cmd.arg("check");
    chk_cmd.arg(format!("--from-export={}", export_path.display()));
    if paranoid {
        chk_cmd.arg("--paranoid");
    }
    if !sandboxed {
        chk_cmd.arg("--inadvisably-no-sandbox");
    }
    let chk_out = chk_cmd
        .output()
        .map_err(|e| format!("failed to execute lake check: {e}"))?;
    let check_ms = t2.elapsed().as_millis();

    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&chk_out.stdout),
        String::from_utf8_lossy(&chk_out.stderr)
    );

    let mut kernels_accepted: Vec<String> = Vec::new();
    let mut axioms: Vec<String> = Vec::new();
    let mut zero_decl_kernel = false;
    let mut declarations_checked = 0usize;

    for line in combined.lines() {
        let l = line.trim();
        if let Some(k) = l.strip_suffix(" kernel accepts the solution") {
            let kname = k.trim().to_string();
            if !kernels_accepted.contains(&kname) {
                kernels_accepted.push(kname);
            }
        }
        if let Some(rest) = l.strip_prefix("checked ")
            && let Some(num_s) = rest.strip_suffix(" declarations")
            && let Ok(n) = num_s.trim().parse::<usize>()
        {
            if n == 0 {
                zero_decl_kernel = true;
            }
            declarations_checked = declarations_checked.max(n);
        }
        if l.contains("accepted 0 declarations") {
            zero_decl_kernel = true;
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
    } else if zero_decl_kernel {
        err_reason = Some(
            "vacuous attestation rejected: one or more external kernels checked 0 declarations"
                .to_string(),
        );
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

    Ok(LakeCheckOutcome {
        passed: err_reason.is_none(),
        sandboxed,
        kernels_accepted,
        axioms,
        forbidden_axioms,
        declarations_checked,
        check_ms,
        error: err_reason,
    })
}

/// Drive the self-hosted `attestation_gate_v1` pure core (`spec/attestation_gate.ilvm`,
/// `INV-ILVM-46`) with online RV `OnViolation::FailFast` monitoring after every transition.
pub(crate) fn drive_attestation_gate_verified<P: attestation_gate_v1::AttestGateStatePort>(
    machine: &mut attestation_gate_v1::Machine,
    start: attestation_gate_v1::Input,
    port: &mut P,
    max_steps: usize,
) -> Result<Option<Result<(), &'static str>>, String> {
    let mut pending: Option<attestation_gate_v1::Effect> = None;
    let mut violation: Option<attestation_gate_v1::ViolationEvent> = None;
    let mut fin = machine
        .observe(
            start,
            attestation_gate_v1::OnViolation::FailFast,
            |e| pending = Some(e),
            |v| violation = Some(v),
        )
        .map_err(|e| format!("attestation_gate_v1 RV violation: {e}"))?;
    if let Some(v) = violation {
        return Err(format!(
            "attestation_gate_v1 RV violation {}: {}",
            v.invariant_id, v.description
        ));
    }
    let mut steps = 0usize;
    while let Some(eff) = pending.take() {
        if steps >= max_steps {
            return Err("attestation_gate_v1 max_steps exceeded".to_string());
        }
        steps += 1;
        let outcome = port.execute(eff, &mut machine.state);
        fin = machine
            .observe(
                attestation_gate_v1::Input::Resume(outcome),
                attestation_gate_v1::OnViolation::FailFast,
                |e| pending = Some(e),
                |v| violation = Some(v),
            )
            .map_err(|e| format!("attestation_gate_v1 RV violation: {e}"))?;
        if let Some(v) = violation {
            return Err(format!(
                "attestation_gate_v1 RV violation {}: {}",
                v.invariant_id, v.description
            ));
        }
    }
    Ok(fin)
}

enum AttestPortMode<'a> {
    FromExport {
        export_path: &'a Path,
    },
    CompileAndExport {
        tmp_dir: &'a Path,
        proof_src: &'a str,
        theorems: &'a [String],
        lean_bin: &'a Path,
        leanexport_bin: &'a Path,
        export_out: Option<&'a Path>,
    },
}

struct CliAttestGatePort<'a> {
    mode: AttestPortMode<'a>,
    lake_bin: &'a Path,
    paranoid: bool,
    require_sandbox: bool,
    // Accumulated artifacts populated only in the verified order enforced by `attestation_gate_v1`
    sandboxed: bool,
    export_path_on_disk: Option<PathBuf>,
    export_bytes_vec: Vec<u8>,
    export_digest: Option<String>,
    ndjson_decl_count: usize,
    persisted_export_str: Option<String>,
    compile_ms: u128,
    export_ms: u128,
    check_ms: u128,
    kernels_accepted: Vec<String>,
    axioms: Vec<String>,
    forbidden_axioms: Vec<String>,
    declarations_checked: usize,
    error: Option<String>,
    fatal_cli_error: Option<String>,
}

impl<'a> CliAttestGatePort<'a> {
    fn new(
        mode: AttestPortMode<'a>,
        lake_bin: &'a Path,
        paranoid: bool,
        require_sandbox: bool,
    ) -> Self {
        Self {
            mode,
            lake_bin,
            paranoid,
            require_sandbox,
            sandboxed: false,
            export_path_on_disk: None,
            export_bytes_vec: Vec::new(),
            export_digest: None,
            ndjson_decl_count: 0,
            persisted_export_str: None,
            compile_ms: 0,
            export_ms: 0,
            check_ms: 0,
            kernels_accepted: Vec::new(),
            axioms: Vec::new(),
            forbidden_axioms: Vec::new(),
            declarations_checked: 0,
            error: None,
            fatal_cli_error: None,
        }
    }
}

impl attestation_gate_v1::AttestGateStatePort for CliAttestGatePort<'_> {
    fn execute(
        &mut self,
        effect: attestation_gate_v1::Effect,
        state: &mut attestation_gate_v1::AttestGateState,
    ) -> attestation_gate_v1::EffectOutcome {
        use attestation_gate_v1::{Effect, EffectOutcome, ExportAudit, KernelVerdict};
        match effect {
            Effect::ProbeSandbox => {
                let sb = bwrap_usable();
                self.sandboxed = sb;
                if self.require_sandbox && !sb {
                    self.error = Some(
                        "--require-sandbox requested, but bubblewrap (`bwrap --ro-bind / / true`) is unavailable or blocked by user-namespace policy"
                            .to_string(),
                    );
                }
                EffectOutcome::ProbeSandboxOk(sb)
            }
            Effect::PrepareProofCone => match &self.mode {
                AttestPortMode::FromExport { export_path } => match fs::read(export_path) {
                    Ok(bytes) => {
                        if bytes.is_empty() {
                            self.error = Some("export file is empty".to_string());
                            return EffectOutcome::Rejected;
                        }
                        self.export_digest = Some(sha256_hex(&bytes));
                        self.export_bytes_vec = bytes;
                        self.export_path_on_disk = Some(export_path.to_path_buf());
                        state.source_prepared = true;
                        EffectOutcome::PrepareProofConeOk
                    }
                    Err(e) => {
                        self.error = Some(format!(
                            "failed to read export file '{}': {e}",
                            export_path.display()
                        ));
                        EffectOutcome::Rejected
                    }
                },
                AttestPortMode::CompileAndExport {
                    tmp_dir,
                    proof_src,
                    theorems,
                    lean_bin,
                    leanexport_bin,
                    ..
                } => {
                    let mod_name = "IlvmAttestMod";
                    let mod_lean = tmp_dir.join(format!("{mod_name}.lean"));
                    let mod_olean = tmp_dir.join(format!("{mod_name}.olean"));
                    let export_path = tmp_dir.join("proof_export.ndjson");
                    if let Err(e) = fs::write(&mod_lean, proof_src) {
                        self.fatal_cli_error = Some(format!("failed to write temp module: {e}"));
                        return EffectOutcome::Rejected;
                    }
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
                            self.fatal_cli_error = Some(format!("failed to execute lean: {e}"));
                            return EffectOutcome::Rejected;
                        }
                    };
                    self.compile_ms = t0.elapsed().as_millis();
                    if !compile_out.status.success() {
                        let diag = format!(
                            "{}\n{}",
                            String::from_utf8_lossy(&compile_out.stdout),
                            String::from_utf8_lossy(&compile_out.stderr)
                        );
                        self.error = Some(format!("lean compilation failed: {}", diag.trim()));
                        return EffectOutcome::Rejected;
                    }
                    let t1 = Instant::now();
                    let mut exp_cmd = Command::new(leanexport_bin);
                    exp_cmd.arg(mod_name).arg("--");
                    for thm in *theorems {
                        exp_cmd.arg(thm);
                    }
                    exp_cmd.env("LEAN_PATH", tmp_dir);
                    let exp_out = match exp_cmd.output() {
                        Ok(o) => o,
                        Err(e) => {
                            self.fatal_cli_error =
                                Some(format!("failed to execute leanexport: {e}"));
                            return EffectOutcome::Rejected;
                        }
                    };
                    self.export_ms = t1.elapsed().as_millis();
                    let exp_stderr = String::from_utf8_lossy(&exp_out.stderr).trim().to_string();
                    let leanexport_panicked = exp_stderr.contains("PANIC")
                        || exp_stderr.contains("not found in environment");
                    if !exp_out.status.success()
                        || exp_out.stdout.is_empty()
                        || leanexport_panicked
                    {
                        self.export_bytes_vec = exp_out.stdout;
                        self.error = Some(format!("leanexport failed: {exp_stderr}"));
                        return EffectOutcome::Rejected;
                    }
                    if let Err(e) = fs::write(&export_path, &exp_out.stdout) {
                        self.fatal_cli_error = Some(format!("failed to write NDJSON export: {e}"));
                        return EffectOutcome::Rejected;
                    }
                    self.export_digest = Some(sha256_hex(&exp_out.stdout));
                    self.export_bytes_vec = exp_out.stdout;
                    self.export_path_on_disk = Some(export_path);
                    state.source_prepared = true;
                    EffectOutcome::PrepareProofConeOk
                }
            },
            Effect::AuditNdjsonExport => {
                let ndjson_info = inspect_ndjson_export(&self.export_bytes_vec);
                self.ndjson_decl_count = ndjson_info.decl_count;
                match &self.mode {
                    AttestPortMode::FromExport { .. } => {
                        if ndjson_info.decl_count == 0 || ndjson_info.theorem_names.is_empty() {
                            self.error = Some(
                                "vacuous export rejected: .ndjson contains 0 theorem declarations"
                                    .to_string(),
                            );
                            return EffectOutcome::AuditNdjsonExportOk(ExportAudit::EmptyOrVacuous);
                        }
                        EffectOutcome::AuditNdjsonExportOk(ExportAudit::ValidNonEmpty)
                    }
                    AttestPortMode::CompileAndExport { theorems, .. } => {
                        let missing_theorems: Vec<&str> = theorems
                            .iter()
                            .map(String::as_str)
                            .filter(|t| !ndjson_info.theorem_names.iter().any(|e| e == t))
                            .collect();
                        if ndjson_info.decl_count == 0 || !missing_theorems.is_empty() {
                            self.error = Some(format!(
                                "vacuous export rejected: missing requested theorem(s) in .ndjson export: [{}] (exported {} declarations)",
                                missing_theorems.join(", "),
                                ndjson_info.decl_count
                            ));
                            let audit = if ndjson_info.decl_count == 0 {
                                ExportAudit::EmptyOrVacuous
                            } else {
                                ExportAudit::MissingTheorems
                            };
                            return EffectOutcome::AuditNdjsonExportOk(audit);
                        }
                        EffectOutcome::AuditNdjsonExportOk(ExportAudit::ValidNonEmpty)
                    }
                }
            }
            Effect::RunExternalKernels => {
                let Some(ref export_path) = self.export_path_on_disk else {
                    self.error = Some("internal error: missing prepared export path".to_string());
                    return EffectOutcome::RunExternalKernelsOk(KernelVerdict::RunnerFailed);
                };
                match run_lake_check_on_export(
                    self.lake_bin,
                    export_path,
                    self.paranoid,
                    self.require_sandbox,
                ) {
                    Ok(outcome) => {
                        self.sandboxed = outcome.sandboxed;
                        self.kernels_accepted = outcome.kernels_accepted;
                        self.axioms = outcome.axioms;
                        self.forbidden_axioms = outcome.forbidden_axioms;
                        self.declarations_checked =
                            outcome.declarations_checked.max(self.ndjson_decl_count);
                        self.check_ms = outcome.check_ms;
                        self.error = outcome.error.clone();
                        let verdict = if outcome.passed {
                            KernelVerdict::AllAccepted
                        } else if !self.forbidden_axioms.is_empty() {
                            KernelVerdict::ForbiddenAxiom
                        } else if outcome
                            .error
                            .as_deref()
                            .is_some_and(|e| e.contains("vacuous"))
                        {
                            KernelVerdict::VacuousZeroDecl
                        } else if outcome
                            .error
                            .as_deref()
                            .is_some_and(|e| e.contains("accepting kernel"))
                        {
                            KernelVerdict::InsufficientKernels
                        } else {
                            KernelVerdict::RunnerFailed
                        };
                        EffectOutcome::RunExternalKernelsOk(verdict)
                    }
                    Err(e) => {
                        self.fatal_cli_error = Some(e);
                        EffectOutcome::RunExternalKernelsOk(KernelVerdict::RunnerFailed)
                    }
                }
            }
            Effect::FinalizeVerifiedOutput => {
                if let AttestPortMode::CompileAndExport {
                    export_out: Some(dest),
                    ..
                } = &self.mode
                {
                    if let Some(parent) = dest.parent()
                        && !parent.as_os_str().is_empty()
                        && let Err(e) = fs::create_dir_all(parent)
                    {
                        self.error = Some(format!(
                            "failed to create export parent directory '{}': {e}",
                            parent.display()
                        ));
                        return EffectOutcome::Rejected;
                    }
                    if let Err(e) = fs::write(dest, &self.export_bytes_vec) {
                        self.error = Some(format!(
                            "failed to write standalone proof export '{}': {e}",
                            dest.display()
                        ));
                        return EffectOutcome::Rejected;
                    }
                    self.persisted_export_str = Some(dest.to_string_lossy().to_string());
                }
                state.output_finalized = true;
                EffectOutcome::FinalizeVerifiedOutputOk
            }
        }
    }
}

pub(crate) fn cmd_attest_lean(args: &[String]) -> ExitCode {
    if args.is_empty() {
        eprintln!(
            "usage:\n  ilvm attest-lean <proof.lean> --theorems <NS.thm1,NS.thm2,...> [--paranoid] [--require-sandbox] [--export-out <path.ndjson>] [--lean-bin <path>] [--format text|json]\n  ilvm attest-lean --from-export <proof.ndjson> [--paranoid] [--require-sandbox] [--lean-bin <path>] [--format text|json]"
        );
        return ExitCode::FAILURE;
    }

    let mut proof_path_opt: Option<String> = None;
    let mut from_export_opt: Option<PathBuf> = None;
    let mut export_out_opt: Option<PathBuf> = None;
    let mut theorems: Vec<String> = Vec::new();
    let mut paranoid = false;
    let mut require_sandbox = false;
    let mut explicit_lean_bin: Option<PathBuf> = None;
    let mut json_output = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--from-export" => {
                if let Some(p) = args.get(i + 1) {
                    from_export_opt = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --from-export requires a path to an .ndjson export file");
                return ExitCode::FAILURE;
            }
            "--export-out" => {
                if let Some(p) = args.get(i + 1) {
                    export_out_opt = Some(PathBuf::from(p));
                    i += 2;
                    continue;
                }
                eprintln!("error: --export-out requires a destination .ndjson path");
                return ExitCode::FAILURE;
            }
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
            "--require-sandbox" => {
                require_sandbox = true;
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
            other if !other.starts_with("--") && proof_path_opt.is_none() => {
                proof_path_opt = Some(other.to_string());
                i += 1;
            }
            other => {
                eprintln!("error: unknown option '{other}'");
                return ExitCode::FAILURE;
            }
        }
    }

    if from_export_opt.is_some() && proof_path_opt.is_some() {
        eprintln!("error: cannot combine positional <proof.lean> with --from-export <proof.ndjson>");
        return ExitCode::FAILURE;
    }
    if from_export_opt.is_some() && export_out_opt.is_some() {
        eprintln!("error: --export-out cannot be combined with --from-export");
        return ExitCode::FAILURE;
    }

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

    // Decoupled standalone verification mode: verify an archived `.ndjson` proof cone directly
    // WITHOUT invoking Lean's elaborator or `leanexport` — driven by self-hosted `attestation_gate_v1`!
    if let Some(export_path) = from_export_opt {
        let export_path_str = export_path.to_string_lossy().to_string();
        let mut gate = attestation_gate_v1::Machine::new();
        let mut port = CliAttestGatePort::new(
            AttestPortMode::FromExport {
                export_path: &export_path,
            },
            &lake_bin,
            paranoid,
            require_sandbox,
        );
        if let Err(rv_err) = drive_attestation_gate_verified(
            &mut gate,
            attestation_gate_v1::Input::StartEvaluateAttestation {
                from_export: true,
                is_paranoid: paranoid,
                need_sandbox: require_sandbox,
            },
            &mut port,
            16,
        ) {
            eprintln!("error: self-hosted attestation_gate_v1 fail-fast RV violation: {rv_err}");
            return ExitCode::FAILURE;
        }
        if let Some(fatal) = port.fatal_cli_error {
            eprintln!("error: {fatal}");
            return ExitCode::FAILURE;
        }
        let passed = gate.state.phase == attestation_gate_v1::AttestPhase::Attested;
        emit_attest_result(
            json_output,
            &AttestReport {
                mode: "from_export",
                passed,
                proof_path: &export_path_str,
                export_file: Some(&export_path_str),
                export_sha256: port.export_digest.as_deref(),
                paranoid,
                require_sandbox,
                sandboxed: port.sandboxed,
                theorems: &theorems,
                export_bytes: port.export_bytes_vec.len(),
                declarations_checked: port.declarations_checked,
                kernels_accepted: &port.kernels_accepted,
                axioms: &port.axioms,
                forbidden_axioms: &port.forbidden_axioms,
                compile_ms: 0,
                export_ms: 0,
                check_ms: port.check_ms,
                error: port.error.as_deref(),
            },
        );
        return if passed {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }

    let Some(proof_path_str) = proof_path_opt else {
        eprintln!("error: either <proof.lean> or --from-export <proof.ndjson> is required");
        return ExitCode::FAILURE;
    };
    if theorems.is_empty() {
        eprintln!("error: --theorems <NS.thm1,...> is required");
        return ExitCode::FAILURE;
    }

    let Ok(proof_src) = read_src(&proof_path_str) else {
        return ExitCode::FAILURE;
    };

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
        &proof_path_str,
        &proof_src,
        &theorems,
        paranoid,
        require_sandbox,
        export_out_opt.as_deref(),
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
    require_sandbox: bool,
    export_out: Option<&Path>,
    lean_bin: &Path,
    leanexport_bin: &Path,
    lake_bin: &Path,
    json_output: bool,
) -> ExitCode {
    let mut gate = attestation_gate_v1::Machine::new();
    let mut port = CliAttestGatePort::new(
        AttestPortMode::CompileAndExport {
            tmp_dir,
            proof_src,
            theorems,
            lean_bin,
            leanexport_bin,
            export_out,
        },
        lake_bin,
        paranoid,
        require_sandbox,
    );
    if let Err(rv_err) = drive_attestation_gate_verified(
        &mut gate,
        attestation_gate_v1::Input::StartEvaluateAttestation {
            from_export: false,
            is_paranoid: paranoid,
            need_sandbox: require_sandbox,
        },
        &mut port,
        16,
    ) {
        eprintln!("error: self-hosted attestation_gate_v1 fail-fast RV violation: {rv_err}");
        return ExitCode::FAILURE;
    }
    if let Some(fatal) = port.fatal_cli_error {
        eprintln!("error: {fatal}");
        return ExitCode::FAILURE;
    }
    let final_passed = gate.state.phase == attestation_gate_v1::AttestPhase::Attested;
    emit_attest_result(
        json_output,
        &AttestReport {
            mode: "compile_and_export",
            passed: final_passed,
            proof_path: proof_path_str,
            export_file: port.persisted_export_str.as_deref(),
            export_sha256: port.export_digest.as_deref(),
            paranoid,
            require_sandbox,
            sandboxed: port.sandboxed,
            theorems,
            export_bytes: port.export_bytes_vec.len(),
            declarations_checked: port.declarations_checked,
            kernels_accepted: &port.kernels_accepted,
            axioms: &port.axioms,
            forbidden_axioms: &port.forbidden_axioms,
            compile_ms: port.compile_ms,
            export_ms: port.export_ms,
            check_ms: port.check_ms,
            error: port.error.as_deref(),
        },
    );

    if final_passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

struct AttestReport<'a> {
    mode: &'a str,
    passed: bool,
    proof_path: &'a str,
    export_file: Option<&'a str>,
    export_sha256: Option<&'a str>,
    paranoid: bool,
    require_sandbox: bool,
    sandboxed: bool,
    theorems: &'a [String],
    export_bytes: usize,
    declarations_checked: usize,
    kernels_accepted: &'a [String],
    axioms: &'a [String],
    forbidden_axioms: &'a [String],
    compile_ms: u128,
    export_ms: u128,
    check_ms: u128,
    error: Option<&'a str>,
}

fn emit_attest_result(json_output: bool, rep: &AttestReport<'_>) {
    if json_output {
        let thm_j: Vec<String> = rep.theorems.iter().map(|s| json_escape(s)).collect();
        let kern_j: Vec<String> = rep.kernels_accepted.iter().map(|s| json_escape(s)).collect();
        let ax_j: Vec<String> = rep.axioms.iter().map(|s| json_escape(s)).collect();
        let forb_j: Vec<String> = rep.forbidden_axioms.iter().map(|s| json_escape(s)).collect();
        let exp_file_j = match rep.export_file {
            Some(p) => json_escape(p),
            None => "null".to_string(),
        };
        let exp_sha_j = match rep.export_sha256 {
            Some(s) => json_escape(s),
            None => "null".to_string(),
        };
        let err_j = match rep.error {
            Some(e) => json_escape(e),
            None => "null".to_string(),
        };
        println!(
            "{{\n\
             \x20 \"mode\": {},\n\
             \x20 \"passed\": {},\n\
             \x20 \"proof_file\": {},\n\
             \x20 \"export_file\": {exp_file_j},\n\
             \x20 \"export_sha256\": {exp_sha_j},\n\
             \x20 \"paranoid\": {},\n\
             \x20 \"require_sandbox\": {},\n\
             \x20 \"sandboxed\": {},\n\
             \x20 \"theorems\": [{}],\n\
             \x20 \"export_bytes\": {},\n\
             \x20 \"declarations_checked\": {},\n\
             \x20 \"kernels_count\": {},\n\
             \x20 \"kernels_accepted\": [{}],\n\
             \x20 \"axioms\": [{}],\n\
             \x20 \"forbidden_axioms\": [{}],\n\
             \x20 \"compile_ms\": {},\n\
             \x20 \"export_ms\": {},\n\
             \x20 \"check_ms\": {},\n\
             \x20 \"error\": {err_j}\n\
             }}",
            json_escape(rep.mode),
            rep.passed,
            json_escape(rep.proof_path),
            rep.paranoid,
            rep.require_sandbox,
            rep.sandboxed,
            thm_j.join(", "),
            rep.export_bytes,
            rep.declarations_checked,
            rep.kernels_accepted.len(),
            kern_j.join(", "),
            ax_j.join(", "),
            forb_j.join(", "),
            rep.compile_ms,
            rep.export_ms,
            rep.check_ms,
        );
    } else if rep.passed {
        let sb_tag = if rep.sandboxed { "bwrap-sandboxed" } else { "unsandboxed" };
        let sha_tag = rep
            .export_sha256
            .map(|s| format!("; sha256={}", &s[..16.min(s.len())]))
            .unwrap_or_default();
        println!(
            "OK attest-lean `{}` [{}|{}] ({} independent kernel(s) accepted: [{}]; axioms: [{}]; export: {} bytes{}; {}ms compile / {}ms export / {}ms check).",
            rep.proof_path,
            rep.mode,
            sb_tag,
            rep.kernels_accepted.len(),
            rep.kernels_accepted.join(", "),
            rep.axioms.join(", "),
            rep.export_bytes,
            sha_tag,
            rep.compile_ms,
            rep.export_ms,
            rep.check_ms,
        );
        if let Some(ef) = rep.export_file {
            println!("  standalone proof cone (.ndjson): {ef}");
        }
    } else {
        eprintln!(
            "FAIL attest-lean `{}`: {}",
            rep.proof_path,
            rep.error.unwrap_or("unknown failure")
        );
    }
}

#[cfg(test)]
mod tests {
    use super::sha256_hex;

    #[test]
    fn sha256_matches_nist_fips_180_4_vectors() {
        assert_eq!(
            sha256_hex(b""),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }
}
