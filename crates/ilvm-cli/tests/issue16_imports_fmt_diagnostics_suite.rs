//! End-to-End Integration Suite for Issue `#16`:
//! - Deterministic Multi-File `.ilvm` Imports (diamond transitive resolution, shared library files,
//!   cycle detection, cross-import conflict, local shadowing, missing import) across CLI & LSP
//! - Canonical AST-Based `ilvm fmt` (`--check`, `--stdout`, in-place, 100% idempotency & comment
//!   preservation across all `examples/*.ilvm` & `spec/*.ilvm`, plus LSP `textDocument/formatting`)
//! - Rich Source-Span Diagnostics (rustc-style `-->` / `:::` underlined snippets, secondary spans,
//!   Levenshtein "did you mean?" suggestions, and `ledger.ilvm` exact spans).

use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use ilvm_core::diagnostics::render_diagnostics;
use ilvm_core::fmt::format_ilvm_source;
use ilvm_core::imports::{MapResolver, resolve_and_merge_module};

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn make_temp_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ilvm_issue16_{name}_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn send_lsp_msg(stdin: &mut impl Write, json: &str) {
    let header = format!("Content-Length: {}\r\n\r\n", json.len());
    stdin.write_all(header.as_bytes()).unwrap();
    stdin.write_all(json.as_bytes()).unwrap();
    stdin.flush().unwrap();
}

fn read_lsp_msg(reader: &mut BufReader<impl Read>) -> Option<String> {
    let mut content_len: Option<usize> = None;
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line).ok()?;
        if n == 0 {
            return None;
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("Content-Length:") {
            content_len = rest.trim().parse().ok();
        }
    }
    let len = content_len?;
    let mut buf = vec![0u8; len];
    reader.read_exact(&mut buf).ok()?;
    String::from_utf8(buf).ok()
}

fn json_esc_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            o => out.push(o),
        }
    }
    out
}

#[test]
fn test_issue16_multifile_diamond_imports_cli_and_build() {
    let dir = make_temp_dir("diamond");
    let lib_dir = dir.join("shared");
    fs::create_dir_all(&lib_dir).unwrap();

    // Leaf shared library (no `state` block!)
    fs::write(
        lib_dir.join("common.ilvm"),
        r#"// Shared leaf types & helpers
module common version 1

type Status = enum { Idle, Active, Closed }
type Payload = opaque

fn is_open(s: Status) -> bool {
  s == Active
}
"#,
    )
    .unwrap();

    // Two mid-level libraries forming a diamond onto `common.ilvm`
    fs::write(
        lib_dir.join("auth.ilvm"),
        r#"module auth_lib version 1

import "common.ilvm"

type AuthReceipt = struct {
  status: Status,
  epoch: u64,
}

effects {
  readonly check_token(s: Status) -> bool;
}
"#,
    )
    .unwrap();

    fs::write(
        lib_dir.join("billing.ilvm"),
        r#"module billing_lib version 1

import "./common.ilvm"

effects {
  mutating charge_once(epoch: u64) -> ();
}
"#,
    )
    .unwrap();

    // Entry module importing both mid-level libraries
    let entry_path = dir.join("service.ilvm");
    fs::write(
        &entry_path,
        r#"module service version 1

import "shared/auth.ilvm"
import "shared/billing.ilvm"

state Service {
  status: Status = Idle,
  payload: option<Payload> = None,
  receipt: AuthReceipt = AuthReceipt { status: Idle, epoch: 0 },
  monotonic epoch: u64 = 0,
}

invariant INV_CLOSED_EPOCH "Closed services must have executed at least one epoch" {
  status == Closed => epoch >= 1
}

flow activate() requires !is_open(status) && status == Idle {
  epoch = epoch + 1;
  @auth
  let ok = perform check_token(status) on {
    Rejected => {
      return Err("auth_rejected");
    }
  };
  if ok {
    @charge
    perform charge_once(epoch) on {
      Rejected | Ambiguous => {
        status = Closed;
        return Err("charge_failed");
      }
    };
    receipt = AuthReceipt { status: Active, epoch: epoch };
    status = Active;
    return Ok();
  }
  return Err("unauthorized");
}
"#,
    )
    .unwrap();

    // 1. `ilvm validate` succeeds across diamond imports
    let val = Command::new(ilvm_bin())
        .args(["validate", entry_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        val.status.success(),
        "validate failed: {}",
        String::from_utf8_lossy(&val.stderr)
    );

    // 2. `ilvm check` succeeds cleanly on multi-file spec
    let chk = Command::new(ilvm_bin())
        .args(["check", entry_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        chk.status.success(),
        "check failed: {}",
        String::from_utf8_lossy(&chk.stderr)
    );

    // 3. `ilvm build --emit rust,ts` emits valid artifacts from multi-file spec
    let out_dir = dir.join("out");
    let bld = Command::new(ilvm_bin())
        .args([
            "build",
            entry_path.to_str().unwrap(),
            "--emit",
            "rust,ts",
            "--out",
            out_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        bld.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&bld.stderr)
    );
    assert!(out_dir.join("service_v1.rs").is_file());
    assert!(out_dir.join("service_v1.ts").is_file());

    // 4. `ilvm smt --emit-only` works on multi-file spec
    let smt = Command::new(ilvm_bin())
        .args(["smt", entry_path.to_str().unwrap(), "--emit-only"])
        .output()
        .unwrap();
    assert!(
        smt.status.success(),
        "smt failed: {}",
        String::from_utf8_lossy(&smt.stderr)
    );
    assert!(String::from_utf8_lossy(&smt.stdout).contains("set-logic"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_issue16_import_cycle_conflict_shadow_and_missing_diagnostics() {
    // 1. Cycle detection (`a -> b -> a`) via pure MapResolver
    let mut cycle_res = MapResolver::new();
    cycle_res.insert(
        "b.ilvm",
        "module b version 1\nimport \"a.ilvm\"\ntype B = enum { X }\n",
    );
    let a_src = "module a version 1\nimport \"b.ilvm\"\nstate S { x: bool = false, }\n";
    cycle_res.insert("a.ilvm", a_src);
    let err = resolve_and_merge_module("a.ilvm", a_src, &cycle_res).unwrap_err();
    assert_eq!(err[0].code, "E_IMPORT_CYCLE");
    assert!(err[0].message.contains("a.ilvm -> b.ilvm -> a.ilvm"));
    assert!(err[0].hint().is_some());

    // 2. Cross-import conflict with primary + secondary span rendered rustc-style
    let mut conflict_res = MapResolver::new();
    let left_src = "module left version 1\ntype Role = enum { A, B }\n";
    let right_src = "module right version 1\ntype Role = enum { C, D }\n";
    let entry_src =
        "module app version 1\nimport \"left.ilvm\"\nimport \"right.ilvm\"\nstate S { r: Role = A, }\n";
    conflict_res.insert("left.ilvm", left_src);
    conflict_res.insert("right.ilvm", right_src);
    let err = resolve_and_merge_module("app.ilvm", entry_src, &conflict_res).unwrap_err();
    assert_eq!(err[0].code, "E_IMPORT_CONFLICT");
    assert_eq!(err[0].secondary_spans().len(), 1);
    let mut smap = BTreeMap::new();
    smap.insert("left.ilvm".to_string(), left_src.to_string());
    smap.insert("right.ilvm".to_string(), right_src.to_string());
    let rendered = render_diagnostics(&err, Some(entry_src), Some("app.ilvm"), &smap);
    assert!(rendered.contains("error[E_IMPORT_CONFLICT]"), "{rendered}");
    assert!(rendered.contains("--> right.ilvm:2:"), "{rendered}");
    assert!(rendered.contains("::: left.ilvm:2:"), "{rendered}");
    assert!(rendered.contains("= help:"), "{rendered}");

    // 3. Local shadowing (`E_IMPORT_SHADOW`)
    let mut shadow_res = MapResolver::new();
    shadow_res.insert(
        "lib.ilvm",
        "module lib version 1\nfn helper(x: bool) -> bool { x }\n",
    );
    let entry_shadow = "module app version 1\nimport \"lib.ilvm\"\nfn helper(x: bool) -> bool { !x }\nstate S { ok: bool = false, }\n";
    let err = resolve_and_merge_module("app.ilvm", entry_shadow, &shadow_res).unwrap_err();
    assert_eq!(err[0].code, "E_IMPORT_SHADOW");
    assert_eq!(err[0].secondary_spans().len(), 1);

    // 4. Missing import via live CLI prints rich underlined snippet + help
    let dir = make_temp_dir("missing_imp");
    let bad = dir.join("bad.ilvm");
    fs::write(
        &bad,
        "module bad version 1\nimport \"does_not_exist.ilvm\"\nstate S { ok: bool = false, }\n",
    )
    .unwrap();
    let out = Command::new(ilvm_bin())
        .args(["validate", bad.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("error[E_IMPORT_NOT_FOUND]"), "{stderr}");
    assert!(stderr.contains("-->"), "{stderr}");
    assert!(stderr.contains("^"), "{stderr}");
    assert!(stderr.contains("= help:"), "{stderr}");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_issue16_fmt_idempotency_check_mode_and_all_repo_specs() {
    // 1. Every `.ilvm` file in `examples/` and `spec/` must format cleanly, idempotently,
    //    and preserve 100% of standalone `//` comments.
    let root = repo_root();
    let mut files = Vec::new();
    for folder in ["examples", "spec"] {
        for entry in fs::read_dir(root.join(folder)).unwrap() {
            let p = entry.unwrap().path();
            if p.extension().and_then(|e| e.to_str()) == Some("ilvm") {
                files.push(p);
            }
        }
    }
    files.sort();
    assert!(files.len() >= 16, "expected >=16 repo .ilvm specs");

    for file in &files {
        let orig = fs::read_to_string(file).unwrap();
        let orig_comments: Vec<&str> = orig
            .lines()
            .map(str::trim)
            .filter(|l| l.starts_with("//"))
            .collect();
        let pass1 = format_ilvm_source(&orig)
            .unwrap_or_else(|e| panic!("fmt pass1 failed on {}: {e:?}", file.display()));
        let pass2 = format_ilvm_source(&pass1)
            .unwrap_or_else(|e| panic!("fmt pass2 failed on {}: {e:?}", file.display()));
        assert_eq!(
            pass1,
            pass2,
            "formatter not idempotent on {}",
            file.display()
        );
        let new_comments: Vec<&str> = pass1
            .lines()
            .map(str::trim)
            .filter(|l| l.starts_with("//"))
            .collect();
        assert_eq!(
            orig_comments,
            new_comments,
            "comments changed on {}",
            file.display()
        );
    }

    // 2. Live CLI `ilvm fmt --check` fails on messy file, `ilvm fmt` fixes it, `--check` passes!
    let dir = make_temp_dir("fmt_cli");
    let messy = dir.join("messy.ilvm");
    fs::write(
        &messy,
        "// header comment\nmodule   messy   version   1\ntype  Phase = enum{Idle,Done}\nstate  S{\nphase:Phase=Idle,\n}\nflow go() requires phase==Idle{\n// step\nphase=Done;\nreturn Ok();\n}\n",
    )
    .unwrap();

    let chk_before = Command::new(ilvm_bin())
        .args(["fmt", "--check", messy.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!chk_before.status.success(), "expected --check to fail on messy file");

    let run_fmt = Command::new(ilvm_bin())
        .args(["fmt", messy.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        run_fmt.status.success(),
        "fmt failed: {}",
        String::from_utf8_lossy(&run_fmt.stderr)
    );

    let chk_after = Command::new(ilvm_bin())
        .args(["fmt", "--check", messy.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        chk_after.status.success(),
        "expected --check to pass after fmt: {}",
        String::from_utf8_lossy(&chk_after.stderr)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_issue16_rich_diagnostics_fuzzy_hints_secondary_spans_and_ledger() {
    let dir = make_temp_dir("rich_diags");

    // 1. Typo in state field (`phaze` -> `did you mean state field \`phase\`?`) + duplicate field
    let bad_spec = dir.join("typo.ilvm");
    fs::write(
        &bad_spec,
        r#"module typo version 1

type Phase = enum { Idle, Done }

state S {
  phase: Phase = Idle,
  phase: Phase = Idle,
}

flow step() {
  phaze = Done;
  return Ok();
}
"#,
    )
    .unwrap();

    let out = Command::new(ilvm_bin())
        .args(["validate", bad_spec.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("error[E_DUP_FIELD]"), "{stderr}");
    assert!(stderr.contains("first declared `phase` here"), "{stderr}");
    assert!(stderr.contains("error[E_UNKNOWN_FIELD]"), "{stderr}");
    assert!(
        stderr.contains("did you mean state field `phase`?"),
        "{stderr}"
    );
    assert!(stderr.contains("^^^"), "{stderr}");

    // 2. Compiled `ledger.ilvm` typoed attribute renders exact line:col underline + fuzzy hint
    let bad_ledger = dir.join("bad_ledger.ilvm");
    fs::write(
        &bad_ledger,
        r#"ledger demo version 1

obligation INV-DEMO-1 {
  category: Safety,
  descripton: "typo in attribute name",
}
"#,
    )
    .unwrap();
    let lout = Command::new(ilvm_bin())
        .args(["check", bad_ledger.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!lout.status.success());
    let lstderr = String::from_utf8_lossy(&lout.stderr);
    assert!(lstderr.contains("error[E_LEDGER_UNKNOWN_ATTR]"), "{lstderr}");
    assert!(lstderr.contains(":5:3"), "{lstderr}");
    assert!(lstderr.contains("did you mean `description:`?"), "{lstderr}");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_issue16_lsp_multifile_imports_and_document_formatting() {
    let dir = make_temp_dir("lsp_fmt");
    let lib_path = dir.join("shared.ilvm");
    let app_path = dir.join("app.ilvm");
    let lib_src = "module shared version 1\ntype Mode = enum { Off, On }\n";
    let app_messy = "module   app   version   1\nimport \"shared.ilvm\"\nstate  S{\nmode:Mode=Off,\n}\nflow toggle(){\nmode=On;\nreturn Ok();\n}\n";
    fs::write(&lib_path, lib_src).unwrap();
    fs::write(&app_path, app_messy).unwrap();

    let mut child = Command::new(ilvm_bin())
        .args(["lsp", "--root", dir.to_str().unwrap(), "--debounce-ms", "0"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();

    let mut stdin = child.stdin.take().unwrap();
    let stdout = child.stdout.take().unwrap();
    let mut reader = BufReader::new(stdout);

    let root_uri = format!("file://{}", dir.to_string_lossy().replace('\\', "/"));
    let app_uri = format!("file://{}", app_path.to_string_lossy().replace('\\', "/"));
    let lib_uri = format!("file://{}", lib_path.to_string_lossy().replace('\\', "/"));

    // 1. Initialize and verify `documentFormattingProvider: true`
    send_lsp_msg(
        &mut stdin,
        &format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{{\"rootUri\":\"{}\"}}}}",
            json_esc_str(&root_uri)
        ),
    );
    let init_resp = read_lsp_msg(&mut reader).expect("initialize response");
    assert!(
        init_resp.contains("\"documentFormattingProvider\":true"),
        "missing documentFormattingProvider capability: {init_resp}"
    );

    // 2. Open shared library (0 errors despite no `state` block)
    send_lsp_msg(
        &mut stdin,
        &format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{}\",\"languageId\":\"ilvm\",\"version\":1,\"text\":\"{}\"}}}}}}",
            json_esc_str(&lib_uri),
            json_esc_str(lib_src)
        ),
    );
    let lib_diag = read_lsp_msg(&mut reader).expect("lib diagnostics");
    assert!(
        lib_diag.contains("\"diagnostics\":[]"),
        "shared lib should have 0 diagnostics: {lib_diag}"
    );

    // 3. Open multi-file importing app (0 errors because `shared.ilvm` resolves cleanly!)
    send_lsp_msg(
        &mut stdin,
        &format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didOpen\",\"params\":{{\"textDocument\":{{\"uri\":\"{}\",\"languageId\":\"ilvm\",\"version\":1,\"text\":\"{}\"}}}}}}",
            json_esc_str(&app_uri),
            json_esc_str(app_messy)
        ),
    );
    let app_diag = read_lsp_msg(&mut reader).expect("app diagnostics");
    assert!(
        app_diag.contains("\"diagnostics\":[]"),
        "multi-file importing app should have 0 diagnostics: {app_diag}"
    );

    // 4. Send `textDocument/formatting` and verify canonical TextEdit is returned
    send_lsp_msg(
        &mut stdin,
        &format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"textDocument/formatting\",\"params\":{{\"textDocument\":{{\"uri\":\"{}\"}},\"options\":{{\"tabSize\":2,\"insertSpaces\":true}}}}}}",
            json_esc_str(&app_uri)
        ),
    );
    let fmt_resp = read_lsp_msg(&mut reader).expect("formatting response");
    assert!(
        fmt_resp.contains("\"newText\":\"module app version 1\\n\\nimport \\\"shared.ilvm\\\"\\n"),
        "unexpected formatting response: {fmt_resp}"
    );

    // 5. Shutdown cleanly
    send_lsp_msg(
        &mut stdin,
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"shutdown\",\"params\":null}",
    );
    let _ = read_lsp_msg(&mut reader);
    send_lsp_msg(
        &mut stdin,
        "{\"jsonrpc\":\"2.0\",\"method\":\"exit\",\"params\":null}",
    );
    let _ = child.wait();
    let _ = fs::remove_dir_all(&dir);
    let _ = Path::new(".");
}
