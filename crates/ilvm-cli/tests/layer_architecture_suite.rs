//! Permanent Formal Architecture Layer Constraints (`INV-ILVM-49`) Test Suite:
//! - Self-dogfoods ILVM's own 4-layer architecture (`kernel`, `scan_plugins`, `scan`, `shell`)
//!   declared in `spec/ledger.ilvm` + `ilvm fmt --check` idempotency.
//! - Verifies all 6 Fail-Closed negative rejections:
//!   1. `E_LAYER_CYCLE`: cyclic `depends_on` DAG (`a -> b -> a`)
//!   2. `E_LAYER_PURITY_VIOLATION`: `std::fs` I/O inside `purity: strict` layer
//!   3. `E_LAYER_DEP_VIOLATION`: undeclared cross-layer crate import
//!   4. `E_LAYER_FORBIDDEN_IMPORT`: forbidden parser/framework import
//!   5. `E_LAYER_FORBIDDEN_TYPE`: unauthorized construction/reference to forbidden type (`AstFinding`)
//!   6. `E_LAYER_EMPTY_SCOPE`: vacuous layer matching 0 source files

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn ilvm_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_ilvm"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn test_compiled_ledger_architecture_layers_dogfood_and_6_negatives() {
    let ilvm = ilvm_bin();
    let root = repo_root();

    // 1. Positive self-dogfood on ILVM's own `spec/ledger.ilvm` (4 architecture layers!)
    let dogfood = Command::new(&ilvm)
        .args([
            "check",
            root.join("spec/ledger.ilvm").to_str().unwrap(),
            "--root",
            root.to_str().unwrap(),
            "--require-prefix",
            "INV-ILVM",
            "--verify-markdown",
            root.join("spec/invariants.md").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    let df_stdout = String::from_utf8_lossy(&dogfood.stdout);
    let df_stderr = String::from_utf8_lossy(&dogfood.stderr);
    assert!(
        dogfood.status.success(),
        "self-dogfood of spec/ledger.ilvm 4 architecture layers failed!\nstdout:\n{df_stdout}\nstderr:\n{df_stderr}"
    );
    assert!(
        df_stdout.contains("4 architecture layer(s) verified"),
        "expected `4 architecture layer(s) verified` in output:\n{df_stdout}"
    );

    // 1b. Canonical formatter idempotency on `spec/ledger.ilvm` (with `layer` blocks!)
    let fmt_chk = Command::new(&ilvm)
        .args(["fmt", root.join("spec/ledger.ilvm").to_str().unwrap(), "--check"])
        .output()
        .unwrap();
    assert!(
        fmt_chk.status.success(),
        "ilvm fmt --check failed on spec/ledger.ilvm:\n{}",
        String::from_utf8_lossy(&fmt_chk.stderr)
    );

    // 2. Build a minimal synthetic multi-crate workspace for 6 anti-vacuity negative checks
    let tmp = std::env::temp_dir().join(format!("ilvm_arch_layers_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("crates/my-core/src")).unwrap();
    fs::create_dir_all(tmp.join("crates/my-front/src")).unwrap();
    fs::create_dir_all(tmp.join("crates/empty-dir")).unwrap();

    fs::write(
        tmp.join("crates/my-core/src/lib.rs"),
        "pub struct CoreState { pub x: u64 }\n",
    )
    .unwrap();
    fs::write(
        tmp.join("crates/my-front/src/lib.rs"),
        "use my_core::CoreState;\npub fn wrap(s: CoreState) -> u64 { s.x }\n",
    )
    .unwrap();

    let run_ledger = |name: &str, body: &str| -> (bool, String) {
        let lp = tmp.join(format!("{name}.ilvm"));
        fs::write(&lp, body).unwrap();
        let out = Command::new(&ilvm)
            .args(["check", lp.to_str().unwrap(), "--root", tmp.to_str().unwrap()])
            .output()
            .unwrap();
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        (out.status.success(), combined)
    };

    // Baseline clean 2-layer ledger passes
    let clean_ledger = r#"ledger sample_arch version 1

obligation INV-ARCH-1 {
  category: Safety,
  description: "Core stays pure",
  modules: ["crates/my-core/src/lib.rs"],
  anti_vacuity: "test_clean",
}

layer core {
  paths: ["crates/my-core/src"],
  depends_on: [],
  purity: strict,
  forbids_imports: ["my_front", "syn"],
  forbids_types: ["AstFinding"],
}

layer front {
  paths: ["crates/my-front/src"],
  depends_on: ["core"],
}
"#;
    let (ok, msg) = run_ledger("clean", clean_ledger);
    assert!(ok, "clean 2-layer ledger must pass:\n{msg}");

    // Negative 1: Cyclic dependency DAG (`E_LAYER_CYCLE`)
    let (ok, msg) = run_ledger(
        "cycle",
        &clean_ledger.replace("depends_on: [],", "depends_on: [\"front\"],"),
    );
    assert!(!ok && msg.contains("E_LAYER_CYCLE"), "expected E_LAYER_CYCLE:\n{msg}");

    // Negative 2: Vacuous empty layer scope (`E_LAYER_EMPTY_SCOPE`)
    let empty_scope = format!(
        "{clean_ledger}\nlayer ghost {{\n  paths: [\"crates/empty-dir\"],\n  depends_on: [],\n}}\n"
    );
    let (ok, msg) = run_ledger("empty_scope", &empty_scope);
    assert!(
        !ok && msg.contains("E_LAYER_EMPTY_SCOPE"),
        "expected E_LAYER_EMPTY_SCOPE:\n{msg}"
    );

    // Negative 3: Purity leak in `purity: strict` layer (`E_LAYER_PURITY_VIOLATION`)
    fs::write(
        tmp.join("crates/my-core/src/lib.rs"),
        "pub fn bad() { let _ = std::fs::read_to_string(\"a\"); }\n",
    )
    .unwrap();
    let (ok, msg) = run_ledger("purity_fail", clean_ledger);
    assert!(
        !ok && msg.contains("E_LAYER_PURITY_VIOLATION"),
        "expected E_LAYER_PURITY_VIOLATION:\n{msg}"
    );

    // Negative 4: Forbidden import (`E_LAYER_FORBIDDEN_IMPORT`)
    fs::write(
        tmp.join("crates/my-core/src/lib.rs"),
        "use syn::Item;\npub fn bad(_: Item) {}\n",
    )
    .unwrap();
    let (ok, msg) = run_ledger("forbid_imp", clean_ledger);
    assert!(
        !ok && msg.contains("E_LAYER_FORBIDDEN_IMPORT"),
        "expected E_LAYER_FORBIDDEN_IMPORT:\n{msg}"
    );

    // Negative 5: Cross-layer dependency DAG violation (`E_LAYER_DEP_VIOLATION`)
    fs::write(
        tmp.join("crates/my-core/src/lib.rs"),
        "use my_front::wrap;\npub fn bad() { let _ = wrap; }\n",
    )
    .unwrap();
    let no_explicit_forb = clean_ledger.replace("forbids_imports: [\"my_front\", \"syn\"],\n", "");
    let (ok, msg) = run_ledger("dep_fail", &no_explicit_forb);
    assert!(
        !ok && msg.contains("E_LAYER_DEP_VIOLATION"),
        "expected E_LAYER_DEP_VIOLATION:\n{msg}"
    );

    // Negative 6: Unauthorized type construction/reference (`E_LAYER_FORBIDDEN_TYPE`)
    fs::write(
        tmp.join("crates/my-core/src/lib.rs"),
        "pub fn sneak() -> AstFinding { todo!() }\n",
    )
    .unwrap();
    let (ok, msg) = run_ledger("forbid_type", clean_ledger);
    assert!(
        !ok && msg.contains("E_LAYER_FORBIDDEN_TYPE"),
        "expected E_LAYER_FORBIDDEN_TYPE:\n{msg}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
