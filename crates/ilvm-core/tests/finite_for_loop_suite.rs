use std::process::Command;

use ilvm_core::checker::{CheckConfig, check_module};
use ilvm_core::compile_source;
use ilvm_core::emit::{Target, emit_target};
use ilvm_core::fmt::format_ilvm_source;

#[test]
fn finite_for_enum_and_set_snapshot_and_early_return_parity() {
    let src = r#"
module batch_commit version 1

type Rm = enum { R1, R2, R3 }

state BatchState {
  prepared: set<Rm> = {},
  committed: set<Rm> = {},
  aborted: set<Rm> = {},
  sealed: bool = false,
}

effects {
  mutating flush_all() -> () apply {
    for r in Rm {
      prepared.insert(r);
    }
  };
}

invariant INV_DISJOINT "No RM is simultaneously committed and aborted" {
  forall r: Rm : !(committed.contains(r) && aborted.contains(r))
}

invariant INV_SEALED_EMPTY_PREPARED "Once sealed, pending prepared set has been drained" {
  sealed => prepared.len() == 0
}

flow prepare(r: Rm) requires !sealed && !aborted.contains(r) {
  prepared.insert(r);
  return Ok();
}

flow commit_all_prepared() requires !sealed && prepared.len() > 0 {
  // Mutating `prepared` inside `for r in prepared` must iterate over entry snapshot cleanly.
  for r in prepared {
    if aborted.contains(r) {
      return Err("aborted");
    }
    prepared.remove(r);
    committed.insert(r);
  }
  sealed = true;
  return Ok();
}

flow abort_uncommitted() requires !sealed {
  for r: Rm {
    if !committed.contains(r) {
      prepared.remove(r);
      aborted.insert(r);
    }
  }
  sealed = true;
  return Ok();
}
"#;

    // 1. Canonical formatter round-trip idempotency
    let fmt1 = format_ilvm_source(src).expect("format pass 1");
    let fmt2 = format_ilvm_source(&fmt1).expect("format pass 2");
    assert_eq!(fmt1, fmt2, "ilvm fmt must be idempotent on `for` loops");
    assert!(fmt1.contains("for r in prepared {"));
    assert!(fmt1.contains("for r in Rm {"));

    // 2. Exact parity across Legacy BFS, Compact slow BFS, and Fast-Slot BFS
    let ir = compile_source(src).expect("compile finite for spec");
    let cfg_leg = CheckConfig {
        compact_table: false,
        fast_slot_bfs: false,
        materialize_states: true,
        ..CheckConfig::default()
    };
    let cfg_cmp = CheckConfig {
        compact_table: true,
        fast_slot_bfs: false,
        materialize_states: true,
        ..CheckConfig::default()
    };
    let cfg_fast = CheckConfig {
        compact_table: true,
        fast_slot_bfs: true,
        materialize_states: true,
        ..CheckConfig::default()
    };
    let r_leg = check_module(&ir, &cfg_leg).expect("legacy bfs");
    let r_cmp = check_module(&ir, &cfg_cmp).expect("compact bfs");
    let r_fast = check_module(&ir, &cfg_fast).expect("fast bfs");

    assert!(r_fast.is_ok(), "spec must pass invariants: {:?}", r_fast.violation);
    assert!(r_fast.states_explored > 5, "must explore multiple states");
    assert_eq!(r_leg.states_explored, r_fast.states_explored);
    assert_eq!(r_leg.edges_explored, r_fast.edges_explored);
    assert_eq!(r_leg.reachable_states, r_fast.reachable_states);
    assert_eq!(r_cmp.states_explored, r_fast.states_explored);
    assert_eq!(r_cmp.edges_explored, r_fast.edges_explored);

    // 3. Verify all codegen & proof targets emit cleanly without errors
    let rust_code = emit_target(&ir, Target::Rust);
    let ts_code = emit_target(&ir, Target::TypeScript);
    let py_code = emit_target(&ir, Target::Python);
    let go_code = emit_target(&ir, Target::Go);
    let java_code = emit_target(&ir, Target::Java);
    let tla_code = emit_target(&ir, Target::Tla);
    let lean_code = emit_target(&ir, Target::Lean);
    let smt_code = emit_target(&ir, Target::Smt);

    assert!(rust_code.contains("CommitAllPrepared"));
    assert!(ts_code.contains("CommitAllPrepared"));
    assert!(py_code.contains("CommitAllPrepared"));
    assert!(go_code.contains("CommitAllPrepared"));
    assert!(java_code.contains("CommitAllPrepared"));
    assert!(tla_code.contains("MODULE batch_commit_v1"));
    assert!(lean_code.contains("theorem"));
    assert!(smt_code.contains("(check-sat)"));

    // 4. Real-runtime compilation check: rustc compiles emitted Rust with zero errors
    if Command::new("rustc").arg("--version").output().is_ok() {
        let rs_path = std::env::temp_dir().join(format!("ilvm_for_rust_{}.rs", std::process::id()));
        let rlib_path =
            std::env::temp_dir().join(format!("libilvm_for_rust_{}.rlib", std::process::id()));
        std::fs::write(&rs_path, &rust_code).unwrap();
        let out = Command::new("rustc")
            .args([
                "--crate-type",
                "lib",
                "--edition",
                "2021",
                rs_path.to_str().unwrap(),
                "-o",
                rlib_path.to_str().unwrap(),
            ])
            .output()
            .expect("run rustc");
        let _ = std::fs::remove_file(&rs_path);
        let _ = std::fs::remove_file(&rlib_path);
        assert!(
            out.status.success(),
            "rustc rejected emitted Rust: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 5. Real-runtime check: node runs emitted TypeScript directly with zero external imports
    if Command::new("node").arg("--version").output().is_ok() {
        let ts_path =
            std::env::temp_dir().join(format!("ilvm_for_ts_{}.mts", std::process::id()));
        let driver = format!(
            "{ts_code}\nlet m = initialMachine();\nm = step(m, {{ kind: 'StartPrepare', r: 'R1' }}).machine;\nm = step(m, {{ kind: 'StartPrepare', r: 'R2' }}).machine;\nm = step(m, {{ kind: 'StartCommitAllPrepared' }}).machine;\nconst st = m.state;\nif (!st.sealed || st.prepared.length !== 0 || !st.committed.includes('R1') || !st.committed.includes('R2') || st.committed.includes('R3')) {{ throw new Error('unexpected state: ' + JSON.stringify(st)); }}\n"
        );
        std::fs::write(&ts_path, &driver).unwrap();
        let out = Command::new("node")
            .args(["--experimental-strip-types", ts_path.to_str().unwrap()])
            .output()
            .expect("run node");
        let _ = std::fs::remove_file(&ts_path);
        assert!(
            out.status.success(),
            "node rejected/failed emitted TS: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // 6. Live Z3 check if `z3` is installed in PATH
    if Command::new("z3").arg("--version").output().is_ok() {
        let tmp = std::env::temp_dir().join(format!("ilvm_for_z3_{}.smt2", std::process::id()));
        std::fs::write(&tmp, &smt_code).unwrap();
        let out = Command::new("z3").arg(&tmp).output().expect("run z3");
        let _ = std::fs::remove_file(&tmp);
        assert!(
            out.status.success(),
            "z3 rejected emitted SMT-LIB2: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn finite_for_catches_real_violation_inside_loop_and_rejects_invalid_domains() {
    // 1. Violation triggered inside a `for` loop must be caught by both legacy & fast BFS
    let buggy = r#"
module buggy_for version 1
type Rm = enum { R1, R2 }
state S {
  a: set<Rm> = {},
  b: set<Rm> = {R2},
}
effects { readonly nop() -> (); }
invariant INV_DISJOINT "a and b disjoint" {
  forall r: Rm : !(a.contains(r) && b.contains(r))
}
flow mark_all() requires true {
  for r in Rm {
    a.insert(r);
  }
  return Ok();
}
"#;
    let ir = compile_source(buggy).expect("compile buggy_for");
    let r_leg = check_module(
        &ir,
        &CheckConfig {
            compact_table: false,
            fast_slot_bfs: false,
            ..CheckConfig::default()
        },
    )
    .expect("legacy");
    let r_fast = check_module(&ir, &CheckConfig::default()).expect("fast");
    assert_eq!(r_leg.violation, r_fast.violation);
    assert_eq!(
        r_fast.violation.as_ref().map(|v| v.invariant_id.as_str()),
        Some("INV_DISJOINT")
    );

    // 2. Non-finite domain (`set<u64>`) must be rejected with `E_FOR_DOMAIN`
    let non_finite = r#"
module bad_dom version 1
state S {
  nums: set<u64> = {},
  cnt: u64 = 0,
}
effects { readonly nop() -> (); }
invariant INV_OK "ok" { cnt >= 0 }
flow bump() requires true {
  for n in nums {
    cnt = cnt + 1;
  }
  return Ok();
}
"#;
    let errs = compile_source(non_finite).expect_err("non-finite set<u64> must fail");
    assert!(
        errs.iter().any(|d| d.code == "E_FOR_DOMAIN"),
        "expected E_FOR_DOMAIN, got: {errs:?}"
    );

    // 3. `@checkpoint perform` inside `for` must be rejected
    let perform_in_for = r#"
module bad_perf version 1
type Rm = enum { R1, R2 }
state S {
  done: set<Rm> = {},
}
effects {
  mutating send(r: Rm) -> () apply { done.insert(r); };
}
invariant INV_OK "ok" { true }
flow broadcast() requires true {
  for r in Rm {
    @cp perform send(r) on {
      Rejected => { return Err("rej"); }
      Ambiguous => { return Err("amb"); }
    };
  }
  return Ok();
}
"#;
    let errs = compile_source(perform_in_for).expect_err("perform inside for must fail");
    assert!(
        errs.iter().any(|d| d.code == "E_PERFORM_IN_APPLY"),
        "expected E_PERFORM_IN_APPLY, got: {errs:?}"
    );
}
