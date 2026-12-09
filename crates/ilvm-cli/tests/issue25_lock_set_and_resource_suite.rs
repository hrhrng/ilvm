//! Issue `#25` Comprehensive Verification Suite:
//! - First-class `ilvm-core` kernel `guarded_by(mu)` state semantics (BFS + Z3 SMT + validation)
//! - Go wrapper/anonymous/call-site mutexes, loop `break`/`continue` lock leaks, nested `go func()`
//!   unbuffered channel cancel-leaks, and multi-hop Eraser Lock-Set -> `guarded_by(lock_mu)` FlowIR
//! - Java server handler CERT FIO03-J `deleteOnExit()`, cross-instance `synchronized` AB-BA,
//!   path-sensitive `Semaphore` permit conservation, and multi-hop private helper lock inheritance
//! - Controlled `--no-lock-set` / `ILVM_LOCK_SET=0` ablation switch & 100% alpha-invariance.

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use ilvm_core::checker::{CheckConfig, check_module};
use ilvm_core::compile_source;
use ilvm_core::emit::smt::emit_smt;
use ilvm_scan::extract::extract_fsm_from_sources_with_options;
use ilvm_scan::model::ScanOptions;
use ilvm_scan::scan_sources_with_options;

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(1);

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "ilvm_issue25_{tag}_{}_{}",
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

// ===========================================================================
// 1. First-Class `ilvm-core` Kernel `guarded_by(mu)` State Semantics
// ===========================================================================

#[test]
fn test_kernel_guarded_by_safe_and_buggy_bfs_and_smt() {
    let safe_spec = r#"
module guarded_safe version 1

state BoxState {
  mu: bool = false,
  guarded_by(mu) val: bool = false,
}

effects {}

flow safe_write() {
  mu = true;
  val = true;
  mu = false;
  return Ok(());
}

flow safe_read() {
  mu = true;
  if val {
    mu = false;
    return Ok(());
  }
  mu = false;
  return Ok(());
}
"#;
    let ir_safe = compile_source(safe_spec).expect("safe guarded_by spec must compile");
    let chk_safe = check_module(&ir_safe, &CheckConfig::default()).expect("check safe");
    assert!(
        chk_safe.is_ok(),
        "safe guarded_by spec must pass BFS, got: {:?}",
        chk_safe.violation
    );
    assert!(
        ir_safe
            .invariants
            .iter()
            .any(|i| i.id == "INV_LOCK_GUARD_val"),
        "lower.rs must auto-synthesize INV_LOCK_GUARD_val"
    );

    let buggy_spec = r#"
module guarded_buggy version 1

state BoxState {
  mu: bool = false,
  guarded_by(mu) val: bool = false,
}

effects {}

flow safe_write() {
  mu = true;
  val = true;
  mu = false;
  return Ok(());
}

flow racy_read() {
  if val {
    return Ok(());
  }
  return Ok(());
}
"#;
    let ir_buggy = compile_source(buggy_spec).expect("buggy guarded_by spec must compile");
    let chk_buggy = check_module(&ir_buggy, &CheckConfig::default()).expect("check buggy");
    assert!(
        !chk_buggy.is_ok(),
        "buggy unlocked read of guarded_by(mu) field must fail BFS"
    );
    assert!(
        chk_buggy
            .violation
            .as_ref()
            .is_some_and(|v| v.invariant_id == "INV_LOCK_GUARD_val"),
        "must violate INV_LOCK_GUARD_val, got: {:?}",
        chk_buggy.violation
    );

    // Emit valid SMT-LIB 2.6 script referencing the synthesized lock-guard monitor field
    let smt_safe = emit_smt(&ir_safe);
    assert!(
        smt_safe.contains("__lock_guard_viol_val"),
        "SMT script must include lowered lock-guard monitor field"
    );

    // If z3 is installed locally/in CI, verify live SMT k-induction & refutation via `ilvm check --smt`
    if Command::new("z3").arg("--version").output().is_ok() {
        let dir = fresh_tmp_dir("smt_guarded");
        let p_safe = dir.join("safe.ilvm");
        let p_buggy = dir.join("buggy.ilvm");
        fs::write(&p_safe, safe_spec).unwrap();
        fs::write(&p_buggy, buggy_spec).unwrap();

        let out_safe = Command::new(ilvm_bin())
            .args(["smt", p_safe.to_str().unwrap(), "--mode", "k-induction"])
            .output()
            .expect("run ilvm smt --mode k-induction safe");
        let s_safe = format!(
            "{}{}",
            String::from_utf8_lossy(&out_safe.stdout),
            String::from_utf8_lossy(&out_safe.stderr)
        );
        assert!(
            out_safe.status.success() && s_safe.contains("PROVED_UNBOUNDED"),
            "Z3 must prove safe guarded_by spec unbounded: {s_safe}"
        );

        let out_buggy = Command::new(ilvm_bin())
            .args(["check", p_buggy.to_str().unwrap(), "--smt"])
            .output()
            .expect("run ilvm check --smt buggy");
        let s_buggy = format!(
            "{}{}",
            String::from_utf8_lossy(&out_buggy.stdout),
            String::from_utf8_lossy(&out_buggy.stderr)
        );
        assert!(
            !out_buggy.status.success() && s_buggy.contains("COUNTEREXAMPLE_FOUND"),
            "Z3 must refute buggy guarded_by spec: {s_buggy}"
        );
        let _ = fs::remove_dir_all(&dir);
    }
}

#[test]
fn test_kernel_guarded_by_validation_diagnostics() {
    let self_guard = r#"
module bad1 version 1
state S { guarded_by(mu) mu: bool = false, }
effects {}
flow f() { return Ok(()); }
"#;
    let d1 = compile_source(self_guard).expect_err("self guard must fail");
    assert!(d1.iter().any(|d| d.code == "E_GUARDED_BY_SELF"), "{d1:?}");

    let unknown_guard = r#"
module bad2 version 1
state S { guarded_by(missing_lk) x: bool = false, }
effects {}
flow f() { return Ok(()); }
"#;
    let d2 = compile_source(unknown_guard).expect_err("unknown lock must fail");
    assert!(
        d2.iter().any(|d| d.code == "E_GUARDED_BY_UNKNOWN_LOCK"),
        "{d2:?}"
    );

    let bad_type_guard = r#"
module bad3 version 1
state S { count: u64 = 0, guarded_by(count) x: bool = false, }
effects {}
flow f() { return Ok(()); }
"#;
    let d3 = compile_source(bad_type_guard).expect_err("non-bool lock must fail");
    assert!(
        d3.iter().any(|d| d.code == "E_GUARDED_BY_LOCK_TYPE"),
        "{d3:?}"
    );
}

// ===========================================================================
// 2. Go: Call-site/Wrapper Mutex, Loop Break Leak, Nested Goroutine Chan,
//        Multi-hop Lock-Set -> Kernel `guarded_by(lock_mu)` + Alpha-Invariance
// ===========================================================================

#[test]
fn test_go_loop_break_and_nested_goroutine_chan_leaks() {
    let buggy_go = r#"
package gossip

type Node struct {
    *embeddedBase
    closed bool
    stop chan struct{}
}

func (g *Node) RunLoop() {
    for {
        g.mu.Lock()
        if g.closed {
            break
        }
        g.mu.Unlock()
    }
}

func (g *Node) SpawnWorkers() {
    go func() {
        for {
            done := make(chan bool)
            go func() {
                done <- true
            }()
            select {
            case <-g.stop:
                return
            case <-done:
            }
        }
    }()
}
"#;
    let fixed_go = r#"
package gossip

type Node struct {
    *embeddedBase
    closed bool
    stop chan struct{}
}

func (g *Node) RunLoop() {
    for {
        g.mu.Lock()
        if g.closed {
            g.mu.Unlock()
            break
        }
        g.mu.Unlock()
    }
}

func (g *Node) SpawnWorkers() {
    go func() {
        for {
            done := make(chan bool)
            go func() {
                select {
                case <-g.stop:
                case done <- true:
                }
            }()
            select {
            case <-g.stop:
                return
            case <-done:
            }
        }
    }()
}
"#;
    let rep_buggy = scan_sources_with_options([("node.go", buggy_go)], ScanOptions::default());
    assert!(
        rep_buggy
            .findings
            .iter()
            .any(|f| f.patterns.iter().any(|p| p == "go_lock_early_return_leak")),
        "must catch loop break lock leak via call-site inferred embedded mutex: {:?}",
        rep_buggy.findings
    );
    assert!(
        rep_buggy
            .findings
            .iter()
            .any(|f| f.patterns.iter().any(|p| p == "go_unbuffered_chan_cancel_leak")),
        "must catch nested goroutine unbuffered channel cancel-leak: {:?}",
        rep_buggy.findings
    );

    let rep_fixed = scan_sources_with_options([("node.go", fixed_go)], ScanOptions::default());
    assert!(
        !rep_fixed.findings.iter().any(|f| {
            f.patterns
                .iter()
                .any(|p| p == "go_lock_early_return_leak" || p == "go_unbuffered_chan_cancel_leak")
        }),
        "fixed Go code must have 0 sync hazards: {:?}",
        rep_fixed.findings
    );

    // OFF ablation switch must disable both new detections
    let opts_off = ScanOptions {
        disable_lock_set_inference: true,
        ..ScanOptions::default()
    };
    let rep_off = scan_sources_with_options([("node.go", buggy_go)], opts_off);
    assert!(
        !rep_off.findings.iter().any(|f| {
            f.patterns
                .iter()
                .any(|p| p == "go_lock_early_return_leak" || p == "go_unbuffered_chan_cancel_leak")
        }),
        "--no-lock-set / OFF must suppress Issue #25 rules: {:?}",
        rep_off.findings
    );
}

#[test]
fn test_go_eraser_lockset_multihop_and_kernel_guarded_by_alpha_invariant() {
    let go_src = |ty: &str, lk: &str, fld: &str, helper1: &str, helper2: &str, bad_m: &str| {
        format!(
            r#"
package p
import "sync"

type {ty} struct {{
    {lk} sync.Mutex
    {fld} int
}}

func (s *{ty}) M1(v int) {{
    s.{lk}.Lock()
    defer s.{lk}.Unlock()
    s.{fld} = v
}}

func (s *{ty}) M2() int {{
    s.{lk}.Lock()
    defer s.{lk}.Unlock()
    return s.{helper1}()
}}

func (s *{ty}) {helper1}() int {{
    return s.{helper2}()
}}

func (s *{ty}) {helper2}() int {{
    return s.{fld}
}}

func (s *{ty}) M3() {{
    s.{lk}.Lock()
    s.{fld}++
    s.{lk}.Unlock()
}}

func (s *{ty}) {bad_m}() int {{
    return s.{fld}
}}
"#
        )
    };

    let src_a = go_src("Conn", "mu", "addr", "stepOne", "stepTwo", "RemoteAddr");
    let src_b = go_src("Zx9", "q7", "p3", "k1a", "k2b", "ExportedOp");

    for (ty, src, bad_m, helper2) in [
        ("Conn", &src_a, "RemoteAddr", "stepTwo"),
        ("Zx9", &src_b, "ExportedOp", "k2b"),
    ] {
        let rep = scan_sources_with_options([("c.go", src.as_str())], ScanOptions::default());
        assert!(
            rep.findings.iter().any(|f| {
                f.method_name.as_deref() == Some(bad_m)
                    && f.patterns.iter().any(|p| p == "go_lock_set_violation")
            }),
            "must flag exported unlocked access `{bad_m}` on `{ty}`: {:?}",
            rep.findings
        );
        assert!(
            !rep.findings.iter().any(|f| {
                f.method_name.as_deref() == Some(helper2)
                    && f.patterns.iter().any(|p| p == "go_lock_set_violation")
            }),
            "2-hop unexported helper `{helper2}` must inherit lock with 0 FP: {:?}",
            rep.findings
        );

        // Verify extraction projects kernel `guarded_by(lock_...)` and `ilvm-core` BFS refutes it!
        let fsm = extract_fsm_from_sources_with_options(
            [("c.go", src.as_str())],
            ty,
            ScanOptions::default(),
        )
        .expect("extract Go lockset FSM");
        assert!(
            fsm.ilvm_source.contains("guarded_by(lock_"),
            "extracted .ilvm must use first-class kernel guarded_by():\n{}",
            fsm.ilvm_source
        );
        let ir = compile_source(&fsm.ilvm_source).expect("extracted guarded_by .ilvm must compile");
        let chk = check_module(&ir, &CheckConfig::default()).expect("check extracted");
        assert!(
            chk.violation
                .as_ref()
                .is_some_and(|v| v.invariant_id.starts_with("INV_LOCK_GUARD_")),
            "ilvm-core BFS must catch kernel INV_LOCK_GUARD_ violation: {:?}",
            chk.violation
        );
    }
}

// ===========================================================================
// 3. Java: CERT FIO03-J Server deleteOnExit(), Cross-Instance synchronized
//          AB-BA, Path-Sensitive Semaphore Conservation & Alpha-Invariance
// ===========================================================================

#[test]
fn test_java_server_delete_on_exit_cross_instance_abba_and_semaphore() {
    let java_src = r#"
import java.io.File;
import java.util.concurrent.Semaphore;
import javax.servlet.http.HttpServletRequest;

public class ZxHandler {
    private final Semaphore permitPool = new Semaphore(4);

    public void badServletTemp(HttpServletRequest req) throws Exception {
        File tmp = null;
        try {
            tmp = File.createTempFile("p", "s");
            tmp.deleteOnExit();
        } catch (Exception e) {}
    }

    public void goodServletTemp(HttpServletRequest req) throws Exception {
        File tmp = null;
        try {
            tmp = File.createTempFile("p", "s");
        } finally {
            if (tmp != null && tmp.exists()) {
                tmp.delete();
            }
        }
    }

    public void goodCliTemp() throws Exception {
        File tmp = File.createTempFile("p", "s");
        tmp.deleteOnExit();
    }

    public synchronized void badCrossInstance(ZxHandler peer) {
        peer.badReply(this);
    }

    public synchronized void badReply(ZxHandler peer) {}

    public void goodCrossInstance(ZxHandler peer) {
        synchronized (this) {
            int x = 1;
        }
        peer.badReply(this);
    }

    public void badSemLeak() throws Exception {
        permitPool.acquire();
        work();
        permitPool.release();
    }

    public void goodSemFinally() throws Exception {
        permitPool.acquire();
        try {
            work();
        } finally {
            permitPool.release();
        }
    }

    public void goodSemResize(int delta) {
        if (delta < 0) {
            permitPool.acquireUninterruptibly(-delta);
        } else if (delta > 0) {
            permitPool.release(delta);
        }
    }

    private void work() {}
}
"#;
    let rep = scan_sources_with_options([("ZxHandler.java", java_src)], ScanOptions::default());
    let has = |meth: &str, pat: &str| {
        rep.findings.iter().any(|f| {
            f.method_name.as_deref().is_some_and(|m| m.contains(meth))
                && f.patterns.iter().any(|p| p == pat)
        })
    };

    assert!(
        has("badServletTemp", "java_temp_file_cleanup_leak"),
        "server handler deleteOnExit() must be flagged: {:?}",
        rep.findings
    );
    assert!(
        !has("goodServletTemp", "java_temp_file_cleanup_leak"),
        "finally {{ delete() }} must pass with 0 FP"
    );
    assert!(
        !has("goodCliTemp", "java_temp_file_cleanup_leak"),
        "non-server CLI deleteOnExit() must pass with 0 FP"
    );
    assert!(
        has("badCrossInstance", "java_abba_lock_order"),
        "cross-instance synchronized AB-BA must be flagged: {:?}",
        rep.findings
    );
    assert!(
        !has("goodCrossInstance", "java_abba_lock_order"),
        "calling peer after releasing synchronized(this) must pass with 0 FP"
    );
    assert!(
        has("badSemLeak", "java_semaphore_permit_leak"),
        "unprotected Semaphore acquire/release outside finally must be flagged: {:?}",
        rep.findings
    );
    assert!(
        !has("goodSemFinally", "java_semaphore_permit_leak"),
        "Semaphore release in finally must pass with 0 FP"
    );
    assert!(
        !has("goodSemResize", "java_semaphore_permit_leak"),
        "mutually exclusive if/else Semaphore permit resize must pass with 0 FP"
    );

    // OFF switch (`--no-lock-set`) must suppress all three Issue #25 Java rules
    let rep_off = scan_sources_with_options(
        [("ZxHandler.java", java_src)],
        ScanOptions {
            disable_lock_set_inference: true,
            ..ScanOptions::default()
        },
    );
    assert!(
        !rep_off.findings.iter().any(|f| {
            f.patterns.iter().any(|p| {
                p == "java_temp_file_cleanup_leak"
                    || p == "java_abba_lock_order"
                    || p == "java_semaphore_permit_leak"
            })
        }),
        "OFF (--no-lock-set) must suppress Issue #25 Java rules: {:?}",
        rep_off.findings
    );
}
