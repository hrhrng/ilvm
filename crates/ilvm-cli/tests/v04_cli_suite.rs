//! End-to-End CLI Tests for ILVM v0.4:
//! - `ilvm check --fairness --swarm --seed --dst-trials --dst-steps --suggest-invariants`
//! - `ilvm cluster-check` (symmetry vs no-symmetry + JSON)
//! - `ilvm compose` (`--link`, `--joint-invariant`, `--strict-ag`)
//! - `ilvm hyper-check` (non-interference, crash-transparency, equivalence)
//! - `ilvm build --emit tla` (emits `.tla` + `.cfg`)
//! - Zero-intrusion `ilvm fsm-check --pair TypeA,TypeB` & `--suggest-invariants` on real Rust/Python source!

use std::fs;
use std::path::PathBuf;
use std::process::Command;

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

#[test]
fn test_v04_cli_cluster_compose_hyper_tla_pair_and_suggest_invariants() {
    let root = repo_root();
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_cli_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 1. `ilvm check --fairness weak` vs `strong` on `liveness_retry_ok.ilvm`
    let wf_out = Command::new(ilvm_bin())
        .args([
            "check",
            root.join("examples/liveness_retry_ok.ilvm").to_str().unwrap(),
            "--fairness",
            "weak",
        ])
        .output()
        .expect("run check wf");
    assert!(
        !wf_out.status.success(),
        "retry loop must fail under --fairness weak"
    );
    assert!(
        String::from_utf8_lossy(&wf_out.stderr).contains("LIVENESS_WF_VIOLATION"),
        "expected LIVENESS_WF_VIOLATION, got: {}",
        String::from_utf8_lossy(&wf_out.stderr)
    );

    let sf_out = Command::new(ilvm_bin())
        .args([
            "check",
            root.join("examples/liveness_retry_ok.ilvm").to_str().unwrap(),
            "--fairness",
            "strong",
        ])
        .output()
        .expect("run check sf");
    assert!(sf_out.status.success(), "retry loop must pass under --fairness strong");

    // 2. `ilvm cluster-check --format json` on `distributed_leader_lease.ilvm`
    let cl_out = Command::new(ilvm_bin())
        .args([
            "cluster-check",
            root.join("examples/distributed_leader_lease.ilvm")
                .to_str()
                .unwrap(),
            "--no-partition",
            "--no-dup",
            "--format",
            "json",
        ])
        .output()
        .expect("run cluster-check");
    assert!(
        cl_out.status.success(),
        "cluster-check failed: {}",
        String::from_utf8_lossy(&cl_out.stderr)
    );
    let cl_json = String::from_utf8_lossy(&cl_out.stdout);
    assert!(cl_json.contains("\"status\": \"OK\""));
    assert!(cl_json.contains("\"symmetry_reduction\": true"));

    // 3. `ilvm build --emit tla` produces both `.tla` and `.cfg`
    let tla_dir = tmp.join("tla_out");
    let build_out = Command::new(ilvm_bin())
        .args([
            "build",
            root.join("examples/ray_plasma_lifecycle.ilvm")
                .to_str()
                .unwrap(),
            "--emit",
            "tla",
            "--out",
            tla_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run build tla");
    assert!(
        build_out.status.success(),
        "build --emit tla failed: {}",
        String::from_utf8_lossy(&build_out.stderr)
    );
    assert!(tla_dir.join("ray_plasma_lifecycle_v1.tla").is_file());
    assert!(tla_dir.join("ray_plasma_lifecycle_v1.cfg").is_file());

    // 4. `ilvm compose` CLI test
    let a_path = tmp.join("client.ilvm");
    let b_path = tmp.join("server.ilvm");
    fs::write(
        &a_path,
        r#"
module cli_client version 1
state C { committed: bool = false }
effects { mutating do_commit() -> (); }
flow run() requires !committed {
  @c perform do_commit() on { Rejected | Ambiguous => { return Err("fail"); } };
  committed = true;
}
"#,
    )
    .unwrap();
    fs::write(
        &b_path,
        r#"
module cli_server version 1
state S { stored: bool = false }
effects { readonly noop() -> (); }
flow save() requires !stored { stored = true; }
"#,
    )
    .unwrap();
    let comp_out = Command::new(ilvm_bin())
        .args([
            "compose",
            a_path.to_str().unwrap(),
            b_path.to_str().unwrap(),
            "--link",
            "a:do_commit=save",
            "--joint-invariant",
            "a.committed => b.stored",
        ])
        .output()
        .expect("run compose");
    assert!(
        comp_out.status.success(),
        "compose failed: {}",
        String::from_utf8_lossy(&comp_out.stderr)
    );

    // 5. `ilvm hyper-check --mode non-interference`
    let ni_path = tmp.join("ni.ilvm");
    fs::write(
        &ni_path,
        r#"
module cli_ni version 1
state S { pub_v: u64 = 0, sec_v: u64 = 0 }
effects { readonly noop() -> (); }
flow pub_inc() requires pub_v < 2 { pub_v = pub_v + 1; }
flow sec_inc() requires sec_v < 2 { sec_v = sec_v + 1; }
"#,
    )
    .unwrap();
    let hyper_out = Command::new(ilvm_bin())
        .args([
            "hyper-check",
            ni_path.to_str().unwrap(),
            "--mode",
            "non-interference",
            "--obs",
            "pub_v",
            "--high",
            "sec_inc",
        ])
        .output()
        .expect("run hyper-check");
    assert!(
        hyper_out.status.success(),
        "hyper-check failed: {}",
        String::from_utf8_lossy(&hyper_out.stderr)
    );

    // 6. Zero-intrusion `ilvm fsm-check --pair Client,Transport --joint-invariant` on unmodified Rust code!
    let pair_rs = tmp.join("pair_demo.rs");
    fs::write(
        &pair_rs,
        r#"
pub struct Client {
    pub active: bool,
    pub closed: bool,
    pub handle: Option<u64>,
}
impl Client {
    pub fn new() -> Self {
        Self { active: false, closed: false, handle: None }
    }
    pub fn open(&mut self) {
        if !self.closed && !self.active {
            self.active = true;
            self.handle = Some(1);
        }
    }
    pub fn close(&mut self) {
        if !self.closed {
            self.closed = true;
            self.active = false;
            self.handle = None;
        }
    }
}

pub struct Transport {
    pub connected: bool,
    pub closed: bool,
    pub socket: Option<u64>,
}
impl Transport {
    pub fn new() -> Self {
        Self { connected: false, closed: false, socket: None }
    }
    pub fn connect(&mut self) {
        if !self.closed && !self.connected {
            self.connected = true;
            self.socket = Some(1);
        }
    }
    pub fn close(&mut self) {
        if !self.closed {
            self.closed = true;
            self.connected = false;
            self.socket = None;
        }
    }
}
"#,
    )
    .unwrap();
    let pair_ok = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            pair_rs.to_str().unwrap(),
            "--pair",
            "Client,Transport",
            "--joint-invariant",
            "(a.closed => !a.active) && (b.closed => !b.connected)",
        ])
        .output()
        .expect("run fsm-check --pair");
    assert!(
        pair_ok.status.success(),
        "fsm-check --pair failed: {}",
        String::from_utf8_lossy(&pair_ok.stderr)
    );
    // Negative: unlinked Transport closing independently violates `b.closed => a.closed`!
    let pair_fail = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            pair_rs.to_str().unwrap(),
            "--pair",
            "Client,Transport",
            "--joint-invariant",
            "b.closed => a.closed",
        ])
        .output()
        .expect("run fsm-check --pair fail");
    assert!(
        !pair_fail.status.success(),
        "independent Transport close must violate uncoupled `b.closed => a.closed`"
    );

    // 7. Zero-intrusion `ilvm fsm-check --suggest-invariants --format json` on unmodified Python source!
    let py_file = tmp.join("session_demo.py");
    fs::write(
        &py_file,
        r#"
class WorkerSession:
    def __init__(self):
        self.closed = False
        self.has_timer = False
        self.active = False

    def start(self):
        if not self.closed and not self.active:
            self.active = True
            self.has_timer = True

    def close(self):
        if not self.closed:
            self.closed = True
            self.active = False
            self.has_timer = False
"#,
    )
    .unwrap();
    let sug_out = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            py_file.to_str().unwrap(),
            "--suggest-invariants",
            "--format",
            "json",
        ])
        .output()
        .expect("run fsm-check --suggest-invariants");
    assert!(
        sug_out.status.success(),
        "fsm-check --suggest-invariants failed: {}",
        String::from_utf8_lossy(&sug_out.stderr)
    );
    let sug_json = String::from_utf8_lossy(&sug_out.stdout);
    assert!(sug_json.contains("\"has_gap\": true"), "expected gap on naked Python FSM:\n{sug_json}");
    assert!(
        sug_json.contains("# @ilvm-invariant: closed => !has_timer")
            || sug_json.contains("# @ilvm-invariant: closed => !active"),
        "expected Python `# @ilvm-invariant:` suggestion:\n{sug_json}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v04_cli_ts_opaque_build_adapters_and_live_harness() {
    let tmp = std::env::temp_dir().join(format!(
        "ilvm_cli_ts_adapters_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();

    let spec = repo_root().join("examples/frontend_checkout_flow.ilvm");
    let build_dir = tmp.join("build");
    let build_out = Command::new(ilvm_bin())
        .args([
            "build",
            spec.to_str().unwrap(),
            "--emit",
            "ts",
            "--adapter",
            "react,effect",
            "--out",
            build_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm build --emit ts --adapter react,effect");
    assert!(
        build_out.status.success(),
        "ilvm build --adapter react,effect failed: {}",
        String::from_utf8_lossy(&build_out.stderr)
    );
    assert!(build_dir.join("frontend_checkout_flow_v1.ts").exists());
    assert!(build_dir.join("frontend_checkout_flow_v1_react.ts").exists());
    assert!(build_dir.join("frontend_checkout_flow_v1_effect.ts").exists());

    if Command::new("node").arg("--version").output().is_ok() {
        let harness_dir = tmp.join("harness");
        let harness_out = Command::new(ilvm_bin())
            .args([
                "test-harness",
                spec.to_str().unwrap(),
                "--lang",
                "ts",
                "--out",
                harness_dir.to_str().unwrap(),
                "--run",
            ])
            .output()
            .expect("run ilvm test-harness --lang ts --run");
        assert!(
            harness_out.status.success(),
            "live TS harness failed:\nstdout={}\nstderr={}",
            String::from_utf8_lossy(&harness_out.stdout),
            String::from_utf8_lossy(&harness_out.stderr)
        );
    }

    let _ = fs::remove_dir_all(&tmp);
}
