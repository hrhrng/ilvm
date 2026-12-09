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

fn make_tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ilvm_v05_e2e_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

#[test]
fn test_v05_cli_red_team_anti_weakening_anti_gaming_and_seam_card() {
    let bin = ilvm_bin();
    let tmp = make_tmp_dir("red_team");

    // Clean baseline with explicit `@ilvm-invariant` + external fallible I/O call
    let base_rs = tmp.join("base_worker.rs");
    let base_code = r#"
use std::collections::VecDeque;

// @ilvm-invariant INV_CLOSED_CLEAN: closed => !has_job && !queue_nonempty
pub struct Worker {
    pub closed: bool,
    pub job: Option<u64>,
    pub queue: VecDeque<u64>,
}

impl Worker {
    pub fn new() -> Self {
        Self { closed: false, job: None, queue: VecDeque::new() }
    }
    pub fn start(&mut self) -> Result<(), &'static str> {
        if self.closed {
            return Err("closed");
        }
        external_io()?;
        self.job = Some(1);
        self.queue.push_back(1);
        Ok(())
    }
    pub fn close(&mut self) {
        self.closed = true;
        self.job = None;
        self.queue.clear();
    }
}

fn external_io() -> Result<(), &'static str> { Ok(()) }
"#;
    fs::write(&base_rs, base_code).unwrap();

    // 1. Red-Team Gaming #1: AI agent weakens `@ilvm-invariant` (`!has_job && !queue_nonempty` -> `!has_job`)
    let weak_rs = tmp.join("weak_worker.rs");
    let weak_code = base_code.replace(
        "closed => !has_job && !queue_nonempty",
        "closed => !has_job",
    );
    fs::write(&weak_rs, &weak_code).unwrap();

    let out_weak = Command::new(bin)
        .args([
            "diff",
            weak_rs.to_str().unwrap(),
            "--base",
            base_rs.to_str().unwrap(),
            "--type",
            "Worker",
            "--format",
            "json",
        ])
        .output()
        .expect("run ilvm diff on weakened invariant");
    let weak_stdout = String::from_utf8_lossy(&out_weak.stdout);
    assert!(
        !out_weak.status.success()
            && weak_stdout.contains("CONTRACT_WEAKENED")
            && weak_stdout.contains("\"blocking_guard_regressions\": true"),
        "weakening @ilvm-invariant must block CI with CONTRACT_WEAKENED!\nstdout:\n{weak_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_weak.stderr)
    );

    // 2. Red-Team Gaming #2: AI agent drops external I/O checkpoint (`external_io()?`) — hardcoded stub shortcut!
    let stub_rs = tmp.join("stub_worker.rs");
    let stub_code = base_code.replace("external_io()?;", "// hardcoded stub");
    fs::write(&stub_rs, &stub_code).unwrap();

    let out_stub = Command::new(bin)
        .args([
            "diff",
            stub_rs.to_str().unwrap(),
            "--base",
            base_rs.to_str().unwrap(),
            "--type",
            "Worker",
            "--format",
            "seam",
        ])
        .output()
        .expect("run ilvm diff --format seam on dropped effect");
    let stub_stdout = String::from_utf8_lossy(&out_stub.stdout);
    assert!(
        !out_stub.status.success()
            && stub_stdout.contains("ILVM Seam Review Card")
            && stub_stdout.contains("EFFECT_CHECKPOINT_DROPPED")
            && stub_stdout.contains("```mermaid"),
        "dropping external effect checkpoint must fail with Seam Review Card!\nstdout:\n{stub_stdout}"
    );

    // 3. Red-Team Gaming #3: `EXACT -> SYMBOLIC` precision loss must be BLOCKED (never FIXED!)
    let exact_bug_rs = tmp.join("exact_bug.rs");
    let exact_bug_code = r#"
// @ilvm-invariant INV_NO_LEAK: closed => !has_job
pub struct Session {
    pub closed: bool,
    pub job: Option<u64>,
}
impl Session {
    pub fn open(&mut self) {
        self.job = Some(1);
    }
    pub fn close(&mut self) {
        self.closed = true;
    }
}
"#;
    let symbolic_hide_rs = tmp.join("symbolic_hide.rs");
    let symbolic_hide_code = r#"
// @ilvm-invariant INV_NO_LEAK: closed => !has_job
pub struct Session {
    pub closed: bool,
    pub job: Option<u64>,
}
impl Session {
    pub fn open(&mut self) {
        if opaque_gate() {
            self.job = Some(1);
        }
    }
    pub fn close(&mut self) {
        self.closed = true;
    }
}
fn opaque_gate() -> bool { true }
"#;
    fs::write(&exact_bug_rs, exact_bug_code).unwrap();
    fs::write(&symbolic_hide_rs, symbolic_hide_code).unwrap();

    let out_sym = Command::new(bin)
        .args([
            "diff",
            symbolic_hide_rs.to_str().unwrap(),
            "--base",
            exact_bug_rs.to_str().unwrap(),
            "--type",
            "Session",
        ])
        .output()
        .expect("run ilvm diff on EXACT->SYMBOLIC evasion");
    let sym_stdout = String::from_utf8_lossy(&out_sym.stdout);
    assert!(
        !out_sym.status.success()
            && sym_stdout.contains("EXACT_TO_SYMBOLIC_PRECISION_LOSS")
            && !sym_stdout.contains("[DIFF-FIXED]"),
        "EXACT -> SYMBOLIC precision downgrade must NEVER be rewarded as FIXED!\nstdout:\n{sym_stdout}"
    );

    // 4. Audited exemption in compiled `ledger.ilvm` unblocks explicitly exempted fingerprint
    let exempt_ledger = tmp.join("exempt.ilvm");
    fs::write(
        &exempt_ledger,
        r#"
ledger pr_exemptions version 1
obligation INV-DUMMY-1 {
  category: Safety,
  description: "Self-hosted spec",
  spec: "spec/cegar_verifier.ilvm",
  anti_vacuity: "test_self_hosted",
}
exempt "fp:Worker::CONTRACT_WEAKENED::INV_CLOSED_CLEAN" {
  owner: "tech-lead",
  reason: "Intentional contract migration reviewed in PR #42",
  tracking: "PR-42",
}
"#,
    )
    .unwrap();
    let out_exempt = Command::new(bin)
        .args([
            "diff",
            weak_rs.to_str().unwrap(),
            "--base",
            base_rs.to_str().unwrap(),
            "--type",
            "Worker",
            "--ledger",
            exempt_ledger.to_str().unwrap(),
        ])
        .output()
        .expect("run ilvm diff with audited exemption");
    let ex_stdout = String::from_utf8_lossy(&out_exempt.stdout);
    assert!(
        out_exempt.status.success() && ex_stdout.contains("EXEMPTED"),
        "audited exemption in compiled ledger must unblock matching fingerprint!\nstdout:\n{ex_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_exempt.stderr)
    );

    // 5. Bidirectional Non-Vacuous `--verify-repro` on real fix (`base` reproduces CONFIRMED_REAL_BUG, `head` passes)
    let fixed_session_rs = tmp.join("fixed_session.rs");
    fs::write(
        &fixed_session_rs,
        r#"
pub struct JobHandle(u32);
pub struct Session {
    pub closed: bool,
    pub handle: Option<JobHandle>,
}
impl Session {
    pub fn new() -> Self { Self { closed: false, handle: None } }
    pub fn open(&mut self) {
        if self.closed { return; }
        self.handle = Some(JobHandle(1));
    }
    pub fn close(&mut self) {
        self.closed = true;
        self.handle = None;
    }
}
"#,
    )
    .unwrap();
    let buggy_session_ctor_rs = tmp.join("buggy_session_ctor.rs");
    fs::write(
        &buggy_session_ctor_rs,
        r#"
pub struct JobHandle(u32);
pub struct Session {
    pub closed: bool,
    pub handle: Option<JobHandle>,
}
impl Session {
    pub fn new() -> Self { Self { closed: false, handle: None } }
    pub fn open(&mut self) {
        if self.closed { return; }
        self.handle = Some(JobHandle(1));
    }
    pub fn close(&mut self) {
        self.closed = true;
    }
}
"#,
    )
    .unwrap();

    let out_bidir = Command::new(bin)
        .args([
            "diff",
            fixed_session_rs.to_str().unwrap(),
            "--base",
            buggy_session_ctor_rs.to_str().unwrap(),
            "--type",
            "Session",
            "--verify-repro",
        ])
        .output()
        .expect("run bidirectional --verify-repro");
    let bidir_stdout = String::from_utf8_lossy(&out_bidir.stdout);
    assert!(
        out_bidir.status.success() && bidir_stdout.contains("[DIFF-FIXED]"),
        "legitimate fix with live bidirectional --verify-repro must pass!\nstdout:\n{bidir_stdout}\nstderr:\n{}",
        String::from_utf8_lossy(&out_bidir.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v05_cli_same_and_cross_language_parity_and_live_dual_run() {
    let bin = ilvm_bin();
    let tmp = make_tmp_dir("parity");

    // 1. Same-language Rust <-> Rust live `--emit-parity-replay` (catches silent data-plane return diff!)
    let rs_old = tmp.join("old_fmt.rs");
    let rs_new_ok = tmp.join("new_fmt_ok.rs");
    let rs_new_bug = tmp.join("new_fmt_bug.rs");

    let rs_old_code = r#"
pub struct Formatter {
    pub active: bool,
    pub closed: bool,
}
impl Formatter {
    pub fn new() -> Self { Self { active: false, closed: false } }
    pub fn activate(&mut self) -> &'static str {
        if self.closed { return "closed"; }
        self.active = true;
        "\\u1f600"
    }
    pub fn close(&mut self) -> &'static str {
        self.closed = true;
        self.active = false;
        "ok"
    }
}
"#;
    let rs_new_bug_code = rs_old_code.replace("\"\\\\u1f600\"", "\"😀\"");
    fs::write(&rs_old, rs_old_code).unwrap();
    fs::write(&rs_new_ok, rs_old_code).unwrap();
    fs::write(&rs_new_bug, &rs_new_bug_code).unwrap();

    // Control-plane bisimulation passes on identical FSMs, AND emits live same-language Rust parity harness!
    let replay_ok_dir = tmp.join("replay_ok");
    let out_par_ok = Command::new(bin)
        .args([
            "diff",
            &format!("{}:Formatter", rs_old.display()),
            &format!("{}:Formatter", rs_new_ok.display()),
            "--mode",
            "bisim",
            "--emit-parity-replay",
            replay_ok_dir.to_str().unwrap(),
        ])
        .output()
        .expect("run same-language parity ok");
    assert!(
        out_par_ok.status.success(),
        "identical Rust twins must pass bisim!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_par_ok.stdout),
        String::from_utf8_lossy(&out_par_ok.stderr)
    );

    // Compile & execute emitted same-language Rust harness on equivalent pair -> EQUIVALENT!
    let harness_ok = replay_ok_dir.join("parity_formatter_vs_formatter.rs");
    let bin_ok = replay_ok_dir.join("parity_ok_bin");
    let c_ok = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            harness_ok.to_str().unwrap(),
            "-o",
            bin_ok.to_str().unwrap(),
        ])
        .output()
        .expect("compile parity_ok_bin");
    assert!(
        c_ok.status.success(),
        "emitted Rust parity harness must compile: {}",
        String::from_utf8_lossy(&c_ok.stderr)
    );
    let r_ok = Command::new(&bin_ok).output().expect("run parity_ok_bin");
    assert!(
        r_ok.status.success()
            && String::from_utf8_lossy(&r_ok.stdout).contains("ILVM_PARITY_VERDICT: EQUIVALENT"),
        "equivalent pair must output EQUIVALENT: {}",
        String::from_utf8_lossy(&r_ok.stdout)
    );

    // Emit & run same-language Rust harness on silent data-plane emoji escaping bug -> DIVERGED!
    let replay_bug_dir = tmp.join("replay_bug");
    let _ = Command::new(bin)
        .args([
            "diff",
            &format!("{}:Formatter", rs_old.display()),
            &format!("{}:Formatter", rs_new_bug.display()),
            "--mode",
            "bisim",
            "--emit-parity-replay",
            replay_bug_dir.to_str().unwrap(),
        ])
        .output()
        .expect("emit buggy parity harness");
    let harness_bug = replay_bug_dir.join("parity_formatter_vs_formatter.rs");
    let bin_bug = replay_bug_dir.join("parity_bug_bin");
    let c_bug = Command::new("rustc")
        .args([
            "--edition",
            "2021",
            harness_bug.to_str().unwrap(),
            "-o",
            bin_bug.to_str().unwrap(),
        ])
        .output()
        .expect("compile parity_bug_bin");
    assert!(c_bug.status.success());
    let r_bug = Command::new(&bin_bug).output().expect("run parity_bug_bin");
    assert!(
        !r_bug.status.success()
            && String::from_utf8_lossy(&r_bug.stdout).contains("ILVM_PARITY_VERDICT: DIVERGED"),
        "concrete dual-run must catch silent data-plane return-value bug!\nstdout:\n{}",
        String::from_utf8_lossy(&r_bug.stdout)
    );

    // 2. Cross-Language Parallel-Ship Parity: Python <-> Rust!
    let py_old = tmp.join("py_session.py");
    fs::write(
        &py_old,
        r#"
class PySession:
    def __init__(self):
        self.active = False
        self.closed = False

    def start(self):
        if self.closed:
            return
        self.active = True

    def close(self):
        self.closed = True
        self.active = False
"#,
    )
    .unwrap();

    let rs_twin = tmp.join("rs_session.rs");
    fs::write(
        &rs_twin,
        r#"
pub struct RsSession {
    pub active: bool,
    pub closed: bool,
}
impl RsSession {
    pub fn new() -> Self { Self { active: false, closed: false } }
    pub fn start(&mut self) {
        if self.closed { return; }
        self.active = true;
    }
    pub fn close(&mut self) {
        self.closed = true;
        self.active = false;
    }
}
"#,
    )
    .unwrap();

    let rs_twin_buggy = tmp.join("rs_session_buggy.rs");
    fs::write(
        &rs_twin_buggy,
        r#"
pub struct RsSession {
    pub active: bool,
    pub closed: bool,
}
impl RsSession {
    pub fn new() -> Self { Self { active: false, closed: false } }
    pub fn start(&mut self) {
        self.active = true;
    }
    pub fn close(&mut self) {
        self.closed = true;
        self.active = false;
    }
}
"#,
    )
    .unwrap();

    let cross_dir = tmp.join("cross_replay");
    let out_cross_ok = Command::new(bin)
        .args([
            "diff",
            &format!("{}:PySession", py_old.display()),
            &format!("{}:RsSession", rs_twin.display()),
            "--mode",
            "bisim",
            "--emit-parity-replay",
            cross_dir.to_str().unwrap(),
        ])
        .output()
        .expect("cross-language Python <-> Rust parity ok");
    assert!(
        out_cross_ok.status.success()
            && String::from_utf8_lossy(&out_cross_ok.stdout).contains("OK parity"),
        "equivalent Python <-> Rust twins must pass bisim!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_cross_ok.stdout),
        String::from_utf8_lossy(&out_cross_ok.stderr)
    );
    assert!(cross_dir.join("parity_inputs.jsonl").exists());
    assert!(cross_dir.join("runner_left.py").exists());
    assert!(cross_dir.join("runner_right.rs").exists());
    assert!(cross_dir.join("run_parity.sh").exists());

    // Buggy Rust twin (missing `if self.closed` guard) MUST FAIL cross-language bisim!
    let out_cross_bad = Command::new(bin)
        .args([
            "diff",
            &format!("{}:PySession", py_old.display()),
            &format!("{}:RsSession", rs_twin_buggy.display()),
            "--mode",
            "bisim",
        ])
        .output()
        .expect("cross-language Python <-> Rust parity buggy");
    assert!(
        !out_cross_bad.status.success(),
        "buggy Rust port missing guard must FAIL cross-language bisim!"
    );

    // 3. Moving-Target `--parity-manifest` CI gate
    let manifest = tmp.join("parity.manifest");
    fs::write(
        &manifest,
        "py_session.py:PySession <-> rs_session.rs:RsSession bisim\n",
    )
    .unwrap();
    let out_man = Command::new(bin)
        .args(["diff", "--parity-manifest", manifest.to_str().unwrap()])
        .output()
        .expect("run parity manifest");
    assert!(
        out_man.status.success()
            && String::from_utf8_lossy(&out_man.stdout).contains("OK parity-manifest"),
        "valid parity manifest must pass!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_man.stdout),
        String::from_utf8_lossy(&out_man.stderr)
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_v05_cli_compiled_ledger_liskov_wing_and_6_verb_matrix() {
    let bin = ilvm_bin();
    let root = repo_root();
    let tmp = make_tmp_dir("ledger_and_6verb");

    // 1. Self-dogfood `spec/ledger.ilvm` via canonical `ilvm check` (including zero-drift view check)!
    let out_self_ledger = Command::new(bin)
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
        .expect("run ilvm check spec/ledger.ilvm");
    assert!(
        out_self_ledger.status.success()
            && String::from_utf8_lossy(&out_self_ledger.stdout).contains("OK ledger"),
        "self-dogfooded spec/ledger.ilvm must pass!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_self_ledger.stdout),
        String::from_utf8_lossy(&out_self_ledger.stderr)
    );

    // Render read-only Markdown view via `ilvm build spec/ledger.ilvm --emit markdown`
    let rendered_md = tmp.join("rendered_ledger.md");
    let out_md = Command::new(bin)
        .args([
            "build",
            root.join("spec/ledger.ilvm").to_str().unwrap(),
            "--emit",
            "markdown",
            "--out",
            rendered_md.to_str().unwrap(),
        ])
        .output()
        .expect("render ledger markdown");
    assert!(out_md.status.success() && rendered_md.exists());
    let md_text = fs::read_to_string(&rendered_md).unwrap();
    let checked_in_md = fs::read_to_string(root.join("spec/invariants.md"))
        .unwrap()
        .replace("\r\n", "\n");
    assert!(
        md_text.contains("INV-ILVM-1")
            && md_text.contains("INV-ILVM-24")
            && md_text.contains("INV-ILVM-43")
            && md_text.contains("cegar_verifier.ilvm")
            && md_text.contains("diff_gate.ilvm")
    );
    assert_eq!(
        md_text, checked_in_md,
        "spec/invariants.md must match `ilvm build spec/ledger.ilvm --emit markdown` byte-for-byte"
    );

    let out_md_check = Command::new(bin)
        .args([
            "build",
            root.join("spec/ledger.ilvm").to_str().unwrap(),
            "--emit",
            "markdown",
            "--out",
            root.join("spec/invariants.md").to_str().unwrap(),
            "--check",
        ])
        .output()
        .expect("check ledger markdown zero-drift");
    assert!(
        out_md_check.status.success(),
        "ilvm build --emit markdown --check must succeed on zero-drift spec/invariants.md!\nstderr:\n{}",
        String::from_utf8_lossy(&out_md_check.stderr)
    );

    // 2. Liskov-Wing Behavioral Subtyping (`bind: implements Transport`) across real Rust classes!
    let ws = tmp.join("liskov_ws");
    fs::create_dir_all(ws.join("spec")).unwrap();
    fs::create_dir_all(ws.join("src")).unwrap();

    fs::write(
        ws.join("spec/transport_contract.ilvm"),
        r#"
module transport_contract version 1
state Transport {
  closed: bool = false,
  pending_nonempty: bool = false,
}
invariant INV_TRANSPORT_CLOSE "closed transport never retains pending items" {
  closed => !pending_nonempty
}
"#,
    )
    .unwrap();

    fs::write(
        ws.join("spec/ledger.ilvm"),
        r#"
ledger transport_ledger version 1
obligation INV-TR-1 {
  category: Safety,
  description: "Every Transport implementation clears pending queue on close",
  contract: "spec/transport_contract.ilvm",
  bind: implements Transport,
  anti_vacuity: "test_bad_transport_caught",
}
"#,
    )
    .unwrap();

    // Conforming implementation -> PASS
    fs::write(
        ws.join("src/transports.rs"),
        r#"
use std::collections::VecDeque;

pub trait Transport {
    fn close(&mut self);
}
pub struct GoodTransport {
    pub closed: bool,
    pub pending: VecDeque<u64>,
}
impl GoodTransport {
    pub fn send(&mut self) {
        if !self.closed { self.pending.push_back(1); }
    }
}
impl Transport for GoodTransport {
    fn close(&mut self) {
        self.closed = true;
        self.pending.clear();
    }
}
"#,
    )
    .unwrap();

    let out_lw_ok = Command::new(bin)
        .args([
            "check",
            ws.join("spec/ledger.ilvm").to_str().unwrap(),
            "--root",
            ws.to_str().unwrap(),
        ])
        .output()
        .expect("run Liskov-Wing ok");
    assert!(
        out_lw_ok.status.success()
            && String::from_utf8_lossy(&out_lw_ok.stdout).contains("1 Liskov-Wing subtype check(s) passed"),
        "conforming Transport impl must pass compiled ledger!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_lw_ok.stdout),
        String::from_utf8_lossy(&out_lw_ok.stderr)
    );

    // Add a second violating `impl Transport` -> MUST FAIL automatically without modifying ilvm!
    fs::write(
        ws.join("src/bad_transport.rs"),
        r#"
use std::collections::VecDeque;

pub struct BadTransport {
    pub closed: bool,
    pub pending: VecDeque<u64>,
}
impl BadTransport {
    pub fn send(&mut self) {
        if !self.closed { self.pending.push_back(1); }
    }
}
impl Transport for BadTransport {
    fn close(&mut self) {
        self.closed = true;
    }
}
"#,
    )
    .unwrap();

    let out_lw_bad = Command::new(bin)
        .args([
            "check",
            ws.join("spec/ledger.ilvm").to_str().unwrap(),
            "--root",
            ws.to_str().unwrap(),
        ])
        .output()
        .expect("run Liskov-Wing bad");
    assert!(
        !out_lw_bad.status.success()
            && String::from_utf8_lossy(&out_lw_bad.stderr).contains("E_SUBTYPE_SAFETY_VIOLATED"),
        "violating Transport subclass must be caught automatically!\nstderr:\n{}",
        String::from_utf8_lossy(&out_lw_bad.stderr)
    );

    // Fail-Closed `E_VACUOUS_CONTRACT_SCOPE`: renaming trait so 0 classes match -> MUST FAIL!
    fs::write(
        ws.join("spec/vacuous_ledger.ilvm"),
        r#"
ledger vacuous_ledger version 1
obligation INV-TR-VAC {
  category: Safety,
  description: "Renamed trait matches 0 classes",
  contract: "spec/transport_contract.ilvm",
  bind: implements NonExistentRenamedTrait,
  anti_vacuity: "test_vacuous_scope",
}
"#,
    )
    .unwrap();
    let out_vac = Command::new(bin)
        .args([
            "check",
            ws.join("spec/vacuous_ledger.ilvm").to_str().unwrap(),
            "--root",
            ws.to_str().unwrap(),
        ])
        .output()
        .expect("run vacuous scope ledger");
    assert!(
        !out_vac.status.success()
            && String::from_utf8_lossy(&out_vac.stderr).contains("E_VACUOUS_CONTRACT_SCOPE"),
        "0-target contract scope must fail closed with E_VACUOUS_CONTRACT_SCOPE!\nstderr:\n{}",
        String::from_utf8_lossy(&out_vac.stderr)
    );

    // 3. Verify all 6 Canonical Verbs + Legacy Aliases work end-to-end!
    // (a) `ilvm check` auto-dispatches `.md` ledger, `--static`, `--mutate`, `--purity-check`, and `cluster`
    assert!(
        Command::new(bin)
            .args([
                "check",
                root.join("spec/invariants.md").to_str().unwrap(),
                "--root",
                root.to_str().unwrap(),
                "--require-prefix",
                "INV-ILVM",
            ])
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new(bin)
            .args([
                "check",
                root.join("spec/cegar_verifier.ilvm").to_str().unwrap(),
                "--static",
            ])
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new(bin)
            .args([
                "check",
                root.join("spec/cegar_verifier.ilvm").to_str().unwrap(),
                "--mutate",
                "--min-score",
                "100",
            ])
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new(bin)
            .args([
                "check",
                root.join("crates/ilvm-core/src").to_str().unwrap(),
                "--purity-check",
            ])
            .status()
            .unwrap()
            .success()
    );

    // (b) `ilvm trace check` & `ilvm trace diff`
    assert!(
        Command::new(bin)
            .args([
                "trace",
                "check",
                root.join("examples/sandbox_migrate_v1.ilvm")
                    .to_str()
                    .unwrap(),
                root.join("examples/runtime_trace_valid.jsonl")
                    .to_str()
                    .unwrap(),
            ])
            .status()
            .unwrap()
            .success()
    );
    let t_old = tmp.join("t_old.jsonl");
    let t_new = tmp.join("t_new.jsonl");
    fs::write(
        &t_old,
        "{\"request_id\":\"q1\",\"checkpoint\":\"p1\",\"outcome\":\"ok\",\"digest\":{\"piece\":\"0\",\"len\":10,\"hash\":\"aa\"}}\n",
    )
    .unwrap();
    fs::write(
        &t_new,
        "{\"request_id\":\"q1\",\"checkpoint\":\"p1\",\"outcome\":\"ok\",\"digest\":{\"piece\":\"0\",\"len\":10,\"hash\":\"aa\"}}\n",
    )
    .unwrap();
    assert!(
        Command::new(bin)
            .args(["trace", "diff", t_old.to_str().unwrap(), t_new.to_str().unwrap()])
            .status()
            .unwrap()
            .success()
    );

    // (c) `ilvm extract`
    let extracted_out = tmp.join("good_transport.ilvm");
    assert!(
        Command::new(bin)
            .args([
                "extract",
                ws.join("src/transports.rs").to_str().unwrap(),
                "--type",
                "GoodTransport",
                "--out",
                extracted_out.to_str().unwrap(),
            ])
            .status()
            .unwrap()
            .success()
    );

    // (d) `ilvm inspect --grammar` & `ilvm inspect spec/ledger.ilvm`
    let out_gram = Command::new(bin)
        .args(["inspect", "--grammar"])
        .output()
        .unwrap();
    assert!(
        out_gram.status.success()
            && String::from_utf8_lossy(&out_gram.stdout).contains("module <name>")
    );
    assert!(
        Command::new(bin)
            .args(["inspect", root.join("spec/ledger.ilvm").to_str().unwrap()])
            .status()
            .unwrap()
            .success()
    );

    let _ = fs::remove_dir_all(&tmp);
}
