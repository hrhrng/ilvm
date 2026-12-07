//! End-to-End tests for the hardened Happy-Path Self-Consistency Oracle (`FAULT_BROKEN_INVARIANT`),
//! Strong-Fairness liveness candidate mining (`--suggest-invariants` -> `@ilvm-eventually`),
//! language-semantics precision (JS/TS `try/catch`, JS generators, Go `if err != nil`),
//! and the Agent Closed-Loop `fsm-check --diff-base` workflow.

use std::fs;
use std::process::Command;

fn ilvm_bin() -> &'static str {
    env!("CARGO_BIN_EXE_ilvm")
}

#[test]
fn test_fault_broken_oracle_go_early_return_alpha_invariant_and_error_latch_suppression() {
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_fb_go_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    let buggy_go = tmp.join("evict_buggy.go");
    fs::write(
        &buggy_go,
        r#"package eviction
type EvictionManager struct {
    dedicatedImageFs *bool
    signalToRankFunc map[string]int
}
func (m *EvictionManager) Synchronize(hasFs bool) error {
    if m.dedicatedImageFs == nil {
        hasImageFs, err := checkFs(hasFs)
        m.dedicatedImageFs = &hasImageFs
        if err != nil {
            return err
        }
        m.signalToRankFunc = map[string]int{"mem": 1}
    }
    return nil
}
"#,
    )
    .unwrap();

    let alpha_go = tmp.join("evict_alpha.go");
    fs::write(
        &alpha_go,
        r#"package pkgz
type ZzzMgr struct {
    q1 *bool
    q2 map[string]int
}
func (z *ZzzMgr) StepX(flag bool) error {
    if z.q1 == nil {
        v, err := probe(flag)
        z.q1 = &v
        if err != nil {
            return err
        }
        z.q2 = map[string]int{"k": 1}
    }
    return nil
}
"#,
    )
    .unwrap();

    let fixed_go = tmp.join("evict_fixed.go");
    fs::write(
        &fixed_go,
        r#"package eviction
type EvictionManager struct {
    dedicatedImageFs *bool
    signalToRankFunc map[string]int
}
func (m *EvictionManager) Synchronize(hasFs bool) error {
    if m.dedicatedImageFs == nil {
        hasImageFs, err := checkFs(hasFs)
        if err != nil {
            return err
        }
        m.dedicatedImageFs = &hasImageFs
        m.signalToRankFunc = map[string]int{"mem": 1}
    }
    return nil
}
"#,
    )
    .unwrap();

    let errlatch_go = tmp.join("evict_errlatch.go");
    fs::write(
        &errlatch_go,
        r#"package eviction
type ExplicitErrJob struct {
    started *bool
    failed bool
    output map[string]int
}
func (j *ExplicitErrJob) Run(flag bool) error {
    if j.started == nil {
        v, err := probe(flag)
        j.started = &v
        if err != nil {
            j.failed = true
            return err
        }
        j.output = map[string]int{"k": 1}
    }
    return nil
}
"#,
    )
    .unwrap();

    // 1. Buggy Go struct -> catches FAULT_BROKEN_INVARIANT (EXACT)
    let out_bug = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            buggy_go.to_str().unwrap(),
            "--type",
            "EvictionManager",
            "--format",
            "json",
        ])
        .output()
        .expect("run buggy go");
    let bug_json = String::from_utf8_lossy(&out_bug.stdout);
    assert!(
        !out_bug.status.success()
            && bug_json.contains("\"kind\": \"FAULT_BROKEN_INVARIANT\"")
            && bug_json.contains("FAULT_BROKEN(has_dedicatedimagefs => signaltorankfunc_nonempty)"),
        "expected EXACT FAULT_BROKEN_INVARIANT on Kubelet-pattern Go tear!\nstdout:\n{bug_json}"
    );

    // 2. Alpha-renamed twin -> catches identical FAULT_BROKEN_INVARIANT (zero wordlists!)
    let out_alpha = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            alpha_go.to_str().unwrap(),
            "--type",
            "ZzzMgr",
            "--format",
            "json",
        ])
        .output()
        .expect("run alpha go");
    let alpha_json = String::from_utf8_lossy(&out_alpha.stdout);
    assert!(
        !out_alpha.status.success()
            && alpha_json.contains("\"kind\": \"FAULT_BROKEN_INVARIANT\"")
            && alpha_json.contains("FAULT_BROKEN(has_q1 => q2_nonempty)"),
        "FAULT_BROKEN_INVARIANT must be 100% alpha-invariant!\nstdout:\n{alpha_json}"
    );

    // 3. Fixed Go struct -> 0 FAULT_BROKEN_INVARIANT
    let out_fix = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            fixed_go.to_str().unwrap(),
            "--type",
            "EvictionManager",
            "--format",
            "json",
        ])
        .output()
        .expect("run fixed go");
    let fix_json = String::from_utf8_lossy(&out_fix.stdout);
    assert!(
        !fix_json.contains("FAULT_BROKEN_INVARIANT"),
        "fixed Go struct must have 0 FAULT_BROKEN_INVARIANT!\nstdout:\n{fix_json}"
    );

    // 4. Explicit error latch (`j.failed = true`) -> 0 FAULT_BROKEN_INVARIANT (Silent-State-Tear filter!)
    let out_el = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            errlatch_go.to_str().unwrap(),
            "--type",
            "ExplicitErrJob",
            "--format",
            "json",
        ])
        .output()
        .expect("run explicit error latch go");
    let el_json = String::from_utf8_lossy(&out_el.stdout);
    assert!(
        !el_json.contains("FAULT_BROKEN_INVARIANT"),
        "explicit fault-only error latch `failed = true` must NOT false-trigger FAULT_BROKEN_INVARIANT!\nstdout:\n{el_json}"
    );

    // 5. Symmetric --diff-base: fix -> buggy blocks; buggy -> fix passes and clears FAULT_BROKEN!
    let out_intro = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            buggy_go.to_str().unwrap(),
            "--type",
            "EvictionManager",
            "--diff-base",
            fixed_go.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .expect("diff-base intro");
    let intro_json = String::from_utf8_lossy(&out_intro.stdout);
    assert!(
        !out_intro.status.success()
            && intro_json.contains("\"blocking_regressions\": true")
            && intro_json.contains("FAULT_BROKEN(has_dedicatedimagefs => signaltorankfunc_nonempty)"),
        "fix -> buggy diff must block on FAULT_BROKEN_INVARIANT!\nstdout:\n{intro_json}"
    );

    let out_clear = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            fixed_go.to_str().unwrap(),
            "--type",
            "EvictionManager",
            "--diff-base",
            buggy_go.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .expect("diff-base fix");
    let clear_json = String::from_utf8_lossy(&out_clear.stdout);
    assert!(
        out_clear.status.success()
            && clear_json.contains("\"blocking_regressions\": false")
            && clear_json.contains("\"fixed_count\": 1"),
        "buggy -> fix diff must pass cleanly and record FAULT_BROKEN as fixed!\nstdout:\n{clear_json}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_sync_rust_return_err_tear_and_ts_catch_generator_precision() {
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_fb_sync_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 1. Synchronous Rust `return Err(...)` multi-field tear (no `.await` at all!)
    let sync_rs = tmp.join("sync_tear.rs");
    fs::write(
        &sync_rs,
        r#"
pub struct SyncBootstrap {
    armed: bool,
    ready: bool,
}
impl SyncBootstrap {
    pub fn new() -> Self { Self { armed: false, ready: false } }
    pub fn init(&mut self, healthy: bool) -> Result<(), &'static str> {
        if !self.armed {
            self.armed = true;
            if !healthy {
                return Err("probe_failed");
            }
            self.ready = true;
        }
        Ok(())
    }
    pub fn reset(&mut self) {
        self.armed = false;
        self.ready = false;
    }
}
"#,
    )
    .unwrap();
    let out_sync = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            sync_rs.to_str().unwrap(),
            "--type",
            "SyncBootstrap",
            "--format",
            "json",
        ])
        .output()
        .expect("run sync rust tear");
    let sync_json = String::from_utf8_lossy(&out_sync.stdout);
    assert!(
        !out_sync.status.success()
            && sync_json.contains("\"kind\": \"FAULT_BROKEN_INVARIANT\"")
            && sync_json.contains("FAULT_BROKEN(armed => ready)")
            && sync_json.contains("-> Err"),
        "synchronous Rust `return Err(...)` multi-field tear must be caught zero-spec!\nstdout:\n{sync_json}"
    );

    // 2. TypeScript guarded `try { await ... } catch { rollback }` + `async *` generator -> 0 FAULT_BROKEN FP
    let ts_clean = tmp.join("ts_clean_catch_gen.ts");
    fs::write(
        &ts_clean,
        r#"
export class CleanCluster {
    #isOpen = false;
    #isReady = false;
    #iterator: AsyncGenerator<number, void> | undefined;
    #ended = false;

    async connect(): Promise<void> {
        if (this.#isOpen) {
            throw new Error("already open");
        }
        this.#isOpen = true;
        this.#isReady = false;
        try {
            await discoverNodes();
            if (this.#isOpen) {
                this.#isReady = true;
            }
        } catch (err) {
            this.#isOpen = false;
            this.#isReady = false;
            throw err;
        }
    }

    iterate(): AsyncGenerator<number, void> {
        if (this.#iterator) {
            throw new Error("already iterating");
        }
        return (this.#iterator = this.#observe());
    }

    async *#observe(): AsyncGenerator<number, void> {
        try {
            await pullNext();
            yield 1;
        } finally {
            this.#ended = true;
        }
    }

    disconnect(): void {
        this.#isOpen = false;
        this.#isReady = false;
    }
}
"#,
    )
    .unwrap();
    let out_ts = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            ts_clean.to_str().unwrap(),
            "--type",
            "CleanCluster",
            "--format",
            "json",
        ])
        .output()
        .expect("run clean TS catch+generator");
    let ts_json = String::from_utf8_lossy(&out_ts.stdout);
    assert!(
        !ts_json.contains("FAULT_BROKEN_INVARIANT"),
        "JS/TS guarded try/catch rollback + async* generator must produce 0 FAULT_BROKEN FPs!\nstdout:\n{ts_json}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_suggest_invariants_mines_sf_liveness_and_closes_agent_diff_base_loop() {
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_agent_loop_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    let healthy_py = tmp.join("writer_healthy.py");
    let healthy_src = r#"
class StreamWriter:
    def __init__(self):
        self.chunked = False
        self._compress: object | None = None
        self._headers_buf: bytes | None = None
        self._headers_written = False

    def enable_chunking(self):
        self.chunked = True

    def enable_compression(self):
        if self._compress is None:
            self._compress = object()

    def write_headers(self):
        if not self._headers_written:
            self._headers_buf = b"H"

    def flush_headers(self):
        if self._headers_buf is not None:
            self._headers_written = True
            self._headers_buf = None

    def reset(self):
        self.chunked = False
        self._compress = None
        self._headers_buf = None
        self._headers_written = False
"#;
    fs::write(&healthy_py, healthy_src).unwrap();

    // 1. `--suggest-invariants` must detect gap despite auto-synthesized INV_TEARDOWN_CLEAN
    //    and auto-mine BOTH safety (`headers_written => !has_headers_buf`) and SF liveness (`has_compress ~> !has_compress`)!
    let out_sug = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            healthy_py.to_str().unwrap(),
            "--type",
            "StreamWriter",
            "--suggest-invariants",
            "--format",
            "json",
        ])
        .output()
        .expect("run suggest-invariants");
    let sug_json = String::from_utf8_lossy(&out_sug.stdout);
    assert!(
        out_sug.status.success()
            && sug_json.contains("\"has_gap\": true")
            && sug_json.contains("# @ilvm-eventually: has_compress ~> !has_compress")
            && sug_json.contains("# @ilvm-invariant: headers_written => !has_headers_buf"),
        "expected --suggest-invariants to report gap & mine SF liveness + safety LOCK_CANDIDATEs!\nstdout:\n{sug_json}"
    );

    // 2. Agent locks the 1-line auto-mined `@ilvm-eventually: has_compress ~> !has_compress`
    //    above the class -> gap closes, healthy passes, regression (dropping `self._compress = None`)
    //    is caught by `fsm-check --diff-base` with 0 FP in reverse!
    let locked_healthy = tmp.join("writer_locked_healthy.py");
    let locked_buggy = tmp.join("writer_locked_buggy.py");
    let ann = "# @ilvm-eventually: has_compress ~> !has_compress\n";
    let locked_healthy_src = healthy_src.replace("class StreamWriter:", &format!("{ann}class StreamWriter:"));
    let locked_buggy_src = locked_healthy_src.replace(
        "        self.chunked = False\n        self._compress = None\n",
        "        self.chunked = False\n",
    );
    fs::write(&locked_healthy, &locked_healthy_src).unwrap();
    fs::write(&locked_buggy, &locked_buggy_src).unwrap();

    let out_reg = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            locked_buggy.to_str().unwrap(),
            "--type",
            "StreamWriter",
            "--diff-base",
            locked_healthy.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .expect("diff-base liveness regression");
    let reg_json = String::from_utf8_lossy(&out_reg.stdout);
    let reg_err = String::from_utf8_lossy(&out_reg.stderr);
    assert!(
        !out_reg.status.success()
            && reg_json.contains("\"blocking_regressions\": true")
            && reg_json.contains("\"kind\": \"LIVENESS_VIOLATION\""),
        "locked @ilvm-eventually must block regression removing reset!\nstdout:\n{reg_json}\nstderr:\n{reg_err}"
    );

    let out_rev = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            locked_healthy.to_str().unwrap(),
            "--type",
            "StreamWriter",
            "--diff-base",
            locked_buggy.to_str().unwrap(),
            "--format",
            "json",
        ])
        .output()
        .expect("diff-base liveness reverse");
    let rev_json = String::from_utf8_lossy(&out_rev.stdout);
    assert!(
        out_rev.status.success() && rev_json.contains("\"blocking_regressions\": false"),
        "reverse bug-fixing direction must have 0 FP!\nstdout:\n{rev_json}"
    );

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_adt_implicit_state_elimination_bundle_nest_mutex_and_lifecycle_enum() {
    let tmp = std::env::temp_dir().join(format!("ilvm_v04_adt_fold_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).expect("mkdir tmp");

    // 1. ADT_BUNDLE (eliminates_fault_tear = true) on Kubelet Go early-return tear + alpha invariance
    let go_evict = tmp.join("evict_bundle.go");
    fs::write(
        &go_evict,
        r#"package eviction
type EvictionManager struct {
    dedicatedImageFs *bool
    signalToRankFunc map[string]int
}
func (m *EvictionManager) Synchronize(hasFs bool) error {
    if m.dedicatedImageFs == nil {
        hasImageFs, err := checkFs(hasFs)
        m.dedicatedImageFs = &hasImageFs
        if err != nil {
            return err
        }
        m.signalToRankFunc = map[string]int{"mem": 1}
    }
    return nil
}
"#,
    )
    .unwrap();
    let out_go = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            go_evict.to_str().unwrap(),
            "--type",
            "EvictionManager",
            "--suggest-invariants",
            "--format",
            "json",
        ])
        .output()
        .expect("run suggest-invariants on Go bundle");
    let go_json = String::from_utf8_lossy(&out_go.stdout);
    assert!(
        out_go.status.success()
            && go_json.contains("\"kind\": \"ADT_BUNDLE\"")
            && go_json.contains("\"cartesian_before\": 4")
            && go_json.contains("\"adt_states_after\": 2")
            && go_json.contains("\"eliminates_fault_tear\": true")
            && go_json.contains("type bundledState struct"),
        "expected Go ADT_BUNDLE eliminating fault tear (4 -> 2 states)!\nstdout:\n{go_json}"
    );

    // 2. ADT_NEST (`A => B`, 4 -> 3 states) + ADT_MUTEX_ENUM (`A => !B`, 4 -> 3 states) in Rust
    let rust_nest_mutex = tmp.join("nest_and_mutex.rs");
    fs::write(
        &rust_nest_mutex,
        r#"
pub struct ConnState {
    timer: Option<u64>,
    timer_deadline: Option<u64>,
    pending: Option<u64>,
    token: Option<String>,
}
impl ConnState {
    pub fn new() -> Self {
        Self { timer: None, timer_deadline: None, pending: None, token: None }
    }
    pub fn arm_timer(&mut self, with_deadline: bool) {
        self.timer = Some(1);
        if with_deadline {
            self.timer_deadline = Some(2);
        } else {
            self.timer_deadline = None;
        }
    }
    pub fn clear_timer(&mut self) {
        self.timer = None;
        self.timer_deadline = None;
    }
    pub fn start_fetch(&mut self) {
        if self.token.is_none() {
            self.pending = Some(1);
        }
    }
    pub fn finish_fetch(&mut self) {
        if self.pending.is_some() {
            self.pending = None;
            self.token = Some("ok".to_string());
        }
    }
}
"#,
    )
    .unwrap();
    let out_rs = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            rust_nest_mutex.to_str().unwrap(),
            "--type",
            "ConnState",
            "--suggest-invariants",
            "--format",
            "json",
        ])
        .output()
        .expect("run suggest-invariants on Rust nest+mutex");
    let rs_json = String::from_utf8_lossy(&out_rs.stdout);
    assert!(
        out_rs.status.success()
            && rs_json.contains("\"kind\": \"ADT_NEST\"")
            && rs_json.contains("\"kind\": \"ADT_MUTEX_ENUM\"")
            && rs_json.contains("struct NestedState")
            && rs_json.contains("enum LifecycleState"),
        "expected both ADT_NEST (timer_deadline => timer) and ADT_MUTEX_ENUM (pending/token)!\nstdout:\n{rs_json}"
    );

    // 3. ADT_LIFECYCLE_ENUM (mixed mutex + implication, 8 -> 4 states, -50% ghost) in TypeScript
    let ts_lifecycle = tmp.join("cluster_lifecycle.ts");
    fs::write(
        &ts_lifecycle,
        r#"
export class ClusterLifecycle {
    #isOpen = false;
    #isReady = false;
    #shutDown = false;

    open(): void {
        if (!this.#shutDown) {
            this.#isOpen = true;
            this.#isReady = false;
        }
    }
    markReady(): void {
        if (this.#isOpen && !this.#shutDown) {
            this.#isReady = true;
        }
    }
    shutdown(): void {
        this.#isOpen = false;
        this.#isReady = false;
        this.#shutDown = true;
    }
}
"#,
    )
    .unwrap();
    let out_ts = Command::new(ilvm_bin())
        .args([
            "fsm-check",
            ts_lifecycle.to_str().unwrap(),
            "--type",
            "ClusterLifecycle",
            "--suggest-invariants",
            "--format",
            "json",
        ])
        .output()
        .expect("run suggest-invariants on TS lifecycle");
    let ts_json = String::from_utf8_lossy(&out_ts.stdout);
    assert!(
        out_ts.status.success()
            && ts_json.contains("\"kind\": \"ADT_LIFECYCLE_ENUM\"")
            && ts_json.contains("\"cartesian_before\": 8")
            && ts_json.contains("\"adt_states_after\": 4")
            && ts_json.contains("\"ghost_states_eliminated\": 4")
            && ts_json.contains("type LifecycleState = "),
        "expected TS ADT_LIFECYCLE_ENUM compressing 8 -> 4 states (-50% ghost)!\nstdout:\n{ts_json}"
    );

    let _ = fs::remove_dir_all(&tmp);
}
