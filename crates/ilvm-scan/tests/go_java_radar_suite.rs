//! Comprehensive Go (`tree-sitter-go`) & Java (`tree-sitter-java`) AST+CFG Radar,
//! Workspace Multi-File Indexing, Alpha-Invariance, Code-First Extraction & Tier 2.8 Suite.

use ilvm_core::checker::CheckConfig;
use ilvm_core::graph_lint::{GraphLintConfig, GraphLintKind};
use ilvm_core::{check_source, lint_graph_source};
use ilvm_scan::extract::extract_fsm_from_sources;
use ilvm_scan::model::{FindingKind, Language, ScanOptions, Severity};
use ilvm_scan::repro::{
    ReproEmitOptions, ReproTraceInputStep, ReproViolationPlan, emit_replay_harness,
    emit_repro_harness,
};
use ilvm_scan::{scan_sources, scan_sources_with_options};

#[test]
fn test_go_ast_cfg_radar_early_return_defer_cancel_asymmetric_and_missing_teardown() {
    let go_buggy = r#"
package worker

import (
    "context"
    "errors"
    "time"
)

type Session struct {
    active  bool
    closed  bool
    timer   *time.Timer
    pending map[string]*Conn
    cancel  context.CancelFunc
}

type Conn struct{}
func (c *Conn) Close() error { return nil }

func (s *Session) Start(ctx context.Context, key string) error {
    if s.closed {
        return errors.New("closed")
    }
    s.active = true
    s.timer = time.NewTimer(time.Second)
    s.pending[key] = &Conn{}
    if err := s.handshake(); err != nil {
        return err
    }
    select {
    case <-ctx.Done():
        return ctx.Err()
    default:
    }
    delete(s.pending, key)
    return nil
}

func (s *Session) handshake() error { return nil }

func (s *Session) Close() error {
    s.closed = true
    s.active = false
    if s.timer != nil {
        s.timer.Stop()
        s.timer = nil
    }
    // BUG: forgets to clear s.pending and invoke s.cancel!
    return nil
}
"#;

    let rep = scan_sources([("session.go", go_buggy)]);
    assert_eq!(rep.go_files, 1);
    assert!(rep.parse_errors.is_empty(), "parse errors: {:?}", rep.parse_errors);

    for expected in [
        FindingKind::ImplicitFsm,
        FindingKind::AsymmetricCleanup,
        FindingKind::EarlyReturnStateTear,
        FindingKind::AsyncAwaitCancelUnsafe,
    ] {
        assert!(
            rep.findings
                .iter()
                .any(|f| f.type_name == "Session"
                    && f.kind == expected
                    && f.language == Language::Go
                    && f.severity == Severity::High),
            "expected Go finding {:?}, got: {:?}",
            expected,
            rep.findings
        );
    }

    // After fix with `defer` rollback + full teardown cleanup, EarlyReturnStateTear,
    // AsyncAwaitCancelUnsafe, and AsymmetricCleanup all disappear cleanly!
    let go_fixed = r#"
package worker

import (
    "context"
    "errors"
    "time"
)

type Session struct {
    active  bool
    closed  bool
    timer   *time.Timer
    pending map[string]*Conn
}

type Conn struct{}
func (c *Conn) Close() error { return nil }

func (s *Session) Start(ctx context.Context, key string) error {
    if s.closed {
        return errors.New("closed")
    }
    s.active = true
    defer func() {
        s.active = false
    }()
    s.timer = time.NewTimer(time.Second)
    defer s.timer.Stop()
    if err := s.handshake(); err != nil {
        return err
    }
    select {
    case <-ctx.Done():
        return ctx.Err()
    default:
    }
    s.pending[key] = &Conn{}
    return nil
}

func (s *Session) handshake() error { return nil }

func (s *Session) Close() error {
    s.closed = true
    s.active = false
    if s.timer != nil {
        s.timer.Stop()
        s.timer = nil
    }
    clear(s.pending)
    return nil
}
"#;
    let fixed_rep = scan_sources([("session.go", go_fixed)]);
    assert!(
        !fixed_rep.findings.iter().any(|f| matches!(
            f.kind,
            FindingKind::EarlyReturnStateTear
                | FindingKind::AsyncAwaitCancelUnsafe
                | FindingKind::AsymmetricCleanup
        )),
        "fixed Go Session must have 0 tear/cancel/asymmetric findings, got: {:?}",
        fixed_rep.findings
    );

    // Dedicated MissingTeardownCleanup test for Go: removes & closes individual elements
    // from map without any bulk clear()/Close() teardown on the owning struct.
    let go_missing_td = r#"
package pool

type Item struct{}
func (i *Item) Close() error { return nil }

type Pool struct {
    items map[string]*Item
}

func (p *Pool) Add(k string, it *Item) {
    p.items[k] = it
}

func (p *Pool) Remove(k string) {
    it := p.items[k]
    delete(p.items, k)
    if it != nil {
        it.Close()
    }
}
"#;
    let mtd_rep = scan_sources([("pool.go", go_missing_td)]);
    assert!(
        mtd_rep
            .findings
            .iter()
            .any(|f| f.type_name == "Pool" && f.kind == FindingKind::MissingTeardownCleanup),
        "Go Pool with effectful item release and no bulk teardown must emit MissingTeardownCleanup: {:?}",
        mtd_rep.findings
    );

    // Clean Go DTO & fluent builder produce ZERO findings
    let go_clean = r#"
package dto

type Config struct {
    Host    string
    Port    int
    Verbose bool
    DryRun  bool
}

func (c *Config) WithVerbose(v bool) *Config {
    c.Verbose = v
    return c
}

func (c *Config) WithDryRun(d bool) *Config {
    c.DryRun = d
    return c
}
"#;
    let clean_rep = scan_sources([("config.go", go_clean)]);
    assert!(
        clean_rep.findings.is_empty(),
        "clean Go DTO/builder must emit 0 findings, got: {:?}",
        clean_rep.findings
    );
}

#[test]
fn test_go_workspace_multifile_split_receivers_embedding_and_alpha_invariance() {
    let f_state = r#"
package conn

import "time"

type BaseConn struct {
    timer *time.Timer
}

func (b *BaseConn) CloseBase() error {
    if b.timer != nil {
        b.timer.Stop()
        b.timer = nil
    }
    return nil
}

type ConnState struct {
    *BaseConn
    open    bool
    pending map[string]int
}
"#;

    let f_ops = r#"
package conn

func (c *ConnState) Open(k string) error {
    if c.open {
        return nil
    }
    c.open = true
    c.timer = time.NewTimer(1)
    c.pending[k] = 1
    if err := dial(); err != nil {
        return err
    }
    return nil
}

func dial() error { return nil }
"#;

    let f_close = r#"
package conn

func (c *ConnState) Close() error {
    c.open = false
    clear(c.pending)
    return c.CloseBase()
}
"#;

    // Unrelated package with same struct name must NOT bleed
    let f_other_pkg = r#"
package other

type ConnState struct {
    flagA bool
    flagB bool
}
"#;

    let rep = scan_sources([
        ("pkg/conn/state.go", f_state),
        ("pkg/conn/ops.go", f_ops),
        ("pkg/conn/close.go", f_close),
        ("pkg/other/state.go", f_other_pkg),
    ]);
    assert!(rep.workspace_links.cross_file_impls >= 2);
    assert!(
        rep.findings.iter().any(|f| f.file == "pkg/conn/state.go"
            && f.type_name == "ConnState"
            && f.kind == FindingKind::ImplicitFsm),
        "split-file Go ConnState must detect ImplicitFsm: {:?}",
        rep.findings
    );
    assert!(
        rep.findings.iter().any(|f| f.file == "pkg/conn/ops.go"
            && f.type_name == "ConnState"
            && f.kind == FindingKind::EarlyReturnStateTear),
        "split-file Go ConnState.Open must detect EarlyReturnStateTear: {:?}",
        rep.findings
    );
    // Because Close() calls inherited CloseBase() which stops timer, AsymmetricCleanup must NOT fire!
    assert!(
        !rep.findings
            .iter()
            .any(|f| f.type_name == "ConnState" && f.kind == FindingKind::AsymmetricCleanup),
        "embedded CloseBase() cleans timer, so AsymmetricCleanup must NOT fire: {:?}",
        rep.findings
    );
    assert!(
        !rep.findings.iter().any(|f| f.file == "pkg/other/state.go"),
        "same-named struct in another Go package must NOT be contaminated: {:?}",
        rep.findings
    );

    // Strict Alpha-Invariance: rename EVERY identifier to meaningless X0/f0/e0/M0
    let obf_go = r#"
package p0

import (
    "context"
    "time"
)

type X0 struct {
    f0 bool
    f1 bool
    f2 *time.Timer
    f3 map[string]int
}

func (z *X0) M0(p0 context.Context, p1 string) error {
    if z.f1 {
        return nil
    }
    z.f0 = true
    z.f2 = time.NewTimer(1)
    z.f3[p1] = 1
    if e0 := k0(); e0 != nil {
        return e0
    }
    select {
    case <-p0.Done():
        return p0.Err()
    default:
    }
    delete(z.f3, p1)
    return nil
}

func k0() error { return nil }

func (z *X0) M9() error {
    z.f1 = true
    z.f0 = false
    if z.f2 != nil {
        z.f2.Stop()
        z.f2 = nil
    }
    return nil
}
"#;
    let obf_rep = scan_sources([("obf.go", obf_go)]);
    for expected in [
        FindingKind::ImplicitFsm,
        FindingKind::AsymmetricCleanup,
        FindingKind::EarlyReturnStateTear,
        FindingKind::AsyncAwaitCancelUnsafe,
    ] {
        assert!(
            obf_rep
                .findings
                .iter()
                .any(|f| f.type_name == "X0" && f.kind == expected),
            "Go alpha-invariance violated: missing {:?} in {:?}",
            expected,
            obf_rep.findings
        );
    }
}

#[test]
fn test_java_ast_cfg_radar_workspace_inheritance_interrupt_cancel_and_alpha_invariance() {
    let java_base = r#"
package com.example.net;

import java.util.Timer;

public class BaseTransport {
    protected Timer heartbeat;

    public void close() {
        if (this.heartbeat != null) {
            this.heartbeat.cancel();
            this.heartbeat = null;
        }
    }
}
"#;

    let java_clean_sub = r#"
package com.example.net;

import java.util.HashMap;
import java.util.Map;
import java.util.Timer;

public class CleanTransport extends BaseTransport {
    private boolean open = false;
    private final Map<String, Object> inflight = new HashMap<>();

    public void start(String id) {
        if (open) return;
        open = true;
        heartbeat = new Timer();
        inflight.put(id, new Object());
    }

    @Override
    public void close() {
        open = false;
        inflight.clear();
        super.close();
    }
}
"#;

    let java_buggy = r#"
package com.example.net;

import java.util.HashMap;
import java.util.Map;
import java.util.Timer;
import java.util.concurrent.CompletableFuture;

public class LeakyClient {
    private boolean busy = false;
    private boolean closed = false;
    private Timer timer = null;
    private final Map<String, Object> pending = new HashMap<>();
    private CompletableFuture<String> inflight = null;

    public void send(String id, boolean failNow) throws Exception {
        if (closed) {
            return;
        }
        busy = true;
        timer = new Timer();
        pending.put(id, new Object());
        if (failNow) {
            throw new IllegalStateException("early boom");
        }
        inflight.get();
        pending.remove(id);
        busy = false;
    }

    public void close() {
        closed = true;
        busy = false;
        if (timer != null) {
            timer.cancel();
            timer = null;
        }
        // BUG: forgets to clear pending!
    }
}
"#;

    let java_clean_record = r#"
package com.example.net;

public record MetricsDto(boolean enabled, boolean sampled, int count) {}
"#;

    let rep = scan_sources([
        ("src/com/example/net/BaseTransport.java", java_base),
        ("src/com/example/net/CleanTransport.java", java_clean_sub),
        ("src/com/example/net/LeakyClient.java", java_buggy),
        ("src/com/example/net/MetricsDto.java", java_clean_record),
    ]);
    assert_eq!(rep.java_files, 4);
    assert!(rep.parse_errors.is_empty(), "parse errors: {:?}", rep.parse_errors);
    assert!(rep.workspace_links.cross_file_superclasses >= 1);
    assert!(rep.workspace_links.cross_file_super_calls >= 1);

    // CleanTransport calls `super.close()` which cancels inherited `heartbeat` -> NO AsymmetricCleanup!
    assert!(
        !rep.findings
            .iter()
            .any(|f| f.type_name == "CleanTransport" && f.kind == FindingKind::AsymmetricCleanup),
        "CleanTransport inherits super.close(), must NOT emit AsymmetricCleanup: {:?}",
        rep.findings
    );
    // Record DTO emits 0 findings
    assert!(
        !rep.findings.iter().any(|f| f.type_name == "MetricsDto"),
        "Java record DTO must emit 0 findings: {:?}",
        rep.findings
    );

    // LeakyClient must catch all 4 high-severity bug classes!
    for expected in [
        FindingKind::ImplicitFsm,
        FindingKind::AsymmetricCleanup,
        FindingKind::EarlyReturnStateTear,
        FindingKind::AsyncAwaitCancelUnsafe,
    ] {
        assert!(
            rep.findings.iter().any(|f| f.type_name == "LeakyClient"
                && f.kind == expected
                && f.language == Language::Java
                && f.severity == Severity::High),
            "expected Java finding {:?} on LeakyClient, got: {:?}",
            expected,
            rep.findings
        );
    }

    // Strict Alpha-Invariance on Java (obfuscate every class, field, method, param name!)
    let obf_java = r#"
package p0;

import java.util.HashMap;
import java.util.Map;
import java.util.Timer;
import java.util.concurrent.CompletableFuture;

public class Z0 {
    private boolean g0 = false;
    private boolean g1 = false;
    private Timer g2 = null;
    private final Map<String, Object> g3 = new HashMap<>();
    private CompletableFuture<String> g4 = null;

    public void q0(String p0, boolean p1) throws Exception {
        if (g1) {
            return;
        }
        g0 = true;
        g2 = new Timer();
        g3.put(p0, new Object());
        if (p1) {
            throw new IllegalStateException("x");
        }
        g4.get();
        g3.remove(p0);
        g0 = false;
    }

    public void q9() {
        g1 = true;
        g0 = false;
        if (g2 != null) {
            g2.cancel();
            g2 = null;
        }
    }
}
"#;
    let obf_rep = scan_sources([("Z0.java", obf_java)]);
    for expected in [
        FindingKind::ImplicitFsm,
        FindingKind::AsymmetricCleanup,
        FindingKind::EarlyReturnStateTear,
        FindingKind::AsyncAwaitCancelUnsafe,
    ] {
        assert!(
            obf_rep
                .findings
                .iter()
                .any(|f| f.type_name == "Z0" && f.kind == expected),
            "Java alpha-invariance violated: missing {:?} in {:?}",
            expected,
            obf_rep.findings
        );
    }
    // Dedicated MissingTeardownCleanup test for Java: removes & closes individual entries
    // from Map without any bulk `.clear()`/`close()` teardown on the owning class.
    let java_missing_td = r#"
package com.example.net;

import java.io.Closeable;
import java.io.IOException;
import java.util.HashMap;
import java.util.Map;

public class StreamRegistry {
    private final Map<String, Closeable> streams = new HashMap<>();

    public void register(String k, Closeable c) {
        streams.put(k, c);
    }

    public void unregister(String k) throws IOException {
        Closeable c = streams.remove(k);
        if (c != null) {
            c.close();
        }
    }
}
"#;
    let java_mtd_rep = scan_sources([("StreamRegistry.java", java_missing_td)]);
    assert!(
        java_mtd_rep.findings.iter().any(|f| f.type_name == "StreamRegistry"
            && f.kind == FindingKind::MissingTeardownCleanup),
        "Java StreamRegistry with effectful close on remove and no bulk teardown must emit MissingTeardownCleanup: {:?}",
        java_mtd_rep.findings
    );
}

#[test]
fn test_go_and_java_code_first_extraction_bfs_invariants_and_repro_replay_harnesses() {
    // 1. Go impure struct with iota enum, @ilvm-invariant, defer/error tear, and asymmetric Close()
    let go_src = r#"
package svc

import "time"

type Phase int

const (
    PhaseIdle Phase = iota
    PhaseActive
    PhaseClosed
)

// @ilvm-invariant INV_CLOSED_CLEAN "Closed phase must never hold active timer": phase == PhaseClosed => !has_timer
type Worker struct {
    phase   Phase
    active  bool
    timer   *time.Timer
    pending map[string]int
}

func NewWorker() *Worker {
    return &Worker{phase: PhaseIdle, active: false}
}

func (w *Worker) Start(k string) error {
    if w.phase == PhaseClosed {
        return nil
    }
    w.phase = PhaseActive
    w.active = true
    w.timer = time.NewTimer(1)
    w.pending[k] = 1
    if err := w.dial(); err != nil {
        return err
    }
    return nil
}

func (w *Worker) dial() error { return nil }

func (w *Worker) Close() error {
    w.phase = PhaseClosed
    w.active = false
    clear(w.pending)
    // BUG: forgets to stop/nil w.timer -> breaks INV_CLOSED_CLEAN & INV_TEARDOWN_CLEAN!
    return nil
}
"#;

    let go_fsm = extract_fsm_from_sources([("worker.go", go_src)], "Worker")
        .expect("extract Go Worker");
    assert_eq!(go_fsm.language, Language::Go);
    assert!(
        go_fsm.enums.contains_key("Phase"),
        "expected iota enum Phase in {:?}",
        go_fsm.enums
    );
    assert!(
        go_fsm.user_invariants.iter().any(|i| i.id == "INV_CLOSED_CLEAN"),
        "expected @ilvm-invariant INV_CLOSED_CLEAN, got: {:?}",
        go_fsm.user_invariants
    );
    let (_, go_check) = check_source(&go_fsm.ilvm_source, &CheckConfig::default())
        .expect("extracted Go .ilvm must compile & BFS-check cleanly");
    assert!(
        go_check.violation.is_some(),
        "buggy Go Worker must violate INV_CLOSED_CLEAN / INV_TEARDOWN_CLEAN in BFS!\nilvm:\n{}",
        go_fsm.ilvm_source
    );

    let (_, go_lint) = lint_graph_source(&go_fsm.ilvm_source, &GraphLintConfig::default())
        .expect("graph lint Go .ilvm");
    assert!(
        go_lint
            .violations
            .iter()
            .any(|v| v.kind == GraphLintKind::InvariantViolation),
        "expected InvariantViolation in Go graph lint: {:?}",
        go_lint.violations
    );

    let plans: Vec<ReproViolationPlan> = go_lint
        .violations
        .iter()
        .map(|v| ReproViolationPlan {
            kind: v.kind.as_str().to_string(),
            id: v.id.clone(),
            confidence: v.confidence.as_str().to_string(),
            message: v.message.clone(),
            trace: v
                .trace
                .iter()
                .map(|s| ReproTraceInputStep {
                    event: s.event.clone(),
                    state_summary: s.state_summary.clone(),
                })
                .collect(),
        })
        .collect();
    let go_opts = ReproEmitOptions {
        source_path: "worker.go".to_string(),
        source_text: go_src.to_string(),
        ..ReproEmitOptions::default()
    };
    let go_repro = emit_repro_harness(&go_fsm, &plans, &go_opts);
    assert_eq!(go_repro.file_name, "repro_worker_test.go");
    assert!(go_repro.content.contains("package svc"));
    assert!(go_repro.content.contains("ILVM_CEGAR_VERDICT"));
    let go_replay = emit_replay_harness(&go_fsm, &go_opts);
    assert_eq!(go_replay.file_name, "replay_worker_test.go");
    assert!(go_replay.content.contains("TestIlvmReplay_Worker"));

    let mut ts_go = tree_sitter::Parser::new();
    ts_go.set_language(&tree_sitter_go::LANGUAGE.into()).unwrap();
    assert!(
        !ts_go.parse(&go_repro.content, None).unwrap().root_node().has_error(),
        "emitted Go repro harness has syntax error:\n{}",
        go_repro.content
    );
    assert!(
        !ts_go.parse(&go_replay.content, None).unwrap().root_node().has_error(),
        "emitted Go replay harness has syntax error:\n{}",
        go_replay.content
    );

    // 2. Java impure class with enum, @ilvm-invariant, try/finally, and relational assert
    let java_src = r#"
package com.example;

import java.util.HashMap;
import java.util.Map;
import java.util.Timer;

// @ilvm-invariant INV_JAVA_CLOSED_CLEAN "Closed state must have no pending work": closed => !pending_nonempty
public class JobRunner {
    private boolean active = false;
    private boolean closed = false;
    private Timer timer = null;
    private final Map<String, Integer> pending = new HashMap<>();

    public void enqueue(String id) {
        if (closed) return;
        active = true;
        timer = new Timer();
        pending.put(id, 1);
    }

    public void close() {
        closed = true;
        active = false;
        if (timer != null) {
            timer.cancel();
            timer = null;
        }
        // BUG: forgets pending.clear() -> violates INV_JAVA_CLOSED_CLEAN!
    }
}
"#;
    let java_fsm = extract_fsm_from_sources([("JobRunner.java", java_src)], "JobRunner")
        .expect("extract Java JobRunner");
    assert_eq!(java_fsm.language, Language::Java);
    assert!(
        java_fsm
            .user_invariants
            .iter()
            .any(|i| i.id == "INV_JAVA_CLOSED_CLEAN"),
        "expected @ilvm-invariant INV_JAVA_CLOSED_CLEAN, got: {:?}",
        java_fsm.user_invariants
    );
    let (_, java_check) = check_source(&java_fsm.ilvm_source, &CheckConfig::default())
        .expect("extracted Java .ilvm must compile & BFS-check cleanly");
    assert!(
        java_check.violation.is_some(),
        "buggy Java JobRunner must violate INV_JAVA_CLOSED_CLEAN in BFS!\nilvm:\n{}",
        java_fsm.ilvm_source
    );

    let java_opts = ReproEmitOptions {
        source_path: "JobRunner.java".to_string(),
        source_text: java_src.to_string(),
        ..ReproEmitOptions::default()
    };
    let java_repro = emit_repro_harness(&java_fsm, &[], &java_opts);
    assert_eq!(java_repro.file_name, "ReproJobRunner.java");
    assert!(java_repro.content.contains("package com.example;"));
    assert!(java_repro.content.contains("ILVM_CEGAR_VERDICT"));
    let java_replay = emit_replay_harness(&java_fsm, &java_opts);
    assert_eq!(java_replay.file_name, "ReplayJobRunner.java");
    assert!(java_replay.content.contains("public final class ReplayJobRunner"));

    let mut ts_java = tree_sitter::Parser::new();
    ts_java
        .set_language(&tree_sitter_java::LANGUAGE.into())
        .unwrap();
    assert!(
        !ts_java.parse(&java_repro.content, None).unwrap().root_node().has_error(),
        "emitted Java repro harness has syntax error:\n{}",
        java_repro.content
    );
    assert!(
        !ts_java.parse(&java_replay.content, None).unwrap().root_node().has_error(),
        "emitted Java replay harness has syntax error:\n{}",
        java_replay.content
    );
}


#[test]
fn test_emitted_go_and_java_codegen_and_harnesses_parse_with_zero_tree_sitter_syntax_errors() {
    use ilvm_core::emit::Target;
    use ilvm_core::emit::test_harness::HarnessLang;
    use ilvm_core::{emit_from_source, test_harness_from_source};

    let mut go_parser = tree_sitter::Parser::new();
    go_parser
        .set_language(&tree_sitter_go::LANGUAGE.into())
        .unwrap();
    let mut java_parser = tree_sitter::Parser::new();
    java_parser
        .set_language(&tree_sitter_java::LANGUAGE.into())
        .unwrap();

    let specs = [
        (
            "sandbox_migrate_v1",
            include_str!("../../../examples/sandbox_migrate_v1.ilvm"),
        ),
        (
            "quorum_ec_write",
            include_str!("../../../examples/quorum_ec_write.ilvm"),
        ),
        (
            "codex_agent_harness",
            include_str!("../../../examples/codex_agent_harness.ilvm"),
        ),
        (
            "minio_ec_quorum_heal",
            include_str!("../../../examples/minio_ec_quorum_heal.ilvm"),
        ),
        (
            "ray_plasma_lifecycle",
            include_str!("../../../examples/ray_plasma_lifecycle.ilvm"),
        ),
    ];

    for (name, spec) in specs {
        let (_, go_code) = emit_from_source(spec, Target::Go).expect("emit go");
        let go_tree = go_parser.parse(&go_code, None).unwrap();
        assert!(
            !go_tree.root_node().has_error(),
            "emitted Go code for `{name}` has tree-sitter syntax error!\n{go_code}"
        );

        let (_, java_code) = emit_from_source(spec, Target::Java).expect("emit java");
        let java_tree = java_parser.parse(&java_code, None).unwrap();
        assert!(
            !java_tree.root_node().has_error(),
            "emitted Java code for `{name}` has tree-sitter syntax error!\n{java_code}"
        );

        let (_, go_hfiles, _) =
            test_harness_from_source(spec, HarnessLang::Go, &CheckConfig::default())
                .expect("go harness");
        for (fname, content) in &go_hfiles {
            if fname.ends_with(".go") {
                let t = go_parser.parse(content, None).unwrap();
                assert!(
                    !t.root_node().has_error(),
                    "emitted Go harness `{fname}` for `{name}` has syntax error!\n{content}"
                );
            }
        }

        let (_, java_hfiles, _) =
            test_harness_from_source(spec, HarnessLang::Java, &CheckConfig::default())
                .expect("java harness");
        for (fname, content) in &java_hfiles {
            if fname.ends_with(".java") {
                let t = java_parser.parse(content, None).unwrap();
                assert!(
                    !t.root_node().has_error(),
                    "emitted Java harness `{fname}` for `{name}` has syntax error!\n{content}"
                );
            }
        }
    }
}

#[test]
fn test_go_standalone_ctx_done_cleanup_and_multihop_defer_rollback_precision() {
    // 1. Standalone `<-ctx.Done()` followed by cleanup (`q.running = false`) is Go's idiomatic
    //    cancellation cleanup (NOT a cancel leak), while `select { case <-ctx.Done(): return }`
    //    without cleanup MUST still trigger `ASYNC_AWAIT_CANCEL_UNSAFE`.
    let go_ctx_clean = r#"
package monitor

import "context"

type QuotaMonitor struct {
    running bool
    stopCh  <-chan struct{}
}

func (qm *QuotaMonitor) Run(ctx context.Context) {
    qm.stopCh = ctx.Done()
    qm.running = true
    <-ctx.Done()
    qm.running = false
}
"#;
    let rep_clean = scan_sources([("quota_monitor.go", go_ctx_clean)]);
    assert!(
        !rep_clean
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsyncAwaitCancelUnsafe),
        "standalone `<-ctx.Done()` followed by cleanup must NOT false-positive: {:?}",
        rep_clean.findings
    );

    // 2. Multi-hop `defer func() { m.rollbackLocked() }()` -> `m.rebuildAllocated()` whole-map
    //    recomputation protects nested closure error returns, while unguarded early returns
    //    (like kubelet eviction_manager.go::synchronize) MUST still fire `EARLY_RETURN_STATE_TEAR`.
    let go_defer_multihop = r#"
package devmgr

import "errors"

type DeviceMgr struct {
    allocated map[string]bool
    ready     bool
}

func (m *DeviceMgr) rebuildAllocated() {
    m.allocated = m.computeAllocated()
}

func (m *DeviceMgr) rollbackLocked() {
    m.rebuildAllocated()
}

func (m *DeviceMgr) computeAllocated() map[string]bool {
    return map[string]bool{}
}

func (m *DeviceMgr) Allocate(id string, ok bool) (retErr error) {
    defer func() {
        if retErr != nil {
            m.rollbackLocked()
        }
    }()
    alloc := func() error {
        m.allocated[id] = true
        if !ok {
            return errors.New("reservation vanished")
        }
        return nil
    }
    return alloc()
}

type EvictionMgr struct {
    dedicatedFs *bool
    rankReady   bool
}

func (e *EvictionMgr) Synchronize(split bool) error {
    if e.dedicatedFs == nil {
        v := true
        e.dedicatedFs = &v
        if split {
            return errors.New("split fs disabled")
        }
        e.rankReady = true
    }
    return nil
}
"#;
    let rep_defer = scan_sources([("devmgr.go", go_defer_multihop)]);
    assert!(
        !rep_defer
            .findings
            .iter()
            .any(|f| f.type_name == "DeviceMgr" && f.kind == FindingKind::EarlyReturnStateTear),
        "2-hop `defer func() {{ m.rollbackLocked() }}()` must protect DeviceMgr::Allocate: {:?}",
        rep_defer.findings
    );
    assert!(
        rep_defer
            .findings
            .iter()
            .any(|f| f.type_name == "EvictionMgr" && f.kind == FindingKind::EarlyReturnStateTear),
        "unguarded EvictionMgr::Synchronize early-return tear MUST still be caught: {:?}",
        rep_defer.findings
    );
}

#[test]
fn test_v06_go_java_precision_fixes_ablation_off_vs_on_and_alpha_invariance() {
    let off_opts = ScanOptions {
        disable_v06_go_java_precision: true,
        ..ScanOptions::default()
    };
    let on_opts = ScanOptions::default();

    // 1. Java: sync primitives (ReentrantLock/Semaphore), catch rollback before re-throw,
    //    AtomicLong timestamp & counter-only AtomicInteger, fluent builder, lazy-init AtomicReference,
    //    single-resource helper, and genuine AtomicInteger CAS FSM + genuine early-throw tear.
    let java_src = r#"
package demo.precision;

import java.util.HashMap;
import java.util.Map;
import java.util.Timer;
import java.util.concurrent.Semaphore;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.concurrent.atomic.AtomicLong;
import java.util.concurrent.atomic.AtomicReference;
import java.util.concurrent.locks.ReentrantLock;

public class PermitGate {
    private final ReentrantLock lock = new ReentrantLock();
    private final Semaphore sem = new Semaphore(4);
    private boolean open = true;

    public void acquire() {
        lock.lock();
        sem.acquire();
        open = true;
    }

    public void release() {
        sem.release();
    }
}

public class RegistryRollback {
    private final Map<String, Object> entries = new HashMap<>();

    public void register(String k, boolean ok) throws Exception {
        entries.put(k, new Object());
        try {
            if (!ok) {
                throw new IllegalStateException("boom");
            }
        } catch (Throwable t) {
            if (ok) {
                entries.remove(k);
            }
            throw t;
        }
    }
}

public class MetricsClock {
    private final AtomicLong reloadAt = new AtomicLong(0);
    private final AtomicInteger counter = new AtomicInteger(0);

    public void tick(long now) {
        if (reloadAt.get() < now) {
            reloadAt.set(now + 1000);
        }
        if (counter.get() > 10) {
            counter.incrementAndGet();
        }
    }
}

public class RealAtomicFsm {
    private final AtomicInteger phase = new AtomicInteger(0);

    public boolean activate() {
        if (phase.get() == 0) {
            return phase.compareAndSet(0, 1);
        }
        return false;
    }
}

public class ConfigBuilder {
    private boolean retry = true;
    private boolean tls = false;

    public ConfigBuilder withRetry(boolean v) {
        if (!v && tls) {
            retry = false;
        } else {
            retry = v;
        }
        return this;
    }

    public ConfigBuilder withTls(boolean v) {
        tls = v;
        return this;
    }
}

public class SnapshotBreaker {
    private final AtomicReference<Object> stateRef = new AtomicReference<>();
    private Timer heartbeat = null;
    private boolean closed = false;

    public void start() {
        if (stateRef.get() == null) {
            stateRef.set(new Object());
        }
        heartbeat = new Timer();
    }

    public void close() {
        closed = true;
        if (heartbeat != null) {
            heartbeat.cancel();
            heartbeat = null;
        }
    }
}
"#;
    let j_off = scan_sources_with_options([("Precision.java", java_src)], off_opts);
    let j_on = scan_sources_with_options([("Precision.java", java_src)], on_opts);

    // OFF baseline fires FPs on PermitGate, RegistryRollback, MetricsClock, ConfigBuilder, SnapshotBreaker
    assert!(
        j_off.findings.iter().any(|f| f.type_name == "PermitGate" && f.kind == FindingKind::AsymmetricCleanup),
        "OFF baseline must reproduce PermitGate AsymmetricCleanup FP: {:?}",
        j_off.findings
    );
    assert!(
        j_off.findings.iter().any(|f| f.type_name == "RegistryRollback" && f.kind == FindingKind::EarlyReturnStateTear),
        "OFF baseline must reproduce RegistryRollback catch-rollback FP: {:?}",
        j_off.findings
    );
    assert!(
        j_off.findings.iter().any(|f| f.type_name == "MetricsClock" && f.kind == FindingKind::ImplicitFsm),
        "OFF baseline must reproduce MetricsClock AtomicLong FP: {:?}",
        j_off.findings
    );
    assert!(
        j_off.findings.iter().any(|f| f.type_name == "ConfigBuilder" && f.kind == FindingKind::ImplicitFsm),
        "OFF baseline must reproduce ConfigBuilder fluent-builder FP: {:?}",
        j_off.findings
    );
    assert!(
        j_off.findings.iter().any(|f| f.type_name == "SnapshotBreaker" && f.kind == FindingKind::AsymmetricCleanup),
        "OFF baseline must reproduce SnapshotBreaker lazy-init AtomicReference FP: {:?}",
        j_off.findings
    );

    // ON eliminates all 5 v0.6 FPs while preserving RealAtomicFsm!
    // (Note: PermitGate intentionally calls `lock.lock()` without any `lock.unlock()` in the
    // class to trigger v0.6's old `AsymmetricCleanup` rule, which Issue #23's `SyncPrimitiveHazard`
    // legitimately catches as `java_lock_leak`.)
    for clean_ty in [
        "PermitGate",
        "RegistryRollback",
        "MetricsClock",
        "ConfigBuilder",
    ] {
        assert!(
            !j_on.findings.iter().any(|f| {
                f.type_name == clean_ty && f.kind != FindingKind::SyncPrimitiveHazard
            }),
            "v0.6 ON must eliminate FP on {clean_ty}, got: {:?}",
            j_on.findings
        );
    }
    assert!(
        !j_on
            .findings
            .iter()
            .any(|f| f.type_name == "SnapshotBreaker" && f.kind == FindingKind::AsymmetricCleanup),
        "v0.6 ON must eliminate SnapshotBreaker lazy-init AtomicReference AsymmetricCleanup FP: {:?}",
        j_on.findings
    );
    assert!(
        j_on.findings.iter().any(|f| f.type_name == "RealAtomicFsm" && f.kind == FindingKind::ImplicitFsm),
        "v0.6 ON must still detect genuine AtomicInteger CAS FSM RealAtomicFsm: {:?}",
        j_on.findings
    );

    // 2. Go: 3-arg `make([]*Item, 0, cap)` & `s[0:0]` clear, 3-hop `Stop -> stop -> cleanup`,
    //    single-resource helper (`stopPingTimer`), lazy-init `*Config` option, AND genuine
    //    `orderedConsumer.Consume`-style early-return state tear MUST still be caught!
    let go_src = r#"
package precision

import (
    "errors"
    "sync/atomic"
    "time"
)

type Server struct{}
type TLSConfig struct{}

type PoolSetup struct {
    servers []*Server
    tlsCfg  *TLSConfig
    ptmr    *time.Timer
    closedCh chan struct{}
    connCount atomic.Int64
}

func (p *PoolSetup) Setup(capHint int, fail bool) error {
    p.servers = make([]*Server, 0, capHint)
    if fail {
        return errors.New("bad seed")
    }
    p.servers = append(p.servers, &Server{})
    if p.tlsCfg == nil {
        p.tlsCfg = &TLSConfig{}
    }
    p.ptmr = time.NewTimer(time.Second)
    p.closedCh = make(chan struct{})
    if p.connCount.Load() >= 0 {
        p.connCount.Add(1)
    }
    return nil
}

func (p *PoolSetup) ResetSlice(fail bool) error {
    p.servers = p.servers[0:0]
    if fail {
        return errors.New("empty")
    }
    return nil
}

func (p *PoolSetup) stopPingTimer() {
    if p.ptmr != nil {
        p.ptmr.Stop()
        p.ptmr = nil
    }
}

func (p *PoolSetup) Stop() { p.stopInner() }
func (p *PoolSetup) stopInner() { p.cleanup() }
func (p *PoolSetup) cleanup() {
    p.stopPingTimer()
    p.servers = nil
    close(p.closedCh)
}

type ConsumerKind int
const (
    KindNone ConsumerKind = iota
    KindConsume
)

type OrderedLike struct {
    kind ConsumerKind
    cur  *Server
}

func (o *OrderedLike) Consume(badOpt bool) error {
    o.cur = &Server{}
    o.kind = KindConsume
    if badOpt {
        return errors.New("invalid option")
    }
    return nil
}
"#;
    let g_off = scan_sources_with_options([("precision.go", go_src)], off_opts);
    let g_on = scan_sources_with_options([("precision.go", go_src)], on_opts);

    assert!(
        g_off.findings.iter().any(|f| f.type_name == "PoolSetup" && f.kind == FindingKind::EarlyReturnStateTear),
        "OFF baseline must reproduce PoolSetup 3-arg make() tear FP: {:?}",
        g_off.findings
    );
    assert!(
        g_off.findings.iter().any(|f| f.type_name == "PoolSetup" && f.kind == FindingKind::AsymmetricCleanup),
        "OFF baseline must reproduce PoolSetup single-resource helper/lazy-option/multi-hop FP: {:?}",
        g_off.findings
    );
    assert!(
        !g_on.findings.iter().any(|f| f.type_name == "PoolSetup"
            && matches!(
                f.kind,
                FindingKind::EarlyReturnStateTear | FindingKind::AsymmetricCleanup
            )),
        "v0.6 ON must eliminate PoolSetup make(0,cap), single-resource helper, lazy option, and multi-hop FPs: {:?}",
        g_on.findings
    );
    assert!(
        !g_on.findings.iter().any(|f| f.type_name == "PoolSetup"
            && f.patterns.iter().any(|p| p == "atomic_encoded")),
        "v0.6 ON must not flag 64-bit atomic.Int64 Add() counter as atomic_encoded: {:?}",
        g_on.findings
    );
    assert!(
        g_on.findings.iter().any(|f| f.type_name == "OrderedLike" && f.kind == FindingKind::EarlyReturnStateTear),
        "v0.6 ON MUST still catch genuine orderedConsumer.Consume early-return state tear: {:?}",
        g_on.findings
    );

    // 3. Alpha-invariance check: rename every user identifier in PoolSetup & OrderedLike
    let go_alpha = go_src
        .replace("PoolSetup", "A0")
        .replace("OrderedLike", "B0")
        .replace("Setup", "M0")
        .replace("ResetSlice", "M1")
        .replace("stopPingTimer", "M2")
        .replace("Stop", "M3")
        .replace("stopInner", "M4")
        .replace("cleanup", "M5")
        .replace("Consume", "M6")
        .replace("servers", "f0")
        .replace("tlsCfg", "f1")
        .replace("ptmr", "f2")
        .replace("closedCh", "f3")
        .replace("connCount", "f4");
    let g_alpha = scan_sources_with_options([("alpha.go", go_alpha.as_str())], on_opts);
    assert!(
        !g_alpha.findings.iter().any(|f| f.type_name == "A0"
            && matches!(
                f.kind,
                FindingKind::EarlyReturnStateTear | FindingKind::AsymmetricCleanup
            )),
        "alpha-renamed A0 must match PoolSetup precision: {:?}",
        g_alpha.findings
    );
    assert!(
        g_alpha.findings.iter().any(|f| f.type_name == "B0" && f.kind == FindingKind::EarlyReturnStateTear),
        "alpha-renamed B0 must still catch OrderedLike tear: {:?}",
        g_alpha.findings
    );
}
