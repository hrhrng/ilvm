use ilvm_core::graph_lint::{GraphLintConfig, GraphLintKind};
use ilvm_core::lint_graph_source;
use ilvm_scan::extract::extract_fsm_from_sources_with_options;
use ilvm_scan::model::{FindingKind, ScanOptions};
use ilvm_scan::scan_sources_with_options;

fn lint_extracted(
    file: &str,
    src: &str,
    ty: &str,
    concurrency: usize,
    opts: ScanOptions,
) -> (String, Vec<(GraphLintKind, String)>) {
    let fsm = extract_fsm_from_sources_with_options([(file, src)], ty, opts)
        .unwrap_or_else(|e| panic!("failed to extract `{ty}` from `{file}`: {e}"));
    let cfg = GraphLintConfig {
        max_concurrent_frames: concurrency,
        ..GraphLintConfig::default()
    };
    let (_, analysis) = lint_graph_source(&fsm.ilvm_source, &cfg)
        .unwrap_or_else(|d| panic!("extracted `.ilvm` for `{ty}` failed validation: {d:?}\n{}", fsm.ilvm_source));
    let viols = analysis
        .violations
        .iter()
        .map(|v| (v.kind, v.id.clone()))
        .collect();
    (fsm.ilvm_source, viols)
}

#[test]
fn test_go_sync_lock_leak_double_lock_rwlock_abba_and_chan_paired() {
    let opts_on = ScanOptions::default();
    let opts_off = ScanOptions {
        disable_sync_primitive_fsm: true,
        ..ScanOptions::default()
    };

    // 1. Go Early-Return Lock Leak (Buggy vs defer Fixed vs manual-unlock Fixed vs Acquire wrapper)
    let go_leak_buggy = r#"
package demo
import "sync"
type Store struct {
    mu sync.Mutex
    val int
}
func (s *Store) Update(bad bool) error {
    s.mu.Lock()
    if bad {
        return errBad
    }
    s.val = 1
    s.mu.Unlock()
    return nil
}
"#;
    let rep_buggy = scan_sources_with_options([("store.go", go_leak_buggy)], opts_on);
    assert!(
        rep_buggy.findings.iter().any(|f| {
            f.kind == FindingKind::SyncPrimitiveHazard
                && f.patterns.iter().any(|p| p == "go_lock_early_return_leak")
        }),
        "expected go_lock_early_return_leak, got: {:?}",
        rep_buggy.findings
    );
    let rep_off = scan_sources_with_options([("store.go", go_leak_buggy)], opts_off);
    assert!(
        !rep_off.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "OFF switch must suppress SyncPrimitiveHazard"
    );
    let (_, viols_buggy) = lint_extracted("store.go", go_leak_buggy, "Store", 1, opts_on);
    assert!(
        viols_buggy
            .iter()
            .any(|(k, id)| *k == GraphLintKind::InvariantViolation && id.starts_with("INV_SYNC_LOCK_BALANCED_")),
        "expected INV_SYNC_LOCK_BALANCED_* violation, got: {viols_buggy:?}"
    );

    let go_leak_fixed = r#"
package demo
import "sync"
type Store struct {
    mu sync.Mutex
    val int
}
func (s *Store) UpdateDefer(bad bool) error {
    s.mu.Lock()
    defer s.mu.Unlock()
    if bad {
        return errBad
    }
    s.val = 1
    return nil
}
func (s *Store) UpdateManual(bad bool) error {
    s.mu.Lock()
    if bad {
        s.mu.Unlock()
        return errBad
    }
    s.val = 1
    s.mu.Unlock()
    return nil
}
func (s *Store) Acquire() { s.mu.Lock() }
func (s *Store) Release() { s.mu.Unlock() }
"#;
    let rep_fixed = scan_sources_with_options([("store.go", go_leak_fixed)], opts_on);
    assert!(
        !rep_fixed.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "clean defer/manual/wrapper lock code must yield 0 SyncPrimitiveHazard, got: {:?}",
        rep_fixed.findings
    );

    // 2. Go 1-Hop Double-Lock vs goroutine spawn clean
    let go_dlock_buggy = r#"
package demo
import "sync"
type Pool struct {
    mu sync.Mutex
}
func (p *Pool) inner() {
    p.mu.Lock()
    defer p.mu.Unlock()
}
func (p *Pool) Outer() {
    p.mu.Lock()
    defer p.mu.Unlock()
    p.inner()
}
"#;
    let rep_dl = scan_sources_with_options([("pool.go", go_dlock_buggy)], opts_on);
    assert!(
        rep_dl.findings.iter().any(|f| {
            f.kind == FindingKind::SyncPrimitiveHazard
                && f.patterns.iter().any(|p| p == "go_double_lock")
        }),
        "expected go_double_lock on 1-hop helper, got: {:?}",
        rep_dl.findings
    );
    let (_, viols_dl) = lint_extracted("pool.go", go_dlock_buggy, "Pool", 1, opts_on);
    assert!(
        viols_dl
            .iter()
            .any(|(k, id)| *k == GraphLintKind::InvariantViolation && id == "INV_SYNC_NO_DOUBLE_LOCK"),
        "expected INV_SYNC_NO_DOUBLE_LOCK, got: {viols_dl:?}"
    );

    let go_dlock_fixed_goroutine = r#"
package demo
import "sync"
type Pool struct {
    mu sync.Mutex
}
func (p *Pool) inner() {
    p.mu.Lock()
    defer p.mu.Unlock()
}
func (p *Pool) Outer() {
    p.mu.Lock()
    go func() { p.inner() }()
    p.mu.Unlock()
}
"#;
    let rep_dl_ok = scan_sources_with_options([("pool.go", go_dlock_fixed_goroutine)], opts_on);
    assert!(
        !rep_dl_ok.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "async goroutine spawn must not trigger go_double_lock, got: {:?}",
        rep_dl_ok.findings
    );

    // 3. Go RWMutex Read->Write Upgrade Deadlock
    let go_rw_buggy = r#"
package demo
import "sync"
type Table struct {
    rw sync.RWMutex
}
func (t *Table) Promote() {
    t.rw.RLock()
    defer t.rw.RUnlock()
    t.rw.Lock()
    t.rw.Unlock()
}
"#;
    let (_, viols_rw) = lint_extracted("table.go", go_rw_buggy, "Table", 1, opts_on);
    assert!(
        viols_rw
            .iter()
            .any(|(k, id)| *k == GraphLintKind::InvariantViolation && id == "INV_SYNC_NO_RWLOCK_UPGRADE"),
        "expected INV_SYNC_NO_RWLOCK_UPGRADE, got: {viols_rw:?}"
    );

    // 4. Go AB-BA Lock-Order Deadlock proved natively via `--concurrency 2` BFS (and gate-lock safe!)
    let go_abba_buggy = r#"
package demo
import "sync"
type Pair struct {
    muA sync.Mutex
    muB sync.Mutex
}
func (p *Pair) LeftToRight() {
    p.muA.Lock()
    defer p.muA.Unlock()
    p.muB.Lock()
    defer p.muB.Unlock()
}
func (p *Pair) RightToLeft() {
    p.muB.Lock()
    defer p.muB.Unlock()
    p.muA.Lock()
    defer p.muA.Unlock()
}
"#;
    let (_, viols_abba_k1) = lint_extracted("pair.go", go_abba_buggy, "Pair", 1, opts_on);
    assert!(
        !viols_abba_k1.iter().any(|(_, id)| id.starts_with("INV_SYNC_NO_ABBA_")),
        "AB-BA deadlock requires concurrency >= 2, should not trigger at k=1: {viols_abba_k1:?}"
    );
    let (_, viols_abba_k2) = lint_extracted("pair.go", go_abba_buggy, "Pair", 2, opts_on);
    assert!(
        viols_abba_k2
            .iter()
            .any(|(k, id)| *k == GraphLintKind::InvariantViolation && id.starts_with("INV_SYNC_NO_ABBA_")),
        "expected INV_SYNC_NO_ABBA_* at concurrency=2, got: {viols_abba_k2:?}"
    );

    let go_abba_gate_safe = r#"
package demo
import "sync"
type Pair struct {
    gate sync.Mutex
    muA  sync.Mutex
    muB  sync.Mutex
}
func (p *Pair) LeftToRight() {
    p.gate.Lock()
    defer p.gate.Unlock()
    p.muA.Lock()
    defer p.muA.Unlock()
    p.muB.Lock()
    defer p.muB.Unlock()
}
func (p *Pair) RightToLeft() {
    p.gate.Lock()
    defer p.gate.Unlock()
    p.muB.Lock()
    defer p.muB.Unlock()
    p.muA.Lock()
    defer p.muA.Unlock()
}
"#;
    let rep_gate_ok = scan_sources_with_options([("pair.go", go_abba_gate_safe)], opts_on);
    assert!(
        !rep_gate_ok.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "common outer gate lock must prevent AB-BA hazard, got: {:?}",
        rep_gate_ok.findings
    );

    // 5. Go Channel Double-Close (Multi-site Stop+Abort Buggy vs sync.Once / select-default / single-site Fixed)
    let go_chan_buggy = r#"
package demo
type Stopper struct {
    done chan struct{}
}
func (s *Stopper) Stop() {
    close(s.done)
}
func (s *Stopper) Abort() {
    close(s.done)
}
"#;
    let (_, viols_ch) = lint_extracted("stopper.go", go_chan_buggy, "Stopper", 1, opts_on);
    assert!(
        viols_ch
            .iter()
            .any(|(k, id)| *k == GraphLintKind::InvariantViolation && id == "INV_SYNC_NO_DOUBLE_CLOSE"),
        "expected INV_SYNC_NO_DOUBLE_CLOSE, got: {viols_ch:?}"
    );

    // Idiomatic single-site teardown, infinite loop relock, caller-held Unlock->Lock, and local unlock closure must be 0 FP!
    let go_idioms_safe = r#"
package demo
import "sync"
type Idiomatic struct {
    mu   sync.Mutex
    done chan struct{}
}
func (s *Idiomatic) Close() {
    close(s.done)
}
func (s *Idiomatic) LoopWait(ready bool) error {
    s.mu.Lock()
    for {
        if ready {
            s.mu.Unlock()
            return nil
        }
        s.mu.Unlock()
        s.mu.Lock()
    }
}
func (s *Idiomatic) CallerHeldHelper(bad bool) bool {
    s.mu.Unlock()
    if bad {
        s.mu.Lock()
        return false
    }
    s.mu.Lock()
    return true
}
func (s *Idiomatic) LocalUnlockClosure(bad bool) {
    s.mu.Lock()
    release := func() {
        s.mu.Unlock()
    }
    if bad {
        release()
        return
    }
    s.mu.Unlock()
}
"#;
    let rep_idioms = scan_sources_with_options([("idioms.go", go_idioms_safe)], opts_on);
    assert!(
        !rep_idioms.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "idiomatic single-site close / infinite loop / caller-held / closure unlock must be 0 FP, got: {:?}",
        rep_idioms.findings
    );

    let go_chan_fixed = r#"
package demo
import "sync"
type Stopper struct {
    once   sync.Once
    done   chan struct{}
    stopCh chan struct{}
}
func (s *Stopper) StopOnce() {
    s.once.Do(func() {
        close(s.done)
    })
}
func (s *Stopper) StopSelect() {
    select {
    case <-s.stopCh:
    default:
        close(s.stopCh)
    }
}
"#;
    let rep_ch_ok = scan_sources_with_options([("stopper.go", go_chan_fixed)], opts_on);
    assert!(
        !rep_ch_ok.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "sync.Once and select-default channel closes must be 0 FP, got: {:?}",
        rep_ch_ok.findings
    );
}

#[test]
fn test_rust_sync_double_lock_match_scrutinee_rwlock_abba_and_await_paired() {
    let opts_on = ScanOptions::default();

    // 1. Rust `match` scrutinee temporary-guard Double-Lock (classic PLDI'20 bug!)
    //    vs plain boolean `if` (drops before body) vs `drop(g)` vs `let _ = ...`
    let rs_buggy = r#"
use std::sync::Mutex;
struct Cache {
    inner: Mutex<Option<u32>>,
}
impl Cache {
    fn refresh(&self) {
        match *self.inner.lock().unwrap() {
            Some(_) => {
                let _g = self.inner.lock().unwrap();
            }
            None => {}
        }
    }
}
"#;
    let rep_rs = scan_sources_with_options([("cache.rs", rs_buggy)], opts_on);
    assert!(
        rep_rs.findings.iter().any(|f| {
            f.kind == FindingKind::SyncPrimitiveHazard
                && f.patterns.iter().any(|p| p == "rust_double_lock")
        }),
        "expected rust_double_lock on match scrutinee temporary guard, got: {:?}",
        rep_rs.findings
    );
    let (_, viols_rs) = lint_extracted("cache.rs", rs_buggy, "Cache", 1, opts_on);
    assert!(
        viols_rs
            .iter()
            .any(|(k, id)| *k == GraphLintKind::InvariantViolation && id == "INV_SYNC_NO_DOUBLE_LOCK"),
        "expected INV_SYNC_NO_DOUBLE_LOCK, got: {viols_rs:?}"
    );

    let rs_clean = r#"
use std::sync::Mutex;
struct Cache {
    inner: Mutex<Option<u32>>,
}
impl Cache {
    fn refresh_safe(&self) {
        if self.inner.lock().unwrap().is_some() {
            let g = self.inner.lock().unwrap();
            drop(g);
            let _ = self.inner.lock();
            let _g2 = self.inner.lock().unwrap();
        }
    }
}
"#;
    let rep_rs_ok = scan_sources_with_options([("cache.rs", rs_clean)], opts_on);
    assert!(
        !rep_rs_ok.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "plain boolean if / drop(g) / let _ = must be 0 FP, got: {:?}",
        rep_rs_ok.findings
    );

    // 2. Rust RwLock Read->Write upgrade via 1-hop `self.helper()`
    let rs_rw_buggy = r#"
use std::sync::RwLock;
struct Registry {
    rw: RwLock<Vec<u32>>,
}
impl Registry {
    fn mutate(&self) {
        let _w = self.rw.write().unwrap();
    }
    fn check_and_mutate(&self) {
        let _r = self.rw.read().unwrap();
        self.mutate();
    }
}
"#;
    let (_, viols_rw) = lint_extracted("reg.rs", rs_rw_buggy, "Registry", 1, opts_on);
    assert!(
        viols_rw
            .iter()
            .any(|(k, id)| *k == GraphLintKind::InvariantViolation && id == "INV_SYNC_NO_RWLOCK_UPGRADE"),
        "expected INV_SYNC_NO_RWLOCK_UPGRADE, got: {viols_rw:?}"
    );

    // 3. Rust AB-BA Lock-Order Deadlock via `--concurrency 2` BFS
    let rs_abba = r#"
use std::sync::Mutex;
struct Bank {
    left: Mutex<u64>,
    right: Mutex<u64>,
}
impl Bank {
    fn transfer_lr(&self) {
        let _a = self.left.lock().unwrap();
        let _b = self.right.lock().unwrap();
    }
    fn transfer_rl(&self) {
        let _b = self.right.lock().unwrap();
        let _a = self.left.lock().unwrap();
    }
}
"#;
    let (_, viols_abba) = lint_extracted("bank.rs", rs_abba, "Bank", 2, opts_on);
    assert!(
        viols_abba
            .iter()
            .any(|(k, id)| *k == GraphLintKind::InvariantViolation && id.starts_with("INV_SYNC_NO_ABBA_")),
        "expected Rust AB-BA INV_SYNC_NO_ABBA_* at concurrency=2, got: {viols_abba:?}"
    );

    // 4. Rust blocking `std::sync::Mutex` held across `.await` vs `tokio::sync::Mutex` safe
    let rs_await_buggy = r#"
use std::sync::Mutex;
struct Runner {
    mu: Mutex<u32>,
}
impl Runner {
    async fn work(&self) {
        let _g = self.mu.lock().unwrap();
        do_io().await;
    }
}
"#;
    let (_, viols_aw) = lint_extracted("runner.rs", rs_await_buggy, "Runner", 1, opts_on);
    assert!(
        viols_aw
            .iter()
            .any(|(k, id)| *k == GraphLintKind::InvariantViolation && id == "INV_SYNC_LOCK_ACROSS_AWAIT"),
        "expected INV_SYNC_LOCK_ACROSS_AWAIT, got: {viols_aw:?}"
    );

    let rs_await_safe = r#"
struct Runner {
    mu: tokio::sync::Mutex<u32>,
    std_mu: std::sync::Mutex<u32>,
}
impl Runner {
    async fn work(&self) {
        let _g = self.mu.lock().await;
        do_io().await;
        let sg = self.std_mu.lock().unwrap();
        drop(sg);
        do_io().await;
    }
}
"#;
    let rep_aw_ok = scan_sources_with_options([("runner.rs", rs_await_safe)], opts_on);
    assert!(
        !rep_aw_ok.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "tokio::sync::Mutex and dropped std::sync::Mutex before .await must be 0 FP, got: {:?}",
        rep_aw_ok.findings
    );
}

#[test]
fn test_sync_primitive_fsm_100pct_alpha_invariant() {
    let opts = ScanOptions::default();
    let go_alpha = r#"
package z9
import "sync"
type Q7 struct {
    x1 sync.Mutex
    x2 sync.Mutex
    z3 chan struct{}
}
func (q *Q7) F1(b bool) error {
    q.x1.Lock()
    if b {
        return e1
    }
    q.x2.Lock()
    q.x2.Unlock()
    q.x1.Unlock()
    return nil
}
func (q *Q7) F2() {
    q.x2.Lock()
    defer q.x2.Unlock()
    q.x1.Lock()
    defer q.x1.Unlock()
}
func (q *Q7) F3() {
    close(q.z3)
}
func (q *Q7) F4() {
    close(q.z3)
}
"#;
    let rep = scan_sources_with_options([("q7.go", go_alpha)], opts);
    let pats: Vec<&str> = rep
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::SyncPrimitiveHazard)
        .flat_map(|f| f.patterns.iter().map(String::as_str))
        .collect();
    assert!(pats.contains(&"go_lock_early_return_leak"), "missing leak: {pats:?}");
    assert!(pats.contains(&"go_abba_lock_order"), "missing abba: {pats:?}");
    assert!(pats.contains(&"go_chan_double_close"), "missing double_close: {pats:?}");

    let (_, viols) = lint_extracted("q7.go", go_alpha, "Q7", 2, opts);
    assert!(viols.iter().any(|(_, id)| id.starts_with("INV_SYNC_LOCK_BALANCED_")));
    assert!(viols.iter().any(|(_, id)| id.starts_with("INV_SYNC_NO_ABBA_")));
    assert!(viols.iter().any(|(_, id)| id == "INV_SYNC_NO_DOUBLE_CLOSE"));
}

#[test]
fn test_go_unbuffered_chan_cancel_leak_zero_wordlist_paired_and_orthogonal() {
    let opts_on = ScanOptions::default();
    let opts_off = ScanOptions {
        disable_sync_primitive_fsm: true,
        ..ScanOptions::default()
    };

    // 1. Positive (100% alpha-renamed identifiers: Z9, M7, p1, x2, v4 — ZERO wordlists!)
    let go_leak_alpha = r#"
package p9
type Z9 struct {
    a1 int
}
func (z *Z9) M7(p1 chan struct{}) int {
    x2 := make(chan int)
    go func() {
        x2 <- 42
    }()
    select {
    case <-p1:
        return 1
    case v4 := <-x2:
        return v4
    }
}
func StandaloneK3(q1 chan struct{}) int {
    y8 := make(chan int, 0)
    go func() {
        y8 <- 7
    }()
    if len(q1) > 0 {
        return 0
    }
    return <-y8
}
"#;
    let rep_pos = scan_sources_with_options([("z9.go", go_leak_alpha)], opts_on);
    let leak_hits: Vec<_> = rep_pos
        .findings
        .iter()
        .filter(|f| {
            f.kind == FindingKind::SyncPrimitiveHazard
                && f.patterns.iter().any(|p| p == "go_unbuffered_chan_cancel_leak")
        })
        .collect();
    assert_eq!(
        leak_hits.len(),
        2,
        "expected both method Z9.M7 and standalone StandaloneK3 unbuffered chan cancel-leaks, got: {leak_hits:?}"
    );
    let (_, viols_pos) = lint_extracted("z9.go", go_leak_alpha, "Z9", 1, opts_on);
    assert!(
        viols_pos.iter().any(|(k, id)| *k == GraphLintKind::InvariantViolation
            && id == "INV_SYNC_NO_CHAN_CANCEL_LEAK"),
        "expected INV_SYNC_NO_CHAN_CANCEL_LEAK on Z9, got: {viols_pos:?}"
    );
    let rep_off = scan_sources_with_options([("z9.go", go_leak_alpha)], opts_off);
    assert!(
        !rep_off.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "--no-sync-fsm must suppress go_unbuffered_chan_cancel_leak"
    );

    // 2. Negative controls (MUST ALL be 0 FP):
    //    - buffered `make(chan int, 1)`
    //    - sender wrapped in multi-case `select { case c <- 1: case <-p1: }` or `default:`
    //    - `defer close(c)` done signal (no blocking send)
    //    - parent always consumes `<-c` (or `defer func() { <-c }()`)
    //    - channel escapes via return / external call / sibling consumer goroutine
    let go_safe = r#"
package p9
type SafeZ9 struct {
    out chan int
}
func (z *SafeZ9) Buffered(p1 chan struct{}) int {
    x2 := make(chan int, 1)
    go func() {
        x2 <- 42
    }()
    select {
    case <-p1:
        return 1
    case v4 := <-x2:
        return v4
    }
}
func (z *SafeZ9) SenderSelectAbort(p1 chan struct{}) int {
    x2 := make(chan int)
    go func() {
        select {
        case x2 <- 42:
        case <-p1:
        }
    }()
    select {
    case <-p1:
        return 1
    case v4 := <-x2:
        return v4
    }
}
func (z *SafeZ9) SenderNonBlocking(p1 chan struct{}) int {
    x2 := make(chan int)
    go func() {
        select {
        case x2 <- 42:
        default:
        }
    }()
    select {
    case <-p1:
        return 1
    case v4 := <-x2:
        return v4
    }
}
func (z *SafeZ9) CloseOnlySignal(p1 chan struct{}) int {
    x2 := make(chan struct{})
    go func() {
        defer close(x2)
    }()
    select {
    case <-p1:
        return 1
    case <-x2:
        return 0
    }
}
func (z *SafeZ9) AlwaysConsumed(p1 chan struct{}) int {
    x2 := make(chan int)
    go func() {
        x2 <- 9
    }()
    select {
    case <-p1:
        // does not return, falls through to consume
    case v := <-x2:
        return v
    }
    return <-x2
}
func (z *SafeZ9) DeferredDrain(p1 chan struct{}) int {
    x2 := make(chan int)
    go func() {
        x2 <- 9
    }()
    defer func() { <-x2 }()
    if len(p1) > 0 {
        return 1
    }
    return 0
}
func (z *SafeZ9) EscapesReturn() chan int {
    x2 := make(chan int)
    go func() {
        x2 <- 9
    }()
    return x2
}
"#;
    let rep_safe = scan_sources_with_options([("safe.go", go_safe)], opts_on);
    assert!(
        !rep_safe.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "all 7 safe Go channel idioms must be 0 FP, got: {:?}",
        rep_safe.findings
    );

    // 3. Strict Formal Product Orthogonality: enabling sync FSM on a struct with a guarded
    //    idempotent `Close()` + business state MUST NOT perturb ANY non-sync violation!
    let go_ortho = r#"
package ortho
import "sync"
type Svc struct {
    mu     sync.Mutex
    closed bool
    active bool
}
func (s *Svc) Start() {
    if !s.closed {
        s.active = true
    }
}
func (s *Svc) Close() {
    if !s.closed {
        s.closed = true
        s.active = false
    }
}
func (s *Svc) BuggySync(p1 chan struct{}) int {
    x2 := make(chan int)
    go func() {
        x2 <- 1
    }()
    select {
    case <-p1:
        return 1
    case v := <-x2:
        return v
    }
}
"#;
    let (_, viols_off) = lint_extracted("ortho.go", go_ortho, "Svc", 2, opts_off);
    let (_, viols_on) = lint_extracted("ortho.go", go_ortho, "Svc", 2, opts_on);
    let non_sync_on: Vec<_> = viols_on
        .iter()
        .filter(|(_, id)| {
            let base = id.strip_prefix("CONCURRENT_").unwrap_or(id);
            !base.starts_with("INV_SYNC_")
        })
        .cloned()
        .collect();
    assert_eq!(
        non_sync_on, viols_off,
        "orthogonal sync_check_* flows must leave non-sync violations 100% identical to OFF"
    );
    assert!(
        viols_on.iter().any(|(_, id)| id == "INV_SYNC_NO_CHAN_CANCEL_LEAK"),
        "ON must still catch INV_SYNC_NO_CHAN_CANCEL_LEAK, got: {viols_on:?}"
    );
}

#[test]
fn test_java_protocol_fsm_paired_and_alpha_invariant() {
    let opts_on = ScanOptions::default();
    let opts_off = ScanOptions {
        disable_sync_primitive_fsm: true,
        ..ScanOptions::default()
    };

    // 1. Java Locks, Monitors, DCL, Improper Locking, Resources, TempFile, Tx — ALL alpha-renamed (`Q8`, `x1`, `x2`, `m1`..`m9`)
    let java_buggy = r#"
import java.io.*;
import java.sql.*;
import java.util.concurrent.locks.*;

public class Q8 {
    private final ReentrantLock x1 = new ReentrantLock();
    private final ReentrantReadWriteLock x2 = new ReentrantReadWriteLock();
    private final Object x3 = new Object();
    private final Object x4 = new Object();
    private static Object x5 = null;
    private int x6 = 0;

    public void m1(boolean f) {
        x1.lock();
        if (f) {
            return;
        }
        x1.unlock();
    }

    public void m2() {
        x1.lock();
        x1.lock();
        try {
            x6++;
        } finally {
            x1.unlock();
        }
    }

    public void m3() {
        x1.lock();
        x1.unlock();
        x1.unlock();
    }

    public void m4() {
        x2.readLock().lock();
        try {
            x2.writeLock().lock();
            x2.writeLock().unlock();
        } finally {
            x2.readLock().unlock();
        }
    }

    public void m5a() {
        synchronized (x3) {
            synchronized (x4) {
                x6 = 1;
            }
        }
    }

    public void m5b() {
        synchronized (x4) {
            synchronized (x3) {
                x6 = 2;
            }
        }
    }

    public static Object m6() {
        if (x5 == null) {
            synchronized (Q8.class) {
                if (x5 == null) {
                    x5 = new Object();
                }
            }
        }
        return x5;
    }

    public void m7() {
        Object z1 = new Object();
        synchronized (z1) {
            x6 = 3;
        }
    }

    public void m8_unlocked() {
        x6 = 4;
    }

    public int m9(String p) throws Exception {
        FileInputStream z2 = new FileInputStream(p);
        return z2.read();
    }

    public void m10() throws Exception {
        File z3 = File.createTempFile("a", ".b");
        z3.exists();
    }

    public void m11(Connection z4) throws Exception {
        z4.setAutoCommit(false);
        z4.commit();
    }
}
"#;
    let rep_buggy = scan_sources_with_options([("Q8.java", java_buggy)], opts_on);
    let patterns: std::collections::BTreeSet<&str> = rep_buggy
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::SyncPrimitiveHazard)
        .flat_map(|f| f.patterns.iter().map(String::as_str))
        .collect();
    for expected in [
        "java_lock_leak",
        "java_double_lock",
        "java_double_unlock",
        "java_rwlock_upgrade",
        "java_abba_lock_order",
        "java_dcl_missing_volatile",
        "java_improper_locking",
        "java_local_resource_leak",
        "java_temp_file_cleanup_leak",
        "java_tx_leak",
    ] {
        assert!(
            patterns.contains(expected),
            "expected Java alpha-invariant pattern `{expected}`, got: {patterns:?}\nfindings: {:?}",
            rep_buggy.findings
        );
    }

    // OFF toggle suppresses every SyncPrimitiveHazard
    let rep_off = scan_sources_with_options([("Q8.java", java_buggy)], opts_off);
    assert!(
        !rep_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "OFF must suppress Java SyncPrimitiveHazard, got: {:?}",
        rep_off.findings
    );

    // Tier 2 FlowIR formal BFS + `--concurrency 2` must catch AB-BA & protocol invariants!
    let (_, viols_buggy) = lint_extracted("Q8.java", java_buggy, "Q8", 2, opts_on);
    for inv_prefix in [
        "INV_SYNC_NO_ABBA_",
        "INV_SYNC_NO_DOUBLE_UNLOCK",
        "INV_SYNC_DCL_VOLATILE",
        "INV_SYNC_PROPER_LOCKING",
        "INV_SYNC_RESOURCE_CLOSED",
    ] {
        assert!(
            viols_buggy.iter().any(|(_, id)| {
                let base = id.strip_prefix("CONCURRENT_").unwrap_or(id);
                base.starts_with(inv_prefix)
            }),
            "expected Java Tier 2 invariant `{inv_prefix}*`, got: {viols_buggy:?}"
        );
    }

    // Paired clean Java class: 0 SyncPrimitiveHazard & 0 FlowIR violations!
    let java_fixed = r#"
import java.io.*;
import java.sql.*;
import java.util.concurrent.locks.*;

public class Q8 {
    private final ReentrantLock x1 = new ReentrantLock();
    private final ReentrantReadWriteLock x2 = new ReentrantReadWriteLock();
    private final Object x3 = new Object();
    private final Object x4 = new Object();
    private static volatile Object x5 = null;
    private int x6 = 0;

    public void m1(boolean f) {
        x1.lock();
        try {
            if (f) {
                return;
            }
            x6++;
        } finally {
            x1.unlock();
        }
    }

    public void m1_multi_and_trylock() {
        if (x1.tryLock()) {
            try {
                x6++;
            } finally {
                x1.unlock();
            }
        }
    }

    public void m1_ordered_pair() {
        x1.lock();
        x2.readLock().lock();
        try {
            int v = x6;
        } finally {
            x2.readLock().unlock();
            x1.unlock();
        }
    }

    public void m4() {
        x2.readLock().lock();
        try {
            int r = x6;
        } finally {
            x2.readLock().unlock();
        }
    }

    public void m5a() {
        synchronized (x3) {
            synchronized (x4) {
                x6 = 1;
            }
        }
    }

    public void m5b() {
        synchronized (x3) {
            synchronized (x4) {
                x6 = 2;
            }
        }
    }

    public static Object m6() {
        if (x5 == null) {
            synchronized (Q8.class) {
                if (x5 == null) {
                    x5 = new Object();
                }
            }
        }
        return x5;
    }

    public int m9(String p) throws Exception {
        try (FileInputStream z2 = new FileInputStream(p)) {
            return z2.read();
        }
    }

    public int m9b(String p) throws Exception {
        FileInputStream z2 = null;
        try {
            z2 = new FileInputStream(p);
            return z2.read();
        } finally {
            if (z2 != null) {
                z2.close();
            }
        }
    }

    public void m10() throws Exception {
        File z3 = File.createTempFile("a", ".b");
        z3.deleteOnExit();
    }

    public void m11(Connection z4) throws Exception {
        z4.setAutoCommit(false);
        try {
            z4.commit();
        } catch (Exception e) {
            z4.rollback();
            throw e;
        }
    }
}
"#;
    let rep_fixed = scan_sources_with_options([("Q8.java", java_fixed)], opts_on);
    assert!(
        !rep_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "clean Java protocol idioms must yield 0 FP, got: {:?}",
        rep_fixed.findings
    );
    let (_, viols_fixed) = lint_extracted("Q8.java", java_fixed, "Q8", 2, opts_on);
    assert!(
        viols_fixed.is_empty(),
        "clean Java Tier 2 FlowIR must yield 0 violations, got: {viols_fixed:?}"
    );
}

#[test]
fn test_python_protocol_fsm_paired_and_alpha_invariant() {
    let opts_on = ScanOptions::default();
    let opts_off = ScanOptions {
        disable_sync_primitive_fsm: true,
        ..ScanOptions::default()
    };

    // 100% alpha-renamed Python class `P7`
    let py_buggy = r#"
import asyncio
import threading

class P7:
    def __init__(self):
        self.x1 = threading.Lock()
        self.x2 = threading.Lock()

    def m1(self, f):
        self.x1.acquire()
        if f:
            return -1
        self.x1.release()
        return 0

    def m2(self):
        self.x1.acquire()
        self.x1.acquire()
        self.x1.release()

    async def m3(self, q):
        with self.x1:
            await q()

    def m4a(self):
        with self.x1:
            with self.x2:
                pass

    def m4b(self):
        with self.x2:
            with self.x1:
                pass

    def m5(self, p):
        z1 = open(p, "r")
        return z1.read()

    async def m6(self, q):
        try:
            await q()
        except BaseException:
            return None
"#;
    let rep_buggy = scan_sources_with_options([("p7.py", py_buggy)], opts_on);
    let patterns: std::collections::BTreeSet<&str> = rep_buggy
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::SyncPrimitiveHazard)
        .flat_map(|f| f.patterns.iter().map(String::as_str))
        .collect();
    for expected in [
        "py_lock_leak",
        "py_double_lock",
        "py_blocking_lock_across_await",
        "py_abba_lock_order",
        "py_local_resource_leak",
        "py_swallowed_cancelled_error",
    ] {
        assert!(
            patterns.contains(expected),
            "expected Python alpha-invariant pattern `{expected}`, got: {patterns:?}\nfindings: {:?}",
            rep_buggy.findings
        );
    }
    let rep_off = scan_sources_with_options([("p7.py", py_buggy)], opts_off);
    assert!(
        !rep_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "OFF must suppress Python SyncPrimitiveHazard"
    );

    let (_, viols_buggy) = lint_extracted("p7.py", py_buggy, "P7", 2, opts_on);
    for inv_prefix in [
        "INV_SYNC_NO_ABBA_",
        "INV_SYNC_LOCK_ACROSS_AWAIT",
        "INV_SYNC_RESOURCE_CLOSED",
        "INV_SYNC_CANCEL_PROPAGATED",
    ] {
        assert!(
            viols_buggy.iter().any(|(_, id)| {
                let base = id.strip_prefix("CONCURRENT_").unwrap_or(id);
                base.starts_with(inv_prefix)
            }),
            "expected Python Tier 2 invariant `{inv_prefix}*`, got: {viols_buggy:?}"
        );
    }

    let py_fixed = r#"
import asyncio
import threading

class P7:
    def __init__(self):
        self.x1 = threading.Lock()
        self.x2 = threading.Lock()
        self.x3 = asyncio.Lock()

    def m1(self, f):
        with self.x1:
            if f:
                return -1
            return 0

    def m2(self):
        self.x1.acquire()
        try:
            pass
        finally:
            self.x1.release()

    async def m3(self, q):
        async with self.x3:
            await q()

    def m4a(self):
        with self.x1:
            with self.x2:
                pass

    def m4b(self):
        with self.x1:
            with self.x2:
                pass

    def m5(self, p):
        with open(p, "r") as z1:
            return z1.read()

    async def m6(self, q):
        try:
            await q()
        except Exception:
            return None

    async def m7(self, q):
        try:
            await q()
        except BaseException:
            raise
"#;
    let rep_fixed = scan_sources_with_options([("p7.py", py_fixed)], opts_on);
    assert!(
        !rep_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "clean Python protocol idioms must yield 0 FP, got: {:?}",
        rep_fixed.findings
    );
    let (_, viols_fixed) = lint_extracted("p7.py", py_fixed, "P7", 2, opts_on);
    assert!(
        viols_fixed.is_empty(),
        "clean Python Tier 2 FlowIR must yield 0 violations, got: {viols_fixed:?}"
    );
}

#[test]
fn test_ts_and_go_protocol_fsm_paired_and_alpha_invariant() {
    let opts_on = ScanOptions::default();
    let opts_off = ScanOptions {
        disable_sync_primitive_fsm: true,
        ..ScanOptions::default()
    };

    // 1. TypeScript: positional Promise settler binding (`(a1, b2)`) + `fs.promises.open` leak
    let ts_buggy = r#"
import * as fs from "fs";

export class T6 {
    m1(x: boolean): Promise<number> {
        return new Promise((a1, b2) => {
            if (x) {
                return;
            }
            a1(42);
        });
    }

    async m2(p: string): Promise<string> {
        const z1 = await fs.promises.open(p, "r");
        return z1.readFile("utf8");
    }
}
"#;
    let rep_ts_buggy = scan_sources_with_options([("t6.ts", ts_buggy)], opts_on);
    let ts_patterns: std::collections::BTreeSet<&str> = rep_ts_buggy
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::SyncPrimitiveHazard)
        .flat_map(|f| f.patterns.iter().map(String::as_str))
        .collect();
    assert!(
        ts_patterns.contains("ts_unsettled_promise")
            && ts_patterns.contains("ts_local_resource_leak"),
        "expected TS alpha-invariant patterns, got: {ts_patterns:?}\nfindings: {:?}",
        rep_ts_buggy.findings
    );
    let rep_ts_off = scan_sources_with_options([("t6.ts", ts_buggy)], opts_off);
    assert!(
        !rep_ts_off
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "OFF must suppress TS SyncPrimitiveHazard"
    );
    let (_, viols_ts_buggy) = lint_extracted("t6.ts", ts_buggy, "T6", 1, opts_on);
    assert!(
        viols_ts_buggy.iter().any(|(_, id)| id == "INV_SYNC_PROMISE_SETTLED")
            && viols_ts_buggy.iter().any(|(_, id)| id == "INV_SYNC_RESOURCE_CLOSED"),
        "expected TS Tier 2 invariants, got: {viols_ts_buggy:?}"
    );

    let ts_fixed = r#"
import * as fs from "fs";

export class T6 {
    m1(x: boolean): Promise<number> {
        return new Promise((a1, b2) => {
            if (x) {
                b2(new Error("e"));
                return;
            }
            a1(42);
        });
    }

    m1_cb(fn: (cb: () => void) => void): Promise<void> {
        return new Promise((a1) => {
            fn(() => a1());
        });
    }

    async m2(p: string): Promise<string> {
        const z1 = await fs.promises.open(p, "r");
        try {
            return await z1.readFile("utf8");
        } finally {
            await z1.close();
        }
    }
}
"#;
    let rep_ts_fixed = scan_sources_with_options([("t6.ts", ts_fixed)], opts_on);
    assert!(
        !rep_ts_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "clean TS Promise & FileHandle must yield 0 FP, got: {:?}",
        rep_ts_fixed.findings
    );
    let (_, viols_ts_fixed) = lint_extracted("t6.ts", ts_fixed, "T6", 1, opts_on);
    assert!(
        viols_ts_fixed.is_empty(),
        "clean TS Tier 2 FlowIR must yield 0 violations, got: {viols_ts_fixed:?}"
    );

    // 2. Go Local Resource & Tx Leak (alpha-renamed `G5`, `z1`, `z2`, `e1`)
    let go_buggy = r#"
package p9
import (
    "os"
    "time"
)
type G5 struct {
    k int
}
func (g *G5) M1(p string, b bool) error {
    z1, e1 := os.Open(p)
    if e1 != nil {
        return e1
    }
    if b {
        return errX
    }
    z1.Close()
    return nil
}
func (g *G5) M2() {
    z2 := time.NewTicker(time.Second)
    <-z2.C
}
"#;
    let rep_go_buggy = scan_sources_with_options([("g5.go", go_buggy)], opts_on);
    let go_res_hits: Vec<_> = rep_go_buggy
        .findings
        .iter()
        .filter(|f| {
            f.kind == FindingKind::SyncPrimitiveHazard
                && f.patterns.iter().any(|p| p == "go_local_resource_leak")
        })
        .collect();
    assert_eq!(
        go_res_hits.len(),
        2,
        "expected 2 Go local resource leaks (os.Open + NewTicker), got: {go_res_hits:?}"
    );
    let (_, viols_go_buggy) = lint_extracted("g5.go", go_buggy, "G5", 1, opts_on);
    assert!(
        viols_go_buggy
            .iter()
            .any(|(_, id)| id == "INV_SYNC_RESOURCE_CLOSED"),
        "expected Go Tier 2 INV_SYNC_RESOURCE_CLOSED, got: {viols_go_buggy:?}"
    );

    let go_fixed = r#"
package p9
import (
    "os"
    "time"
)
type G5 struct {
    k int
}
func (g *G5) M1(p string, b bool) error {
    z1, e1 := os.Open(p)
    if e1 != nil {
        return e1
    }
    defer z1.Close()
    if b {
        return errX
    }
    return nil
}
func (g *G5) M2() {
    z2 := time.NewTicker(time.Second)
    defer z2.Stop()
    <-z2.C
}
"#;
    let rep_go_fixed = scan_sources_with_options([("g5.go", go_fixed)], opts_on);
    assert!(
        !rep_go_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "clean Go defer Close/Stop must yield 0 FP, got: {:?}",
        rep_go_fixed.findings
    );
    let (_, viols_go_fixed) = lint_extracted("g5.go", go_fixed, "G5", 1, opts_on);
    assert!(
        viols_go_fixed.is_empty(),
        "clean Go Tier 2 FlowIR must yield 0 violations, got: {viols_go_fixed:?}"
    );
}

#[test]
fn test_issue24_rust_lock_held_wake_go_waitgroup_java_tempfile_wrap_and_2hop_abba() {
    let opts_on = ScanOptions::default();

    // 1. Rust P1: calling `waker.wake()` / `notify_waiters()` while holding std::sync::Mutex (vs drop first)
    let rust_buggy = r#"
use std::sync::Mutex;
use std::task::Waker;
pub struct B9 {
    x1: Mutex<Option<Waker>>,
}
impl B9 {
    pub fn fire(&self) {
        let mut g = self.x1.lock().unwrap();
        if let Some(w) = g.take() {
            w.wake();
        }
    }
}
"#;
    let rust_fixed = r#"
use std::sync::Mutex;
use std::task::Waker;
pub struct B9 {
    x1: Mutex<Option<Waker>>,
}
impl B9 {
    pub fn fire(&self) {
        let mut g = self.x1.lock().unwrap();
        let w = g.take();
        drop(g);
        if let Some(w) = w {
            w.wake();
        }
    }
}
"#;
    let rb = scan_sources_with_options([("b9.rs", rust_buggy)], opts_on);
    assert!(
        rb.findings.iter().any(|f| {
            f.kind == FindingKind::SyncPrimitiveHazard
                && f.patterns.iter().any(|p| p == "rust_lock_held_blocking_wake")
        }),
        "expected rust_lock_held_blocking_wake, got: {:?}",
        rb.findings
    );
    let (_, rvb) = lint_extracted("b9.rs", rust_buggy, "B9", 1, opts_on);
    assert!(
        rvb.iter().any(|(_, id)| id == "INV_SYNC_NO_LOCK_HELD_BLOCK"),
        "expected INV_SYNC_NO_LOCK_HELD_BLOCK, got: {rvb:?}"
    );
    let rf = scan_sources_with_options([("b9.rs", rust_fixed)], opts_on);
    assert!(
        !rf.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "dropping guard before wake() must be 0 FP, got: {:?}",
        rf.findings
    );

    // 2. Go P3: sync.WaitGroup Add inside goroutine & early-return missing Done() (vs clean Add + defer Done)
    let go_wg_buggy = r#"
package p9
import "sync"
type W9 struct { k int }
func (w *W9) RunBad(flag bool) {
    var z1 sync.WaitGroup
    go func() {
        z1.Add(1)
        defer z1.Done()
    }()
    z1.Wait()
}
func (w *W9) RunLeak(flag bool) {
    var z2 sync.WaitGroup
    z2.Add(1)
    go func() {
        if flag {
            return
        }
        z2.Done()
    }()
    z2.Wait()
}
"#;
    let go_wg_fixed = r#"
package p9
import "sync"
type W9 struct { k int }
func (w *W9) RunOk(flag bool) {
    var z1 sync.WaitGroup
    z1.Add(1)
    go func() {
        defer z1.Done()
        if flag {
            return
        }
    }()
    z1.Wait()
}
"#;
    let gwb = scan_sources_with_options([("w9.go", go_wg_buggy)], opts_on);
    let gw_pats: std::collections::BTreeSet<&str> = gwb
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::SyncPrimitiveHazard)
        .flat_map(|f| f.patterns.iter().map(String::as_str))
        .collect();
    assert!(
        gw_pats.contains("go_waitgroup_add_in_goroutine")
            && gw_pats.contains("go_waitgroup_missing_done"),
        "expected both Go WaitGroup bugs, got: {gw_pats:?}\n{:?}",
        gwb.findings
    );
    let gwf = scan_sources_with_options([("w9.go", go_wg_fixed)], opts_on);
    assert!(
        !gwf.findings.iter().any(|f| f.kind == FindingKind::SyncPrimitiveHazard),
        "clean WaitGroup Add-before-spawn + defer Done must be 0 FP, got: {:?}",
        gwf.findings
    );

    // 3. Java P3: TempFile wrapped in FileOutputStream (closing stream does NOT delete temp file!) + 2-hop AB-BA
    let java_p3_buggy = r#"
import java.io.*;
public class J9 {
    private final Object a = new Object();
    private final Object b = new Object();

    public void writeTmp() throws Exception {
        File f = File.createTempFile("p", ".tmp");
        try (FileOutputStream fos = new FileOutputStream(f)) {
            fos.write(1);
        }
    }

    public void m1() { synchronized (a) { h2(); } }
    public void m2() { synchronized (b) { h1(); } }
    private void h1() { synchronized (a) {} }
    private void h2() { synchronized (b) {} }
}
"#;
    let jp = scan_sources_with_options([("J9.java", java_p3_buggy)], opts_on);
    let jp_pats: std::collections::BTreeSet<&str> = jp
        .findings
        .iter()
        .filter(|f| f.kind == FindingKind::SyncPrimitiveHazard)
        .flat_map(|f| f.patterns.iter().map(String::as_str))
        .collect();
    assert!(
        jp_pats.contains("java_temp_file_cleanup_leak")
            && jp_pats.contains("java_abba_lock_order"),
        "expected Java TempFile stream-wrap leak + 2-hop AB-BA, got: {jp_pats:?}\n{:?}",
        jp.findings
    );
}
