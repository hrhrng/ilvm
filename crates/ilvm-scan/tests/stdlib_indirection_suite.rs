use ilvm_scan::model::{FindingKind, ScanOptions};
use ilvm_scan::scan_sources_with_options;

#[test]
fn java_varhandle_tracks_reversible_int_and_negated_cas_guard() {
    let buggy = r#"
import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;

class VhWorker {
    volatile int active;
    static final VarHandle ACTIVE =
        MethodHandles.lookup().findVarHandle(VhWorker.class, "active", int.class);

    void submit(Runnable r) {
        if ((int) ACTIVE.getAndAdd(this, 1) == 0) {
            try {
                r.run();
            } catch (Throwable ex) {
                throw new RuntimeException(ex);
            }
        }
    }

    void finish() {
        ACTIVE.getAndAdd(this, -1);
    }
}
"#;
    let rep = scan_sources_with_options([("VhWorker.java", buggy)], ScanOptions::default());
    let tear = rep
        .findings
        .iter()
        .find(|f| f.kind == FindingKind::EarlyReturnStateTear);
    assert!(
        tear.is_some() && tear.unwrap().fields.contains(&"active".to_string()),
        "expected VarHandle EarlyReturnStateTear on `active`, got {:?}",
        rep.findings
    );

    let safe_negated_cas = r#"
import java.lang.invoke.MethodHandles;
import java.lang.invoke.VarHandle;

class VhCasGuard {
    volatile int state;
    static final VarHandle STATE =
        MethodHandles.lookup().findVarHandle(VhCasGuard.class, "state", int.class);

    void acquire(Runnable r) {
        if (!STATE.compareAndSet(this, 0, 1)) {
            throw new IllegalStateException("busy");
        }
        try {
            r.run();
        } finally {
            STATE.setRelease(this, 0);
        }
    }
}
"#;
    let rep_safe = scan_sources_with_options(
        [("VhCasGuard.java", safe_negated_cas)],
        ScanOptions::default(),
    );
    assert!(
        !rep_safe
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "negated VarHandle.compareAndSet guard should not FP, got {:?}",
        rep_safe.findings
    );
}

#[test]
fn go_sync_atomic_pointer_functions_and_negated_cas_guard() {
    let buggy = r#"
package demo

import (
	"errors"
	"sync/atomic"
)

type Pool struct {
	inFlight int32
}

func (p *Pool) Acquire(fail bool) error {
	atomic.AddInt32(&p.inFlight, 1)
	if fail {
		return errors.New("boom")
	}
	return nil
}

func (p *Pool) Release() {
	atomic.AddInt32(&p.inFlight, -1)
}
"#;
    let rep = scan_sources_with_options([("pool.go", buggy)], ScanOptions::default());
    let tear = rep
        .findings
        .iter()
        .find(|f| f.kind == FindingKind::EarlyReturnStateTear);
    assert!(
        tear.is_some() && tear.unwrap().fields.contains(&"inFlight".to_string()),
        "expected Go atomic.AddInt32 EarlyReturnStateTear on `inFlight`, got {:?}",
        rep.findings
    );

    let safe_negated_cas = r#"
package demo

import (
	"errors"
	"sync/atomic"
)

type Gate struct {
	busy int32
}

func (g *Gate) Run(work func() error) error {
	if !atomic.CompareAndSwapInt32(&g.busy, 0, 1) {
		return errors.New("busy")
	}
	defer atomic.StoreInt32(&g.busy, 0)
	return work()
}
"#;
    let rep_safe =
        scan_sources_with_options([("gate.go", safe_negated_cas)], ScanOptions::default());
    assert!(
        !rep_safe
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "negated Go atomic.CompareAndSwapInt32 guard should not FP, got {:?}",
        rep_safe.findings
    );

    let monotonic = r#"
package demo

import (
	"errors"
	"sync/atomic"
)

type Counter struct {
	total int64
}

func (c *Counter) Record(fail bool) error {
	atomic.AddInt64(&c.total, 1)
	if fail {
		return errors.New("boom")
	}
	return nil
}
"#;
    let rep_mono = scan_sources_with_options([("counter.go", monotonic)], ScanOptions::default());
    assert!(
        !rep_mono
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "monotonic Go atomic.AddInt64 counter must not FP, got {:?}",
        rep_mono.findings
    );
}

#[test]
fn rust_std_mem_take_clears_field_and_negated_set_insert_eliminates_fp() {
    let mem_take_teardown = r#"
use std::collections::HashMap;

struct Session {
    pending: HashMap<u64, String>,
    active: Option<String>,
}

impl Session {
    fn open(&mut self, id: u64, s: String) {
        self.pending.insert(id, s.clone());
        self.active = Some(s);
    }

    fn close(&mut self) {
        let _ = std::mem::take(&mut self.pending);
        let _ = std::mem::take(&mut self.active);
    }
}
"#;
    let rep_take =
        scan_sources_with_options([("session.rs", mem_take_teardown)], ScanOptions::default());
    assert!(
        !rep_take
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::AsymmetricCleanup),
        "std::mem::take(&mut self.field) should clear both fields in teardown, got {:?}",
        rep_take.findings
    );

    let negated_insert_safe = r#"
use std::collections::HashSet;

struct Deduper {
    seen: HashSet<u64>,
}

impl Deduper {
    fn register(&mut self, id: u64) -> Result<(), &'static str> {
        if !self.seen.insert(id) {
            return Err("duplicate");
        }
        Ok(())
    }
}
"#;
    let rep_guard = scan_sources_with_options(
        [("deduper.rs", negated_insert_safe)],
        ScanOptions::default(),
    );
    assert!(
        !rep_guard
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "if !self.seen.insert(id) return Err should not FP, got {:?}",
        rep_guard.findings
    );
}

#[test]
fn python_exit_stack_enter_context_and_close_tracks_asymmetric_teardown() {
    let py_src = r#"
from contextlib import ExitStack

class ResourceOwner:
    def __init__(self) -> None:
        self._stack: ExitStack = ExitStack()
        self._cache: dict[str, object] = {}

    def open(self, key: str, cm) -> None:
        self._cache[key] = self._stack.enter_context(cm)

    def close(self) -> None:
        self._cache.clear()
"#;
    let rep = scan_sources_with_options([("owner.py", py_src)], ScanOptions::default());
    let asym = rep
        .findings
        .iter()
        .find(|f| f.kind == FindingKind::AsymmetricCleanup);
    assert!(
        asym.is_some() && asym.unwrap().fields.contains(&"_stack".to_string()),
        "expected ExitStack populated via enter_context and unclosed in close() to flag _stack, got {:?}",
        rep.findings
    );
}
