use ilvm_scan::model::{FindingKind, ScanOptions};
use ilvm_scan::scan_sources_with_options as scan_ast_with_options;

#[test]
fn atomic_integer_field_updater_reversible_counter_flags_unguarded_throw_and_respects_rollback() {
    let buggy = r#"
import java.util.concurrent.atomic.AtomicIntegerFieldUpdater;

class WorkerA {
    volatile int wip;
    static final AtomicIntegerFieldUpdater<WorkerA> WIP =
        AtomicIntegerFieldUpdater.newUpdater(WorkerA.class, "wip");

    void schedule(Runnable exec) {
        if (WIP.getAndIncrement(this) == 0) {
            try {
                exec.run();
            } catch (Throwable ex) {
                throw new RuntimeException(ex);
            }
        }
    }

    void drain() {
        WIP.addAndGet(this, -1);
    }
}
"#;
    let rep = scan_ast_with_options([("WorkerA.java", buggy)], ScanOptions::default());
    let tear = rep
        .findings
        .iter()
        .find(|f| f.kind == FindingKind::EarlyReturnStateTear && f.method_name.as_deref() == Some("schedule"));
    assert!(tear.is_some(), "expected EarlyReturnStateTear on WorkerA.schedule, got {:?}", rep.findings);
    assert!(
        tear.unwrap().fields.contains(&"wip".to_string()),
        "expected `wip` in torn fields, got {:?}",
        tear.unwrap().fields
    );

    let fixed = r#"
import java.util.concurrent.atomic.AtomicIntegerFieldUpdater;

class WorkerB {
    volatile int wip;
    static final AtomicIntegerFieldUpdater<WorkerB> WIP =
        AtomicIntegerFieldUpdater.newUpdater(WorkerB.class, "wip");

    void schedule(Runnable exec) {
        if (WIP.getAndIncrement(this) == 0) {
            try {
                exec.run();
            } catch (Throwable ex) {
                WIP.decrementAndGet(this);
                throw new RuntimeException(ex);
            }
        }
    }

    void drain() {
        WIP.addAndGet(this, -1);
    }
}
"#;
    let rep_fixed = scan_ast_with_options([("WorkerB.java", fixed)], ScanOptions::default());
    assert!(
        !rep_fixed
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "rollback via WIP.decrementAndGet(this) should clear EarlyReturnStateTear, got {:?}",
        rep_fixed.findings
    );
}

#[test]
fn atomic_integer_field_updater_alpha_invariant_and_monotonic_counter_exempt() {
    let renamed = r#"
import java.util.concurrent.atomic.AtomicIntegerFieldUpdater;

class C0 {
    volatile int x0;
    static final AtomicIntegerFieldUpdater<C0> U0 =
        AtomicIntegerFieldUpdater.newUpdater(C0.class, "x0");

    void m0(Runnable f0) {
        if (U0.getAndIncrement(this) == 0) {
            try {
                f0.run();
            } catch (Throwable e0) {
                throw new RuntimeException(e0);
            }
        }
    }

    void m1() {
        U0.addAndGet(this, -1);
    }
}
"#;
    let rep = scan_ast_with_options([("C0.java", renamed)], ScanOptions::default());
    let tear = rep
        .findings
        .iter()
        .find(|f| f.kind == FindingKind::EarlyReturnStateTear);
    assert!(tear.is_some(), "alpha-renamed updater must still flag EarlyReturnStateTear");
    assert_eq!(tear.unwrap().fields, vec!["x0".to_string()]);

    let monotonic = r#"
import java.util.concurrent.atomic.AtomicLongFieldUpdater;

class MetricsCounter {
    volatile long totalCalls;
    static final AtomicLongFieldUpdater<MetricsCounter> TOTAL =
        AtomicLongFieldUpdater.newUpdater(MetricsCounter.class, "totalCalls");

    void call(Runnable r) {
        TOTAL.incrementAndGet(this);
        if (r == null) {
            throw new IllegalArgumentException();
        }
    }
}
"#;
    let rep_mono = scan_ast_with_options([("MetricsCounter.java", monotonic)], ScanOptions::default());
    assert!(
        !rep_mono
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "monotonic counter (never decremented/cleared) must not trigger EarlyReturnStateTear, got {:?}",
        rep_mono.findings
    );
}

#[test]
fn negated_collection_add_guard_eliminates_fp_without_masking_post_guard_tear() {
    let safe_with_guard = r#"
import java.util.Set;
import java.util.HashSet;

class TaskRegistry {
    final Set<Runnable> tasks = new HashSet<>();

    void submit(Runnable r, Runnable exec) {
        if (!tasks.add(r)) {
            throw new IllegalStateException("closed");
        }
        try {
            exec.run();
        } catch (Throwable ex) {
            tasks.remove(r);
            throw new RuntimeException(ex);
        }
    }
}
"#;
    let rep_safe = scan_ast_with_options([("TaskRegistry.java", safe_with_guard)], ScanOptions::default());
    assert!(
        !rep_safe
            .findings
            .iter()
            .any(|f| f.kind == FindingKind::EarlyReturnStateTear),
        "if (!tasks.add(r)) throw should NOT flag tasks when catch rolls back, got {:?}",
        rep_safe.findings
    );

    let buggy_post_guard = r#"
import java.util.Set;
import java.util.HashSet;

class LeakyRegistry {
    final Set<Runnable> tasks = new HashSet<>();

    void submit(Runnable r, Runnable exec) {
        if (!tasks.add(r)) {
            throw new IllegalStateException("closed");
        }
        try {
            exec.run();
        } catch (Throwable ex) {
            throw new RuntimeException(ex);
        }
    }
}
"#;
    let rep_buggy = scan_ast_with_options([("LeakyRegistry.java", buggy_post_guard)], ScanOptions::default());
    let tear = rep_buggy
        .findings
        .iter()
        .find(|f| f.kind == FindingKind::EarlyReturnStateTear);
    assert!(
        tear.is_some() && tear.unwrap().fields.contains(&"tasks".to_string()),
        "post-guard unrolled-back throw MUST still flag tasks, got {:?}",
        rep_buggy.findings
    );
}
