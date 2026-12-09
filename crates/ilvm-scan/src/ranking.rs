//! Deterministic High-SNR Priority Scoring for AST+CFG Radar Findings.
//!
//! Strictly pure, zero-I/O, `#![forbid(unsafe_code)]`, and 100% alpha-invariant on user
//! identifiers: scores are derived solely from bug class, structural AST/CFG evidence tags,
//! severity, and reachability scope — never from user variable/class/method names.

use std::cmp::Ordering;

use crate::model::{AstFinding, FindingKind, Severity};

/// Compute a deterministic 0..=100 Signal-to-Noise Ratio (SNR) priority score for `finding`.
///
/// Calibration tiers (highest precision / real-world impact first):
/// - **95–98**: High-confidence real-world 0-day signatures:
///   - `catch_granularity_mismatch` (Python `BaseException` vs narrow `except` rollback in same class/file)
///   - `sync_reentrant_arm_after_stop` (synchronous re-entrant teardown before unconditional resource/timer arming)
/// - **90–94**: `sibling_teardown_omission` (teardown clears >=2 sibling resources and omits 1–2)
/// - **84–89**: Class/struct `ASYNC_AWAIT_CANCEL_UNSAFE` or `unchecked_abort_after_await`
/// - **78–83**: Class/struct `EARLY_RETURN_STATE_TEAR` and `MISSING_TEARDOWN_CLEANUP`
/// - **70–79**: General `ASYMMETRIC_CLEANUP` and closure/hook ref/resource cancel hazards
/// - **50–55**: `ui_state_flag` (React `useState`-only loading flag without external resources/refs)
/// - **40–48**: `IMPLICIT_FSM` (structural discovery, never outranks direct bug-class alerts)
/// - **30**: `OUTER_STATEFUL_ENUM` (FVDD boundary governance)
pub fn compute_signal_score(finding: &AstFinding) -> u16 {
    let has_pattern = |tag: &str| finding.patterns.iter().any(|p| p == tag);
    let is_closure = finding.caller_scope.as_deref() == Some("closure_unit");
    let is_internal = finding.caller_scope.as_deref() == Some("internal_only");

    let base: i32 = match finding.kind {
        FindingKind::AsyncAwaitCancelUnsafe => {
            if has_pattern("catch_granularity_mismatch") {
                96
            } else if has_pattern("unchecked_abort_after_await") {
                88
            } else if has_pattern("ui_state_flag") || finding.severity == Severity::Medium {
                52
            } else if is_closure {
                74
            } else {
                86
            }
        }
        FindingKind::SyncPrimitiveHazard => {
            if has_pattern("go_double_lock")
                || has_pattern("rust_double_lock")
                || has_pattern("java_double_lock")
                || has_pattern("py_double_lock")
                || has_pattern("go_rwlock_upgrade")
                || has_pattern("rust_rwlock_upgrade")
                || has_pattern("java_rwlock_upgrade")
                || has_pattern("go_abba_lock_order")
                || has_pattern("rust_abba_lock_order")
                || has_pattern("java_abba_lock_order")
                || has_pattern("py_abba_lock_order")
            {
                94
            } else if has_pattern("go_lock_early_return_leak")
                || has_pattern("java_lock_leak")
                || has_pattern("java_double_unlock")
                || has_pattern("py_lock_leak")
                || has_pattern("rust_sync_lock_across_await")
                || has_pattern("rust_lock_held_blocking_wake")
                || has_pattern("py_blocking_lock_across_await")
                || has_pattern("go_chan_double_close")
                || has_pattern("go_unbuffered_chan_cancel_leak")
                || has_pattern("go_waitgroup_add_in_goroutine")
                || has_pattern("go_waitgroup_missing_done")
                || has_pattern("go_lock_set_violation")
                || has_pattern("java_lock_set_violation")
                || has_pattern("java_semaphore_permit_leak")
                || has_pattern("ts_unsettled_promise")
                || has_pattern("py_swallowed_cancelled_error")
            {
                90
            } else {
                84
            }
        }
        FindingKind::EarlyReturnStateTear => {
            if has_pattern("sync_reentrant_arm_after_stop") {
                95
            } else if has_pattern("cross_variant_field_leak") {
                88
            } else if is_closure {
                72
            } else {
                82
            }
        }
        FindingKind::AsymmetricCleanup => {
            if has_pattern("sync_reentrant_arm_after_stop") {
                95
            } else if has_pattern("sibling_teardown_omission") {
                92
            } else if is_closure {
                72
            } else {
                78
            }
        }
        FindingKind::MissingTeardownCleanup => {
            if is_closure {
                74
            } else {
                80
            }
        }
        FindingKind::ImplicitFsm => {
            let mut s = 42;
            if finding.patterns.len() >= 2 {
                s += 2;
            }
            if finding.fields.len() >= 4 {
                s += 2;
            }
            return s.clamp(1, 48) as u16;
        }
        FindingKind::OuterStatefulEnum => return 30,
    };

    let mut score = base;
    if finding.fields.len() >= 2 && !has_pattern("ui_state_flag") {
        score += 2;
    }
    if is_internal {
        score -= 4;
    }
    score.clamp(1, 100) as u16
}

/// Deterministic comparator ordering highest-SNR findings first.
pub fn cmp_by_priority(a: &AstFinding, b: &AstFinding) -> Ordering {
    let kind_tie = |k: FindingKind| -> u8 {
        match k {
            FindingKind::AsyncAwaitCancelUnsafe => 0,
            FindingKind::SyncPrimitiveHazard => 1,
            FindingKind::EarlyReturnStateTear => 2,
            FindingKind::AsymmetricCleanup => 3,
            FindingKind::MissingTeardownCleanup => 4,
            FindingKind::ImplicitFsm => 5,
            FindingKind::OuterStatefulEnum => 6,
        }
    };
    b.signal_score()
        .cmp(&a.signal_score())
        .then_with(|| a.severity.cmp(&b.severity))
        .then_with(|| kind_tie(a.kind).cmp(&kind_tie(b.kind)))
        .then_with(|| a.file.cmp(&b.file))
        .then_with(|| a.line.cmp(&b.line))
        .then_with(|| a.type_name.cmp(&b.type_name))
        .then_with(|| a.method_name.cmp(&b.method_name))
}

/// Return references to `findings` sorted from highest SNR priority to lowest.
pub fn prioritize_findings(findings: &[AstFinding]) -> Vec<&AstFinding> {
    let mut refs: Vec<&AstFinding> = findings.iter().collect();
    refs.sort_by(|a, b| cmp_by_priority(a, b));
    refs
}
