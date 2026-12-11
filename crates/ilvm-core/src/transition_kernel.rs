//! Frozen, language-agnostic Unified Transition IR & State-Transition Judgment Kernel.
//!
//! Architectural role (`INV-ILVM-50`):
//! - Lives strictly inside `layer kernel` (`crates/ilvm-core/src`, `purity: strict`, zero I/O,
//!   zero external dependencies, `#![forbid(unsafe_code)]`, zero AST parser or `AstFinding` imports).
//! - All 5 language frontends (`rust_ast`, `ts_ast`, `py_ast`, `go_ast`, `java_ast`) lower
//!   language-specific syntax and declarative `LibraryModelRegistry` effects into the opaque
//!   algebraic facts of [`TypeLifecycleIr`], [`EarlyFaultTransitionIr`], and
//!   [`SuspendCancelTransitionIr`].
//! - Field IDs and method names are treated strictly as **opaque symbols** (`String` keys only
//!   used for set membership and deterministic `BTreeSet` ordering) — guaranteeing 100%
//!   parametric alpha-invariance by construction (`INV-ILVM-47`).
//! - Verified by randomized differential testing against an explicit finite-state BFS
//!   Naive Reference Oracle (`crates/ilvm-core/tests/transition_kernel_oracle_suite.rs`).

use std::collections::{BTreeMap, BTreeSet};

/// Language-neutral algebraic classification of a state field.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IrFieldKind {
    Collection,
    Timer,
    Handle,
    Option,
    Bool,
    SyncFlag,
    SyncCounter,
    Scalar,
}

impl IrFieldKind {
    /// Parse a frontend field-kind tag into the canonical kernel algebra.
    pub fn from_tag(tag: &str) -> Self {
        match tag {
            "collection" => Self::Collection,
            "timer" => Self::Timer,
            "handle" => Self::Handle,
            "option" => Self::Option,
            "bool" => Self::Bool,
            "atomic_bool" => Self::SyncFlag,
            "atomic_updater_int" | "atomic_counter" => Self::SyncCounter,
            _ => Self::Scalar,
        }
    }

    /// True when this field kind represents a tracked resource / container / nullable handle.
    pub const fn is_resource_kind(self) -> bool {
        matches!(self, Self::Collection | Self::Timer | Self::Handle | Self::Option)
    }

    /// True when this field kind can act as a CALM one-way monotonic latch (`INV-ILVM-47`).
    pub const fn is_monotonic_latch_kind(self) -> bool {
        matches!(self, Self::Bool | Self::SyncFlag | Self::SyncCounter)
    }
}

/// Language-agnostic lifecycle summary of a single opaque field on a type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrResourceField {
    /// Opaque field identifier (never inspected semantically by the kernel).
    pub id: String,
    pub kind: IrFieldKind,
    /// True if at least one method populates / acquires / sets this field.
    pub populated: bool,
    /// True if at least one method clears / releases / resets this field.
    pub cleared_anywhere: bool,
    /// True if at least one method branches / guards on this field.
    pub guarded_anywhere: bool,
    /// True if removed elements from this collection are passed to an effectful release call.
    pub effectfully_removed: bool,
    /// True if any method bulk-clears/drains this collection.
    pub has_bulk_clear: bool,
    /// True if this field is unconditionally treated as an active resource whenever populated
    /// (e.g., `Timer`, `Handle`, or spawned background task handle).
    pub always_tracked_resource: bool,
    /// True if the field requires explicit teardown cleanup (false only when language ownership
    /// semantics guarantee automatic cleanup, e.g., Rust `Drop` on plain owned values or
    /// self-clearing single-flight promises).
    pub requires_explicit_teardown: bool,
}

/// A teardown method and the set of opaque field IDs it clears/releases.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IrTeardownMethod {
    /// Opaque method name (used only for reporting order, never inspected).
    pub name: String,
    pub clears: BTreeSet<String>,
}

/// Precision policy for resource tracking on `Option`/`Collection` fields.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LifecyclePrecision {
    /// Track `always_tracked_resource` fields and any resource-kind field that is cleared or guarded.
    Standard,
    /// Stricter v0.6 precision: `Option` requires explicit `cleared_anywhere` (not guard-only).
    StrictOptionRequiresClear,
}

/// Unified type-level lifecycle IR consumed by the frozen kernel.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeLifecycleIr {
    pub fields: Vec<IrResourceField>,
    pub teardown_methods: Vec<IrTeardownMethod>,
    pub precision: LifecyclePrecision,
    /// When true (Rust `Drop`/teardown asymmetry), only emit `AsymmetricCleanup` if teardown
    /// clears at least one field.
    pub require_non_empty_teardown_clears: bool,
    /// When true, evaluate `MissingTeardownCleanup` for collections with effectful element release
    /// and no bulk clear.
    pub check_missing_teardown: bool,
}

/// Verdict for `ASYMMETRIC_CLEANUP` (`Active ∈ Reach_after_teardown(f)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsymmetricCleanupVerdict {
    pub teardown_names: Vec<String>,
    pub uncleaned_fields: Vec<String>,
    /// True when teardown clears `>= 2` tracked resource-kind fields and omits `1..=2` siblings.
    pub sibling_teardown_omission: bool,
}

/// Combined lifecycle verdict produced by [`evaluate_type_lifecycle`].
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct TypeLifecycleVerdict {
    pub asymmetric_cleanup: Option<AsymmetricCleanupVerdict>,
    pub missing_teardown_fields: Vec<String>,
}

/// Unified early-fault state-tear IR (`Reach_fault \ Reach_happy`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EarlyFaultTransitionIr {
    /// Fields mutated prior to an unguarded fault exit (`throw`, `raise`, `?`, error `return`).
    pub mutated_before_fault: BTreeSet<String>,
    /// Fields explicitly rolled back on the fault exit path (e.g., catch helper, `defer`, `finally`).
    pub rolled_back_on_fault: BTreeSet<String>,
    /// Fields proven to be one-way CALM monotonic latches (`populated && !cleared_anywhere`).
    pub monotonic_latch_fields: BTreeSet<String>,
}

/// Unified async/blocking suspension-point cancellation IR.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SuspendCancelTransitionIr {
    /// Fields mutated before a suspension point (`await`, blocking `select`/channel).
    pub mutated_before_suspend: BTreeSet<String>,
    /// Fields restored on the happy path after the suspension point completes.
    pub restored_after_suspend: BTreeSet<String>,
    /// Fields restored on cancellation (`finally`, `defer`, `Drop`, cancel branch, `BaseException`).
    pub restored_on_cancel: BTreeSet<String>,
}

/// Returns `true` iff `field` is a CALM one-way monotonic latch (`INV-ILVM-47`).
///
/// Monotonic latches transition only `0 -> 1` and are never reset on any method or ancestor path,
/// so remaining `1` on an error exit is not a reversible state tear.
pub const fn is_monotonic_latch(field: &IrResourceField) -> bool {
    field.kind.is_monotonic_latch_kind() && field.populated && !field.cleared_anywhere
}

/// Returns `true` iff `field` is an active tracked resource that must be cleared on teardown.
pub const fn is_tracked_teardown_resource(
    field: &IrResourceField,
    precision: LifecyclePrecision,
) -> bool {
    if !field.requires_explicit_teardown
        || !field.kind.is_resource_kind()
        || !field.populated
    {
        return false;
    }
    match precision {
        LifecyclePrecision::Standard => {
            field.always_tracked_resource || field.cleared_anywhere || field.guarded_anywhere
        }
        LifecyclePrecision::StrictOptionRequiresClear => {
            field.always_tracked_resource
                || (matches!(field.kind, IrFieldKind::Collection)
                    && (field.cleared_anywhere || field.guarded_anywhere))
                || (matches!(field.kind, IrFieldKind::Option) && field.cleared_anywhere)
        }
    }
}

/// Frozen kernel judgment for type-level teardown symmetry (`ASYMMETRIC_CLEANUP`) and
/// missing bulk teardown (`MISSING_TEARDOWN_CLEANUP`).
///
/// Semantics:
/// - Models every tracked resource `f` as a two-state automaton `{Empty, Active}`.
/// - `Acquire` moves `f` from `Empty -> Active` (when `f.populated`).
/// - `Teardown` moves `f` from `Active -> Empty` iff `f ∈ ⋃_{m ∈ teardown_methods} m.clears`.
/// - A violation exists iff `Active` remains reachable after `Teardown` (`f ∈ tracked \ cleared`).
pub fn evaluate_type_lifecycle(ir: &TypeLifecycleIr) -> TypeLifecycleVerdict {
    let field_map: BTreeMap<&str, &IrResourceField> =
        ir.fields.iter().map(|f| (f.id.as_str(), f)).collect();

    let mut verdict = TypeLifecycleVerdict::default();

    if !ir.teardown_methods.is_empty() {
        let mut cleared_in_teardown: BTreeSet<&str> = BTreeSet::new();
        for tm in &ir.teardown_methods {
            for c in &tm.clears {
                cleared_in_teardown.insert(c.as_str());
            }
        }

        let tracked_resources: Vec<&str> = ir
            .fields
            .iter()
            .filter(|f| is_tracked_teardown_resource(f, ir.precision))
            .map(|f| f.id.as_str())
            .collect();

        if !tracked_resources.is_empty()
            && (!ir.require_non_empty_teardown_clears || !cleared_in_teardown.is_empty())
        {
            let cleared_tracked_count = cleared_in_teardown
                .iter()
                .filter(|name| {
                    field_map
                        .get(*name)
                        .is_some_and(|sf| sf.kind.is_resource_kind())
                })
                .count();
            let uncleaned: Vec<String> = tracked_resources
                .into_iter()
                .filter(|name| !cleared_in_teardown.contains(name))
                .map(str::to_string)
                .collect();

            if !uncleaned.is_empty() {
                let teardown_names: Vec<String> =
                    ir.teardown_methods.iter().map(|m| m.name.clone()).collect();
                let sibling_teardown_omission =
                    cleared_tracked_count >= 2 && uncleaned.len() <= 2;
                verdict.asymmetric_cleanup = Some(AsymmetricCleanupVerdict {
                    teardown_names,
                    uncleaned_fields: uncleaned,
                    sibling_teardown_omission,
                });
            }
        }
    }

    if ir.check_missing_teardown {
        let mut missing: BTreeSet<String> = BTreeSet::new();
        for f in &ir.fields {
            if matches!(f.kind, IrFieldKind::Collection)
                && f.populated
                && f.effectfully_removed
                && !f.has_bulk_clear
            {
                missing.insert(f.id.clone());
            }
        }
        verdict.missing_teardown_fields = missing.into_iter().collect();
    }

    verdict
}

/// Frozen kernel judgment for early-return / throw state tear (`EARLY_RETURN_STATE_TEAR`).
///
/// Semantics:
/// - Computes `torn = mutated_before_fault \ (rolled_back_on_fault ∪ monotonic_latch_fields)`.
/// - Returns torn opaque field IDs in deterministic ascending order.
pub fn evaluate_early_fault_tear(ir: &EarlyFaultTransitionIr) -> Vec<String> {
    ir.mutated_before_fault
        .iter()
        .filter(|f| {
            !ir.rolled_back_on_fault.contains(*f) && !ir.monotonic_latch_fields.contains(*f)
        })
        .cloned()
        .collect()
}

/// Frozen kernel judgment for suspension-point cancellation state tear
/// (`ASYNC_AWAIT_CANCEL_UNSAFE`).
///
/// Semantics:
/// - Computes `cancel_torn = (mutated_before_suspend ∩ restored_after_suspend) \ restored_on_cancel`.
/// - Returns torn opaque field IDs in deterministic ascending order.
pub fn evaluate_suspend_cancel_tear(ir: &SuspendCancelTransitionIr) -> Vec<String> {
    ir.mutated_before_suspend
        .iter()
        .filter(|f| {
            ir.restored_after_suspend.contains(*f) && !ir.restored_on_cancel.contains(*f)
        })
        .cloned()
        .collect()
}

/// Collect the set of one-way CALM monotonic latch field IDs from a type's field list.
pub fn collect_monotonic_latches(fields: &[IrResourceField]) -> BTreeSet<String> {
    fields
        .iter()
        .filter(|f| is_monotonic_latch(f))
        .map(|f| f.id.clone())
        .collect()
}
