//! First-Principles Synchronization Primitive FSM Projection (`Mutex`, `RwLock`, Go `chan`, `sync.Once`).
//!
//! Models struct/receiver-owned synchronization primitives directly as finite state machines on
//! `FlowIR` — with zero new `FlowIR` primitives, zero user-identifier wordlists (100% alpha-invariant),
//! and zero compiler MIR/SSA dependency:
//! - `Mutex`: `Unlocked <-> Locked` (Go early-return lock leaks, direct & 1-hop Double-Lock,
//!   AB-BA lock-order deadlocks via native `--concurrency 2` BFS, and Rust sync lock held across `.await`).
//! - `RwLock`: `Unlocked | ReadLocked | WriteLocked` (Read->Write / Write->Read / Write->Write
//!   self-deadlocks, including Rust `match` / `if let` scrutinee temporary-guard lifetimes).
//! - Go `chan`: `Open -> Closed` (unguarded Double-Close panic respecting `sync.Once`,
//!   `select { case <-ch: default: close(ch) }`, boolean/atomic/nil guards, and goroutine ownership;
//!   plus asymmetric Send-on-Closed-Channel).
//!
//! Strictly gated behind `ScanOptions::sync_primitive_fsm_enabled()` (`--no-sync-fsm` / `ILVM_SYNC_FSM=0`).

use std::collections::{BTreeMap, BTreeSet};

use syn::spanned::Spanned;
use syn::{Block, Expr, ImplItem, Item, Pat, Stmt};

use crate::extract::{
    AbsCond, AbsStmt, ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm,
    ExtractedInvariant, InvariantOrigin, sanitize_lower_ident_for_sync as sanitize_lower_ident,
};
use crate::go_parser::{GoExpr, GoFile, GoFuncDecl, GoStmt, GoStructDecl, parse_go_file};
use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, Language, Severity, TypeStateMatrix,
};
use crate::workspace::{
    go_base_type_name, go_package_key, normalize_rel_path, rust_same_module_family,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LockMode {
    Exclusive,
    Shared,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SyncFieldKind {
    Mutex,
    RwLock,
    Channel,
    Once,
}

#[derive(Debug, Clone)]
pub struct SyncFieldDecl {
    pub key: String,
    pub display_name: String,
    pub ty: String,
    pub kind: SyncFieldKind,
    pub is_embedded: bool,
    pub is_async_lock: bool,
}

#[derive(Debug, Clone)]
pub struct LockOrderEdge {
    pub outer: String,
    pub inner: String,
    pub gate_locks: BTreeSet<String>,
    pub method: String,
    pub file: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct LockSetViolation {
    pub method: String,
    pub field: String,
    pub lock: String,
    pub line: usize,
}

#[derive(Debug, Clone)]
pub struct SyncHazardRecord {
    pub pattern: &'static str,
    pub file: String,
    pub line: usize,
    pub method: String,
    pub fields: Vec<String>,
    pub summary: String,
    pub fix_hint: String,
}

#[derive(Debug, Clone, Default)]
pub struct StructSyncAnalysis {
    pub type_name: String,
    pub file: String,
    pub line: usize,
    pub sync_fields: BTreeMap<String, SyncFieldDecl>,
    pub hazards: Vec<SyncHazardRecord>,
    pub lock_leak_methods: BTreeMap<String, BTreeSet<String>>,
    pub double_lock_methods: BTreeMap<String, BTreeSet<String>>,
    pub rwlock_upgrade_methods: BTreeMap<String, BTreeSet<String>>,
    pub lock_across_await_methods: BTreeMap<String, BTreeSet<String>>,
    pub lock_order_edges: Vec<LockOrderEdge>,
    /// Unordered canonical pairs `(A, B)` with `A < B` having both `A->B` and `B->A` edges
    /// (with disjoint outer gate lock sets).
    pub abba_pairs: BTreeSet<(String, String)>,
    /// Closable channels (`chan T` / `chan<- T`) where at least one method calls `close(s.ch)`.
    pub closable_channels: BTreeSet<String>,
    /// Methods performing unguarded `close(s.ch)` outside single-owner goroutines.
    pub unguarded_close_methods: BTreeMap<String, BTreeSet<String>>,
    /// Methods performing `s.ch <- v` without a lifecycle/closed guard on a closable channel.
    pub unguarded_send_methods: BTreeMap<String, BTreeSet<String>>,
    /// Methods performing guarded `close(s.ch)` (via `sync.Once`, `select`, bool/atomic/nil guard).
    pub guarded_close_methods: BTreeMap<String, BTreeSet<String>>,
    /// Methods spawning a goroutine with an unguarded blocking send onto a function-local
    /// unbuffered `make(chan T)` channel that can be orphaned on an early exit / competing `select`.
    pub chan_cancel_leak_methods: BTreeMap<String, BTreeSet<String>>,
    /// Methods releasing a lock that is not held / double-unlocking on the same execution path.
    pub double_unlock_methods: BTreeMap<String, BTreeSet<String>>,
    /// Methods violating lock discipline (unsynchronized mutation of lock-protected shared state
    /// or locking on a thread-local object).
    pub improper_locking_methods: BTreeMap<String, BTreeSet<String>>,
    /// Methods implementing double-checked locking on a non-`volatile` field.
    pub dcl_volatile_methods: BTreeMap<String, BTreeSet<String>>,
    /// Methods opening a function-local closeable resource/temp-file/transaction without closing
    /// or rolling back on all normal + error/exception exit paths.
    pub local_resource_leak_methods: BTreeMap<String, BTreeSet<String>>,
    /// JS/TS `new Promise((resolve, reject) => ...)` executors with an early exit that never settles.
    pub unsettled_promise_methods: BTreeMap<String, BTreeSet<String>>,
    /// Python `async def` handlers catching `BaseException`/`CancelledError` without re-raising.
    pub swallowed_cancel_methods: BTreeMap<String, BTreeSet<String>>,
    /// Methods calling blocking wake/notify/channel-send while holding a non-async mutex guard (P1).
    pub lock_held_blocking_methods: BTreeMap<String, BTreeSet<String>>,
    /// Methods with Go `sync.WaitGroup` protocol bugs (`Add` inside goroutine or early-return missing `Done`) (P3).
    pub waitgroup_bug_methods: BTreeMap<String, BTreeSet<String>>,
    /// Lock-Set discipline (`guarded_by(L)`) violations projected directly to `ilvm-core` kernel
    /// `guarded_by(lock_L)` state semantics (`INV_LOCK_GUARD_*`).
    pub lock_set_violations: Vec<LockSetViolation>,
    /// Fields inferred to be consistently guarded by a unique lock (`field -> lock_key`).
    pub lock_set_guarded_fields: BTreeMap<String, String>,
    /// True if any method on this struct has a `bool`/atomic/enum closed/stop guard in the same struct.
    pub has_lifecycle_guard_field: bool,
    /// All methods that acquire at least one tracked lock or close/send/spawn on a tracked channel.
    pub touching_methods: BTreeMap<String, usize>,
}

impl StructSyncAnalysis {
    pub fn has_material_sync_activity(&self) -> bool {
        !self.hazards.is_empty()
            || !self.abba_pairs.is_empty()
            || !self.lock_leak_methods.is_empty()
            || !self.double_lock_methods.is_empty()
            || !self.rwlock_upgrade_methods.is_empty()
            || !self.lock_across_await_methods.is_empty()
            || !self.unguarded_close_methods.is_empty()
            || !self.unguarded_send_methods.is_empty()
            || !self.chan_cancel_leak_methods.is_empty()
            || !self.double_unlock_methods.is_empty()
            || !self.improper_locking_methods.is_empty()
            || !self.dcl_volatile_methods.is_empty()
            || !self.local_resource_leak_methods.is_empty()
            || !self.unsettled_promise_methods.is_empty()
            || !self.swallowed_cancel_methods.is_empty()
            || !self.lock_held_blocking_methods.is_empty()
            || !self.waitgroup_bug_methods.is_empty()
            || !self.lock_set_violations.is_empty()
    }

    pub fn has_any_closable_chan_or_lock_ops(&self) -> bool {
        self.has_material_sync_activity()
            || !self.closable_channels.is_empty()
            || !self.lock_order_edges.is_empty()
            || !self.touching_methods.is_empty()
    }
}

fn lock_modes_conflict(held: LockMode, acquiring: LockMode) -> Option<&'static str> {
    match (held, acquiring) {
        (LockMode::Exclusive, LockMode::Exclusive) => Some("double_lock"),
        (LockMode::Shared, LockMode::Exclusive) | (LockMode::Exclusive, LockMode::Shared) => {
            Some("rwlock_upgrade")
        }
        (LockMode::Shared, LockMode::Shared) => None,
    }
}

pub(crate) fn compute_abba_pairs(edges: &[LockOrderEdge]) -> BTreeSet<(String, String)> {
    let mut pairs = BTreeSet::new();
    for e1 in edges {
        for e2 in edges {
            if e1.outer == e2.inner
                && e1.inner == e2.outer
                && e1.outer < e1.inner
                && e1.gate_locks.is_disjoint(&e2.gate_locks)
            {
                pairs.insert((e1.outer.clone(), e1.inner.clone()));
            }
        }
    }
    pairs
}

// ===========================================================================
// PART A: Go Synchronization Primitive Analyzer (`tree-sitter-go` AST)
// ===========================================================================

fn classify_go_sync_type(raw_ty: &str, extended: bool) -> Option<SyncFieldKind> {
    let t = raw_ty.trim().trim_start_matches('*').trim();
    if t == "sync.Mutex" || t == "Mutex" || (extended && t.ends_with(".Mutex")) {
        return Some(SyncFieldKind::Mutex);
    }
    if t == "sync.RWMutex" || t == "RWMutex" || (extended && t.ends_with(".RWMutex")) {
        return Some(SyncFieldKind::RwLock);
    }
    if t == "sync.Once" || t == "Once" || (extended && t.ends_with(".Once")) {
        return Some(SyncFieldKind::Once);
    }
    // Anonymous embedded-mutex struct field (`mu struct { syncutil.Mutex; ... }`):
    // check only embedded type lines inside the inline struct definition (zero wordlists).
    if extended && t.starts_with("struct") && t.contains('{') {
        for line in t.lines() {
            let trimmed = line.split("//").next().unwrap_or("").trim();
            let tok = trimmed.trim_start_matches('*').trim();
            if tok == "sync.RWMutex" || tok == "RWMutex" || tok.ends_with(".RWMutex") {
                return Some(SyncFieldKind::RwLock);
            }
            if tok == "sync.Mutex" || tok == "Mutex" || tok.ends_with(".Mutex") {
                return Some(SyncFieldKind::Mutex);
            }
        }
    }
    // Closable/sendable channel (`chan T` or `chan<- T`), strictly excluding receive-only `<-chan T`.
    if (t.starts_with("chan ") || t.starts_with("chan<-")) && !t.starts_with("<-chan") {
        return Some(SyncFieldKind::Channel);
    }
    None
}

fn go_sync_fields_for_struct(
    st: &GoStructDecl,
    pkg_structs: &BTreeMap<String, &GoStructDecl>,
    extended: bool,
) -> (BTreeMap<String, SyncFieldDecl>, BTreeSet<String>, bool) {
    let mut out = BTreeMap::new();
    let mut wrapper_fields = BTreeSet::new();
    let mut has_lifecycle_flag = false;

    for f in &st.fields {
        if let Some(ref fname) = f.name {
            let trimmed = f.ty.trim();
            if trimmed == "bool" || trimmed == "atomic.Bool" || trimmed == "*atomic.Bool" {
                has_lifecycle_flag = true;
            }
            if let Some(kind) = classify_go_sync_type(&f.ty, extended) {
                out.insert(
                    fname.clone(),
                    SyncFieldDecl {
                        key: fname.clone(),
                        display_name: fname.clone(),
                        ty: f.ty.clone(),
                        kind,
                        is_embedded: false,
                        is_async_lock: false,
                    },
                );
            } else {
                let base = go_base_type_name(&f.ty);
                if base != st.name
                    && let Some(inner_st) = pkg_structs.get(&base)
                {
                    wrapper_fields.insert(fname.clone());
                    for inf in &inner_st.fields {
                        if let Some(ref iname) = inf.name
                            && let Some(kind) = classify_go_sync_type(&inf.ty, extended)
                        {
                            out.entry(iname.clone()).or_insert(SyncFieldDecl {
                                key: iname.clone(),
                                display_name: format!("{fname}.{iname}"),
                                ty: inf.ty.clone(),
                                kind,
                                is_embedded: false,
                                is_async_lock: false,
                            });
                        }
                    }
                }
            }
        } else if let Some(kind) = classify_go_sync_type(&f.ty, extended) {
            let key = match kind {
                SyncFieldKind::Mutex => "__embedded_mutex".to_string(),
                SyncFieldKind::RwLock => "__embedded_rwmutex".to_string(),
                SyncFieldKind::Once => "__embedded_once".to_string(),
                SyncFieldKind::Channel => "__embedded_chan".to_string(),
            };
            let display = f.ty.trim().trim_start_matches('*').to_string();
            out.insert(
                key.clone(),
                SyncFieldDecl {
                    key,
                    display_name: display,
                    ty: f.ty.clone(),
                    kind,
                    is_embedded: true,
                    is_async_lock: false,
                },
            );
        }
    }
    (out, wrapper_fields, has_lifecycle_flag)
}

/// Zero-wordlist Go `sync.Locker` call-site discovery: if methods on receiver `r` invoke BOTH
/// acquire (`Lock`/`RLock`) and release (`Unlock`/`RUnlock`) on `r.<field>` (or embedded `r`),
/// classify `<field>` as a tracked `Mutex`/`RwLock` even when inherited from an embedded struct
/// in another file or wrapped in a custom `sync.Locker` type.
fn infer_go_callsite_sync_fields(
    methods: &[(String, &GoFuncDecl)],
    sync_fields: &mut BTreeMap<String, SyncFieldDecl>,
) {
    // key -> (saw_acq, saw_rel, saw_rw, is_embedded)
    let mut stats: BTreeMap<String, (bool, bool, bool, bool)> = BTreeMap::new();

    fn walk_expr(
        expr: &GoExpr,
        recv: &str,
        stats: &mut BTreeMap<String, (bool, bool, bool, bool)>,
    ) {
        match expr {
            GoExpr::Call { callee, args, .. } => {
                if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                    && args.is_empty()
                    && matches!(field.as_str(), "Lock" | "Unlock" | "RLock" | "RUnlock")
                {
                    let is_acq = matches!(field.as_str(), "Lock" | "RLock");
                    let is_rw = matches!(field.as_str(), "RLock" | "RUnlock");
                    match base.as_ref() {
                        GoExpr::Ident { name, .. } if name == recv => {
                            let e = stats.entry("__embedded_callsite".to_string()).or_default();
                            if is_acq {
                                e.0 = true;
                            } else {
                                e.1 = true;
                            }
                            e.2 |= is_rw;
                            e.3 = true;
                        }
                        GoExpr::Selector {
                            base: root,
                            field: f,
                            ..
                        } if matches!(root.as_ref(), GoExpr::Ident { name, .. } if name == recv) => {
                            let e = stats.entry(f.clone()).or_default();
                            if is_acq {
                                e.0 = true;
                            } else {
                                e.1 = true;
                            }
                            e.2 |= is_rw;
                        }
                        _ => {}
                    }
                }
                walk_expr(callee, recv, stats);
                for a in args {
                    walk_expr(a, recv, stats);
                }
            }
            GoExpr::Selector { base, .. }
            | GoExpr::Unary { expr: base, .. }
            | GoExpr::TypeAssert { base, .. } => walk_expr(base, recv, stats),
            GoExpr::Binary { left, right, .. } => {
                walk_expr(left, recv, stats);
                walk_expr(right, recv, stats);
            }
            GoExpr::Index { base, index, .. } => {
                walk_expr(base, recv, stats);
                walk_expr(index, recv, stats);
            }
            GoExpr::FuncLit { body, .. } => walk_stmts(body, recv, stats),
            _ => {}
        }
    }

    fn walk_stmts(
        stmts: &[GoStmt],
        recv: &str,
        stats: &mut BTreeMap<String, (bool, bool, bool, bool)>,
    ) {
        for s in stmts {
            match s {
                GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
                    walk_stmts(stmts, recv, stats);
                }
                GoStmt::Expr { expr, .. }
                | GoStmt::Defer { call: expr, .. }
                | GoStmt::GoSpawn { call: expr, .. } => walk_expr(expr, recv, stats),
                GoStmt::ShortVarDecl { rhs, .. } | GoStmt::Assign { rhs, .. } => {
                    for r in rhs {
                        walk_expr(r, recv, stats);
                    }
                }
                GoStmt::VarDecl { values, .. } | GoStmt::Return { values, .. } => {
                    for v in values {
                        walk_expr(v, recv, stats);
                    }
                }
                GoStmt::If {
                    init,
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    if let Some(ist) = init {
                        walk_stmts(std::slice::from_ref(ist.as_ref()), recv, stats);
                    }
                    walk_expr(cond, recv, stats);
                    walk_stmts(then_body, recv, stats);
                    walk_stmts(else_body, recv, stats);
                }
                GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => {
                    for c in cases {
                        walk_stmts(&c.body, recv, stats);
                    }
                }
                _ => {}
            }
        }
    }

    for (_, func) in methods {
        if let Some(rvar) = func.receiver.as_ref().and_then(|r| r.var_name.as_deref()) {
            walk_stmts(&func.body, rvar, &mut stats);
        }
    }

    for (k, (saw_acq, saw_rel, saw_rw, is_emb)) in stats {
        if !(saw_acq && saw_rel) {
            continue;
        }
        let kind = if saw_rw {
            SyncFieldKind::RwLock
        } else {
            SyncFieldKind::Mutex
        };
        if is_emb {
            if !sync_fields.contains_key("__embedded_mutex")
                && !sync_fields.contains_key("__embedded_rwmutex")
            {
                let ekey = if saw_rw {
                    "__embedded_rwmutex".to_string()
                } else {
                    "__embedded_mutex".to_string()
                };
                sync_fields.insert(
                    ekey.clone(),
                    SyncFieldDecl {
                        key: ekey,
                        display_name: if saw_rw {
                            "sync.RWMutex".to_string()
                        } else {
                            "sync.Mutex".to_string()
                        },
                        ty: if saw_rw {
                            "sync.RWMutex".to_string()
                        } else {
                            "sync.Mutex".to_string()
                        },
                        kind,
                        is_embedded: true,
                        is_async_lock: false,
                    },
                );
            }
        } else {
            sync_fields.entry(k.clone()).or_insert(SyncFieldDecl {
                key: k.clone(),
                display_name: k,
                ty: if saw_rw {
                    "sync.RWMutex".to_string()
                } else {
                    "sync.Mutex".to_string()
                },
                kind,
                is_embedded: false,
                is_async_lock: false,
            });
        }
    }
}

#[derive(Debug, Clone)]
enum GoSyncOp {
    Lock(String, LockMode, usize),
    Unlock(String),
    CallHelper(String, usize),
}

#[derive(Debug, Clone, Default)]
struct GoMethodSyncSummary {
    /// Locks acquired on entry / main path before any unlock on that lock.
    entry_locks: BTreeMap<String, LockMode>,
    /// Locks unlocked on at least one path (direct or deferred).
    unlocked_any: BTreeSet<String>,
    /// Methods called from inside a `sync.Once.Do` or guarded `if` in some caller.
    called_from_guarded_ctx: bool,
    /// Methods called from an unguarded context in some caller.
    called_from_unguarded_ctx: bool,
}

fn go_resolve_sync_target(
    base: &GoExpr,
    recv: &str,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    wrapper_fields: &BTreeSet<String>,
) -> Option<String> {
    match base {
        GoExpr::Ident { name, .. } if name == recv => {
            if sync_fields.contains_key("__embedded_rwmutex") {
                Some("__embedded_rwmutex".to_string())
            } else if sync_fields.contains_key("__embedded_mutex") {
                Some("__embedded_mutex".to_string())
            } else {
                None
            }
        }
        GoExpr::Selector {
            base: inner, field, ..
        } => match inner.as_ref() {
            GoExpr::Ident { name, .. } if name == recv => {
                if sync_fields.contains_key(field) {
                    Some(field.clone())
                } else if field == "Mutex" && sync_fields.contains_key("__embedded_mutex") {
                    Some("__embedded_mutex".to_string())
                } else if field == "RWMutex" && sync_fields.contains_key("__embedded_rwmutex") {
                    Some("__embedded_rwmutex".to_string())
                } else if field == "Once" && sync_fields.contains_key("__embedded_once") {
                    Some("__embedded_once".to_string())
                } else {
                    None
                }
            }
            GoExpr::Selector {
                base: root,
                field: mid,
                ..
            } if matches!(root.as_ref(), GoExpr::Ident { name, .. } if name == recv)
                && wrapper_fields.contains(mid)
                && sync_fields.contains_key(field) =>
            {
                Some(field.clone())
            }
            _ => None,
        },
        _ => None,
    }
}

fn go_resolve_once_target(
    base: &GoExpr,
    recv: &str,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    wrapper_fields: &BTreeSet<String>,
) -> Option<String> {
    match base {
        GoExpr::Ident { name, .. } if name == recv => {
            if sync_fields.contains_key("__embedded_once") {
                Some("__embedded_once".to_string())
            } else {
                None
            }
        }
        _ => go_resolve_sync_target(base, recv, sync_fields, wrapper_fields)
            .filter(|k| sync_fields.get(k).is_some_and(|d| d.kind == SyncFieldKind::Once)),
    }
}

fn go_resolve_chan_target(
    expr: &GoExpr,
    recv: &str,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    wrapper_fields: &BTreeSet<String>,
) -> Option<String> {
    go_resolve_sync_target(expr, recv, sync_fields, wrapper_fields)
        .filter(|k| sync_fields.get(k).is_some_and(|d| d.kind == SyncFieldKind::Channel))
}

fn go_classify_lock_call(
    callee: &GoExpr,
    recv: &str,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    wrapper_fields: &BTreeSet<String>,
) -> Option<(String, bool, LockMode)> {
    // Returns `(lock_key, is_acquire, mode)`.
    let GoExpr::Selector { base, field, .. } = callee else {
        return None;
    };
    let (is_acquire, mode) = match field.as_str() {
        "Lock" => (true, LockMode::Exclusive),
        "RLock" => (true, LockMode::Shared),
        "Unlock" => (false, LockMode::Exclusive),
        "RUnlock" => (false, LockMode::Shared),
        _ => return None,
    };
    let target = go_resolve_sync_target(base, recv, sync_fields, wrapper_fields)?;
    let decl = sync_fields.get(&target)?;
    if matches!(decl.kind, SyncFieldKind::Mutex | SyncFieldKind::RwLock) {
        Some((target, is_acquire, mode))
    } else {
        None
    }
}

fn go_classify_trylock_call(
    expr: &GoExpr,
    recv: &str,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    wrapper_fields: &BTreeSet<String>,
) -> Option<(String, LockMode, bool)> {
    // Returns `(lock_key, mode, negated)`.
    match expr {
        GoExpr::Unary { op, expr: inner, .. } if op == "!" => {
            go_classify_trylock_call(inner, recv, sync_fields, wrapper_fields)
                .map(|(k, m, neg)| (k, m, !neg))
        }
        GoExpr::Call { callee, .. } => {
            let GoExpr::Selector { base, field, .. } = callee.as_ref() else {
                return None;
            };
            let mode = match field.as_str() {
                "TryLock" => LockMode::Exclusive,
                "TryRLock" => LockMode::Shared,
                _ => return None,
            };
            let target = go_resolve_sync_target(base, recv, sync_fields, wrapper_fields)?;
            let decl = sync_fields.get(&target)?;
            if matches!(decl.kind, SyncFieldKind::Mutex | SyncFieldKind::RwLock) {
                Some((target, mode, false))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn go_cond_mentions_recv_state_or_chan(
    expr: &GoExpr,
    recv: &str,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
) -> bool {
    match expr {
        GoExpr::Selector { base, field, .. } => {
            if matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == recv) {
                // Any receiver field check (`s.closed`, `s.state`, `s.ch != nil`, `s.stopped`)
                // counts as a structural state guard — excluding bare lock calls.
                !sync_fields
                    .get(field)
                    .is_some_and(|d| matches!(d.kind, SyncFieldKind::Mutex | SyncFieldKind::RwLock))
            } else {
                go_cond_mentions_recv_state_or_chan(base, recv, sync_fields)
            }
        }
        GoExpr::Call { callee, args, .. } => {
            // `s.closed.CompareAndSwap(...)`, `s.closed.Swap(...)`, `s.closed.Load()`, `s.isClosed()`
            if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                && matches!(
                    field.as_str(),
                    "CompareAndSwap" | "Swap" | "Load" | "TryLock" | "TryRLock"
                )
                && go_cond_mentions_recv_state_or_chan(base, recv, sync_fields)
            {
                return true;
            }
            if let GoExpr::Selector { base, .. } = callee.as_ref()
                && matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == recv)
            {
                return true;
            }
            args.iter()
                .any(|a| go_cond_mentions_recv_state_or_chan(a, recv, sync_fields))
        }
        GoExpr::Unary { expr: inner, .. } => {
            go_cond_mentions_recv_state_or_chan(inner, recv, sync_fields)
        }
        GoExpr::Binary { left, right, .. } => {
            go_cond_mentions_recv_state_or_chan(left, recv, sync_fields)
                || go_cond_mentions_recv_state_or_chan(right, recv, sync_fields)
        }
        _ => false,
    }
}

fn collect_go_method_summary_stmts(
    stmts: &[GoStmt],
    recv: &str,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    wrapper_fields: &BTreeSet<String>,
    top_level: bool,
    unlocked_so_far: &mut BTreeSet<String>,
    summary: &mut GoMethodSyncSummary,
) {
    for st in stmts {
        match st {
            GoStmt::Block { stmts, .. } => {
                collect_go_method_summary_stmts(
                    stmts,
                    recv,
                    sync_fields,
                    wrapper_fields,
                    top_level,
                    unlocked_so_far,
                    summary,
                );
            }
            GoStmt::GoSpawn { .. } => {
                // Separate goroutine: never part of synchronous caller lock acquisition.
            }
            GoStmt::Defer {
                call: GoExpr::Call { callee, .. },
                ..
            } => {
                if let GoExpr::FuncLit { body, .. } = callee.as_ref() {
                    collect_go_method_summary_stmts(
                        body,
                        recv,
                        sync_fields,
                        wrapper_fields,
                        false,
                        unlocked_so_far,
                        summary,
                    );
                } else if let Some((k, is_acq, _)) =
                    go_classify_lock_call(callee, recv, sync_fields, wrapper_fields)
                    && !is_acq
                {
                    summary.unlocked_any.insert(k);
                }
            }
            GoStmt::Expr {
                expr: GoExpr::Call { callee, args, .. },
                ..
            } => {
                if let Some((k, is_acq, mode)) =
                    go_classify_lock_call(callee, recv, sync_fields, wrapper_fields)
                {
                    if is_acq {
                        if top_level && !unlocked_so_far.contains(&k) {
                            summary.entry_locks.entry(k).or_insert(mode);
                        }
                    } else {
                        unlocked_so_far.insert(k.clone());
                        summary.unlocked_any.insert(k);
                    }
                } else if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                    && field == "Do"
                    && go_resolve_once_target(base, recv, sync_fields, wrapper_fields).is_some()
                    && let Some(GoExpr::FuncLit { body, .. }) = args.first()
                {
                    collect_go_method_summary_stmts(
                        body,
                        recv,
                        sync_fields,
                        wrapper_fields,
                        false,
                        unlocked_so_far,
                        summary,
                    );
                }
            }
            GoStmt::If {
                init,
                then_body,
                else_body,
                ..
            } => {
                if let Some(ist) = init {
                    collect_go_method_summary_stmts(
                        std::slice::from_ref(ist.as_ref()),
                        recv,
                        sync_fields,
                        wrapper_fields,
                        false,
                        unlocked_so_far,
                        summary,
                    );
                }
                let mut u1 = unlocked_so_far.clone();
                collect_go_method_summary_stmts(
                    then_body,
                    recv,
                    sync_fields,
                    wrapper_fields,
                    false,
                    &mut u1,
                    summary,
                );
                let mut u2 = unlocked_so_far.clone();
                collect_go_method_summary_stmts(
                    else_body,
                    recv,
                    sync_fields,
                    wrapper_fields,
                    false,
                    &mut u2,
                    summary,
                );
            }
            GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => {
                for c in cases {
                    let mut uc = unlocked_so_far.clone();
                    collect_go_method_summary_stmts(
                        &c.body,
                        recv,
                        sync_fields,
                        wrapper_fields,
                        false,
                        &mut uc,
                        summary,
                    );
                }
            }
            GoStmt::For { body, .. } => {
                let mut uf = unlocked_so_far.clone();
                collect_go_method_summary_stmts(
                    body,
                    recv,
                    sync_fields,
                    wrapper_fields,
                    false,
                    &mut uf,
                    summary,
                );
            }
            _ => {}
        }
    }
}

#[derive(Debug, Clone)]
struct GoChanCloseSite {
    chan_key: String,
    method: String,
    file: String,
    line: usize,
    is_guarded: bool,
    in_loop: bool,
    same_path_double: bool,
}

fn go_stmts_has_any_break(stmts: &[GoStmt]) -> bool {
    stmts.iter().any(|s| match s {
        GoStmt::Branch { kind, .. } => kind == "break",
        GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
            go_stmts_has_any_break(stmts)
        }
        GoStmt::If {
            then_body,
            else_body,
            ..
        } => go_stmts_has_any_break(then_body) || go_stmts_has_any_break(else_body),
        GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => {
            cases.iter().any(|c| go_stmts_has_any_break(&c.body))
        }
        _ => false,
    })
}

#[derive(Debug, Clone)]
struct GoFieldAccess {
    method: String,
    file: String,
    line: usize,
    is_write: bool,
    held_locks: BTreeSet<String>,
    in_goroutine: bool,
}

fn go_stmts_unlock_key_any(
    stmts: &[GoStmt],
    recv: &str,
    target_key: &str,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    wrapper_fields: &BTreeSet<String>,
) -> bool {
    fn expr_unlocks(
        expr: &GoExpr,
        recv: &str,
        target_key: &str,
        sync_fields: &BTreeMap<String, SyncFieldDecl>,
        wrapper_fields: &BTreeSet<String>,
    ) -> bool {
        match expr {
            GoExpr::Call { callee, args, .. } => {
                if let Some((k, is_acq, _)) =
                    go_classify_lock_call(callee, recv, sync_fields, wrapper_fields)
                    && !is_acq
                    && k == target_key
                {
                    return true;
                }
                expr_unlocks(callee, recv, target_key, sync_fields, wrapper_fields)
                    || args
                        .iter()
                        .any(|a| expr_unlocks(a, recv, target_key, sync_fields, wrapper_fields))
            }
            GoExpr::FuncLit { body, .. } => {
                go_stmts_unlock_key_any(body, recv, target_key, sync_fields, wrapper_fields)
            }
            _ => false,
        }
    }
    stmts.iter().any(|s| match s {
        GoStmt::Expr { expr, .. } | GoStmt::Defer { call: expr, .. } => {
            expr_unlocks(expr, recv, target_key, sync_fields, wrapper_fields)
        }
        GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
            go_stmts_unlock_key_any(stmts, recv, target_key, sync_fields, wrapper_fields)
        }
        GoStmt::If {
            then_body,
            else_body,
            ..
        } => {
            go_stmts_unlock_key_any(then_body, recv, target_key, sync_fields, wrapper_fields)
                || go_stmts_unlock_key_any(else_body, recv, target_key, sync_fields, wrapper_fields)
        }
        GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => cases
            .iter()
            .any(|c| go_stmts_unlock_key_any(&c.body, recv, target_key, sync_fields, wrapper_fields)),
        _ => false,
    })
}

struct GoSyncCfgCtx<'a> {
    type_name: &'a str,
    file: &'a str,
    method_name: &'a str,
    recv: &'a str,
    lock_set_enabled: bool,
    data_fields: &'a BTreeSet<String>,
    sync_fields: &'a BTreeMap<String, SyncFieldDecl>,
    wrapper_fields: &'a BTreeSet<String>,
    method_summaries: &'a BTreeMap<String, GoMethodSyncSummary>,
    has_any_unlock_in_method: &'a BTreeSet<String>,
    caller_held_locks: BTreeSet<String>,
    loop_break_states: Vec<(usize, BTreeMap<String, LockMode>)>,
    field_accesses: &'a mut BTreeMap<String, Vec<GoFieldAccess>>,
    helper_call_locks: &'a mut BTreeMap<String, Vec<(String, BTreeSet<String>)>>,
    chan_close_sites: &'a mut Vec<GoChanCloseSite>,
    analysis: &'a mut StructSyncAnalysis,
    seen_hazards: &'a mut BTreeSet<(String, String, String)>,
}

#[derive(Debug, Clone, Default)]
struct GoSyncPathState {
    held: BTreeMap<String, LockMode>,
    defers: Vec<Vec<GoSyncOp>>,
    local_unlock_closures: BTreeMap<String, BTreeSet<String>>,
    closed_on_path: BTreeSet<String>,
    deferred_close_on_path: BTreeSet<String>,
    guarded_close: bool,
    guarded_send: bool,
    in_loop: bool,
    in_switch_or_select: bool,
    loop_entry_locks: BTreeSet<String>,
    in_goroutine: bool,
    goroutine_defers_close: BTreeSet<String>,
}

impl GoSyncCfgCtx<'_> {
    fn display_field(&self, key: &str) -> String {
        self.sync_fields
            .get(key)
            .map(|d| d.display_name.clone())
            .unwrap_or_else(|| key.to_string())
    }

    fn record_hazard(
        &mut self,
        pattern: &'static str,
        line: usize,
        field_key: &str,
        summary: String,
        fix_hint: String,
    ) {
        let dedup = (
            pattern.to_string(),
            self.method_name.to_string(),
            field_key.to_string(),
        );
        if self.seen_hazards.insert(dedup) {
            self.analysis.hazards.push(SyncHazardRecord {
                pattern,
                file: self.file.to_string(),
                line,
                method: self.method_name.to_string(),
                fields: vec![self.display_field(field_key)],
                summary,
                fix_hint,
            });
        }
    }

    fn apply_lock_acquire(&mut self, state: &mut GoSyncPathState, key: &str, mode: LockMode, line: usize) {
        self.analysis
            .touching_methods
            .entry(self.method_name.to_string())
            .or_insert(line);
        if let Some(&existing_mode) = state.held.get(key) {
            if let Some(conflict) = lock_modes_conflict(existing_mode, mode) {
                let disp = self.display_field(key);
                if conflict == "double_lock" {
                    self.analysis
                        .double_lock_methods
                        .entry(self.method_name.to_string())
                        .or_default()
                        .insert(key.to_string());
                    self.record_hazard(
                        "go_double_lock",
                        line,
                        key,
                        format!(
                            "Go `(*{}).{}()` re-acquires `{disp}` while already holding an exclusive lock on `{disp}` (self-deadlock)",
                            self.type_name, self.method_name
                        ),
                        format!("Release `{disp}` before re-acquiring it or extract an unlocked internal helper."),
                    );
                } else {
                    self.analysis
                        .rwlock_upgrade_methods
                        .entry(self.method_name.to_string())
                        .or_default()
                        .insert(key.to_string());
                    self.record_hazard(
                        "go_rwlock_upgrade",
                        line,
                        key,
                        format!(
                            "Go `(*{}).{}()` acquires conflicting lock mode on RWMutex `{disp}` while already holding `{disp}` (self-deadlock)",
                            self.type_name, self.method_name
                        ),
                        format!("Release the existing RWMutex lock on `{disp}` before upgrading/downgrading."),
                    );
                }
            }
            return;
        }
        // Record directed lock-order edges from all currently held locks to `key`
        for outer in state.held.keys() {
            if outer != key {
                let mut gates = BTreeSet::new();
                for g in state.held.keys() {
                    if g != outer && g != key {
                        gates.insert(g.clone());
                    }
                }
                self.analysis.lock_order_edges.push(LockOrderEdge {
                    outer: outer.clone(),
                    inner: key.to_string(),
                    gate_locks: gates,
                    method: self.method_name.to_string(),
                    file: self.file.to_string(),
                    line,
                });
            }
        }
        state.held.insert(key.to_string(), mode);
    }

    fn apply_helper_call(&mut self, state: &mut GoSyncPathState, helper: &str, line: usize) {
        if helper == self.method_name || state.held.is_empty() {
            return;
        }
        let Some(hsum) = self.method_summaries.get(helper) else {
            return;
        };
        for (hk, &hmode) in &hsum.entry_locks {
            if let Some(&existing_mode) = state.held.get(hk) {
                if let Some(conflict) = lock_modes_conflict(existing_mode, hmode) {
                    let disp = self.display_field(hk);
                    if conflict == "double_lock" {
                        self.analysis
                            .double_lock_methods
                            .entry(self.method_name.to_string())
                            .or_default()
                            .insert(hk.clone());
                        self.record_hazard(
                            "go_double_lock",
                            line,
                            hk,
                            format!(
                                "Go `(*{}).{}()` calls `{helper}()` while holding `{disp}`, which re-acquires `{disp}` (double-lock deadlock)",
                                self.type_name, self.method_name
                            ),
                            format!("Release `{disp}` before calling `{helper}()` or split `{helper}()` into an unlocked helper."),
                        );
                    } else {
                        self.analysis
                            .rwlock_upgrade_methods
                            .entry(self.method_name.to_string())
                            .or_default()
                            .insert(hk.clone());
                        self.record_hazard(
                            "go_rwlock_upgrade",
                            line,
                            hk,
                            format!(
                                "Go `(*{}).{}()` calls `{helper}()` while holding RWMutex `{disp}`, causing conflicting lock acquisition (deadlock)",
                                self.type_name, self.method_name
                            ),
                            format!("Release `{disp}` before calling `{helper}()`."),
                        );
                    }
                }
            } else {
                for outer in state.held.keys() {
                    if outer != hk {
                        let mut gates = BTreeSet::new();
                        for g in state.held.keys() {
                            if g != outer && g != hk {
                                gates.insert(g.clone());
                            }
                        }
                        self.analysis.lock_order_edges.push(LockOrderEdge {
                            outer: outer.clone(),
                            inner: hk.clone(),
                            gate_locks: gates,
                            method: self.method_name.to_string(),
                            file: self.file.to_string(),
                            line,
                        });
                    }
                }
            }
        }
        // Pure unlock-wrapper helper (e.g. `handleErrAndUnlock()`): if `helper` unlocks `k`
        // without acquiring `k` itself, calling `helper` releases `k` from `state.held`!
        if self.lock_set_enabled {
            for uk in &hsum.unlocked_any {
                if !hsum.entry_locks.contains_key(uk) {
                    state.held.remove(uk);
                }
            }
        }
    }

    fn check_exit_leak(&mut self, state: &GoSyncPathState, exit_line: usize) {
        if state.held.is_empty() && state.defers.is_empty() {
            return;
        }
        // Replay defers in Go's exact LIFO order on a cloned lock state.
        let mut exit_state = state.clone();
        let defers = exit_state.defers.clone();
        for batch in defers.iter().rev() {
            for op in batch {
                match op {
                    GoSyncOp::Unlock(k) => {
                        exit_state.held.remove(k);
                    }
                    GoSyncOp::Lock(k, m, l) => {
                        self.apply_lock_acquire(&mut exit_state, k, *m, *l);
                    }
                    GoSyncOp::CallHelper(h, l) => {
                        self.apply_helper_call(&mut exit_state, h, *l);
                    }
                }
            }
        }
        // Only flag leaked locks that ARE unlocked on some other path in this method
        // (excludes intentional `Lock()` / `Acquire()` wrapper methods AND methods where
        // the caller passed the lock already held on entry, e.g. Unlock -> work -> Lock!).
        for held_k in exit_state.held.keys() {
            if self.has_any_unlock_in_method.contains(held_k)
                && !self.caller_held_locks.contains(held_k)
            {
                let disp = self.display_field(held_k);
                self.analysis
                    .lock_leak_methods
                    .entry(self.method_name.to_string())
                    .or_default()
                    .insert(held_k.clone());
                self.record_hazard(
                    "go_lock_early_return_leak",
                    exit_line,
                    held_k,
                    format!(
                        "Go `(*{}).{}()` exits at line {exit_line} while still holding `{disp}` (unlocked on other paths without `defer`)",
                        self.type_name, self.method_name
                    ),
                    format!("Add `defer {}.{disp}.Unlock()` immediately after locking or unlock `{disp}` on this return path.", self.recv),
                );
            }
        }
    }

    fn collect_defer_ops(&self, stmts: &[GoStmt], out: &mut Vec<GoSyncOp>) {
        for st in stmts {
            match st {
                GoStmt::Block { stmts, .. } => self.collect_defer_ops(stmts, out),
                GoStmt::Expr {
                    line,
                    expr: GoExpr::Call { callee, .. },
                } => {
                    if let Some((k, is_acq, mode)) =
                        go_classify_lock_call(callee, self.recv, self.sync_fields, self.wrapper_fields)
                    {
                        if is_acq {
                            out.push(GoSyncOp::Lock(k, mode, *line));
                        } else {
                            out.push(GoSyncOp::Unlock(k));
                        }
                    } else if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                        && matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == self.recv)
                        && self.method_summaries.contains_key(field)
                    {
                        out.push(GoSyncOp::CallHelper(field.clone(), *line));
                    }
                }
                _ => {}
            }
        }
    }

    fn deferred_unlock_keys(state: &GoSyncPathState) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for batch in &state.defers {
            for op in batch {
                if let GoSyncOp::Unlock(k) = op {
                    out.insert(k.clone());
                }
            }
        }
        out
    }

    fn record_data_field_access(
        &mut self,
        field: &str,
        line: usize,
        is_write: bool,
        state: &GoSyncPathState,
    ) {
        if !self.lock_set_enabled || !self.data_fields.contains(field) {
            return;
        }
        let held_locks: BTreeSet<String> = state.held.keys().cloned().collect();
        self.field_accesses
            .entry(field.to_string())
            .or_default()
            .push(GoFieldAccess {
                method: self.method_name.to_string(),
                file: self.file.to_string(),
                line,
                is_write,
                held_locks,
                in_goroutine: state.in_goroutine,
            });
    }

    fn record_lhs_writes(&mut self, lhs: &GoExpr, line: usize, state: &GoSyncPathState) {
        if !self.lock_set_enabled {
            return;
        }
        match lhs {
            GoExpr::Selector { base, field, .. } => {
                if matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == self.recv) {
                    self.record_data_field_access(field, line, true, state);
                } else {
                    self.record_lhs_writes(base, line, state);
                }
            }
            GoExpr::Index { base, index, .. } => {
                self.record_lhs_writes(base, line, state);
                self.record_expr_reads(index, line, state);
            }
            GoExpr::Unary { expr, .. } => self.record_lhs_writes(expr, line, state),
            _ => {}
        }
    }

    fn record_expr_reads(&mut self, expr: &GoExpr, line: usize, state: &GoSyncPathState) {
        if !self.lock_set_enabled {
            return;
        }
        match expr {
            GoExpr::Selector { base, field, .. } => {
                if matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == self.recv) {
                    self.record_data_field_access(field, line, false, state);
                } else {
                    self.record_expr_reads(base, line, state);
                }
            }
            GoExpr::Call { callee, args, .. } => {
                // Skip `s.helper(...)` method name itself (only record field bases like `s.conn.LocalAddr()`)
                if let GoExpr::Selector { base, .. } = callee.as_ref() {
                    if !matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == self.recv) {
                        self.record_expr_reads(base, line, state);
                    }
                } else {
                    self.record_expr_reads(callee, line, state);
                }
                for a in args {
                    self.record_expr_reads(a, line, state);
                }
            }
            GoExpr::Index { base, index, .. } => {
                self.record_expr_reads(base, line, state);
                self.record_expr_reads(index, line, state);
            }
            GoExpr::Slice { base, low, high, .. } => {
                self.record_expr_reads(base, line, state);
                if let Some(l) = low {
                    self.record_expr_reads(l, line, state);
                }
                if let Some(h) = high {
                    self.record_expr_reads(h, line, state);
                }
            }
            GoExpr::Unary { expr, .. } | GoExpr::TypeAssert { base: expr, .. } => {
                self.record_expr_reads(expr, line, state);
            }
            GoExpr::Binary { left, right, .. } => {
                self.record_expr_reads(left, line, state);
                self.record_expr_reads(right, line, state);
            }
            GoExpr::CompositeLit { fields, .. } => {
                for (_, v) in fields {
                    self.record_expr_reads(v, line, state);
                }
            }
            _ => {}
        }
    }

    fn walk_stmts(&mut self, stmts: &[GoStmt], state: &mut GoSyncPathState) -> bool {
        // Returns `true` if control flow definitely returned/branched on all paths.
        for (idx, stmt) in stmts.iter().enumerate() {
            match stmt {
                GoStmt::Block { stmts, .. } => {
                    if self.walk_stmts(stmts, state) {
                        return true;
                    }
                }
                GoStmt::GoSpawn { call, .. } => {
                    // Goroutine runs asynchronously on a fresh stack (no inherited locks/defers).
                    if let GoExpr::Call { callee, .. } = call
                        && let GoExpr::FuncLit { body, .. } = callee.as_ref()
                    {
                        let mut gstate = GoSyncPathState {
                            in_goroutine: true,
                            ..GoSyncPathState::default()
                        };
                        self.walk_stmts(body, &mut gstate);
                    }
                }
                GoStmt::Defer { line, call } => {
                    let mut ops = Vec::new();
                    if let GoExpr::Call { callee, args, .. } = call {
                        if let GoExpr::FuncLit { body, .. } = callee.as_ref() {
                            self.collect_defer_ops(body, &mut ops);
                        } else if let Some((k, is_acq, mode)) = go_classify_lock_call(
                            callee,
                            self.recv,
                            self.sync_fields,
                            self.wrapper_fields,
                        ) {
                            if is_acq {
                                ops.push(GoSyncOp::Lock(k, mode, *line));
                            } else {
                                ops.push(GoSyncOp::Unlock(k));
                            }
                        } else if let GoExpr::Ident { name, .. } = callee.as_ref()
                            && name == "close"
                            && let Some(a0) = args.first()
                            && let Some(ck) = go_resolve_chan_target(
                                a0,
                                self.recv,
                                self.sync_fields,
                                self.wrapper_fields,
                            )
                        {
                            if state.in_goroutine {
                                state.goroutine_defers_close.insert(ck);
                            } else {
                                let already = state.closed_on_path.contains(&ck)
                                    || state.deferred_close_on_path.contains(&ck);
                                state.deferred_close_on_path.insert(ck.clone());
                                self.handle_chan_close(state, &ck, *line, already);
                            }
                        } else if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                            && matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == self.recv)
                            && self.method_summaries.contains_key(field)
                        {
                            ops.push(GoSyncOp::CallHelper(field.clone(), *line));
                        }
                    }
                    if !ops.is_empty() {
                        state.defers.push(ops);
                    }
                }
                GoStmt::Expr { line, expr } => {
                    self.record_expr_reads(expr, *line, state);
                    self.walk_expr(expr, *line, state);
                }
                GoStmt::ShortVarDecl { line, lhs, rhs } => {
                    if lhs.len() == 1
                        && rhs.len() == 1
                        && let GoExpr::FuncLit { body, .. } = &rhs[0]
                    {
                        let mut ops = Vec::new();
                        self.collect_defer_ops(body, &mut ops);
                        let unlocks: BTreeSet<String> = ops
                            .into_iter()
                            .filter_map(|op| match op {
                                GoSyncOp::Unlock(k) => Some(k),
                                _ => None,
                            })
                            .collect();
                        if !unlocks.is_empty() {
                            state
                                .local_unlock_closures
                                .insert(lhs[0].clone(), unlocks);
                        }
                    }
                    for r in rhs {
                        self.record_expr_reads(r, *line, state);
                        self.walk_expr(r, *line, state);
                    }
                }
                GoStmt::VarDecl { line, values, .. } => {
                    for v in values {
                        self.record_expr_reads(v, *line, state);
                        self.walk_expr(v, *line, state);
                    }
                }
                GoStmt::Assign { line, lhs, rhs, .. } => {
                    for r in rhs {
                        self.record_expr_reads(r, *line, state);
                        self.walk_expr(r, *line, state);
                    }
                    for l in lhs {
                        self.record_lhs_writes(l, *line, state);
                    }
                }
                GoStmt::IncDec { line, expr, .. } => {
                    self.record_lhs_writes(expr, *line, state);
                }
                GoStmt::Send { line, chan, .. } => {
                    if let Some(ck) =
                        go_resolve_chan_target(chan, self.recv, self.sync_fields, self.wrapper_fields)
                    {
                        self.analysis
                            .touching_methods
                            .entry(self.method_name.to_string())
                            .or_insert(*line);
                        if !state.in_goroutine && !state.guarded_send {
                            self.analysis
                                .unguarded_send_methods
                                .entry(self.method_name.to_string())
                                .or_default()
                                .insert(ck);
                        }
                    }
                }
                GoStmt::If {
                    line,
                    init,
                    cond,
                    then_body,
                    else_body,
                } => {
                    if let Some(ist) = init {
                        self.walk_stmts(std::slice::from_ref(ist.as_ref()), state);
                    }
                    // Handle Go 1.18+ `TryLock()` / `!TryLock()` cleanly!
                    if let Some((lk, lmode, negated)) =
                        go_classify_trylock_call(cond, self.recv, self.sync_fields, self.wrapper_fields)
                    {
                        if !negated {
                            let mut tstate = state.clone();
                            self.apply_lock_acquire(&mut tstate, &lk, lmode, *line);
                            let t_ret = self.walk_stmts(then_body, &mut tstate);
                            let mut estate = state.clone();
                            let e_ret = self.walk_stmts(else_body, &mut estate);
                            if t_ret && e_ret {
                                return true;
                            }
                            continue;
                        } else {
                            let mut tstate = state.clone();
                            let t_ret = self.walk_stmts(then_body, &mut tstate);
                            if t_ret {
                                // `if !s.mu.TryLock() { return }` -> lock IS held after the `if`!
                                self.apply_lock_acquire(state, &lk, lmode, *line);
                            }
                            if !else_body.is_empty() {
                                let mut estate = state.clone();
                                self.apply_lock_acquire(&mut estate, &lk, lmode, *line);
                                self.walk_stmts(else_body, &mut estate);
                            }
                            continue;
                        }
                    }

                    let guards_state = go_cond_mentions_recv_state_or_chan(cond, self.recv, self.sync_fields);
                    self.record_expr_reads(cond, *line, state);
                    if self.lock_set_enabled {
                        self.walk_expr(cond, *line, state);
                    }
                    let mut tstate = state.clone();
                    let mut estate = state.clone();
                    if guards_state {
                        tstate.guarded_close = true;
                        tstate.guarded_send = true;
                    }
                    let t_ret = self.walk_stmts(then_body, &mut tstate);
                    let e_ret = if else_body.is_empty() {
                        false
                    } else {
                        if guards_state {
                            estate.guarded_close = true;
                            estate.guarded_send = true;
                        }
                        self.walk_stmts(else_body, &mut estate)
                    };

                    if t_ret && e_ret {
                        return true;
                    } else if t_ret && !else_body.is_empty() {
                        *state = estate;
                    } else if t_ret && else_body.is_empty() {
                        if guards_state {
                            state.guarded_close = true;
                            state.guarded_send = true;
                        }
                    } else if e_ret {
                        *state = tstate;
                    } else {
                        // Conservative lock merge: a lock remains held only if held on BOTH branches.
                        let intersect: BTreeMap<String, LockMode> = tstate
                            .held
                            .iter()
                            .filter(|(k, _)| estate.held.contains_key(*k))
                            .map(|(k, v)| (k.clone(), *v))
                            .collect();
                        state.held = intersect;
                    }
                }
                GoStmt::Switch {
                    line,
                    init,
                    tag,
                    cases,
                } => {
                    if let Some(ist) = init {
                        self.walk_stmts(std::slice::from_ref(ist.as_ref()), state);
                    }
                    if let Some(t) = tag {
                        self.record_expr_reads(t, *line, state);
                    }
                    for c in cases {
                        let mut cs = state.clone();
                        cs.guarded_close = true;
                        cs.guarded_send = true;
                        cs.in_switch_or_select = true;
                        self.walk_stmts(&c.body, &mut cs);
                    }
                }
                GoStmt::Select { cases, .. } => {
                    // Detect idiomatic Go non-blocking double-close guard:
                    // `select { case <-s.ch: ... default: close(s.ch) }`
                    let has_chan_recv_case = cases.iter().any(|c| {
                        c.comm.as_deref().is_some_and(|st| match st {
                            GoStmt::Expr { expr, .. } => expr.compact_text().contains("<-"),
                            GoStmt::ShortVarDecl { rhs, .. } | GoStmt::Assign { rhs, .. } => {
                                rhs.iter().any(|r| r.compact_text().contains("<-"))
                            }
                            _ => false,
                        })
                    });
                    let has_default = cases.iter().any(|c| c.is_default);
                    for c in cases {
                        let mut cs = state.clone();
                        cs.in_switch_or_select = true;
                        if c.is_default && has_chan_recv_case {
                            cs.guarded_close = true;
                        }
                        if has_chan_recv_case || has_default {
                            cs.guarded_send = true;
                        }
                        if let Some(comm) = &c.comm {
                            self.walk_stmts(std::slice::from_ref(comm.as_ref()), &mut cs);
                        }
                        self.walk_stmts(&c.body, &mut cs);
                    }
                }
                GoStmt::For {
                    line,
                    init,
                    cond,
                    post,
                    range_expr,
                    body,
                } => {
                    if let Some(c) = cond {
                        self.record_expr_reads(c, *line, state);
                    }
                    if let Some(re) = range_expr {
                        self.record_expr_reads(re, *line, state);
                    }
                    let outer_breaks = std::mem::take(&mut self.loop_break_states);
                    let mut fs = state.clone();
                    fs.in_loop = true;
                    fs.in_switch_or_select = false;
                    fs.loop_entry_locks = state.held.keys().cloned().collect();
                    self.walk_stmts(body, &mut fs);
                    let inner_breaks =
                        std::mem::replace(&mut self.loop_break_states, outer_breaks);
                    if self.lock_set_enabled && !inner_breaks.is_empty() {
                        let deferred = Self::deferred_unlock_keys(state);
                        let after_loop = &stmts[idx + 1..];
                        for (bline, bheld) in inner_breaks {
                            for held_k in bheld.keys() {
                                if !fs.loop_entry_locks.contains(held_k)
                                    && !deferred.contains(held_k)
                                    && self.has_any_unlock_in_method.contains(held_k)
                                    && !self.caller_held_locks.contains(held_k)
                                    && !go_stmts_unlock_key_any(
                                        after_loop,
                                        self.recv,
                                        held_k,
                                        self.sync_fields,
                                        self.wrapper_fields,
                                    )
                                {
                                    let disp = self.display_field(held_k);
                                    self.analysis
                                        .lock_leak_methods
                                        .entry(self.method_name.to_string())
                                        .or_default()
                                        .insert(held_k.clone());
                                    self.record_hazard(
                                        "go_lock_early_return_leak",
                                        bline,
                                        held_k,
                                        format!(
                                            "Go `(*{}).{}()` breaks out of loop at line {bline} while still holding `{disp}` acquired inside the loop (lock leak)",
                                            self.type_name, self.method_name
                                        ),
                                        format!("Call `{}.{disp}.Unlock()` before `break` (or move the critical section into a helper with `defer`).", self.recv),
                                    );
                                }
                            }
                        }
                    }
                    // An infinite `for { ... }` loop with no `break` never falls through past the loop!
                    if init.is_none()
                        && cond.is_none()
                        && post.is_none()
                        && range_expr.is_none()
                        && !go_stmts_has_any_break(body)
                    {
                        return true;
                    }
                }
                GoStmt::Branch { line, kind } => {
                    if self.lock_set_enabled {
                        if kind == "break" {
                            if state.in_loop && !state.in_switch_or_select {
                                self.loop_break_states.push((*line, state.held.clone()));
                            }
                            return true;
                        } else if kind == "continue" {
                            if state.in_loop {
                                let deferred = Self::deferred_unlock_keys(state);
                                for held_k in state.held.keys() {
                                    if !state.loop_entry_locks.contains(held_k)
                                        && !deferred.contains(held_k)
                                        && self.has_any_unlock_in_method.contains(held_k)
                                        && !self.caller_held_locks.contains(held_k)
                                    {
                                        let disp = self.display_field(held_k);
                                        self.analysis
                                            .lock_leak_methods
                                            .entry(self.method_name.to_string())
                                            .or_default()
                                            .insert(held_k.clone());
                                        self.record_hazard(
                                            "go_lock_early_return_leak",
                                            *line,
                                            held_k,
                                            format!(
                                                "Go `(*{}).{}()` executes `continue` at line {line} while still holding `{disp}` acquired inside the loop (deadlock/leak on next iteration)",
                                                self.type_name, self.method_name
                                            ),
                                            format!("Call `{}.{disp}.Unlock()` before `continue`.", self.recv),
                                        );
                                    }
                                }
                            }
                            return true;
                        }
                    }
                }
                GoStmt::Return { line, values } => {
                    for v in values {
                        self.record_expr_reads(v, *line, state);
                        if self.lock_set_enabled {
                            self.walk_expr(v, *line, state);
                        }
                    }
                    self.check_exit_leak(state, *line);
                    return true;
                }
            }
        }
        false
    }

    fn handle_chan_close(
        &mut self,
        state: &mut GoSyncPathState,
        ck: &str,
        line: usize,
        same_path_double: bool,
    ) {
        self.analysis
            .touching_methods
            .entry(self.method_name.to_string())
            .or_insert(line);
        self.analysis.closable_channels.insert(ck.to_string());
        if state.in_goroutine {
            return;
        }
        let caller_guarded_only = self
            .method_summaries
            .get(self.method_name)
            .is_some_and(|s| s.called_from_guarded_ctx && !s.called_from_unguarded_ctx)
            && self
                .method_name
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_lowercase());
        let is_guarded = state.guarded_close || caller_guarded_only;
        self.chan_close_sites.push(GoChanCloseSite {
            chan_key: ck.to_string(),
            method: self.method_name.to_string(),
            file: self.file.to_string(),
            line,
            is_guarded,
            in_loop: state.in_loop,
            same_path_double,
        });
        if is_guarded {
            self.analysis
                .guarded_close_methods
                .entry(self.method_name.to_string())
                .or_default()
                .insert(ck.to_string());
        }
    }

    fn walk_expr(&mut self, expr: &GoExpr, line: usize, state: &mut GoSyncPathState) {
        let GoExpr::Call { callee, args, .. } = expr else {
            if self.lock_set_enabled {
                match expr {
                    GoExpr::Unary { expr: inner, .. } | GoExpr::TypeAssert { base: inner, .. } => {
                        self.walk_expr(inner, line, state);
                    }
                    GoExpr::Binary { left, right, .. } => {
                        self.walk_expr(left, line, state);
                        self.walk_expr(right, line, state);
                    }
                    GoExpr::Selector { base, .. } => self.walk_expr(base, line, state),
                    GoExpr::Index { base, index, .. } => {
                        self.walk_expr(base, line, state);
                        self.walk_expr(index, line, state);
                    }
                    GoExpr::CompositeLit { fields, .. } => {
                        for (_, v) in fields {
                            self.walk_expr(v, line, state);
                        }
                    }
                    _ => {}
                }
            }
            return;
        };
        // 0. Local unlock closure `doErr(...)` declared in the same function
        if let GoExpr::Ident { name, .. } = callee.as_ref()
            && let Some(unlocks) = state.local_unlock_closures.get(name).cloned()
        {
            for k in unlocks {
                if state.held.remove(&k).is_none() {
                    self.caller_held_locks.insert(k);
                }
            }
        }
        // 1. Builtin `close(s.ch)`
        if let GoExpr::Ident { name, .. } = callee.as_ref()
            && name == "close"
            && let Some(a0) = args.first()
            && let Some(ck) = go_resolve_chan_target(a0, self.recv, self.sync_fields, self.wrapper_fields)
        {
            let already = state.closed_on_path.contains(&ck)
                || state.deferred_close_on_path.contains(&ck);
            state.closed_on_path.insert(ck.clone());
            self.handle_chan_close(state, &ck, line, already);
            return;
        }
        // 2. Lock / Unlock calls on tracked Mutex / RWMutex fields (named or embedded)
        if let Some((k, is_acq, mode)) =
            go_classify_lock_call(callee, self.recv, self.sync_fields, self.wrapper_fields)
        {
            if is_acq {
                self.apply_lock_acquire(state, &k, mode, line);
            } else if state.held.remove(&k).is_none() {
                // First op on `k` is Unlock -> lock was held by caller on entry!
                self.caller_held_locks.insert(k);
            }
            return;
        }
        // 3. `s.once.Do(func() { ... })`
        if let GoExpr::Selector { base, field, .. } = callee.as_ref()
            && field == "Do"
            && go_resolve_once_target(base, self.recv, self.sync_fields, self.wrapper_fields).is_some()
        {
            if let Some(arg0) = args.first() {
                match arg0 {
                    GoExpr::FuncLit { body, .. } => {
                        let mut ostate = state.clone();
                        ostate.guarded_close = true;
                        self.walk_stmts(body, &mut ostate);
                    }
                    GoExpr::Selector { base: mb, field: mf, .. }
                        if matches!(mb.as_ref(), GoExpr::Ident { name, .. } if name == self.recv) =>
                    {
                        self.apply_helper_call(state, mf, line);
                    }
                    _ => {}
                }
            }
            return;
        }
        // 4. Synchronous 1-hop same-receiver method call `s.helper(...)`
        if let GoExpr::Selector { base, field, .. } = callee.as_ref()
            && matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == self.recv)
        {
            if self.lock_set_enabled && field != self.method_name {
                let caller_tag = if state.in_goroutine {
                    String::new()
                } else {
                    self.method_name.to_string()
                };
                self.helper_call_locks
                    .entry(field.clone())
                    .or_default()
                    .push((caller_tag, state.held.keys().cloned().collect()));
            }
            self.apply_helper_call(state, field, line);
        }
        for a in args {
            self.walk_expr(a, line, state);
        }
    }
}

fn mark_go_helper_call_contexts(
    stmts: &[GoStmt],
    recv: &str,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    wrapper_fields: &BTreeSet<String>,
    guarded: bool,
    summaries: &mut BTreeMap<String, GoMethodSyncSummary>,
) {
    for st in stmts {
        match st {
            GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
                mark_go_helper_call_contexts(stmts, recv, sync_fields, wrapper_fields, guarded, summaries);
            }
            GoStmt::Expr {
                expr: GoExpr::Call { callee, args, .. },
                ..
            } => {
                if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                    && field == "Do"
                    && go_resolve_once_target(base, recv, sync_fields, wrapper_fields).is_some()
                {
                    for a in args {
                        match a {
                            GoExpr::FuncLit { body, .. } => {
                                mark_go_helper_call_contexts(
                                    body,
                                    recv,
                                    sync_fields,
                                    wrapper_fields,
                                    true,
                                    summaries,
                                );
                            }
                            GoExpr::Selector { base: mb, field: mf, .. }
                                if matches!(mb.as_ref(), GoExpr::Ident { name, .. } if name == recv) =>
                            {
                                if let Some(s) = summaries.get_mut(mf) {
                                    s.called_from_guarded_ctx = true;
                                }
                            }
                            _ => {}
                        }
                    }
                    continue;
                }
                if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                    && matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == recv)
                    && let Some(s) = summaries.get_mut(field)
                {
                    if guarded {
                        s.called_from_guarded_ctx = true;
                    } else {
                        s.called_from_unguarded_ctx = true;
                    }
                }
            }
            GoStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let g = guarded || go_cond_mentions_recv_state_or_chan(cond, recv, sync_fields);
                mark_go_helper_call_contexts(then_body, recv, sync_fields, wrapper_fields, g, summaries);
                mark_go_helper_call_contexts(else_body, recv, sync_fields, wrapper_fields, g, summaries);
            }
            GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => {
                for c in cases {
                    mark_go_helper_call_contexts(&c.body, recv, sync_fields, wrapper_fields, true, summaries);
                }
            }
            _ => {}
        }
    }
}

fn is_go_lockset_excluded_field_type(raw_ty: &str) -> bool {
    let t = raw_ty.trim().trim_start_matches('*').trim();
    t.starts_with("sync.")
        || t.starts_with("atomic.")
        || t.contains(".Mutex")
        || t.contains(".RWMutex")
        || t == "Mutex"
        || t == "RWMutex"
        || t == "Once"
        || t == "WaitGroup"
        || t == "Cond"
        || t.starts_with("chan ")
        || t.starts_with("chan<-")
        || t.starts_with("<-chan")
        || t == "context.Context"
}

pub(crate) fn analyze_go_struct_sync(
    st: &GoStructDecl,
    struct_file: &str,
    pkg_structs: &BTreeMap<String, &GoStructDecl>,
    methods: &[(String, &GoFuncDecl)],
    lock_set_enabled: bool,
) -> StructSyncAnalysis {
    let (mut sync_fields, wrapper_fields, has_lifecycle_flag) =
        go_sync_fields_for_struct(st, pkg_structs, lock_set_enabled);
    if lock_set_enabled {
        infer_go_callsite_sync_fields(methods, &mut sync_fields);
    }
    let data_fields: BTreeSet<String> = st
        .fields
        .iter()
        .filter_map(|f| {
            let fname = f.name.as_ref()?;
            if sync_fields.contains_key(fname) || is_go_lockset_excluded_field_type(&f.ty) {
                None
            } else {
                Some(fname.clone())
            }
        })
        .collect();
    let mut analysis = StructSyncAnalysis {
        type_name: st.name.clone(),
        file: struct_file.to_string(),
        line: st.line,
        sync_fields: sync_fields.clone(),
        has_lifecycle_guard_field: has_lifecycle_flag,
        ..StructSyncAnalysis::default()
    };
    if methods.is_empty() {
        return analysis;
    }

    // Pass 0: Zero-wordlist Go function-local unbuffered `make(chan T)` + `go func()` cancel-leak FSM.
    // Runs on ALL methods of the struct (even when the struct itself has no mutex/chan fields!).
    for (mfile, func) in methods {
        let local_chan_res = analyze_go_func_unbuffered_chan_leaks(func, lock_set_enabled);
        if local_chan_res.saw_any_local_chan_spawn {
            analysis
                .touching_methods
                .entry(func.name.clone())
                .or_insert(func.line);
        }
        for leak in local_chan_res.leaks {
            analysis
                .chan_cancel_leak_methods
                .entry(func.name.clone())
                .or_default()
                .insert(leak.chan_var.clone());
            analysis.hazards.push(SyncHazardRecord {
                pattern: "go_unbuffered_chan_cancel_leak",
                file: mfile.clone(),
                line: leak.spawn_line,
                method: func.name.clone(),
                fields: vec![leak.chan_var.clone()],
                summary: format!(
                    "Go `(*{}).{}()` spawns a goroutine performing an unguarded blocking send on unbuffered local channel `{}` (line {}), while an exit path returns without receiving `<-{}` (goroutine leaks permanently)",
                    st.name, func.name, leak.chan_var, leak.decl_line, leak.chan_var
                ),
                fix_hint: format!(
                    "Buffer `{}` (`make(chan ..., 1)`) or wrap the goroutine's send `{}` in a `select` with a cancellation arm.",
                    leak.chan_var, leak.chan_var
                ),
            });
        }
        let (saw_res, res_leaks) =
            crate::protocol_fsm::analyze_go_func_local_resource_leaks(func);
        if saw_res {
            analysis
                .touching_methods
                .entry(func.name.clone())
                .or_insert(func.line);
        }
        for rleak in res_leaks {
            analysis
                .local_resource_leak_methods
                .entry(func.name.clone())
                .or_default()
                .insert(rleak.var_name.clone());
            analysis.hazards.push(SyncHazardRecord {
                pattern: "go_local_resource_leak",
                file: mfile.clone(),
                line: rleak.open_line,
                method: func.name.clone(),
                fields: vec![rleak.var_name.clone()],
                summary: format!(
                    "Go `(*{}).{}()` opens local resource `{}` without `defer {}.{}()` (leaks on exit or early return)",
                    st.name, func.name, rleak.var_name, rleak.var_name, rleak.cleanup_method
                ),
                fix_hint: format!(
                    "Add `defer {}.{}()` immediately after checking the error.",
                    rleak.var_name, rleak.cleanup_method
                ),
            });
        }
        let (saw_wg, wg_bugs) = crate::protocol_fsm::analyze_go_func_waitgroup_bugs(func);
        if saw_wg {
            analysis
                .touching_methods
                .entry(func.name.clone())
                .or_insert(func.line);
        }
        for wb in wg_bugs {
            analysis
                .waitgroup_bug_methods
                .entry(func.name.clone())
                .or_default()
                .insert(wb.wg_var.clone());
            analysis.hazards.push(SyncHazardRecord {
                pattern: wb.pattern,
                file: mfile.clone(),
                line: wb.line,
                method: func.name.clone(),
                fields: vec![wb.wg_var.clone()],
                summary: format!("Go `(*{}).{}()`: {}", st.name, func.name, wb.summary),
                fix_hint: wb.fix_hint,
            });
        }
    }

    if sync_fields.is_empty() {
        return analysis;
    }

    // Pass 1: Collect per-method entry lock acquisitions & unlock sets
    let mut method_summaries: BTreeMap<String, GoMethodSyncSummary> = BTreeMap::new();
    for (_, func) in methods {
        let Some(rvar) = func.receiver.as_ref().and_then(|r| r.var_name.as_deref()) else {
            continue;
        };
        let mut summary = GoMethodSyncSummary::default();
        let mut unlocked_so_far = BTreeSet::new();
        collect_go_method_summary_stmts(
            &func.body,
            rvar,
            &sync_fields,
            &wrapper_fields,
            true,
            &mut unlocked_so_far,
            &mut summary,
        );
        method_summaries.insert(func.name.clone(), summary);
    }
    // Pass 1b: Track whether unexported helpers are exclusively invoked under `sync.Once` / state guards
    for (_, func) in methods {
        let Some(rvar) = func.receiver.as_ref().and_then(|r| r.var_name.as_deref()) else {
            continue;
        };
        mark_go_helper_call_contexts(
            &func.body,
            rvar,
            &sync_fields,
            &wrapper_fields,
            false,
            &mut method_summaries,
        );
    }

    // Pass 2: Path-sensitive CFG walk for every method
    let mut seen_hazards = BTreeSet::new();
    let mut chan_close_sites: Vec<GoChanCloseSite> = Vec::new();
    let mut field_accesses: BTreeMap<String, Vec<GoFieldAccess>> = BTreeMap::new();
    let mut helper_call_locks: BTreeMap<String, Vec<(String, BTreeSet<String>)>> = BTreeMap::new();
    let mut method_calls_any_lock: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (mfile, func) in methods {
        let Some(rvar) = func.receiver.as_ref().and_then(|r| r.var_name.as_deref()) else {
            continue;
        };
        let has_any_unlock = method_summaries
            .get(&func.name)
            .map(|s| s.unlocked_any.clone())
            .unwrap_or_default();
        if lock_set_enabled {
            let entry_lks: BTreeSet<String> = method_summaries
                .get(&func.name)
                .map(|s| {
                    s.entry_locks
                        .keys()
                        .chain(s.unlocked_any.iter())
                        .cloned()
                        .collect()
                })
                .unwrap_or_default();
            method_calls_any_lock.insert(func.name.clone(), entry_lks);
        }
        let mut state = GoSyncPathState::default();
        let mut ctx = GoSyncCfgCtx {
            type_name: &st.name,
            file: mfile,
            method_name: &func.name,
            recv: rvar,
            lock_set_enabled,
            data_fields: &data_fields,
            sync_fields: &sync_fields,
            wrapper_fields: &wrapper_fields,
            method_summaries: &method_summaries,
            has_any_unlock_in_method: &has_any_unlock,
            caller_held_locks: BTreeSet::new(),
            loop_break_states: Vec::new(),
            field_accesses: &mut field_accesses,
            helper_call_locks: &mut helper_call_locks,
            chan_close_sites: &mut chan_close_sites,
            analysis: &mut analysis,
            seen_hazards: &mut seen_hazards,
        };
        let returned = ctx.walk_stmts(&func.body, &mut state);
        if !returned {
            ctx.check_exit_leak(&state, func.end_line);
        }
    }

    // Pass 3: Zero-Wordlist Universal Eraser Lock-Set Inference + Intra-Type 2-Hop Call-Graph
    // Lock Inheritance -> First-Class `ilvm-core` Kernel `guarded_by(mu)` Semantics (Issue #25).
    if lock_set_enabled && !field_accesses.is_empty() {
        let mutex_keys: BTreeSet<String> = sync_fields
            .iter()
            .filter(|(_, d)| matches!(d.kind, SyncFieldKind::Mutex | SyncFieldKind::RwLock))
            .map(|(k, _)| k.clone())
            .collect();
        if !mutex_keys.is_empty() {
            // 3a. Multi-hop fixed-point transitive lock inheritance for unexported helpers:
            // If an unexported method `h` has >= 1 intra-type caller and ALL call sites hold `L`
            // (directly OR transitively inherited by the caller!), `h` inherits `L`!
            let mut inherited_locks: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            for _ in 0..5 {
                let mut next_inherited: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
                for (callee, call_sites) in &helper_call_locks {
                    let is_unexported = callee
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_lowercase());
                    if !is_unexported || call_sites.is_empty() {
                        continue;
                    }
                    let mut inter: Option<BTreeSet<String>> = None;
                    for (caller, held) in call_sites {
                        let mut eff = held.clone();
                        if !caller.is_empty()
                            && let Some(caller_inh) = inherited_locks.get(caller)
                        {
                            eff.extend(caller_inh.iter().cloned());
                        }
                        inter = Some(match inter {
                            None => eff,
                            Some(prev) => prev.intersection(&eff).cloned().collect(),
                        });
                    }
                    if let Some(lks) = inter
                        && !lks.is_empty()
                    {
                        next_inherited.insert(callee.clone(), lks);
                    }
                }
                if next_inherited == inherited_locks {
                    break;
                }
                inherited_locks = next_inherited;
            }

            // 3b. Identify multi-field unlocked setup/constructor-like helpers (writing >= 4
            // distinct struct fields without holding any lock) so one-time initialization
            // methods are not mistaken for concurrent data races (pure structural rule).
            let mut unlocked_written_fields_by_method: BTreeMap<String, BTreeSet<String>> =
                BTreeMap::new();
            for (fname, accesses) in &field_accesses {
                for acc in accesses {
                    if acc.is_write && acc.held_locks.is_empty() {
                        unlocked_written_fields_by_method
                            .entry(acc.method.clone())
                            .or_default()
                            .insert(fname.clone());
                    }
                }
            }
            let init_like_methods: BTreeSet<String> = unlocked_written_fields_by_method
                .into_iter()
                .filter(|(m, flds)| {
                    flds.len() >= 4
                        && method_calls_any_lock
                            .get(m)
                            .is_none_or(|lks| lks.is_empty())
                })
                .map(|(m, _)| m)
                .collect();

            // 3c. Strict Engler/Eraser majority lock-set consistency per candidate field `f`.
            for (fname, accesses) in &field_accesses {
                // Collect per-lock method stats: (write_locked_methods, any_locked_methods)
                let mut lock_stats: BTreeMap<String, (BTreeSet<String>, BTreeSet<String>)> =
                    BTreeMap::new();
                let mut all_touching_methods: BTreeSet<String> = BTreeSet::new();
                for acc in accesses {
                    if init_like_methods.contains(&acc.method) {
                        continue;
                    }
                    all_touching_methods.insert(acc.method.clone());
                    let mut eff_held = acc.held_locks.clone();
                    if !acc.in_goroutine
                        && let Some(inh) = inherited_locks.get(&acc.method)
                    {
                        eff_held.extend(inh.iter().cloned());
                    }
                    for lk in &eff_held {
                        if mutex_keys.contains(lk) {
                            let entry = lock_stats.entry(lk.clone()).or_default();
                            entry.1.insert(acc.method.clone());
                            if acc.is_write {
                                entry.0.insert(acc.method.clone());
                            }
                        }
                    }
                }
                if all_touching_methods.len() < 4 {
                    continue;
                }
                // Find unique dominant guarding lock `L` (`>= 1` locked write, `>= 3` locked methods,
                // `>= 75%` of touching methods hold `L`).
                let mut dominant: Vec<(String, usize)> = Vec::new();
                for (lk, (w_meths, any_meths)) in &lock_stats {
                    if !w_meths.is_empty()
                        && any_meths.len() >= 3
                        && any_meths.len() * 4 >= all_touching_methods.len() * 3
                    {
                        dominant.push((lk.clone(), any_meths.len()));
                    }
                }
                if dominant.len() != 1 {
                    continue;
                }
                let (dom_lock, dom_count) = dominant.remove(0);
                let total_meths = all_touching_methods.len();
                let unlocked_count = total_meths.saturating_sub(dom_count);
                // Record inferred `guarded_by` contract even when 0 outliers (healthy base!)
                analysis
                    .lock_set_guarded_fields
                    .insert(fname.clone(), dom_lock.clone());
                if unlocked_count == 0 || unlocked_count > 2 {
                    continue;
                }

                // Collect violating outlier accesses on methods NOT holding `dom_lock`
                let locked_set = &lock_stats[&dom_lock].1;
                let disp_lock = analysis
                    .sync_fields
                    .get(&dom_lock)
                    .map(|d| d.display_name.clone())
                    .unwrap_or_else(|| dom_lock.clone());
                let mut flagged_methods = BTreeSet::new();
                for acc in accesses {
                    if init_like_methods.contains(&acc.method)
                        || locked_set.contains(&acc.method)
                        || flagged_methods.contains(&acc.method)
                    {
                        continue;
                    }
                    // Skip methods that already acquire/unlock `dom_lock` elsewhere in the body
                    // (avoids partial-lock false positives from imprecise conditional locking).
                    if method_calls_any_lock
                        .get(&acc.method)
                        .is_some_and(|lks| lks.contains(&dom_lock))
                    {
                        continue;
                    }
                    // Concurrency-boundary precision filter (100% zero-wordlist, Go visibility + goroutine semantics):
                    // Flag an unlocked access ONLY when reachable concurrently:
                    //   (1) inside an exported method (`Uppercase`, public concurrent API), OR
                    //   (2) inside a spawned `go func()` goroutine (`in_goroutine`), OR
                    //   (3) an unexported method MUTATING `f` when explicitly called unlocked by an exported method
                    //       (excludes pre-publication single-threaded unexported setup helpers!).
                    let is_exported = acc
                        .method
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_uppercase());
                    let called_unlocked_by_exported = helper_call_locks
                        .get(&acc.method)
                        .is_some_and(|sites| {
                            sites.iter().any(|(caller, held)| {
                                caller.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                                    && !held.contains(&dom_lock)
                            })
                        });
                    if !is_exported
                        && !acc.in_goroutine
                        && !(acc.is_write && called_unlocked_by_exported)
                    {
                        continue;
                    }
                    flagged_methods.insert(acc.method.clone());
                    analysis
                        .touching_methods
                        .entry(acc.method.clone())
                        .or_insert(acc.line);
                    analysis.lock_set_violations.push(LockSetViolation {
                        method: acc.method.clone(),
                        field: fname.clone(),
                        lock: dom_lock.clone(),
                        line: acc.line,
                    });
                    let dedup = (
                        "go_lock_set_violation".to_string(),
                        acc.method.clone(),
                        fname.clone(),
                    );
                    if seen_hazards.insert(dedup) {
                        let access_verb = if acc.is_write { "mutates" } else { "reads" };
                        analysis.hazards.push(SyncHazardRecord {
                            pattern: "go_lock_set_violation",
                            file: acc.file.clone(),
                            line: acc.line,
                            method: acc.method.clone(),
                            fields: vec![fname.clone(), disp_lock.clone()],
                            summary: format!(
                                "Go `(*{}).{}()` {access_verb} field `{fname}` without holding `{disp_lock}`, while {dom_count}/{total_meths} other methods guard `{fname}` under `{disp_lock}` (data race / `guarded_by({disp_lock})` violation)",
                                st.name, acc.method
                            ),
                            fix_hint: format!(
                                "Acquire `{disp_lock}` (`Lock()`/`RLock()` + `defer Unlock()`) before accessing `{fname}` in `{}()`.",
                                acc.method
                            ),
                        });
                    }
                }
            }
        }
    }

    // Evaluate Go Channel Double-Close hazards structurally (zero single-site teardown noise):
    // Flag unguarded `close(s.ch)` ONLY when there is concrete multi-close risk:
    //   (a) >= 2 distinct close sites for `ch` across the struct's methods (with >= 1 unguarded),
    //   (b) same-path double close (`defer close(ch)` + explicit `close(ch)` or sequential closes),
    //   (c) unguarded `close(ch)` inside a `for` loop body.
    let mut closes_by_chan: BTreeMap<String, Vec<GoChanCloseSite>> = BTreeMap::new();
    for site in chan_close_sites {
        closes_by_chan
            .entry(site.chan_key.clone())
            .or_default()
            .push(site);
    }
    let mut has_explicit_close_guard = false;
    for (ck, sites) in closes_by_chan {
        if sites.iter().any(|s| s.is_guarded) {
            has_explicit_close_guard = true;
        }
        let distinct_sites: BTreeSet<(&str, usize)> = sites
            .iter()
            .map(|s| (s.method.as_str(), s.line))
            .collect();
        let multi_site = distinct_sites.len() >= 2;
        let has_unguarded_risk = sites
            .iter()
            .any(|s| !s.is_guarded && (multi_site || s.same_path_double || s.in_loop));
        if has_unguarded_risk {
            let disp = analysis
                .sync_fields
                .get(&ck)
                .map(|d| d.display_name.clone())
                .unwrap_or_else(|| ck.clone());
            for s in &sites {
                if !s.is_guarded && (multi_site || s.same_path_double || s.in_loop) {
                    analysis
                        .unguarded_close_methods
                        .entry(s.method.clone())
                        .or_default()
                        .insert(ck.clone());
                    let dedup = (
                        "go_chan_double_close".to_string(),
                        s.method.clone(),
                        ck.clone(),
                    );
                    if seen_hazards.insert(dedup) {
                        let reason = if s.same_path_double {
                            "closes the same channel twice on one execution path"
                        } else if s.in_loop {
                            "calls `close()` inside a loop without a `sync.Once`, `select`, or state guard"
                        } else {
                            "closes a multi-site channel without a `sync.Once`, `select`, or state guard"
                        };
                        analysis.hazards.push(SyncHazardRecord {
                            pattern: "go_chan_double_close",
                            file: s.file.clone(),
                            line: s.line,
                            method: s.method.clone(),
                            fields: vec![disp.clone()],
                            summary: format!(
                                "Go `(*{}).{}()` {reason} on `{disp}` (double-close panics at runtime)",
                                st.name, s.method
                            ),
                            fix_hint: format!(
                                "Guard every `close()` on `{disp}` with `sync.Once`, a closed boolean under lock, or `select {{ case <-{disp}: default: close({disp}) }}`."
                            ),
                        });
                    }
                }
            }
        } else {
            // Single-shot idiomatic close (1 site, non-loop): still register as guarded close
            // so `go_chan_send_after_close` tracks channel closure cleanly with 0 FP.
            for s in &sites {
                analysis
                    .guarded_close_methods
                    .entry(s.method.clone())
                    .or_default()
                    .insert(ck.clone());
            }
        }
    }

    // Compute AB-BA lock-order inversion cycles across methods (gate-lock aware)
    analysis.abba_pairs = compute_abba_pairs(&analysis.lock_order_edges);
    for (a, b) in &analysis.abba_pairs {
        let e1 = analysis
            .lock_order_edges
            .iter()
            .find(|e| &e.outer == a && &e.inner == b);
        let e2 = analysis
            .lock_order_edges
            .iter()
            .find(|e| &e.outer == b && &e.inner == a);
        if let (Some(e1), Some(e2)) = (e1, e2) {
            let da = analysis
                .sync_fields
                .get(a)
                .map(|d| d.display_name.as_str())
                .unwrap_or(a.as_str());
            let db = analysis
                .sync_fields
                .get(b)
                .map(|d| d.display_name.as_str())
                .unwrap_or(b.as_str());
            analysis.hazards.push(SyncHazardRecord {
                pattern: "go_abba_lock_order",
                file: e1.file.clone(),
                line: e1.line,
                method: format!("{},{}", e1.method, e2.method),
                fields: vec![da.to_string(), db.to_string()],
                summary: format!(
                    "Go struct `{}` acquires locks in opposite orders: `{}()` locks `{da} -> {db}` while `{}()` locks `{db} -> {da}` (AB-BA deadlock)",
                    st.name, e1.method, e2.method
                ),
                fix_hint: format!("Enforce a single global lock acquisition order (`{da}` before `{db}`) across all methods of `{}`.", st.name),
            });
        }
    }

    // Keep unguarded sends ONLY for channels that are actually closed by the struct AND
    // when the struct maintains a lifecycle guard (avoiding noise on single-owner unguarded APIs).
    let closable = analysis.closable_channels.clone();
    let has_guard = analysis.has_lifecycle_guard_field || has_explicit_close_guard;
    analysis.unguarded_send_methods.retain(|_, chs| {
        if !has_guard {
            return false;
        }
        chs.retain(|c| closable.contains(c));
        !chs.is_empty()
    });
    for (mname, chs) in &analysis.unguarded_send_methods {
        for ch in chs {
            let disp = analysis
                .sync_fields
                .get(ch)
                .map(|d| d.display_name.as_str())
                .unwrap_or(ch.as_str());
            let line = analysis.touching_methods.get(mname).copied().unwrap_or(st.line);
            analysis.hazards.push(SyncHazardRecord {
                pattern: "go_chan_send_after_close",
                file: struct_file.to_string(),
                line,
                method: mname.clone(),
                fields: vec![disp.to_string()],
                summary: format!(
                    "Go `(*{}).{mname}()` sends to closable channel `{disp}` without checking the struct's closed/stop lifecycle guard (send-on-closed panic)",
                    st.name
                ),
                fix_hint: format!("Guard sends on `{disp}` with the struct's lifecycle flag under lock or a `select` on a done channel."),
            });
        }
    }

    analysis
}

/// Workspace-level Tier 1 AST+CFG pass for Go synchronization primitives.
pub fn scan_go_sync_primitives(
    files: &[(&str, &str)],
    lock_set_enabled: bool,
    report: &mut AstScanReport,
) {
    let mut parsed: Vec<(String, Option<GoFile>)> = Vec::with_capacity(files.len());
    for &(path, src) in files {
        parsed.push((path.to_string(), parse_go_file(src).ok()));
    }

    // Group structs and receiver methods by Go package key
    type PkgKey = (String, String);
    type PkgStructs<'a> = BTreeMap<PkgKey, BTreeMap<String, (String, &'a GoStructDecl)>>;
    type PkgMethods<'a> = BTreeMap<PkgKey, BTreeMap<String, Vec<(String, &'a GoFuncDecl)>>>;
    let mut pkg_structs: PkgStructs<'_> = BTreeMap::new();
    let mut pkg_methods: PkgMethods<'_> = BTreeMap::new();

    for (path, gf_opt) in &parsed {
        let Some(gf) = gf_opt.as_ref() else {
            continue;
        };
        let pkey = go_package_key(path, &gf.package);
        for st in &gf.structs {
            pkg_structs
                .entry(pkey.clone())
                .or_default()
                .insert(st.name.clone(), (path.clone(), st));
        }
        for func in &gf.funcs {
            if let Some(ref recv) = func.receiver {
                pkg_methods
                    .entry(pkey.clone())
                    .or_default()
                    .entry(recv.type_name.clone())
                    .or_default()
                    .push((path.clone(), func));
            }
        }
    }

    let existing_matrices: BTreeSet<(String, String)> = report
        .matrices
        .iter()
        .map(|m| (normalize_rel_path(&m.file), m.type_name.clone()))
        .collect();

    for (pkey, structs) in &pkg_structs {
        let decl_map: BTreeMap<String, &GoStructDecl> =
            structs.iter().map(|(k, (_, s))| (k.clone(), *s)).collect();
        for (sname, (sfile, st)) in structs {
            let meths = pkg_methods
                .get(pkey)
                .and_then(|m| m.get(sname))
                .map(|v| v.as_slice())
                .unwrap_or(&[]);
            let analysis = analyze_go_struct_sync(st, sfile, &decl_map, meths, lock_set_enabled);
            emit_sync_analysis_to_report(
                Language::Go,
                &analysis,
                &existing_matrices,
                report,
            );
        }
    }

    // Standalone package-level Go functions & receiver methods whose struct definition lives
    // in another file not present in this scan slice: check zero-wordlist local unbuffered
    // `make(chan T)` + `go func()` cancel-safety leaks!
    for (path, gf_opt) in &parsed {
        let Some(gf) = gf_opt.as_ref() else {
            continue;
        };
        let pkey = go_package_key(path, &gf.package);
        for func in &gf.funcs {
            let already_handled_by_struct = func.receiver.as_ref().is_some_and(|r| {
                pkg_structs
                    .get(&pkey)
                    .is_some_and(|m| m.contains_key(&r.type_name))
            });
            if already_handled_by_struct {
                continue;
            }
            let local_chan_res = analyze_go_func_unbuffered_chan_leaks(func, lock_set_enabled);
            let owner = func
                .receiver
                .as_ref()
                .map(|r| r.type_name.clone())
                .unwrap_or_else(|| gf.package.clone());
            for leak in local_chan_res.leaks {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::SyncPrimitiveHazard,
                    patterns: vec!["go_unbuffered_chan_cancel_leak".to_string()],
                    language: Language::Go,
                    file: path.clone(),
                    line: leak.spawn_line,
                    type_name: owner.clone(),
                    method_name: Some(func.name.clone()),
                    caller_scope: None,
                    fields: vec![leak.chan_var.clone()],
                    summary: format!(
                        "Go `{}()` spawns a goroutine performing an unguarded blocking send on unbuffered local channel `{}` (line {}), while an exit path returns without receiving `<-{}` (goroutine leaks permanently)",
                        func.name, leak.chan_var, leak.decl_line, leak.chan_var
                    ),
                    fix_hint: format!(
                        "Buffer `{}` (`make(chan ..., 1)`) or wrap the goroutine's send in a `select` with a cancellation arm.",
                        leak.chan_var
                    ),
                });
            }
            let (_, res_leaks) = crate::protocol_fsm::analyze_go_func_local_resource_leaks(func);
            for rleak in res_leaks {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::SyncPrimitiveHazard,
                    patterns: vec!["go_local_resource_leak".to_string()],
                    language: Language::Go,
                    file: path.clone(),
                    line: rleak.open_line,
                    type_name: owner.clone(),
                    method_name: Some(func.name.clone()),
                    caller_scope: None,
                    fields: vec![rleak.var_name.clone()],
                    summary: format!(
                        "Go `{}()` opens local resource `{}` without `defer {}.{}()` (leaks on exit or early return)",
                        func.name, rleak.var_name, rleak.var_name, rleak.cleanup_method
                    ),
                    fix_hint: format!(
                        "Add `defer {}.{}()` immediately after checking the error.",
                        rleak.var_name, rleak.cleanup_method
                    ),
                });
            }
            let (_, wg_bugs) = crate::protocol_fsm::analyze_go_func_waitgroup_bugs(func);
            for wb in wg_bugs {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::SyncPrimitiveHazard,
                    patterns: vec![wb.pattern.to_string()],
                    language: Language::Go,
                    file: path.clone(),
                    line: wb.line,
                    type_name: owner.clone(),
                    method_name: Some(func.name.clone()),
                    caller_scope: None,
                    fields: vec![wb.wg_var],
                    summary: format!("Go `{}()`: {}", func.name, wb.summary),
                    fix_hint: wb.fix_hint,
                });
            }
        }
    }
}

// ===========================================================================
// PART A2: Zero-Wordlist Go Local Unbuffered `make(chan T)` Cancel-Leak FSM
// ===========================================================================

#[derive(Debug, Clone)]
struct GoUnbufferedChanLeak {
    chan_var: String,
    decl_line: usize,
    spawn_line: usize,
}

#[derive(Debug, Default)]
struct GoLocalChanAnalysis {
    saw_any_local_chan_spawn: bool,
    leaks: Vec<GoUnbufferedChanLeak>,
}

fn is_go_chan_type_syntax(ty: &str) -> bool {
    let t = ty.trim();
    t == "chan"
        || t.starts_with("chan ")
        || t.starts_with("chan\t")
        || t.starts_with("chan<-")
        || t.starts_with("<-chan")
}

/// Classify `make(chan T)` / `make(chan T, cap)` purely by Go builtin syntax (zero wordlists).
/// Returns `Some(true)` if unbuffered (`args.len() == 1` or explicit `0` capacity),
/// `Some(false)` if buffered (`args.len() >= 2` with non-zero capacity), `None` if not a channel `make`.
fn classify_go_make_chan(expr: &GoExpr) -> Option<bool> {
    let GoExpr::Call { callee, args, .. } = expr else {
        return None;
    };
    if !matches!(callee.as_ref(), GoExpr::Ident { name, .. } if name == "make") {
        return None;
    }
    let is_chan = match args.first()? {
        GoExpr::TypeExpr { ty, .. } => is_go_chan_type_syntax(ty),
        GoExpr::Ident { name, .. } => is_go_chan_type_syntax(name),
        _ => false,
    };
    if !is_chan {
        return None;
    }
    let unbuffered = match args.len() {
        1 => true,
        2 => matches!(&args[1], GoExpr::Int { raw, .. } if raw.trim() == "0"),
        _ => false,
    };
    Some(unbuffered)
}

fn go_expr_mentions_ident(expr: &GoExpr, target: &str) -> bool {
    match expr {
        GoExpr::Ident { name, .. } => name == target,
        GoExpr::Selector { base, .. } => go_expr_mentions_ident(base, target),
        GoExpr::Index { base, index, .. } => {
            go_expr_mentions_ident(base, target) || go_expr_mentions_ident(index, target)
        }
        GoExpr::Slice { base, low, high, .. } => {
            go_expr_mentions_ident(base, target)
                || low.as_deref().is_some_and(|e| go_expr_mentions_ident(e, target))
                || high.as_deref().is_some_and(|e| go_expr_mentions_ident(e, target))
        }
        GoExpr::Call { callee, args, .. } => {
            go_expr_mentions_ident(callee, target)
                || args.iter().any(|a| go_expr_mentions_ident(a, target))
        }
        GoExpr::Unary { expr, .. } | GoExpr::TypeAssert { base: expr, .. } => {
            go_expr_mentions_ident(expr, target)
        }
        GoExpr::Binary { left, right, .. } => {
            go_expr_mentions_ident(left, target) || go_expr_mentions_ident(right, target)
        }
        GoExpr::CompositeLit { fields, .. } => {
            fields.iter().any(|(_, v)| go_expr_mentions_ident(v, target))
        }
        GoExpr::FuncLit { body, .. } => go_stmts_mention_ident(body, target),
        GoExpr::Bool { .. }
        | GoExpr::Nil { .. }
        | GoExpr::Int { .. }
        | GoExpr::Float { .. }
        | GoExpr::Str { .. }
        | GoExpr::TypeExpr { .. } => false,
    }
}

fn go_stmts_mention_ident(stmts: &[GoStmt], target: &str) -> bool {
    stmts.iter().any(|s| match s {
        GoStmt::Block { stmts, .. } => go_stmts_mention_ident(stmts, target),
        GoStmt::VarDecl { values, .. } | GoStmt::ShortVarDecl { rhs: values, .. } => {
            values.iter().any(|e| go_expr_mentions_ident(e, target))
        }
        GoStmt::Assign { lhs, rhs, .. } => {
            lhs.iter().any(|e| go_expr_mentions_ident(e, target))
                || rhs.iter().any(|e| go_expr_mentions_ident(e, target))
        }
        GoStmt::IncDec { expr, .. } | GoStmt::Expr { expr, .. } => {
            go_expr_mentions_ident(expr, target)
        }
        GoStmt::Send { chan, value, .. } => {
            go_expr_mentions_ident(chan, target) || go_expr_mentions_ident(value, target)
        }
        GoStmt::If {
            init,
            cond,
            then_body,
            else_body,
            ..
        } => {
            init.as_deref()
                .is_some_and(|st| go_stmts_mention_ident(std::slice::from_ref(st), target))
                || go_expr_mentions_ident(cond, target)
                || go_stmts_mention_ident(then_body, target)
                || go_stmts_mention_ident(else_body, target)
        }
        GoStmt::For {
            init,
            cond,
            post,
            range_expr,
            body,
            ..
        } => {
            init.as_deref()
                .is_some_and(|st| go_stmts_mention_ident(std::slice::from_ref(st), target))
                || cond.as_ref().is_some_and(|e| go_expr_mentions_ident(e, target))
                || post
                    .as_deref()
                    .is_some_and(|st| go_stmts_mention_ident(std::slice::from_ref(st), target))
                || range_expr
                    .as_ref()
                    .is_some_and(|e| go_expr_mentions_ident(e, target))
                || go_stmts_mention_ident(body, target)
        }
        GoStmt::Switch {
            init, tag, cases, ..
        } => {
            init.as_deref()
                .is_some_and(|st| go_stmts_mention_ident(std::slice::from_ref(st), target))
                || tag.as_ref().is_some_and(|e| go_expr_mentions_ident(e, target))
                || cases.iter().any(|c| {
                    c.exprs.iter().any(|e| go_expr_mentions_ident(e, target))
                        || go_stmts_mention_ident(&c.body, target)
                })
        }
        GoStmt::Select { cases, .. } => cases.iter().any(|c| {
            c.comm
                .as_deref()
                .is_some_and(|st| go_stmts_mention_ident(std::slice::from_ref(st), target))
                || go_stmts_mention_ident(&c.body, target)
        }),
        GoStmt::Defer { call, .. } | GoStmt::GoSpawn { call, .. } => {
            go_expr_mentions_ident(call, target)
        }
        GoStmt::Return { values, .. } => values.iter().any(|e| go_expr_mentions_ident(e, target)),
        GoStmt::Branch { .. } => false,
    })
}

fn go_expr_receives_chan(expr: &GoExpr, target: &str) -> bool {
    match expr {
        GoExpr::Unary { op, expr, .. } if op == "<-" => {
            matches!(expr.as_ref(), GoExpr::Ident { name, .. } if name == target)
        }
        GoExpr::Unary { expr, .. } | GoExpr::TypeAssert { base: expr, .. } => {
            go_expr_receives_chan(expr, target)
        }
        GoExpr::Selector { base, .. } => go_expr_receives_chan(base, target),
        GoExpr::Index { base, index, .. } => {
            go_expr_receives_chan(base, target) || go_expr_receives_chan(index, target)
        }
        GoExpr::Slice { base, low, high, .. } => {
            go_expr_receives_chan(base, target)
                || low.as_deref().is_some_and(|e| go_expr_receives_chan(e, target))
                || high.as_deref().is_some_and(|e| go_expr_receives_chan(e, target))
        }
        GoExpr::Call { callee, args, .. } => {
            go_expr_receives_chan(callee, target)
                || args.iter().any(|a| go_expr_receives_chan(a, target))
        }
        GoExpr::Binary { left, right, .. } => {
            go_expr_receives_chan(left, target) || go_expr_receives_chan(right, target)
        }
        GoExpr::CompositeLit { fields, .. } => {
            fields.iter().any(|(_, v)| go_expr_receives_chan(v, target))
        }
        GoExpr::FuncLit { body, .. } => go_stmts_receive_chan_anywhere(body, target),
        _ => false,
    }
}

fn go_stmt_directly_receives_chan(stmt: &GoStmt, target: &str) -> bool {
    match stmt {
        GoStmt::Expr { expr, .. } => go_expr_receives_chan(expr, target),
        GoStmt::VarDecl { values, .. } | GoStmt::ShortVarDecl { rhs: values, .. } => {
            values.iter().any(|e| go_expr_receives_chan(e, target))
        }
        GoStmt::Assign { rhs, .. } => rhs.iter().any(|e| go_expr_receives_chan(e, target)),
        GoStmt::Return { values, .. } => values.iter().any(|e| go_expr_receives_chan(e, target)),
        GoStmt::For { range_expr, .. } => {
            matches!(range_expr.as_ref(), Some(GoExpr::Ident { name, .. }) if name == target)
        }
        _ => false,
    }
}

fn go_stmts_receive_chan_anywhere(stmts: &[GoStmt], target: &str) -> bool {
    stmts.iter().any(|s| {
        go_stmt_directly_receives_chan(s, target)
            || match s {
                GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
                    go_stmts_receive_chan_anywhere(stmts, target)
                }
                GoStmt::If {
                    init,
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    init.as_deref()
                        .is_some_and(|st| go_stmt_directly_receives_chan(st, target))
                        || go_expr_receives_chan(cond, target)
                        || go_stmts_receive_chan_anywhere(then_body, target)
                        || go_stmts_receive_chan_anywhere(else_body, target)
                }
                GoStmt::Switch { cases, .. } => cases
                    .iter()
                    .any(|c| go_stmts_receive_chan_anywhere(&c.body, target)),
                GoStmt::Select { cases, .. } => cases.iter().any(|c| {
                    c.comm
                        .as_deref()
                        .is_some_and(|st| go_stmt_directly_receives_chan(st, target))
                        || go_stmts_receive_chan_anywhere(&c.body, target)
                }),
                GoStmt::Defer { call, .. } | GoStmt::GoSpawn { call, .. } => {
                    go_expr_receives_chan(call, target)
                }
                _ => false,
            }
    })
}

/// True if local channel `ch` escapes the function (returned, stored to a field/container,
/// passed to an external call outside `go func()`, or reassigned). Zero wordlists!
fn go_local_chan_escapes(stmts: &[GoStmt], ch: &str, decl_line: usize) -> bool {
    fn expr_escapes(e: &GoExpr, ch: &str) -> bool {
        match e {
            GoExpr::Call { callee, args, .. } => {
                // Builtin `close(ch)` / `len(ch)` / `cap(ch)` do not escape ownership
                let is_non_escaping_builtin = matches!(
                    callee.as_ref(),
                    GoExpr::Ident { name, .. } if matches!(name.as_str(), "close" | "len" | "cap")
                );
                if !is_non_escaping_builtin
                    && args
                        .iter()
                        .any(|a| matches!(a, GoExpr::Ident { name, .. } if name == ch))
                {
                    return true;
                }
                expr_escapes(callee, ch) || args.iter().any(|a| expr_escapes(a, ch))
            }
            GoExpr::CompositeLit { fields, .. } => fields
                .iter()
                .any(|(_, v)| matches!(v, GoExpr::Ident { name, .. } if name == ch) || expr_escapes(v, ch)),
            GoExpr::Unary { expr, .. } | GoExpr::TypeAssert { base: expr, .. } => {
                expr_escapes(expr, ch)
            }
            GoExpr::Binary { left, right, .. } => expr_escapes(left, ch) || expr_escapes(right, ch),
            GoExpr::Selector { base, .. } => expr_escapes(base, ch),
            GoExpr::Index { base, index, .. } => expr_escapes(base, ch) || expr_escapes(index, ch),
            _ => false,
        }
    }

    for s in stmts {
        match s {
            GoStmt::Return { values, .. } => {
                if values.iter().any(|v| {
                    matches!(v, GoExpr::Ident { name, .. } if name == ch) || expr_escapes(v, ch)
                }) {
                    return true;
                }
            }
            GoStmt::Assign { line, lhs, rhs, .. } => {
                // Reassigning `ch = ...` or storing `s.field = ch` / `m[k] = ch`
                if *line != decl_line
                    && lhs
                        .iter()
                        .any(|l| matches!(l, GoExpr::Ident { name, .. } if name == ch))
                {
                    return true;
                }
                if rhs
                    .iter()
                    .any(|r| matches!(r, GoExpr::Ident { name, .. } if name == ch) || expr_escapes(r, ch))
                {
                    return true;
                }
            }
            GoStmt::ShortVarDecl { line, rhs, .. } => {
                if *line != decl_line
                    && rhs.iter().any(|r| expr_escapes(r, ch))
                {
                    return true;
                }
            }
            GoStmt::VarDecl { line, values, .. } => {
                if *line != decl_line && values.iter().any(|r| expr_escapes(r, ch)) {
                    return true;
                }
            }
            GoStmt::Expr { expr, .. } => {
                if expr_escapes(expr, ch) {
                    return true;
                }
            }
            GoStmt::Send { value, .. } => {
                if matches!(value, GoExpr::Ident { name, .. } if name == ch)
                    || expr_escapes(value, ch)
                {
                    return true;
                }
            }
            GoStmt::GoSpawn {
                call: GoExpr::Call { callee, args, .. },
                ..
            } => {
                // Passing `ch` directly to a non-FuncLit external goroutine `go worker(ch)`
                // transfers channel lifecycle to `worker` (unknown whether it sends or drains).
                if !matches!(callee.as_ref(), GoExpr::FuncLit { .. }) {
                    if args
                        .iter()
                        .any(|a| matches!(a, GoExpr::Ident { name, .. } if name == ch))
                    {
                        return true;
                    }
                } else if let GoExpr::FuncLit { body, .. } = callee.as_ref() {
                    // Another spawned goroutine draining `<-ch` means `ch` has a live async consumer
                    if go_stmts_receive_chan_anywhere(body, ch) {
                        return true;
                    }
                }
            }
            GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
                if go_local_chan_escapes(stmts, ch, decl_line) {
                    return true;
                }
            }
            GoStmt::If {
                init,
                then_body,
                else_body,
                ..
            } => {
                if init
                    .as_deref()
                    .is_some_and(|st| go_local_chan_escapes(std::slice::from_ref(st), ch, decl_line))
                    || go_local_chan_escapes(then_body, ch, decl_line)
                    || go_local_chan_escapes(else_body, ch, decl_line)
                {
                    return true;
                }
            }
            GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. }
                if cases
                    .iter()
                    .any(|c| go_local_chan_escapes(&c.body, ch, decl_line)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// True if a spawned goroutine body contains an unguarded blocking `Send` (`c <- expr`) on any
/// identifier in `bound_names` — i.e., NOT the comm of a multi-case `select` (`cases.len() >= 2`).
fn go_spawn_body_has_unguarded_send(stmts: &[GoStmt], bound_names: &BTreeSet<String>) -> bool {
    for s in stmts {
        match s {
            GoStmt::Send { chan, .. } => {
                if let GoExpr::Ident { name, .. } = chan
                    && bound_names.contains(name)
                {
                    return true;
                }
            }
            GoStmt::Select { cases, .. } => {
                let has_escape_arm = cases.len() >= 2;
                for c in cases {
                    // Only a 1-case `select { case ch <- v: }` has no escape arm!
                    if !has_escape_arm
                        && let Some(comm) = c.comm.as_deref()
                        && go_spawn_body_has_unguarded_send(std::slice::from_ref(comm), bound_names)
                    {
                        return true;
                    }
                    // A send inside a select case BODY (after receiving/matching) IS unguarded!
                    if go_spawn_body_has_unguarded_send(&c.body, bound_names) {
                        return true;
                    }
                }
            }
            GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
                if go_spawn_body_has_unguarded_send(stmts, bound_names) {
                    return true;
                }
            }
            GoStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if go_spawn_body_has_unguarded_send(then_body, bound_names)
                    || go_spawn_body_has_unguarded_send(else_body, bound_names)
                {
                    return true;
                }
            }
            GoStmt::Switch { cases, .. }
                if cases
                    .iter()
                    .any(|c| go_spawn_body_has_unguarded_send(&c.body, bound_names)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn go_spawn_targets_chan_with_unguarded_send(call: &GoExpr, ch: &str) -> (bool, bool) {
    let GoExpr::Call { callee, args, .. } = call else {
        return (false, false);
    };
    let GoExpr::FuncLit { params, body, .. } = callee.as_ref() else {
        return (false, false);
    };
    let mut bound = BTreeSet::new();
    let shadowed = params.iter().any(|p| p.name == ch);
    if !shadowed {
        bound.insert(ch.to_string());
    }
    for (idx, a) in args.iter().enumerate() {
        if matches!(a, GoExpr::Ident { name, .. } if name == ch)
            && let Some(p) = params.get(idx)
            && !p.name.is_empty()
        {
            bound.insert(p.name.clone());
        }
    }
    if bound.is_empty() {
        return (false, false);
    }
    let mentions = bound.iter().any(|b| go_stmts_mention_ident(body, b));
    let unguarded_send = mentions && go_spawn_body_has_unguarded_send(body, &bound);
    (mentions, unguarded_send)
}

#[derive(Debug, Clone, Default)]
struct GoChanConsumeState {
    received: bool,
    deferred_recv: bool,
}

/// Path-sensitive CFG walk checking whether ANY reachable exit path from `stmts` exits
/// without consuming `<-ch` (after an unguarded blocking send goroutine was spawned).
/// Returns `(definitely_returned, found_unconsumed_exit)`.
fn go_stmts_can_exit_without_recv(
    stmts: &[GoStmt],
    ch: &str,
    state: &mut GoChanConsumeState,
) -> (bool, bool) {
    let mut leaked = false;
    for s in stmts {
        match s {
            GoStmt::Block { stmts, .. } => {
                let (ret, l) = go_stmts_can_exit_without_recv(stmts, ch, state);
                leaked |= l;
                if ret {
                    return (true, leaked);
                }
            }
            GoStmt::Defer { call, .. } => {
                if go_expr_receives_chan(call, ch) {
                    state.deferred_recv = true;
                }
            }
            GoStmt::Expr { .. }
            | GoStmt::VarDecl { .. }
            | GoStmt::ShortVarDecl { .. }
            | GoStmt::Assign { .. } => {
                if go_stmt_directly_receives_chan(s, ch) {
                    state.received = true;
                }
            }
            GoStmt::Return { values, .. } => {
                if values.iter().any(|v| go_expr_receives_chan(v, ch)) {
                    state.received = true;
                }
                if !state.received && !state.deferred_recv {
                    leaked = true;
                }
                return (true, leaked);
            }
            GoStmt::If {
                init,
                cond,
                then_body,
                else_body,
                ..
            } => {
                if let Some(ist) = init
                    && go_stmt_directly_receives_chan(ist, ch)
                {
                    state.received = true;
                }
                if go_expr_receives_chan(cond, ch) {
                    state.received = true;
                }
                let mut ts = state.clone();
                let mut es = state.clone();
                let (t_ret, t_leak) = go_stmts_can_exit_without_recv(then_body, ch, &mut ts);
                let (e_ret, e_leak) = if else_body.is_empty() {
                    (false, false)
                } else {
                    go_stmts_can_exit_without_recv(else_body, ch, &mut es)
                };
                leaked |= t_leak || e_leak;
                if t_ret && e_ret {
                    return (true, leaked);
                } else if t_ret {
                    *state = es;
                } else if e_ret {
                    *state = ts;
                } else {
                    state.received = ts.received && es.received;
                    state.deferred_recv = ts.deferred_recv && es.deferred_recv;
                }
            }
            GoStmt::Select { cases, .. } => {
                let mut all_ret = !cases.is_empty();
                let mut non_ret_all_recv = true;
                let mut any_non_ret = false;
                for c in cases {
                    let mut cs = state.clone();
                    if let Some(comm) = c.comm.as_deref()
                        && go_stmt_directly_receives_chan(comm, ch)
                    {
                        cs.received = true;
                    }
                    let (c_ret, c_leak) = go_stmts_can_exit_without_recv(&c.body, ch, &mut cs);
                    leaked |= c_leak;
                    if !c_ret {
                        all_ret = false;
                        any_non_ret = true;
                        non_ret_all_recv &= cs.received;
                    }
                }
                if all_ret {
                    return (true, leaked);
                }
                if any_non_ret && non_ret_all_recv {
                    state.received = true;
                }
            }
            GoStmt::Switch {
                init, tag, cases, ..
            } => {
                if let Some(ist) = init
                    && go_stmt_directly_receives_chan(ist, ch)
                {
                    state.received = true;
                }
                if tag.as_ref().is_some_and(|e| go_expr_receives_chan(e, ch)) {
                    state.received = true;
                }
                let has_default = cases.iter().any(|c| c.is_default);
                let mut all_ret = has_default && !cases.is_empty();
                for c in cases {
                    let mut cs = state.clone();
                    let (c_ret, c_leak) = go_stmts_can_exit_without_recv(&c.body, ch, &mut cs);
                    leaked |= c_leak;
                    if !c_ret {
                        all_ret = false;
                    }
                }
                if all_ret {
                    return (true, leaked);
                }
            }
            GoStmt::For {
                init,
                cond,
                post,
                range_expr,
                body,
                ..
            } => {
                if matches!(range_expr.as_ref(), Some(GoExpr::Ident { name, .. }) if name == ch) {
                    state.received = true;
                }
                let mut fs = state.clone();
                let (_, f_leak) = go_stmts_can_exit_without_recv(body, ch, &mut fs);
                leaked |= f_leak;
                if init.is_none()
                    && cond.is_none()
                    && post.is_none()
                    && range_expr.is_none()
                    && !go_stmts_has_any_break(body)
                {
                    return (true, leaked);
                }
            }
            _ => {}
        }
    }
    (false, leaked)
}

fn scan_go_expr_func_lits_for_unbuffered_chan_leaks(
    expr: &GoExpr,
    out: &mut GoLocalChanAnalysis,
    seen: &mut BTreeSet<(String, usize)>,
) {
    match expr {
        GoExpr::FuncLit { body, .. } => {
            scan_go_block_for_unbuffered_chan_leaks(body, true, out, seen);
        }
        GoExpr::Call { callee, args, .. } => {
            scan_go_expr_func_lits_for_unbuffered_chan_leaks(callee, out, seen);
            for a in args {
                scan_go_expr_func_lits_for_unbuffered_chan_leaks(a, out, seen);
            }
        }
        GoExpr::Selector { base, .. }
        | GoExpr::Unary { expr: base, .. }
        | GoExpr::TypeAssert { base, .. } => {
            scan_go_expr_func_lits_for_unbuffered_chan_leaks(base, out, seen);
        }
        GoExpr::Binary { left, right, .. } => {
            scan_go_expr_func_lits_for_unbuffered_chan_leaks(left, out, seen);
            scan_go_expr_func_lits_for_unbuffered_chan_leaks(right, out, seen);
        }
        GoExpr::CompositeLit { fields, .. } => {
            for (_, v) in fields {
                scan_go_expr_func_lits_for_unbuffered_chan_leaks(v, out, seen);
            }
        }
        _ => {}
    }
}

fn scan_go_block_for_unbuffered_chan_leaks(
    stmts: &[GoStmt],
    recurse_func_lits: bool,
    out: &mut GoLocalChanAnalysis,
    seen: &mut BTreeSet<(String, usize)>,
) {
    // 1. Inspect block-local `ch := make(chan T)` declarations inside this slice
    for (idx, stmt) in stmts.iter().enumerate() {
        let mut decls: Vec<(String, usize, bool)> = Vec::new();
        match stmt {
            GoStmt::ShortVarDecl { line, lhs, rhs } if lhs.len() == rhs.len() => {
                for (name, val) in lhs.iter().zip(rhs.iter()) {
                    if let Some(unbuffered) = classify_go_make_chan(val) {
                        decls.push((name.clone(), *line, unbuffered));
                    }
                }
            }
            GoStmt::VarDecl {
                line,
                names,
                values,
                ..
            } if names.len() == values.len() => {
                for (name, val) in names.iter().zip(values.iter()) {
                    if let Some(unbuffered) = classify_go_make_chan(val) {
                        decls.push((name.clone(), *line, unbuffered));
                    }
                }
            }
            _ => {}
        }

        let after_decl = &stmts[idx + 1..];
        for (ch_var, decl_line, is_unbuffered) in decls {
            // Check if any subsequent `go func()` in this block spawns on `ch_var`
            let mut spawn_info: Option<(usize, usize, bool)> = None;
            for (rel_j, st2) in after_decl.iter().enumerate() {
                if let GoStmt::GoSpawn { line, call } = st2 {
                    let (mentions, unguarded_send) =
                        go_spawn_targets_chan_with_unguarded_send(call, &ch_var);
                    if mentions {
                        out.saw_any_local_chan_spawn = true;
                        if unguarded_send && spawn_info.is_none() {
                            spawn_info = Some((rel_j, *line, true));
                        }
                    }
                }
            }

            if !is_unbuffered {
                continue;
            }
            let Some((spawn_rel_idx, spawn_line, true)) = spawn_info else {
                continue;
            };
            if go_local_chan_escapes(after_decl, &ch_var, decl_line) {
                continue;
            }
            // Check if any `defer` BEFORE the spawn already registers `<-ch_var`
            let mut cstate = GoChanConsumeState::default();
            for pre in &after_decl[..spawn_rel_idx] {
                if let GoStmt::Defer { call, .. } = pre
                    && go_expr_receives_chan(call, &ch_var)
                {
                    cstate.deferred_recv = true;
                }
            }
            let after_spawn = &after_decl[spawn_rel_idx + 1..];
            let (def_ret, mut leaked) =
                go_stmts_can_exit_without_recv(after_spawn, &ch_var, &mut cstate);
            if !def_ret && !cstate.received && !cstate.deferred_recv {
                leaked = true;
            }
            if leaked && seen.insert((ch_var.clone(), spawn_line)) {
                out.leaks.push(GoUnbufferedChanLeak {
                    chan_var: ch_var,
                    decl_line,
                    spawn_line,
                });
            }
        }

        // 2. Recurse into nested statement blocks (and nested goroutine/closure FuncLits)
        // for inner-scoped `make(chan T)`
        match stmt {
            GoStmt::Block { stmts: inner, .. } | GoStmt::For { body: inner, .. } => {
                scan_go_block_for_unbuffered_chan_leaks(inner, recurse_func_lits, out, seen);
            }
            GoStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_go_block_for_unbuffered_chan_leaks(then_body, recurse_func_lits, out, seen);
                scan_go_block_for_unbuffered_chan_leaks(else_body, recurse_func_lits, out, seen);
            }
            GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => {
                for c in cases {
                    scan_go_block_for_unbuffered_chan_leaks(&c.body, recurse_func_lits, out, seen);
                }
            }
            GoStmt::GoSpawn { call, .. } | GoStmt::Defer { call, .. } if recurse_func_lits => {
                scan_go_expr_func_lits_for_unbuffered_chan_leaks(call, out, seen);
            }
            GoStmt::Expr { expr, .. } if recurse_func_lits => {
                scan_go_expr_func_lits_for_unbuffered_chan_leaks(expr, out, seen);
            }
            GoStmt::ShortVarDecl { rhs, .. } | GoStmt::Assign { rhs, .. } if recurse_func_lits => {
                for r in rhs {
                    scan_go_expr_func_lits_for_unbuffered_chan_leaks(r, out, seen);
                }
            }
            GoStmt::VarDecl { values, .. } | GoStmt::Return { values, .. }
                if recurse_func_lits =>
            {
                for v in values {
                    scan_go_expr_func_lits_for_unbuffered_chan_leaks(v, out, seen);
                }
            }
            _ => {}
        }
    }
}

fn analyze_go_func_unbuffered_chan_leaks(
    func: &GoFuncDecl,
    recurse_func_lits: bool,
) -> GoLocalChanAnalysis {
    let mut out = GoLocalChanAnalysis::default();
    let mut seen = BTreeSet::new();
    scan_go_block_for_unbuffered_chan_leaks(&func.body, recurse_func_lits, &mut out, &mut seen);
    out
}

// ===========================================================================
// PART B: Rust Synchronization Primitive Analyzer (`syn` AST)
// ===========================================================================

fn compact_rust_type(ty: &syn::Type) -> String {
    match ty {
        syn::Type::Path(tp) => {
            let mut out = String::new();
            for (i, seg) in tp.path.segments.iter().enumerate() {
                if i > 0 {
                    out.push_str("::");
                }
                out.push_str(&seg.ident.to_string());
                if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                    out.push('<');
                    for (j, arg) in ab.args.iter().enumerate() {
                        if j > 0 {
                            out.push(',');
                        }
                        if let syn::GenericArgument::Type(t) = arg {
                            out.push_str(&compact_rust_type(t));
                        }
                    }
                    out.push('>');
                }
            }
            out
        }
        syn::Type::Reference(tr) => compact_rust_type(&tr.elem),
        _ => String::new(),
    }
}

fn classify_rust_sync_field_type(ty_str: &str) -> Option<(SyncFieldKind, bool)> {
    // Strip outer wrappers (`Arc<...>`, `Box<...>`, `Option<...>`, `Pin<...>`) while preserving
    // module path prefixes so we can distinguish `tokio::sync::Mutex` (async-aware) from
    // `std::sync::Mutex` / `parking_lot::Mutex` (blocking OS mutex).
    let mut cur = ty_str.trim();
    loop {
        let stripped = cur.trim_start_matches('&').trim();
        let stripped = stripped.strip_prefix("mut ").unwrap_or(stripped).trim();
        let outer = stripped
            .split('<')
            .next()
            .unwrap_or(stripped)
            .rsplit("::")
            .next()
            .unwrap_or(stripped)
            .trim();
        if matches!(outer, "Arc" | "Box" | "Rc" | "Pin" | "Option")
            && let Some((_, rest)) = stripped.split_once('<')
            && let Some(inner) = rest.strip_suffix('>')
        {
            cur = inner.trim();
            continue;
        }
        cur = stripped;
        break;
    }
    let path_part = cur.split('<').next().unwrap_or(cur).trim();
    let base = path_part.rsplit("::").next().unwrap_or(path_part).trim();
    let is_async_lock = path_part.contains("tokio::")
        || path_part.contains("async_std::")
        || path_part.contains("futures::")
        || path_part.contains("smol::");
    match base {
        "Mutex" | "ReentrantMutex" => Some((SyncFieldKind::Mutex, is_async_lock)),
        "RwLock" => Some((SyncFieldKind::RwLock, is_async_lock)),
        _ => None,
    }
}

fn rust_sync_fields_for_struct(st: &syn::ItemStruct) -> BTreeMap<String, SyncFieldDecl> {
    let mut out = BTreeMap::new();
    if let syn::Fields::Named(named) = &st.fields {
        for fld in &named.named {
            let Some(ident) = &fld.ident else { continue };
            let fname = ident.to_string();
            let ty_str = compact_rust_type(&fld.ty);
            if let Some((kind, is_async_lock)) = classify_rust_sync_field_type(&ty_str) {
                out.insert(
                    fname.clone(),
                    SyncFieldDecl {
                        key: fname.clone(),
                        display_name: fname,
                        ty: ty_str,
                        kind,
                        is_embedded: false,
                        is_async_lock,
                    },
                );
            }
        }
    }
    out
}

/// Detect whether `expr` directly acquires a tracked lock on `self.<field>`, peeling
/// `.unwrap()`, `.expect(...)`, `.unwrap_or_else(...)`, `?`, and `.await`!
/// Returns `(field_key, mode, is_awaited_async_lock, line)`.
fn rust_expr_lock_acquire(
    expr: &Expr,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
) -> Option<(String, LockMode, bool, usize)> {
    match expr {
        Expr::Paren(p) => rust_expr_lock_acquire(&p.expr, sync_fields),
        Expr::Group(g) => rust_expr_lock_acquire(&g.expr, sync_fields),
        Expr::Try(t) => rust_expr_lock_acquire(&t.expr, sync_fields),
        Expr::Reference(r) => rust_expr_lock_acquire(&r.expr, sync_fields),
        Expr::Unary(u) => rust_expr_lock_acquire(&u.expr, sync_fields),
        Expr::Await(a) => rust_expr_lock_acquire(&a.base, sync_fields)
            .map(|(f, m, _, l)| (f, m, true, l)),
        Expr::MethodCall(mc) => {
            let mname = mc.method.to_string();
            if matches!(
                mname.as_str(),
                "unwrap" | "expect" | "unwrap_or_else" | "ok" | "map_err"
            ) {
                return rust_expr_lock_acquire(&mc.receiver, sync_fields);
            }
            let mode = match mname.as_str() {
                "lock" | "try_lock" | "write" | "try_write" => LockMode::Exclusive,
                "read" | "try_read" => LockMode::Shared,
                _ => return None,
            };
            if let Some(fname) = rust_expr_self_field(&mc.receiver)
                && let Some(decl) = sync_fields.get(&fname)
            {
                return Some((fname, mode, decl.is_async_lock, mc.method.span().start().line));
            }
            None
        }
        _ => None,
    }
}

fn rust_expr_self_field(expr: &Expr) -> Option<String> {
    match expr {
        Expr::Paren(p) => rust_expr_self_field(&p.expr),
        Expr::Group(g) => rust_expr_self_field(&g.expr),
        Expr::Reference(r) => rust_expr_self_field(&r.expr),
        Expr::Field(ef) => {
            if let syn::Member::Named(id) = &ef.member
                && matches!(ef.base.as_ref(), Expr::Path(p) if p.path.is_ident("self"))
            {
                return Some(id.to_string());
            }
            None
        }
        _ => None,
    }
}

fn rust_is_spawn_call(expr: &Expr) -> bool {
    match expr {
        Expr::Call(ec) => {
            if let Expr::Path(ep) = ec.func.as_ref()
                && let Some(last) = ep.path.segments.last()
            {
                return matches!(
                    last.ident.to_string().as_str(),
                    "spawn" | "spawn_blocking" | "spawn_local"
                );
            }
            false
        }
        Expr::MethodCall(mc) => matches!(
            mc.method.to_string().as_str(),
            "spawn" | "spawn_blocking" | "spawn_local"
        ),
        _ => false,
    }
}

fn rust_is_drop_var_call(expr: &Expr) -> Option<String> {
    let Expr::Call(ec) = expr else {
        return None;
    };
    let Expr::Path(ep) = ec.func.as_ref() else {
        return None;
    };
    let is_drop = ep
        .path
        .segments
        .last()
        .is_some_and(|s| s.ident == "drop");
    if !is_drop || ec.args.len() != 1 {
        return None;
    }
    if let Some(Expr::Path(argp)) = ec.args.first()
        && let Some(id) = argp.path.get_ident()
    {
        return Some(id.to_string());
    }
    None
}

fn rust_pat_bound_var(pat: &Pat) -> Option<String> {
    match pat {
        Pat::Ident(pi) => {
            let s = pi.ident.to_string();
            // `_` drops immediately in Rust, whereas `_guard` keeps the guard alive until scope exit!
            if s == "_" { None } else { Some(s) }
        }
        Pat::Type(pt) => rust_pat_bound_var(&pt.pat),
        Pat::Reference(pr) => rust_pat_bound_var(&pr.pat),
        _ => None,
    }
}

fn collect_rust_method_entry_locks_block(
    block: &Block,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    out: &mut BTreeMap<String, LockMode>,
) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Local(loc) => {
                if let Some(init) = &loc.init {
                    collect_rust_entry_locks_expr(&init.expr, sync_fields, out);
                }
            }
            Stmt::Expr(expr, _) => {
                collect_rust_entry_locks_expr(expr, sync_fields, out);
            }
            _ => {}
        }
    }
}

fn collect_rust_entry_locks_expr(
    expr: &Expr,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
    out: &mut BTreeMap<String, LockMode>,
) {
    if rust_is_spawn_call(expr) {
        return;
    }
    if let Some((f, mode, _, _)) = rust_expr_lock_acquire(expr, sync_fields) {
        out.entry(f).or_insert(mode);
        return;
    }
    match expr {
        Expr::Block(b) => collect_rust_method_entry_locks_block(&b.block, sync_fields, out),
        Expr::MethodCall(mc) => {
            collect_rust_entry_locks_expr(&mc.receiver, sync_fields, out);
            for a in &mc.args {
                collect_rust_entry_locks_expr(a, sync_fields, out);
            }
        }
        Expr::Call(ec) => {
            for a in &ec.args {
                collect_rust_entry_locks_expr(a, sync_fields, out);
            }
        }
        Expr::If(eif) => {
            collect_rust_entry_locks_expr(&eif.cond, sync_fields, out);
            collect_rust_method_entry_locks_block(&eif.then_branch, sync_fields, out);
            if let Some((_, eb)) = &eif.else_branch {
                collect_rust_entry_locks_expr(eb, sync_fields, out);
            }
        }
        Expr::Match(em) => {
            collect_rust_entry_locks_expr(&em.expr, sync_fields, out);
            for arm in &em.arms {
                collect_rust_entry_locks_expr(&arm.body, sync_fields, out);
            }
        }
        Expr::Assign(ea) => {
            collect_rust_entry_locks_expr(&ea.left, sync_fields, out);
            collect_rust_entry_locks_expr(&ea.right, sync_fields, out);
        }
        Expr::Binary(eb) => {
            collect_rust_entry_locks_expr(&eb.left, sync_fields, out);
            collect_rust_entry_locks_expr(&eb.right, sync_fields, out);
        }
        Expr::Try(t) => collect_rust_entry_locks_expr(&t.expr, sync_fields, out),
        Expr::Await(a) => collect_rust_entry_locks_expr(&a.base, sync_fields, out),
        Expr::Reference(r) => collect_rust_entry_locks_expr(&r.expr, sync_fields, out),
        Expr::Unary(u) => collect_rust_entry_locks_expr(&u.expr, sync_fields, out),
        Expr::Paren(p) => collect_rust_entry_locks_expr(&p.expr, sync_fields, out),
        Expr::Return(r) => {
            if let Some(e) = &r.expr {
                collect_rust_entry_locks_expr(e, sync_fields, out);
            }
        }
        Expr::Let(el) => collect_rust_entry_locks_expr(&el.expr, sync_fields, out),
        _ => {}
    }
}

#[derive(Debug, Clone)]
struct HeldRustGuard {
    var_name: Option<String>,
    field: String,
    mode: LockMode,
    is_async_lock: bool,
}

struct RustSyncWalkCtx<'a> {
    type_name: &'a str,
    file: &'a str,
    method_name: &'a str,
    is_async_fn: bool,
    sync_fields: &'a BTreeMap<String, SyncFieldDecl>,
    method_entry_locks: &'a BTreeMap<String, BTreeMap<String, LockMode>>,
    scope_stack: Vec<Vec<HeldRustGuard>>,
    analysis: &'a mut StructSyncAnalysis,
    seen_hazards: &'a mut BTreeSet<(String, String, String)>,
}

impl RustSyncWalkCtx<'_> {
    fn active_locks(&self) -> BTreeMap<String, (LockMode, bool)> {
        let mut out = BTreeMap::new();
        for scope in &self.scope_stack {
            for g in scope {
                out.insert(g.field.clone(), (g.mode, g.is_async_lock));
            }
        }
        out
    }

    fn drop_var(&mut self, var: &str) {
        for scope in self.scope_stack.iter_mut().rev() {
            if let Some(pos) = scope
                .iter()
                .rposition(|g| g.var_name.as_deref() == Some(var))
            {
                scope.remove(pos);
                return;
            }
        }
    }

    fn record_hazard(
        &mut self,
        pattern: &'static str,
        line: usize,
        field_key: &str,
        summary: String,
        fix_hint: String,
    ) {
        let dedup = (
            pattern.to_string(),
            self.method_name.to_string(),
            field_key.to_string(),
        );
        if self.seen_hazards.insert(dedup) {
            self.analysis.hazards.push(SyncHazardRecord {
                pattern,
                file: self.file.to_string(),
                line,
                method: self.method_name.to_string(),
                fields: vec![field_key.to_string()],
                summary,
                fix_hint,
            });
        }
    }

    fn check_lock_acquire(&mut self, field: &str, mode: LockMode, line: usize) {
        self.analysis
            .touching_methods
            .entry(self.method_name.to_string())
            .or_insert(line);
        let held = self.active_locks();
        if let Some(&(existing_mode, _)) = held.get(field) {
            if let Some(conflict) = lock_modes_conflict(existing_mode, mode) {
                if conflict == "double_lock" {
                    self.analysis
                        .double_lock_methods
                        .entry(self.method_name.to_string())
                        .or_default()
                        .insert(field.to_string());
                    self.record_hazard(
                        "rust_double_lock",
                        line,
                        field,
                        format!(
                            "Rust `{}::{}()` re-acquires `self.{field}` while a guard on `self.{field}` is still live in scope (double-lock deadlock)",
                            self.type_name, self.method_name
                        ),
                        format!("Drop the existing lock guard on `self.{field}` (or end its lexical block / `match` scrutinee) before re-locking."),
                    );
                } else {
                    self.analysis
                        .rwlock_upgrade_methods
                        .entry(self.method_name.to_string())
                        .or_default()
                        .insert(field.to_string());
                    self.record_hazard(
                        "rust_rwlock_upgrade",
                        line,
                        field,
                        format!(
                            "Rust `{}::{}()` acquires conflicting RwLock mode on `self.{field}` while a guard on `self.{field}` is still live in scope (deadlock)",
                            self.type_name, self.method_name
                        ),
                        format!("Drop the existing `RwLock` guard on `self.{field}` before upgrading/downgrading."),
                    );
                }
            }
            return;
        }
        for outer in held.keys() {
            if outer != field {
                let mut gates = BTreeSet::new();
                for g in held.keys() {
                    if g != outer && g != field {
                        gates.insert(g.clone());
                    }
                }
                self.analysis.lock_order_edges.push(LockOrderEdge {
                    outer: outer.clone(),
                    inner: field.to_string(),
                    gate_locks: gates,
                    method: self.method_name.to_string(),
                    file: self.file.to_string(),
                    line,
                });
            }
        }
    }

    fn check_helper_call(&mut self, helper: &str, line: usize) {
        if helper == self.method_name {
            return;
        }
        let held = self.active_locks();
        if held.is_empty() {
            return;
        }
        let Some(hlocks) = self.method_entry_locks.get(helper) else {
            return;
        };
        for (hk, &hmode) in hlocks {
            if let Some(&(existing_mode, _)) = held.get(hk) {
                if let Some(conflict) = lock_modes_conflict(existing_mode, hmode) {
                    if conflict == "double_lock" {
                        self.analysis
                            .double_lock_methods
                            .entry(self.method_name.to_string())
                            .or_default()
                            .insert(hk.clone());
                        self.record_hazard(
                            "rust_double_lock",
                            line,
                            hk,
                            format!(
                                "Rust `{}::{}()` calls `self.{helper}()` while holding `self.{hk}`, which re-acquires `self.{hk}` (double-lock deadlock)",
                                self.type_name, self.method_name
                            ),
                            format!("Drop the guard on `self.{hk}` before calling `self.{helper}()` or pass the guard to an unlocked helper."),
                        );
                    } else {
                        self.analysis
                            .rwlock_upgrade_methods
                            .entry(self.method_name.to_string())
                            .or_default()
                            .insert(hk.clone());
                        self.record_hazard(
                            "rust_rwlock_upgrade",
                            line,
                            hk,
                            format!(
                                "Rust `{}::{}()` calls `self.{helper}()` while holding RwLock `self.{hk}`, causing conflicting lock acquisition (deadlock)",
                                self.type_name, self.method_name
                            ),
                            format!("Drop the `RwLock` guard on `self.{hk}` before calling `self.{helper}()`."),
                        );
                    }
                }
            } else {
                for outer in held.keys() {
                    if outer != hk {
                        let mut gates = BTreeSet::new();
                        for g in held.keys() {
                            if g != outer && g != hk {
                                gates.insert(g.clone());
                            }
                        }
                        self.analysis.lock_order_edges.push(LockOrderEdge {
                            outer: outer.clone(),
                            inner: hk.clone(),
                            gate_locks: gates,
                            method: self.method_name.to_string(),
                            file: self.file.to_string(),
                            line,
                        });
                    }
                }
            }
        }
    }

    fn walk_block(&mut self, block: &Block) {
        self.scope_stack.push(Vec::new());
        for stmt in &block.stmts {
            match stmt {
                Stmt::Local(loc) => {
                    if let Some(init) = &loc.init {
                        if let Some((f, mode, is_async_acq, line)) =
                            rust_expr_lock_acquire(&init.expr, self.sync_fields)
                        {
                            self.check_lock_acquire(&f, mode, line);
                            if let Some(var_name) = rust_pat_bound_var(&loc.pat)
                                && let Some(top) = self.scope_stack.last_mut()
                            {
                                top.push(HeldRustGuard {
                                    var_name: Some(var_name),
                                    field: f,
                                    mode,
                                    is_async_lock: is_async_acq,
                                });
                            }
                        } else {
                            self.walk_expr(&init.expr);
                        }
                        if let Some((_, div)) = &init.diverge {
                            self.walk_expr(div);
                        }
                    }
                }
                Stmt::Expr(expr, _) => {
                    if let Some(dropped_var) = rust_is_drop_var_call(expr) {
                        self.drop_var(&dropped_var);
                    } else {
                        self.walk_expr(expr);
                    }
                }
                _ => {}
            }
        }
        self.scope_stack.pop();
    }

    fn walk_expr(&mut self, expr: &Expr) {
        if rust_is_spawn_call(expr) {
            return;
        }
        match expr {
            Expr::Block(b) => self.walk_block(&b.block),
            Expr::Async(a) => self.walk_block(&a.block),
            Expr::Unsafe(u) => self.walk_block(&u.block),
            Expr::If(eif) => {
                if let Expr::Let(el) = eif.cond.as_ref() {
                    // Exact Rust temporary lifetime: lock guard acquired inside `if let` scrutinee
                    // remains alive for the ENTIRE `then_branch`!
                    self.scope_stack.push(Vec::new());
                    if let Some((f, mode, is_async_acq, line)) =
                        rust_expr_lock_acquire_nested(&el.expr, self.sync_fields)
                    {
                        self.check_lock_acquire(&f, mode, line);
                        if let Some(top) = self.scope_stack.last_mut() {
                            top.push(HeldRustGuard {
                                var_name: None,
                                field: f,
                                mode,
                                is_async_lock: is_async_acq,
                            });
                        }
                    } else {
                        self.walk_expr(&el.expr);
                    }
                    self.walk_block(&eif.then_branch);
                    self.scope_stack.pop();
                } else {
                    // Plain boolean `if`: temporaries in condition drop BEFORE `then_branch`!
                    self.walk_expr(&eif.cond);
                    self.walk_block(&eif.then_branch);
                }
                if let Some((_, eb)) = &eif.else_branch {
                    self.walk_expr(eb);
                }
            }
            Expr::Match(em) => {
                // Exact Rust temporary lifetime: lock guard acquired inside `match` scrutinee
                // remains alive across ALL match arms! (Classic PLDI'20 Rust deadlock!)
                self.scope_stack.push(Vec::new());
                if let Some((f, mode, is_async_acq, line)) =
                    rust_expr_lock_acquire_nested(&em.expr, self.sync_fields)
                {
                    self.check_lock_acquire(&f, mode, line);
                    if let Some(top) = self.scope_stack.last_mut() {
                        top.push(HeldRustGuard {
                            var_name: None,
                            field: f,
                            mode,
                            is_async_lock: is_async_acq,
                        });
                    }
                } else {
                    self.walk_expr(&em.expr);
                }
                for arm in &em.arms {
                    if let Some((_, guard)) = &arm.guard {
                        self.walk_expr(guard);
                    }
                    self.walk_expr(&arm.body);
                }
                self.scope_stack.pop();
            }
            Expr::While(ew) => {
                if let Expr::Let(el) = ew.cond.as_ref() {
                    self.scope_stack.push(Vec::new());
                    if let Some((f, mode, is_async_acq, line)) =
                        rust_expr_lock_acquire_nested(&el.expr, self.sync_fields)
                    {
                        self.check_lock_acquire(&f, mode, line);
                        if let Some(top) = self.scope_stack.last_mut() {
                            top.push(HeldRustGuard {
                                var_name: None,
                                field: f,
                                mode,
                                is_async_lock: is_async_acq,
                            });
                        }
                    } else {
                        self.walk_expr(&el.expr);
                    }
                    self.walk_block(&ew.body);
                    self.scope_stack.pop();
                } else {
                    self.walk_expr(&ew.cond);
                    self.walk_block(&ew.body);
                }
            }
            Expr::Loop(el) => self.walk_block(&el.body),
            Expr::ForLoop(ef) => {
                self.walk_expr(&ef.expr);
                self.walk_block(&ef.body);
            }
            Expr::Await(ea) => {
                // If this `.await` IS locking an async mutex (`self.mu.lock().await`), check
                // lock acquisition rather than falsely reporting lock-across-await on itself.
                if let Some((f, mode, _, line)) = rust_expr_lock_acquire(expr, self.sync_fields) {
                    self.check_lock_acquire(&f, mode, line);
                    return;
                }
                self.walk_expr(&ea.base);
                if self.is_async_fn {
                    let line = ea.await_token.span.start().line;
                    let held = self.active_locks();
                    for (fk, (_, is_async_lock)) in held {
                        if !is_async_lock {
                            self.analysis
                                .lock_across_await_methods
                                .entry(self.method_name.to_string())
                                .or_default()
                                .insert(fk.clone());
                            self.record_hazard(
                                "rust_sync_lock_across_await",
                                line,
                                &fk,
                                format!(
                                    "Rust async `{}::{}()` holds blocking sync lock guard on `self.{fk}` across `.await` at line {line} (executor deadlock hazard)",
                                    self.type_name, self.method_name
                                ),
                                format!("Drop the blocking lock guard on `self.{fk}` before `.await`, or switch to `tokio::sync::Mutex`."),
                            );
                        }
                    }
                }
            }
            Expr::MethodCall(mc) => {
                if let Some((f, mode, _, line)) = rust_expr_lock_acquire(expr, self.sync_fields) {
                    self.check_lock_acquire(&f, mode, line);
                    return;
                }
                // Check chained call on a temporary lock: `self.mu.lock().unwrap().foo(arg)`
                // -> `self.mu` is live while evaluating `arg`!
                if let Some((f, mode, is_async_acq, line)) =
                    rust_expr_lock_acquire(&mc.receiver, self.sync_fields)
                {
                    self.check_lock_acquire(&f, mode, line);
                    self.scope_stack.push(vec![HeldRustGuard {
                        var_name: None,
                        field: f,
                        mode,
                        is_async_lock: is_async_acq,
                    }]);
                    for a in &mc.args {
                        self.walk_expr(a);
                    }
                    self.scope_stack.pop();
                    return;
                }
                // P1 (Lock-Held Blocking Wake): calling `Waker::wake()` / `wake_by_ref()` /
                // `Notify::notify_waiters()` while holding a blocking `Mutex`/`RwLock` guard
                // risks re-entrant deadlock (`tokio-8556`, `tokio-8558`, `tokio-8529`).
                let mname_str = mc.method.to_string();
                if matches!(mname_str.as_str(), "wake" | "wake_by_ref" | "notify_waiters") {
                    let held = self.active_locks();
                    let wline = mc.method.span().start().line;
                    for (fk, (_, is_async_lock)) in held {
                        if !is_async_lock {
                            self.analysis
                                .lock_held_blocking_methods
                                .entry(self.method_name.to_string())
                                .or_default()
                                .insert(fk.clone());
                            self.record_hazard(
                                "rust_lock_held_blocking_wake",
                                wline,
                                &fk,
                                format!(
                                    "Rust `{}::{}()` invokes `.{mname_str}()` at line {wline} while holding blocking lock guard on `self.{fk}` (re-entrant wake deadlock hazard)",
                                    self.type_name, self.method_name
                                ),
                                format!(
                                    "Collect wakers and explicitly `drop()` the lock guard on `self.{fk}` before calling `.{mname_str}()`."
                                ),
                            );
                        }
                    }
                }
                // Synchronous 1-hop `self.helper(...)` call
                if matches!(mc.receiver.as_ref(), Expr::Path(p) if p.path.is_ident("self")) {
                    let hname = mc.method.to_string();
                    self.check_helper_call(&hname, mc.method.span().start().line);
                } else {
                    self.walk_expr(&mc.receiver);
                }
                for a in &mc.args {
                    self.walk_expr(a);
                }
            }
            Expr::Call(ec) => {
                if let Some(dropped_var) = rust_is_drop_var_call(expr) {
                    self.drop_var(&dropped_var);
                    return;
                }
                for a in &ec.args {
                    self.walk_expr(a);
                }
            }
            Expr::Assign(ea) => {
                self.walk_expr(&ea.left);
                self.walk_expr(&ea.right);
            }
            Expr::Binary(eb) => {
                self.walk_expr(&eb.left);
                self.walk_expr(&eb.right);
            }
            Expr::Unary(u) => self.walk_expr(&u.expr),
            Expr::Reference(r) => self.walk_expr(&r.expr),
            Expr::Paren(p) => self.walk_expr(&p.expr),
            Expr::Group(g) => self.walk_expr(&g.expr),
            Expr::Try(t) => self.walk_expr(&t.expr),
            Expr::Return(r) => {
                if let Some(e) = &r.expr {
                    self.walk_expr(e);
                }
            }
            Expr::Tuple(t) => {
                for e in &t.elems {
                    self.walk_expr(e);
                }
            }
            Expr::Array(a) => {
                for e in &a.elems {
                    self.walk_expr(e);
                }
            }
            Expr::Index(ix) => {
                self.walk_expr(&ix.expr);
                self.walk_expr(&ix.index);
            }
            _ => {}
        }
    }
}

/// Detect lock acquisition nested inside a `match` / `if let` scrutinee like
/// `self.mu.lock().unwrap().get(&k)` or `*self.mu.lock().unwrap()`.
fn rust_expr_lock_acquire_nested(
    expr: &Expr,
    sync_fields: &BTreeMap<String, SyncFieldDecl>,
) -> Option<(String, LockMode, bool, usize)> {
    if let Some(hit) = rust_expr_lock_acquire(expr, sync_fields) {
        return Some(hit);
    }
    match expr {
        Expr::MethodCall(mc) => rust_expr_lock_acquire_nested(&mc.receiver, sync_fields),
        Expr::Field(ef) => rust_expr_lock_acquire_nested(&ef.base, sync_fields),
        Expr::Index(ix) => rust_expr_lock_acquire_nested(&ix.expr, sync_fields),
        Expr::Reference(r) => rust_expr_lock_acquire_nested(&r.expr, sync_fields),
        Expr::Unary(u) => rust_expr_lock_acquire_nested(&u.expr, sync_fields),
        Expr::Paren(p) => rust_expr_lock_acquire_nested(&p.expr, sync_fields),
        Expr::Try(t) => rust_expr_lock_acquire_nested(&t.expr, sync_fields),
        _ => None,
    }
}

fn collect_rust_struct_and_impls_in_items<'a>(
    items: &'a [Item],
    file: &'a str,
    structs: &mut Vec<(&'a str, &'a syn::ItemStruct)>,
    impl_methods: &mut BTreeMap<String, Vec<(&'a str, &'a syn::ImplItemFn)>>,
) {
    for item in items {
        match item {
            Item::Struct(st) => {
                structs.push((file, st));
            }
            Item::Impl(imp) => {
                let self_ty = compact_rust_type(&imp.self_ty);
                let base_self = self_ty
                    .split('<')
                    .next()
                    .unwrap_or(&self_ty)
                    .rsplit("::")
                    .next()
                    .unwrap_or(&self_ty)
                    .trim()
                    .to_string();
                for assoc in &imp.items {
                    if let ImplItem::Fn(m) = assoc
                        && m.sig
                            .inputs
                            .first()
                            .is_some_and(|a| matches!(a, syn::FnArg::Receiver(_)))
                    {
                        impl_methods.entry(base_self.clone()).or_default().push((file, m));
                    }
                }
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &m.content {
                    collect_rust_struct_and_impls_in_items(sub, file, structs, impl_methods);
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn analyze_rust_struct_sync(
    st: &syn::ItemStruct,
    struct_file: &str,
    methods: &[(&str, &syn::ImplItemFn)],
) -> StructSyncAnalysis {
    let type_name = st.ident.to_string();
    let line = st.span().start().line;
    let sync_fields = rust_sync_fields_for_struct(st);
    let mut analysis = StructSyncAnalysis {
        type_name: type_name.clone(),
        file: struct_file.to_string(),
        line,
        sync_fields: sync_fields.clone(),
        ..StructSyncAnalysis::default()
    };
    if sync_fields.is_empty() || methods.is_empty() {
        return analysis;
    }

    // Pass 1: Entry lock summary for 1-hop `self.helper()` checks
    let mut method_entry_locks: BTreeMap<String, BTreeMap<String, LockMode>> = BTreeMap::new();
    for (_, m) in methods {
        let mut entry = BTreeMap::new();
        collect_rust_method_entry_locks_block(&m.block, &sync_fields, &mut entry);
        method_entry_locks.insert(m.sig.ident.to_string(), entry);
    }

    // Pass 2: Exact lexical RAII walk per method
    let mut seen_hazards = BTreeSet::new();
    for &(mfile, m) in methods {
        let mname = m.sig.ident.to_string();
        let mut ctx = RustSyncWalkCtx {
            type_name: &type_name,
            file: mfile,
            method_name: &mname,
            is_async_fn: m.sig.asyncness.is_some(),
            sync_fields: &sync_fields,
            method_entry_locks: &method_entry_locks,
            scope_stack: Vec::new(),
            analysis: &mut analysis,
            seen_hazards: &mut seen_hazards,
        };
        ctx.walk_block(&m.block);
    }

    // Compute AB-BA lock-order inversions (gate-lock aware)
    analysis.abba_pairs = compute_abba_pairs(&analysis.lock_order_edges);
    for (a, b) in &analysis.abba_pairs {
        let e1 = analysis
            .lock_order_edges
            .iter()
            .find(|e| &e.outer == a && &e.inner == b);
        let e2 = analysis
            .lock_order_edges
            .iter()
            .find(|e| &e.outer == b && &e.inner == a);
        if let (Some(e1), Some(e2)) = (e1, e2) {
            analysis.hazards.push(SyncHazardRecord {
                pattern: "rust_abba_lock_order",
                file: e1.file.clone(),
                line: e1.line,
                method: format!("{},{}", e1.method, e2.method),
                fields: vec![a.clone(), b.clone()],
                summary: format!(
                    "Rust struct `{type_name}` acquires locks in opposite orders: `{}()` locks `self.{a} -> self.{b}` while `{}()` locks `self.{b} -> self.{a}` (AB-BA deadlock)",
                    e1.method, e2.method
                ),
                fix_hint: format!("Enforce a single global lock acquisition order (`self.{a}` before `self.{b}`) across all methods of `{type_name}`."),
            });
        }
    }

    analysis
}

/// Workspace-level Tier 1 AST+CFG pass for Rust synchronization primitives.
pub fn scan_rust_sync_primitives(files: &[(&str, &str)], report: &mut AstScanReport) {
    let mut parsed: Vec<(&str, syn::File)> = Vec::new();
    for &(path, src) in files {
        if let Ok(f) = syn::parse_file(src) {
            parsed.push((path, f));
        }
    }

    let mut structs: Vec<(&str, &syn::ItemStruct)> = Vec::new();
    let mut impl_methods: BTreeMap<String, Vec<(&str, &syn::ImplItemFn)>> = BTreeMap::new();
    for (path, f) in &parsed {
        collect_rust_struct_and_impls_in_items(&f.items, path, &mut structs, &mut impl_methods);
    }

    let existing_matrices: BTreeSet<(String, String)> = report
        .matrices
        .iter()
        .map(|m| (normalize_rel_path(&m.file), m.type_name.clone()))
        .collect();

    for (sfile, st) in structs {
        let sname = st.ident.to_string();
        let sfile_norm = normalize_rel_path(sfile);
        let meths: Vec<(&str, &syn::ImplItemFn)> = impl_methods
            .get(&sname)
            .map(|v| {
                v.iter()
                    .copied()
                    .filter(|(mf, _)| {
                        let mn = normalize_rel_path(mf);
                        mn == sfile_norm || rust_same_module_family(&mn, &sfile_norm)
                    })
                    .collect()
            })
            .unwrap_or_default();
        let analysis = analyze_rust_struct_sync(st, sfile, &meths);
        emit_sync_analysis_to_report(Language::Rust, &analysis, &existing_matrices, report);
    }
}

pub(crate) fn emit_sync_analysis_to_report(
    lang: Language,
    analysis: &StructSyncAnalysis,
    existing_matrices: &BTreeSet<(String, String)>,
    report: &mut AstScanReport,
) {
    for h in &analysis.hazards {
        report.findings.push(AstFinding {
            severity: Severity::High,
            kind: FindingKind::SyncPrimitiveHazard,
            patterns: vec![h.pattern.to_string()],
            language: lang,
            file: h.file.clone(),
            line: h.line,
            type_name: analysis.type_name.clone(),
            method_name: Some(h.method.clone()),
            caller_scope: None,
            fields: h.fields.clone(),
            summary: h.summary.clone(),
            fix_hint: h.fix_hint.clone(),
        });
    }

    // Emit a `TypeStateMatrix` for sync-only structs that have material sync-lifecycle activity
    // so Tier 2 `fsm-check` & `diff --base --concurrency 2` automatically model-check them!
    let key = (normalize_rel_path(&analysis.file), analysis.type_name.clone());
    if analysis.has_material_sync_activity() && !existing_matrices.contains(&key) {
        let mut state_fields = Vec::new();
        for (fkey, decl) in &analysis.sync_fields {
            if matches!(
                decl.kind,
                SyncFieldKind::Mutex | SyncFieldKind::RwLock | SyncFieldKind::Channel
            ) {
                let kind_str = match decl.kind {
                    SyncFieldKind::Mutex => "sync_mutex",
                    SyncFieldKind::RwLock => "sync_rwlock",
                    SyncFieldKind::Channel => "sync_chan",
                    SyncFieldKind::Once => continue,
                };
                let mut populated = BTreeSet::new();
                let mut cleared = BTreeSet::new();
                for m in analysis.touching_methods.keys() {
                    populated.insert(m.clone());
                    cleared.insert(m.clone());
                }
                if populated.is_empty() {
                    populated.insert("<sync>".to_string());
                    cleared.insert("<sync>".to_string());
                }
                state_fields.push(AstStateField {
                    name: fkey.clone(),
                    ty: decl.ty.clone(),
                    kind: kind_str.to_string(),
                    populated_in: populated,
                    cleared_in: cleared,
                    read_in: BTreeSet::new(),
                    guarded_in: BTreeSet::new(),
                });
            }
        }
        if state_fields.is_empty() && analysis.has_material_sync_activity() {
            let mut populated = BTreeSet::new();
            let mut cleared = BTreeSet::new();
            for m in analysis.touching_methods.keys() {
                populated.insert(m.clone());
                cleared.insert(m.clone());
            }
            if populated.is_empty() {
                populated.insert("<sync>".to_string());
                cleared.insert("<sync>".to_string());
            }
            state_fields.push(AstStateField {
                name: "sync_protocol_state".to_string(),
                ty: "protocol".to_string(),
                kind: "sync_protocol".to_string(),
                populated_in: populated,
                cleared_in: cleared,
                read_in: BTreeSet::new(),
                guarded_in: BTreeSet::new(),
            });
        }
        if !state_fields.is_empty() {
            let bits = state_fields.len().clamp(1, 30) as u32;
            report.matrices.push(TypeStateMatrix {
                file: analysis.file.clone(),
                line: analysis.line,
                language: lang,
                type_name: analysis.type_name.clone(),
                suppressed_clippy_bools: false,
                has_teardown_method: false,
                state_fields,
                methods: Vec::new(),
                combo_states: 1u64 << bits,
            });
        }
    }
}

// ===========================================================================
// PART C: Unified FlowIR Projection (`inject_sync_into_extracted_fsm`)
// ===========================================================================

fn ensure_sync_field(
    fsm: &mut ExtractedFsm,
    ilvm_name: &str,
    source_name: &str,
    init_expr: &str,
) {
    if !fsm.fields.iter().any(|f| f.ilvm_name == ilvm_name) {
        fsm.fields.push(ExtractedField {
            source_name: source_name.to_string(),
            ilvm_name: ilvm_name.to_string(),
            domain: ExtractedFieldDomain::Bool,
            init_expr: init_expr.to_string(),
            is_resource: false,
            is_atomic_bool: false,
            guarded_by: None,
        });
    }
}

fn ensure_guarded_sync_field(
    fsm: &mut ExtractedFsm,
    ilvm_name: &str,
    source_name: &str,
    lock_ilvm_name: &str,
) {
    if let Some(existing) = fsm.fields.iter_mut().find(|f| f.ilvm_name == ilvm_name) {
        if existing.guarded_by.is_none() {
            existing.guarded_by = Some(lock_ilvm_name.to_string());
        }
    } else {
        fsm.fields.push(ExtractedField {
            source_name: source_name.to_string(),
            ilvm_name: ilvm_name.to_string(),
            domain: ExtractedFieldDomain::Bool,
            init_expr: "false".to_string(),
            is_resource: false,
            is_atomic_bool: false,
            guarded_by: Some(lock_ilvm_name.to_string()),
        });
    }
}

fn abs_stmts_always_return(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => {
            !else_body.is_empty()
                && abs_stmts_always_return(then_body)
                && abs_stmts_always_return(else_body)
        }
        AbsStmt::Assign { .. } | AbsStmt::IoCheckpoint { .. } => false,
    })
}

fn inject_stmts_before_return(body: &mut Vec<AbsStmt>, mut stmts: Vec<AbsStmt>) {
    if stmts.is_empty() {
        return;
    }
    if body.is_empty() {
        *body = stmts;
        return;
    }
    let insert_at = body
        .iter()
        .position(|s| match s {
            AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => true,
            AbsStmt::If {
                then_body,
                else_body,
                ..
            } => {
                !else_body.is_empty()
                    && abs_stmts_always_return(then_body)
                    && abs_stmts_always_return(else_body)
            }
            AbsStmt::Assign { .. } | AbsStmt::IoCheckpoint { .. } => false,
        })
        .unwrap_or(body.len());
    let tail = body.split_off(insert_at);
    body.append(&mut stmts);
    body.extend(tail);
}

fn ensure_sync_invariant(fsm: &mut ExtractedFsm, id: &str, description: &str, expr: &str) {
    if !fsm.user_invariants.iter().any(|inv| inv.id == id) {
        fsm.user_invariants.push(ExtractedInvariant {
            id: id.to_string(),
            description: description.to_string(),
            expr: expr.to_string(),
            origin: InvariantOrigin::CodeAssertion,
            line: Some(fsm.line),
        });
    }
}

fn ensure_sync_flow_mut<'a>(
    fsm: &'a mut ExtractedFsm,
    sync_ilvm_name: &str,
    source_method: &str,
    line: usize,
) -> &'a mut ExtractedFlow {
    if let Some(pos) = fsm.flows.iter().position(|f| f.ilvm_name == sync_ilvm_name) {
        return &mut fsm.flows[pos];
    }
    fsm.flows.push(ExtractedFlow {
        source_name: source_method.to_string(),
        ilvm_name: sync_ilvm_name.to_string(),
        line,
        is_async: false,
        is_teardown: false,
        is_drop: false,
        is_mut_self: true,
        consumes_self: false,
        consumes_self_terminally: false,
        returns_result: false,
        params: Vec::new(),
        ext_params: Vec::new(),
        body: Vec::new(),
    });
    fsm.flows.last_mut().expect("just pushed sync flow")
}

/// Project discovered synchronization primitive state machines & invariants orthogonally onto an
/// [`ExtractedFsm`] via dedicated `sync_check_*` flows + `<sync:*>` ghost fields so `ilvm-core`'s
/// existing BFS + `--concurrency 2` verifies them natively with ZERO perturbation to business-state
/// checks (`LIVELOCK_TRAP`, `TERMINAL_RESURRECTION`, `DEADLOCK`, `FAULT_BROKEN_INVARIANT`).
pub(crate) fn inject_sync_into_extracted_fsm(
    fsm: &mut ExtractedFsm,
    analysis: &StructSyncAnalysis,
) {
    let needs_healthy_sync_scaffold =
        fsm.fields.is_empty() && !analysis.touching_methods.is_empty();
    if !analysis.has_any_closable_chan_or_lock_ops() && !needs_healthy_sync_scaffold {
        return;
    }

    // 1. AB-BA Lock-Order Deadlock -> Orthogonal `sync_check_abba_*` flows + `--concurrency 2` BFS!
    for (a, b) in &analysis.abba_pairs {
        let sa = sanitize_lower_ident(a, "a");
        let sb = sanitize_lower_ident(b, "b");
        let lock_a = format!("lock_{sa}");
        let lock_b = format!("lock_{sb}");
        let want_ab = format!("want_{sa}_to_{sb}");
        let want_ba = format!("want_{sb}_to_{sa}");
        ensure_sync_field(fsm, &lock_a, &format!("<sync:lock:{a}>"), "false");
        ensure_sync_field(fsm, &lock_b, &format!("<sync:lock:{b}>"), "false");
        ensure_sync_field(fsm, &want_ab, "<sync:monitor:want>", "false");
        ensure_sync_field(fsm, &want_ba, "<sync:monitor:want>", "false");
        let inv_id = format!(
            "INV_SYNC_NO_ABBA_{}_{}",
            sa.to_ascii_uppercase(),
            sb.to_ascii_uppercase()
        );
        ensure_sync_invariant(
            fsm,
            &inv_id,
            &format!("Concurrent methods must not deadlock acquiring `{a}` and `{b}` in opposite orders"),
            &format!("!({want_ab} && {want_ba})"),
        );

        let e_ab = analysis
            .lock_order_edges
            .iter()
            .find(|e| &e.outer == a && &e.inner == b)
            .cloned();
        let e_ba = analysis
            .lock_order_edges
            .iter()
            .find(|e| &e.outer == b && &e.inner == a)
            .cloned();

        for (edge_opt, first_lock, want_field, dir_tag) in [
            (e_ab, &lock_a, &want_ab, format!("{sa}_to_{sb}")),
            (e_ba, &lock_b, &want_ba, format!("{sb}_to_{sa}")),
        ] {
            let Some(edge) = edge_opt else { continue };
            let mut inner_stmts = vec![
                AbsStmt::Assign {
                    ilvm_field: first_lock.clone(),
                    expr: "true".to_string(),
                },
                AbsStmt::Assign {
                    ilvm_field: want_field.clone(),
                    expr: "true".to_string(),
                },
                AbsStmt::IoCheckpoint {
                    line: edge.line,
                    reason: format!("sync_lock_wait_{}", edge.inner),
                    on_error: vec![
                        AbsStmt::Assign {
                            ilvm_field: want_field.clone(),
                            expr: "false".to_string(),
                        },
                        AbsStmt::Assign {
                            ilvm_field: first_lock.clone(),
                            expr: "false".to_string(),
                        },
                        AbsStmt::ReturnErr("sync_wait_abort".to_string()),
                    ],
                    on_cancel: vec![
                        AbsStmt::Assign {
                            ilvm_field: want_field.clone(),
                            expr: "false".to_string(),
                        },
                        AbsStmt::Assign {
                            ilvm_field: first_lock.clone(),
                            expr: "false".to_string(),
                        },
                        AbsStmt::ReturnErr("sync_wait_abort".to_string()),
                    ],
                },
                AbsStmt::Assign {
                    ilvm_field: want_field.clone(),
                    expr: "false".to_string(),
                },
                AbsStmt::Assign {
                    ilvm_field: first_lock.clone(),
                    expr: "false".to_string(),
                },
            ];
            let mut guarded = vec![AbsStmt::If {
                cond: AbsCond::FieldBool {
                    ilvm_field: first_lock.clone(),
                    expected: false,
                },
                then_body: inner_stmts,
                else_body: Vec::new(),
            }];
            for gate in &edge.gate_locks {
                let glock = format!("lock_{}", sanitize_lower_ident(gate, "g"));
                ensure_sync_field(fsm, &glock, &format!("<sync:lock:{gate}>"), "false");
                inner_stmts = vec![AbsStmt::Assign {
                    ilvm_field: glock.clone(),
                    expr: "true".to_string(),
                }];
                inner_stmts.extend(guarded);
                inner_stmts.push(AbsStmt::Assign {
                    ilvm_field: glock.clone(),
                    expr: "false".to_string(),
                });
                guarded = vec![AbsStmt::If {
                    cond: AbsCond::FieldBool {
                        ilvm_field: glock,
                        expected: false,
                    },
                    then_body: inner_stmts,
                    else_body: Vec::new(),
                }];
            }
            let flow_name = format!(
                "sync_check_abba_{}_{dir_tag}",
                sanitize_lower_ident(&edge.method, "m")
            );
            let fl = ensure_sync_flow_mut(fsm, &flow_name, &edge.method, edge.line);
            inject_stmts_before_return(&mut fl.body, guarded);
        }
    }

    // 2. Go Early-Return Lock Leaks -> `ghost lock_<f>` + `INV_SYNC_LOCK_BALANCED_<F>`
    let mut leaked_locks: BTreeSet<String> = BTreeSet::new();
    for (mname, locks) in &analysis.lock_leak_methods {
        let line = analysis.touching_methods.get(mname).copied().unwrap_or(fsm.line);
        let flow_name = format!("sync_check_leak_{}", sanitize_lower_ident(mname, "m"));
        for lk in locks {
            leaked_locks.insert(lk.clone());
            let fname = format!("lock_{}", sanitize_lower_ident(lk, "mu"));
            ensure_sync_field(fsm, &fname, &format!("<sync:lock:{lk}>"), "false");
            let fl = ensure_sync_flow_mut(fsm, &flow_name, mname, line);
            inject_stmts_before_return(
                &mut fl.body,
                vec![AbsStmt::Assign {
                    ilvm_field: fname.clone(),
                    expr: "true".to_string(),
                }],
            );
        }
    }
    for lk in &leaked_locks {
        let fname = format!("lock_{}", sanitize_lower_ident(lk, "mu"));
        let inv_id = format!(
            "INV_SYNC_LOCK_BALANCED_{}",
            sanitize_lower_ident(lk, "mu").to_ascii_uppercase()
        );
        ensure_sync_invariant(
            fsm,
            &inv_id,
            &format!("Lock `{lk}` must be released on all method return paths"),
            &format!("!{fname}"),
        );
    }

    // 3. Double-Lock Deadlock -> `ghost sync_double_lock` + `INV_SYNC_NO_DOUBLE_LOCK`
    if !analysis.double_lock_methods.is_empty() {
        ensure_sync_field(fsm, "sync_double_lock", "<sync:monitor:double_lock>", "false");
        ensure_sync_invariant(
            fsm,
            "INV_SYNC_NO_DOUBLE_LOCK",
            "Mutex must never be re-acquired while already held by the same execution frame",
            "!sync_double_lock",
        );
        for (mname, locks) in &analysis.double_lock_methods {
            let line = analysis.touching_methods.get(mname).copied().unwrap_or(fsm.line);
            for lk in locks {
                let fname = format!("lock_{}", sanitize_lower_ident(lk, "mu"));
                ensure_sync_field(fsm, &fname, &format!("<sync:lock:{lk}>"), "false");
            }
            let flow_name = format!("sync_check_dlock_{}", sanitize_lower_ident(mname, "m"));
            let fl = ensure_sync_flow_mut(fsm, &flow_name, mname, line);
            inject_stmts_before_return(
                &mut fl.body,
                vec![AbsStmt::Assign {
                    ilvm_field: "sync_double_lock".to_string(),
                    expr: "true".to_string(),
                }],
            );
        }
    }

    // 4. RwLock Upgrade/Conflict Deadlock -> `ghost sync_rwlock_deadlock` + `INV_SYNC_NO_RWLOCK_UPGRADE`
    if !analysis.rwlock_upgrade_methods.is_empty() {
        ensure_sync_field(fsm, "sync_rwlock_deadlock", "<sync:monitor:rwlock>", "false");
        ensure_sync_invariant(
            fsm,
            "INV_SYNC_NO_RWLOCK_UPGRADE",
            "RwLock must never acquire a conflicting lock mode while already held in the same frame",
            "!sync_rwlock_deadlock",
        );
        for (mname, locks) in &analysis.rwlock_upgrade_methods {
            let line = analysis.touching_methods.get(mname).copied().unwrap_or(fsm.line);
            for lk in locks {
                let fname = format!("lock_{}", sanitize_lower_ident(lk, "rw"));
                ensure_sync_field(fsm, &fname, &format!("<sync:lock:{lk}>"), "false");
            }
            let flow_name = format!("sync_check_rwlock_{}", sanitize_lower_ident(mname, "m"));
            let fl = ensure_sync_flow_mut(fsm, &flow_name, mname, line);
            inject_stmts_before_return(
                &mut fl.body,
                vec![AbsStmt::Assign {
                    ilvm_field: "sync_rwlock_deadlock".to_string(),
                    expr: "true".to_string(),
                }],
            );
        }
    }

    // 5. Rust Sync Lock Held Across `.await` -> `ghost sync_lock_across_await` + `INV_SYNC_LOCK_ACROSS_AWAIT`
    if !analysis.lock_across_await_methods.is_empty() {
        ensure_sync_field(
            fsm,
            "sync_lock_across_await",
            "<sync:monitor:lock_await>",
            "false",
        );
        ensure_sync_invariant(
            fsm,
            "INV_SYNC_LOCK_ACROSS_AWAIT",
            "Blocking Mutex/RwLock guard must not be held across an .await suspension point",
            "!sync_lock_across_await",
        );
        for (mname, locks) in &analysis.lock_across_await_methods {
            let line = analysis.touching_methods.get(mname).copied().unwrap_or(fsm.line);
            for lk in locks {
                let fname = format!("lock_{}", sanitize_lower_ident(lk, "mu"));
                ensure_sync_field(fsm, &fname, &format!("<sync:lock:{lk}>"), "false");
            }
            let flow_name = format!("sync_check_await_{}", sanitize_lower_ident(mname, "m"));
            let fl = ensure_sync_flow_mut(fsm, &flow_name, mname, line);
            inject_stmts_before_return(
                &mut fl.body,
                vec![AbsStmt::Assign {
                    ilvm_field: "sync_lock_across_await".to_string(),
                    expr: "true".to_string(),
                }],
            );
        }
    }

    // 6. Go Channel Double-Close -> `ghost chan_closed_<ch>` + `INV_SYNC_NO_DOUBLE_CLOSE`
    if !analysis.unguarded_close_methods.is_empty() || !analysis.unguarded_send_methods.is_empty() {
        for ch in &analysis.closable_channels {
            let cf = format!("chan_closed_{}", sanitize_lower_ident(ch, "ch"));
            ensure_sync_field(fsm, &cf, &format!("<sync:chan:{ch}>"), "false");
        }
    }
    if !analysis.unguarded_close_methods.is_empty() {
        ensure_sync_field(fsm, "sync_double_close", "<sync:monitor:double_close>", "false");
        ensure_sync_invariant(
            fsm,
            "INV_SYNC_NO_DOUBLE_CLOSE",
            "Go channel must never be closed twice (panics at runtime)",
            "!sync_double_close",
        );
        for (mname, chs) in &analysis.unguarded_close_methods {
            let line = analysis.touching_methods.get(mname).copied().unwrap_or(fsm.line);
            let flow_name = format!("sync_check_close_{}", sanitize_lower_ident(mname, "m"));
            let fl = ensure_sync_flow_mut(fsm, &flow_name, mname, line);
            let mut stmts = Vec::new();
            for ch in chs {
                let cf = format!("chan_closed_{}", sanitize_lower_ident(ch, "ch"));
                stmts.push(AbsStmt::If {
                    cond: AbsCond::FieldBool {
                        ilvm_field: cf.clone(),
                        expected: true,
                    },
                    then_body: vec![AbsStmt::Assign {
                        ilvm_field: "sync_double_close".to_string(),
                        expr: "true".to_string(),
                    }],
                    else_body: Vec::new(),
                });
                stmts.push(AbsStmt::Assign {
                    ilvm_field: cf,
                    expr: "true".to_string(),
                });
            }
            inject_stmts_before_return(&mut fl.body, stmts);
        }
    }

    // 7. Go Send-on-Closed-Channel -> `ghost sync_send_closed_chan` + `INV_SYNC_NO_SEND_CLOSED_CHAN`
    if !analysis.unguarded_send_methods.is_empty() {
        ensure_sync_field(
            fsm,
            "sync_send_closed_chan",
            "<sync:monitor:send_closed>",
            "false",
        );
        ensure_sync_invariant(
            fsm,
            "INV_SYNC_NO_SEND_CLOSED_CHAN",
            "Go channel must not be sent to after close() (panics at runtime)",
            "!sync_send_closed_chan",
        );
        for (mname, chs) in &analysis.guarded_close_methods {
            let line = analysis.touching_methods.get(mname).copied().unwrap_or(fsm.line);
            let flow_name = format!("sync_check_gclose_{}", sanitize_lower_ident(mname, "m"));
            let fl = ensure_sync_flow_mut(fsm, &flow_name, mname, line);
            let mut stmts = Vec::new();
            for ch in chs {
                let cf = format!("chan_closed_{}", sanitize_lower_ident(ch, "ch"));
                stmts.push(AbsStmt::If {
                    cond: AbsCond::FieldBool {
                        ilvm_field: cf.clone(),
                        expected: false,
                    },
                    then_body: vec![AbsStmt::Assign {
                        ilvm_field: cf,
                        expr: "true".to_string(),
                    }],
                    else_body: Vec::new(),
                });
            }
            inject_stmts_before_return(&mut fl.body, stmts);
        }
        for (mname, chs) in &analysis.unguarded_send_methods {
            let line = analysis.touching_methods.get(mname).copied().unwrap_or(fsm.line);
            let flow_name = format!("sync_check_send_{}", sanitize_lower_ident(mname, "m"));
            let fl = ensure_sync_flow_mut(fsm, &flow_name, mname, line);
            let mut stmts = Vec::new();
            for ch in chs {
                let cf = format!("chan_closed_{}", sanitize_lower_ident(ch, "ch"));
                stmts.push(AbsStmt::If {
                    cond: AbsCond::FieldBool {
                        ilvm_field: cf,
                        expected: true,
                    },
                    then_body: vec![AbsStmt::Assign {
                        ilvm_field: "sync_send_closed_chan".to_string(),
                        expr: "true".to_string(),
                    }],
                    else_body: Vec::new(),
                });
            }
            inject_stmts_before_return(&mut fl.body, stmts);
        }
    }

    // 8. Go Local Unbuffered `make(chan T)` + `go func()` Cancel-Leak -> `INV_SYNC_NO_CHAN_CANCEL_LEAK`
    if !analysis.chan_cancel_leak_methods.is_empty() {
        ensure_sync_field(
            fsm,
            "sync_chan_cancel_leak",
            "<sync:monitor:chan_cancel_leak>",
            "false",
        );
        ensure_sync_invariant(
            fsm,
            "INV_SYNC_NO_CHAN_CANCEL_LEAK",
            "Spawned goroutine must not block permanently on an unbuffered local channel when the enclosing method exits early",
            "!sync_chan_cancel_leak",
        );
        for mname in analysis.chan_cancel_leak_methods.keys() {
            let line = analysis.touching_methods.get(mname).copied().unwrap_or(fsm.line);
            let flow_name = format!("sync_check_chan_leak_{}", sanitize_lower_ident(mname, "m"));
            let fl = ensure_sync_flow_mut(fsm, &flow_name, mname, line);
            inject_stmts_before_return(
                &mut fl.body,
                vec![AbsStmt::Assign {
                    ilvm_field: "sync_chan_cancel_leak".to_string(),
                    expr: "true".to_string(),
                }],
            );
        }
    }

    // 9. Universal 5-Language Protocol Monitors (Double-Unlock, Improper Locking, DCL Volatile,
    //    Local Resource/Tx Leak, Unsettled Promise, Swallowed Cancel, Lock-Held Wake, WaitGroup) -> Orthogonal `sync_check_*`!
    type ProtocolMonitorSpec<'a> = (&'a BTreeMap<String, BTreeSet<String>>, &'a str, &'a str, &'a str, &'a str);
    let extra_monitors: [ProtocolMonitorSpec<'_>; 8] = [
        (
            &analysis.double_unlock_methods,
            "sync_double_unlock",
            "INV_SYNC_NO_DOUBLE_UNLOCK",
            "Lock must not be unlocked more times than it was acquired",
            "sync_check_dunlock",
        ),
        (
            &analysis.improper_locking_methods,
            "sync_improper_locking",
            "INV_SYNC_PROPER_LOCKING",
            "Shared state protected by a lock must not be mutated unsynchronized or guarded by a thread-local lock",
            "sync_check_plock",
        ),
        (
            &analysis.dcl_volatile_methods,
            "sync_dcl_non_volatile",
            "INV_SYNC_DCL_VOLATILE",
            "Double-checked locking field must be declared volatile to prevent unsafe publication",
            "sync_check_dcl",
        ),
        (
            &analysis.local_resource_leak_methods,
            "sync_resource_leak",
            "INV_SYNC_RESOURCE_CLOSED",
            "Locally opened closeable resource, temporary file, or transaction must be released on all exit paths",
            "sync_check_res_leak",
        ),
        (
            &analysis.unsettled_promise_methods,
            "sync_unsettled_promise",
            "INV_SYNC_PROMISE_SETTLED",
            "Promise executor must settle (resolve or reject) on every reachable return path",
            "sync_check_promise",
        ),
        (
            &analysis.swallowed_cancel_methods,
            "sync_swallowed_cancel",
            "INV_SYNC_CANCEL_PROPAGATED",
            "Async cancellation exception must be re-raised rather than swallowed silently",
            "sync_check_cancel",
        ),
        (
            &analysis.lock_held_blocking_methods,
            "sync_lock_held_block",
            "INV_SYNC_NO_LOCK_HELD_BLOCK",
            "Blocking lock guard must be released before invoking wake/notify/blocking operations",
            "sync_check_lblock",
        ),
        (
            &analysis.waitgroup_bug_methods,
            "sync_waitgroup_bug",
            "INV_SYNC_WAITGROUP_SAFE",
            "WaitGroup Add must happen before spawning goroutine and every goroutine exit must invoke Done",
            "sync_check_wg",
        ),
    ];
    for (methods_map, field_name, inv_id, desc, flow_prefix) in extra_monitors {
        if !methods_map.is_empty() {
            ensure_sync_field(fsm, field_name, &format!("<sync:monitor:{field_name}>"), "false");
            ensure_sync_invariant(fsm, inv_id, desc, &format!("!{field_name}"));
            for mname in methods_map.keys() {
                let line = analysis.touching_methods.get(mname).copied().unwrap_or(fsm.line);
                let flow_name = format!("{flow_prefix}_{}", sanitize_lower_ident(mname, "m"));
                let fl = ensure_sync_flow_mut(fsm, &flow_name, mname, line);
                inject_stmts_before_return(
                    &mut fl.body,
                    vec![AbsStmt::Assign {
                        ilvm_field: field_name.to_string(),
                        expr: "true".to_string(),
                    }],
                );
            }
        }
    }

    // 10. First-Class Kernel `guarded_by(mu)` Lock-Set Projection (Issue #25):
    // Emits native `ghost guarded_by(lock_<L>) sync_data_<f>: bool = false` so `ilvm-core`'s
    // `lower.rs` synthesizes `INV_LOCK_GUARD_sync_data_<f>` checked natively by BFS, Z3 SMT,
    // TLA+, and Lean 4 — zero custom monitor boilerplate!
    if !analysis.lock_set_violations.is_empty() {
        for viol in &analysis.lock_set_violations {
            let lock_ilvm = format!("lock_{}", sanitize_lower_ident(&viol.lock, "mu"));
            let data_ilvm = format!("sync_data_{}", sanitize_lower_ident(&viol.field, "f"));
            ensure_sync_field(fsm, &lock_ilvm, &format!("<sync:lock:{}>", viol.lock), "false");
            ensure_guarded_sync_field(
                fsm,
                &data_ilvm,
                &format!("<sync:guarded:{}>", viol.field),
                &lock_ilvm,
            );
            let flow_name = format!(
                "sync_check_lockset_{}_{}",
                sanitize_lower_ident(&viol.method, "m"),
                sanitize_lower_ident(&viol.field, "f")
            );
            let fl = ensure_sync_flow_mut(fsm, &flow_name, &viol.method, viol.line);
            inject_stmts_before_return(
                &mut fl.body,
                vec![AbsStmt::Assign {
                    ilvm_field: data_ilvm,
                    expr: "true".to_string(),
                }],
            );
        }
    }

    // Healthy sync-only scaffold: if the struct had no other extractable finite-state fields
    // (only Mutex/RwLock/chan or local channel goroutine ops), materialize minimal ghost state
    // so fixed versions extract cleanly for `ilvm diff <buggy> --base <fixed>` with 0 FP.
    if fsm.fields.is_empty() && !analysis.touching_methods.is_empty() {
        for decl in analysis.sync_fields.values() {
            match decl.kind {
                SyncFieldKind::Mutex | SyncFieldKind::RwLock => {
                    let fname = format!("lock_{}", sanitize_lower_ident(&decl.key, "mu"));
                    ensure_sync_field(fsm, &fname, &format!("<sync:lock:{}>", decl.key), "false");
                }
                SyncFieldKind::Channel => {
                    let cf = format!("chan_closed_{}", sanitize_lower_ident(&decl.key, "ch"));
                    ensure_sync_field(fsm, &cf, &format!("<sync:chan:{}>", decl.key), "false");
                }
                SyncFieldKind::Once => {}
            }
        }
        if fsm.fields.is_empty() {
            ensure_sync_field(
                fsm,
                "sync_chan_cancel_leak",
                "<sync:monitor:chan_cancel_leak>",
                "false",
            );
        }
        if fsm.flows.is_empty() {
            let first = analysis.touching_methods.iter().next();
            let (mname, line) = first
                .map(|(m, l)| (m.as_str(), *l))
                .unwrap_or(("sync_noop", fsm.line));
            let fl = ensure_sync_flow_mut(fsm, "sync_check_healthy", mname, line);
            if fl.body.is_empty() {
                fl.body.push(AbsStmt::ReturnOk);
            }
        }
    }
}
