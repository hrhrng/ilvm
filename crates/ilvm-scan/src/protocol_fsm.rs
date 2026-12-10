//! 5-Language Universal Protocol & Lifecycle FSM Engine (`#![forbid(unsafe_code)]`).
//!
//! Brings full 5-language parity (`Java`, `Python`, `TypeScript/JS`, `Go`, `Rust`) to ILVM's
//! first-principles state-machine paradigms — with ZERO new `FlowIR` primitives and ZERO
//! user-identifier wordlists (100% alpha-invariant; strictly language keywords & standard
//! library APIs):
//!
//! 1. **Lock & Synchronization FSM (`Unlocked <-> Locked | Shared | Exclusive`)**:
//!    - **Java**: `ReentrantLock` / `Lock` / `StampedLock` / `ReentrantReadWriteLock` /
//!      `synchronized(lock)` / `synchronized` methods (missing `finally { unlock() }`,
//!      double-lock hold-count leak, double-unlock, RwLock read->write upgrade, AB-BA
//!      lock-order deadlock via `--concurrency 2`, non-`volatile` double-checked locking,
//!      thread-local lock / asymmetric unsynchronized field mutation).
//!    - **Python**: `threading.Lock` / `threading.RLock` / `asyncio.Lock` (missing
//!      `with`/`finally { release() }`, double-acquire, blocking `threading.Lock` across
//!      `await`, AB-BA lock-order deadlock).
//! 2. **Local Resource, Temp-File & Transaction Lifecycle FSM (`Open -> Closed`, `Begun -> Commit|Rollback`)**:
//!    - **Java**: JDK `Closeable`/`AutoCloseable` handles, `File.createTempFile`, `setAutoCommit(false)`
//!    - **Go**: `os.Open`/`os.Create`/`os.CreateTemp`/`time.NewTicker`/`sql.Open`/`Begin`/`BeginTx`
//!    - **Python**: `open()` / `sqlite3.connect` / `socket.socket` / `aiohttp.ClientSession`
//!    - **TypeScript/JS**: `fs.promises.open` / `fsPromises.open`
//! 3. **Async Settlement & Cancellation FSM (`Pending -> Settled | Cancelled`)**:
//!    - **TypeScript/JS**: `new Promise((p0, p1) => ...)` early-return paths leaving the Promise unsettled
//!    - **Python**: `async def` `except BaseException:` / bare `except:` / `except CancelledError:` without `raise`
//!
//! Strictly gated behind `ScanOptions::sync_primitive_fsm_enabled()` (`--no-sync-fsm` / `ILVM_SYNC_FSM=0`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use oxc_allocator::Allocator;
use oxc_ast::ast::{
    ArrowFunctionBody, BindingPattern, Class, ClassElement, Declaration, Expression, Function,
    Statement,
};
use oxc_parser::Parser;
use oxc_span::SourceType;
use rustpython_parser::ast::{self, ExceptHandler, Expr, Mod, Ranged, Stmt};
use rustpython_parser::{Mode, parse as parse_python};

use crate::go_parser::{GoExpr, GoFuncDecl, GoStmt};
use crate::java_parser::{
    JavaClassDecl, JavaExpr, JavaFieldDecl, JavaFile, JavaMethodDecl, JavaStmt, parse_java_file,
};
use crate::model::{AstFinding, AstScanReport, FindingKind, Language, Severity};
use crate::sync_fsm::{
    LockMode, LockOrderEdge, LockSetViolation, StructSyncAnalysis, SyncFieldDecl, SyncFieldKind,
    SyncHazardRecord, compute_abba_pairs, emit_sync_analysis_to_report,
};
use crate::workspace::normalize_rel_path;

// ===========================================================================
// PART 1: JAVA PROTOCOL FSM (Locks, Monitors, DCL, Resources, TempFiles, Tx)
// ===========================================================================

fn java_simple_type(ty: &str) -> &str {
    let base = ty.split('<').next().unwrap_or(ty).trim();
    let base = base.trim_end_matches("[]").trim();
    base.rsplit('.').next().unwrap_or(base).trim()
}

fn classify_java_lock_type(ty: &str) -> Option<SyncFieldKind> {
    match java_simple_type(ty) {
        "ReentrantLock" | "Lock" | "StampedLock" => Some(SyncFieldKind::Mutex),
        "ReentrantReadWriteLock" | "ReadWriteLock" => Some(SyncFieldKind::RwLock),
        _ => None,
    }
}

fn is_java_semaphore_type(ty: &str) -> bool {
    java_simple_type(ty) == "Semaphore"
}

/// True iff `m` takes a standard Java/Jakarta/Netty/Spring server request-handler parameter
/// (long-lived JVM server lifecycle where `File.deleteOnExit()` leaks disk & `DeleteOnExitHook`
/// heap memory until JVM shutdown — CERT FIO03-J / CWE-459). Zero user-identifier wordlists!
fn java_method_is_server_request_handler(m: &JavaMethodDecl) -> bool {
    m.params.iter().any(|p| {
        matches!(
            java_simple_type(&p.ty),
            "HttpServletRequest"
                | "HttpServletResponse"
                | "ServletRequest"
                | "ServletResponse"
                | "HttpExchange"
                | "ServerHttpRequest"
                | "ServerWebExchange"
                | "ChannelHandlerContext"
        )
    })
}

fn is_java_closeable_type(ty: &str) -> bool {
    matches!(
        java_simple_type(ty),
        "FileInputStream"
            | "FileOutputStream"
            | "BufferedInputStream"
            | "BufferedOutputStream"
            | "InputStreamReader"
            | "OutputStreamWriter"
            | "BufferedReader"
            | "BufferedWriter"
            | "FileReader"
            | "FileWriter"
            | "RandomAccessFile"
            | "Scanner"
            | "Socket"
            | "ServerSocket"
            | "DatagramSocket"
            | "SocketChannel"
            | "ServerSocketChannel"
            | "DatagramChannel"
            | "FileChannel"
            | "Connection"
            | "Statement"
            | "PreparedStatement"
            | "CallableStatement"
            | "ResultSet"
            | "ZipFile"
            | "JarFile"
            | "PrintWriter"
            | "ObjectInputStream"
            | "ObjectOutputStream"
            | "DataInputStream"
            | "DataOutputStream"
            | "ZipInputStream"
            | "ZipOutputStream"
            | "GZIPInputStream"
            | "GZIPOutputStream"
            | "JarInputStream"
            | "JarOutputStream"
    )
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum JavaLocalResKind {
    Closeable,
    TempFile,
}

fn classify_java_resource_alloc(decl_ty: Option<&str>, expr: &JavaExpr) -> Option<JavaLocalResKind> {
    match expr {
        JavaExpr::New { ty, .. } => {
            if is_java_closeable_type(ty) {
                Some(JavaLocalResKind::Closeable)
            } else {
                None
            }
        }
        JavaExpr::Call {
            receiver, method, ..
        } => {
            let recv_txt = receiver.as_deref().map(java_expr_compact).unwrap_or_default();
            let recv_simple = recv_txt.rsplit('.').next().unwrap_or(&recv_txt);
            if matches!(method.as_str(), "createTempFile" | "createTempDirectory")
                && matches!(recv_simple, "File" | "Files")
            {
                return Some(JavaLocalResKind::TempFile);
            }
            if matches!(
                (recv_simple, method.as_str()),
                ("DriverManager", "getConnection")
                    | ("Files", "newBufferedReader")
                    | ("Files", "newBufferedWriter")
                    | ("Files", "newInputStream")
                    | ("Files", "newOutputStream")
                    | ("Files", "lines")
                    | ("FileChannel", "open")
                    | ("SocketChannel", "open")
                    | ("ServerSocketChannel", "open")
                    | ("DatagramChannel", "open")
            ) {
                return Some(JavaLocalResKind::Closeable);
            }
            if matches!(
                method.as_str(),
                "getConnection"
                    | "createStatement"
                    | "prepareStatement"
                    | "prepareCall"
                    | "executeQuery"
                    | "openStream"
                    | "getInputStream"
                    | "getOutputStream"
            ) && decl_ty.is_some_and(is_java_closeable_type)
            {
                return Some(JavaLocalResKind::Closeable);
            }
            None
        }
        _ => None,
    }
}

fn java_expr_compact(expr: &JavaExpr) -> String {
    match expr {
        JavaExpr::Ident { name, .. } => name.clone(),
        JavaExpr::This { .. } => "this".to_string(),
        JavaExpr::Super { .. } => "super".to_string(),
        JavaExpr::FieldAccess { object, field, .. } => {
            format!("{}.{field}", java_expr_compact(object))
        }
        JavaExpr::Call {
            receiver, method, ..
        } => {
            if let Some(r) = receiver {
                format!("{}.{method}()", java_expr_compact(r))
            } else {
                format!("{method}()")
            }
        }
        _ => String::new(),
    }
}

fn java_resolve_lock_target(
    expr: &JavaExpr,
    class_fields: &BTreeMap<String, &JavaFieldDecl>,
    local_locks: &BTreeMap<String, SyncFieldKind>,
    shadowed: &BTreeSet<String>,
) -> Option<(String, bool)> {
    // Returns `(canonical_lock_key, is_local_var)`
    match expr {
        JavaExpr::This { .. } => Some(("<this>".to_string(), false)),
        JavaExpr::Ident { name, .. } => {
            if local_locks.contains_key(name) {
                Some((format!("local:{name}"), true))
            } else if !shadowed.contains(name) && class_fields.contains_key(name) {
                Some((name.clone(), false))
            } else {
                None
            }
        }
        JavaExpr::FieldAccess { object, field, .. } => {
            if matches!(object.as_ref(), JavaExpr::This { .. }) && class_fields.contains_key(field)
            {
                Some((field.clone(), false))
            } else if field == "class" {
                Some((format!("{}.class", java_expr_compact(object)), false))
            } else if class_fields.contains_key(field) {
                Some((field.clone(), false))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Classify Java `lock.lock()` / `lock.unlock()` / `rw.readLock().lock()` / `rw.writeLock().unlock()`
/// Returns `(lock_key, is_acquire, mode, is_try_lock, is_local)`.
fn java_classify_lock_call(
    receiver: Option<&JavaExpr>,
    method: &str,
    class_fields: &BTreeMap<String, &JavaFieldDecl>,
    local_locks: &BTreeMap<String, SyncFieldKind>,
    shadowed: &BTreeSet<String>,
) -> Option<(String, bool, LockMode, bool, bool)> {
    let recv = receiver?;
    let (is_acq, is_try) = match method {
        "lock" | "lockInterruptibly" => (true, false),
        "tryLock" => (true, true),
        "unlock" => (false, false),
        _ => return None,
    };
    // Case 1: `rw.readLock().lock()` / `rw.writeLock().unlock()`
    if let JavaExpr::Call {
        receiver: inner_recv,
        method: inner_m,
        args,
        ..
    } = recv
        && args.is_empty()
        && matches!(inner_m.as_str(), "readLock" | "writeLock")
        && let Some(ir) = inner_recv.as_deref()
        && let Some((k, is_loc)) = java_resolve_lock_target(ir, class_fields, local_locks, shadowed)
    {
        let mode = if inner_m == "readLock" {
            LockMode::Shared
        } else {
            LockMode::Exclusive
        };
        return Some((k, is_acq, mode, is_try, is_loc));
    }
    // Case 2: `mu.lock()` / `mu.unlock()` on declared Lock/ReentrantLock/StampedLock field or local
    if let Some((k, is_loc)) = java_resolve_lock_target(recv, class_fields, local_locks, shadowed) {
        let is_lock_typed = is_loc
            || class_fields
                .get(&k)
                .is_some_and(|f| classify_java_lock_type(&f.ty).is_some());
        if is_lock_typed {
            return Some((k, is_acq, LockMode::Exclusive, is_try, is_loc));
        }
    }
    None
}

#[derive(Debug, Clone, Default)]
struct JavaLockState {
    /// Active lock acquisition counts per key (`lock_key -> (count, mode)`).
    held: BTreeMap<String, (usize, LockMode)>,
    /// Active JVM `synchronized` monitor acquisition counts per key (auto-released on all exits per JLS §14.19).
    monitor_counts: BTreeMap<String, usize>,
    /// Peak manual lock hold count reached for each lock key along the current path (CWE-764).
    max_held: BTreeMap<String, usize>,
    /// Locks currently protected by an enclosing `finally` block that unlocks them.
    finally_protected: BTreeSet<String>,
    /// True if any lock was acquired outside `synchronized` without being released in `finally`.
    unprotected_acquires: BTreeMap<String, usize>,
    /// Locks that were acquired at least once in this method.
    ever_locked: BTreeSet<String>,
}

fn java_stmts_unlock_key(
    stmts: &[JavaStmt],
    target_key: &str,
    class_fields: &BTreeMap<String, &JavaFieldDecl>,
    local_locks: &BTreeMap<String, SyncFieldKind>,
    shadowed: &BTreeSet<String>,
) -> bool {
    for s in stmts {
        match s {
            JavaStmt::Expr {
                expr:
                    JavaExpr::Call {
                        receiver, method, ..
                    },
                ..
            } => {
                if let Some((k, is_acq, _, _, _)) = java_classify_lock_call(
                    receiver.as_deref(),
                    method,
                    class_fields,
                    local_locks,
                    shadowed,
                ) && !is_acq
                    && k == target_key
                {
                    return true;
                }
            }
            JavaStmt::Block { stmts, .. }
            | JavaStmt::Synchronized { body: stmts, .. }
            | JavaStmt::Loop { body: stmts, .. } => {
                if java_stmts_unlock_key(stmts, target_key, class_fields, local_locks, shadowed) {
                    return true;
                }
            }
            JavaStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if java_stmts_unlock_key(then_body, target_key, class_fields, local_locks, shadowed)
                    || java_stmts_unlock_key(
                        else_body,
                        target_key,
                        class_fields,
                        local_locks,
                        shadowed,
                    )
                {
                    return true;
                }
            }
            JavaStmt::Try {
                body,
                catches,
                finally_body,
                ..
            } if java_stmts_unlock_key(body, target_key, class_fields, local_locks, shadowed)
                || catches.iter().any(|c| {
                    java_stmts_unlock_key(&c.body, target_key, class_fields, local_locks, shadowed)
                })
                || java_stmts_unlock_key(
                    finally_body,
                    target_key,
                    class_fields,
                    local_locks,
                    shadowed,
                ) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn java_method_has_any_unlock(
    stmts: &[JavaStmt],
    class_fields: &BTreeMap<String, &JavaFieldDecl>,
    out: &mut BTreeSet<String>,
) {
    let empty_loc = BTreeMap::new();
    let empty_shad = BTreeSet::new();
    for s in stmts {
        match s {
            JavaStmt::Expr {
                expr:
                    JavaExpr::Call {
                        receiver, method, ..
                    },
                ..
            } => {
                if let Some((k, is_acq, _, _, _)) = java_classify_lock_call(
                    receiver.as_deref(),
                    method,
                    class_fields,
                    &empty_loc,
                    &empty_shad,
                ) && !is_acq
                {
                    out.insert(k);
                }
            }
            JavaStmt::Block { stmts, .. }
            | JavaStmt::Synchronized { body: stmts, .. }
            | JavaStmt::Loop { body: stmts, .. } => {
                java_method_has_any_unlock(stmts, class_fields, out);
            }
            JavaStmt::If {
                then_body,
                else_body,
                ..
            } => {
                java_method_has_any_unlock(then_body, class_fields, out);
                java_method_has_any_unlock(else_body, class_fields, out);
            }
            JavaStmt::Try {
                body,
                catches,
                finally_body,
                ..
            } => {
                java_method_has_any_unlock(body, class_fields, out);
                for c in catches {
                    java_method_has_any_unlock(&c.body, class_fields, out);
                }
                java_method_has_any_unlock(finally_body, class_fields, out);
            }
            JavaStmt::Switch { cases, .. } => {
                for c in cases {
                    java_method_has_any_unlock(&c.body, class_fields, out);
                }
            }
            _ => {}
        }
    }
}

fn java_method_has_any_lock(
    stmts: &[JavaStmt],
    class_fields: &BTreeMap<String, &JavaFieldDecl>,
    out: &mut BTreeSet<String>,
) {
    let empty_loc = BTreeMap::new();
    let empty_shad = BTreeSet::new();
    for s in stmts {
        match s {
            JavaStmt::Expr {
                expr:
                    JavaExpr::Call {
                        receiver, method, ..
                    },
                ..
            } => {
                if let Some((k, is_acq, _, _, _)) = java_classify_lock_call(
                    receiver.as_deref(),
                    method,
                    class_fields,
                    &empty_loc,
                    &empty_shad,
                ) && is_acq
                {
                    out.insert(k);
                }
            }
            JavaStmt::Block { stmts, .. }
            | JavaStmt::Synchronized { body: stmts, .. }
            | JavaStmt::Loop { body: stmts, .. } => {
                java_method_has_any_lock(stmts, class_fields, out);
            }
            JavaStmt::If {
                then_body,
                else_body,
                ..
            } => {
                java_method_has_any_lock(then_body, class_fields, out);
                java_method_has_any_lock(else_body, class_fields, out);
            }
            JavaStmt::Try {
                body,
                catches,
                finally_body,
                ..
            } => {
                java_method_has_any_lock(body, class_fields, out);
                for c in catches {
                    java_method_has_any_lock(&c.body, class_fields, out);
                }
                java_method_has_any_lock(finally_body, class_fields, out);
            }
            JavaStmt::Switch { cases, .. } => {
                for c in cases {
                    java_method_has_any_lock(&c.body, class_fields, out);
                }
            }
            _ => {}
        }
    }
}

fn java_expr_mentions_ident(expr: &JavaExpr, target: &str) -> bool {
    match expr {
        JavaExpr::Ident { name, .. } => name == target,
        JavaExpr::FieldAccess { object, field, .. } => {
            (matches!(object.as_ref(), JavaExpr::This { .. }) && field == target)
                || java_expr_mentions_ident(object, target)
        }
        JavaExpr::Binary { left, right, .. } | JavaExpr::Assign { left, right, .. } => {
            java_expr_mentions_ident(left, target) || java_expr_mentions_ident(right, target)
        }
        JavaExpr::Unary { expr: inner, .. } => java_expr_mentions_ident(inner, target),
        JavaExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            java_expr_mentions_ident(cond, target)
                || java_expr_mentions_ident(then_expr, target)
                || java_expr_mentions_ident(else_expr, target)
        }
        JavaExpr::Call { receiver, args, .. } => {
            receiver
                .as_deref()
                .is_some_and(|r| java_expr_mentions_ident(r, target))
                || args.iter().any(|a| java_expr_mentions_ident(a, target))
        }
        JavaExpr::New { args, .. } => args.iter().any(|a| java_expr_mentions_ident(a, target)),
        _ => false,
    }
}

struct JavaProtocolCtx<'a> {
    cls: &'a JavaClassDecl,
    file: &'a str,
    method: &'a JavaMethodDecl,
    lock_set_enabled: bool,
    class_fields: &'a BTreeMap<String, &'a JavaFieldDecl>,
    locks_with_separate_unlock_method: &'a BTreeSet<String>,
    method_direct_locks: &'a BTreeMap<String, BTreeSet<String>>,
    synchronized_instance_methods: &'a BTreeSet<String>,
    param_types: BTreeMap<String, String>,
    local_locks: BTreeMap<String, SyncFieldKind>,
    local_fresh_objects: BTreeSet<String>,
    shadowed: BTreeSet<String>,
    method_has_any_unlock: BTreeSet<String>,
    analysis: &'a mut StructSyncAnalysis,
    seen: &'a mut BTreeSet<(String, String, String)>,
    /// Tracks mutable class fields mutated inside locked vs unlocked scopes for CWE-667 analysis.
    locked_mutated_fields: &'a mut BTreeMap<String, BTreeSet<String>>,
    /// Tracks specific locks guarding each mutated field (`field -> lock_key -> methods`).
    locked_field_locks: &'a mut BTreeMap<String, BTreeMap<String, BTreeSet<String>>>,
    unlocked_mutated_fields: &'a mut BTreeMap<String, Vec<(String, usize)>>,
    /// Intra-class calls (`callee -> (caller, held lock sets)`) for multi-hop private helper inheritance.
    intra_class_calls: &'a mut BTreeMap<String, Vec<(String, BTreeSet<String>)>>,
}

impl JavaProtocolCtx<'_> {
    fn record_hazard(
        &mut self,
        pattern: &'static str,
        line: usize,
        key: &str,
        summary: String,
        fix_hint: String,
    ) {
        let dedup = (
            pattern.to_string(),
            self.method.name.clone(),
            key.to_string(),
        );
        if self.seen.insert(dedup) {
            self.analysis.hazards.push(SyncHazardRecord {
                pattern,
                file: self.file.to_string(),
                line,
                method: self.method.name.clone(),
                fields: vec![key.to_string()],
                summary,
                fix_hint,
            });
        }
    }

    fn record_lock_acquire(
        &mut self,
        state: &mut JavaLockState,
        key: &str,
        mode: LockMode,
        line: usize,
        is_monitor: bool,
    ) {
        self.analysis
            .touching_methods
            .entry(self.method.name.clone())
            .or_insert(line);
        if !is_monitor
            && let Some(&(cnt, existing_mode)) = state.held.get(key)
            && cnt > 0
        {
            if (existing_mode == LockMode::Shared && mode == LockMode::Exclusive)
                || (existing_mode == LockMode::Exclusive && mode == LockMode::Shared)
            {
                self.analysis
                    .rwlock_upgrade_methods
                    .entry(self.method.name.clone())
                    .or_default()
                    .insert(key.to_string());
                self.record_hazard(
                    "java_rwlock_upgrade",
                    line,
                    key,
                    format!(
                        "Java `{}.{}()` acquires conflicting ReadWriteLock mode on `{key}` while already holding `{key}` (deadlock)",
                        self.cls.name, self.method.name
                    ),
                    format!("Release the existing lock on `{key}` before acquiring the conflicting mode."),
                );
            } else {
                // Re-acquiring a Lock in the same frame increments ReentrantLock hold count:
                // track exact & peak count so unmatched unlock at exit (CWE-764) is proved cleanly!
                let next_cnt = cnt + 1;
                state.held.insert(key.to_string(), (next_cnt, mode));
                let peak = state.max_held.entry(key.to_string()).or_insert(0);
                if next_cnt > *peak {
                    *peak = next_cnt;
                }
                return;
            }
        }
        // Record directed lock-order edges from all currently held locks to `key` (AB-BA CWE-833)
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
                    method: self.method.name.clone(),
                    file: self.file.to_string(),
                    line,
                });
            }
        }
        let entry = state.held.entry(key.to_string()).or_insert((0, mode));
        entry.0 += 1;
        entry.1 = mode;
        if is_monitor {
            *state.monitor_counts.entry(key.to_string()).or_insert(0) += 1;
        }
        state.ever_locked.insert(key.to_string());
        if !is_monitor && !state.finally_protected.contains(key) {
            state
                .unprotected_acquires
                .entry(key.to_string())
                .or_insert(line);
        }
    }

    fn record_lock_release(&mut self, state: &mut JavaLockState, key: &str, line: usize) {
        self.analysis
            .touching_methods
            .entry(self.method.name.clone())
            .or_insert(line);
        if let Some((cnt, _)) = state.held.get_mut(key)
            && *cnt > 0
        {
            *cnt -= 1;
            if *cnt == 0 {
                state.held.remove(key);
            }
        } else if state.ever_locked.contains(key) {
            // Unlocked MORE times than locked in this same method -> CWE-765 Double-Unlock!
            self.analysis
                .double_unlock_methods
                .entry(self.method.name.clone())
                .or_default()
                .insert(key.to_string());
            self.record_hazard(
                "java_double_unlock",
                line,
                key,
                format!(
                    "Java `{}.{}()` calls `{key}.unlock()` more times than `{key}.lock()` (throws IllegalMonitorStateException)",
                    self.cls.name, self.method.name
                ),
                format!("Ensure each `{key}.lock()` is paired with exactly one `{key}.unlock()` in a `finally` block."),
            );
        }
    }

    fn check_exit_leaks(&mut self, state: &JavaLockState, exit_line: usize) {
        for (k, &(raw_cnt, _)) in &state.held {
            let mon_cnt = state.monitor_counts.get(k).copied().unwrap_or(0);
            let cnt = raw_cnt.saturating_sub(mon_cnt);
            if cnt == 0 || k == "<this>" || k == "<class>" || k.ends_with(".class") {
                continue;
            }
            let peak = state.max_held.get(k).copied().unwrap_or(cnt);
            if peak >= 2 {
                // Held count reached >= 2 on this path and remained >= 1 at exit -> CWE-764!
                self.analysis
                    .double_lock_methods
                    .entry(self.method.name.clone())
                    .or_default()
                    .insert(k.clone());
                self.record_hazard(
                    "java_double_lock",
                    exit_line,
                    k,
                    format!(
                        "Java `{}.{}()` acquires `{k}` multiple times without matching `unlock()` calls (hold count={cnt} on exit, deadlocks other threads)",
                        self.cls.name, self.method.name
                    ),
                    format!("Acquire `{k}` once and release it in a single matching `finally` block."),
                );
            } else if self.method_has_any_unlock.contains(k)
                || !self.locks_with_separate_unlock_method.contains(k)
            {
                // If `k` is locked once AND never released on this exit path (and class has no separate release wrapper)
                if state.ever_locked.contains(k) && !self.locks_with_separate_unlock_method.contains(k) {
                    if self.method_has_any_unlock.contains(k) {
                        // Locked twice & unlocked once -> double-lock; locked once & early-return -> leak!
                        // Distinguish cleanly: if unlocked once in this method AND still held here on normal exit
                        // with no early return, check whether `k` was acquired >= 2 times on this path!
                        self.analysis
                            .lock_leak_methods
                            .entry(self.method.name.clone())
                            .or_default()
                            .insert(k.clone());
                        self.record_hazard(
                            "java_lock_leak",
                            exit_line,
                            k,
                            format!(
                                "Java `{}.{}()` exits at line {exit_line} while still holding lock `{k}` (missing matching `unlock()` in `finally`)",
                                self.cls.name, self.method.name
                            ),
                            format!("Wrap the critical section in `try {{ ... }} finally {{ {k}.unlock(); }}`."),
                        );
                    } else {
                        self.analysis
                            .lock_leak_methods
                            .entry(self.method.name.clone())
                            .or_default()
                            .insert(k.clone());
                        self.record_hazard(
                            "java_lock_leak",
                            exit_line,
                            k,
                            format!(
                                "Java `{}.{}()` acquires `{k}` without releasing it (no matching `unlock()` in method or class)",
                                self.cls.name, self.method.name
                            ),
                            format!("Release `{k}` inside a `finally` block."),
                        );
                    }
                }
            }
        }
    }

    fn record_field_mutation(
        &mut self,
        lhs: &JavaExpr,
        line: usize,
        state: &JavaLockState,
        is_rmw: bool,
    ) {
        if self.method.is_constructor || self.method.name == "main" {
            return;
        }
        let field_name = match lhs {
            JavaExpr::Ident { name, .. }
                if !self.shadowed.contains(name) && self.class_fields.contains_key(name) =>
            {
                Some(name.as_str())
            }
            JavaExpr::FieldAccess { object, field, .. }
                if matches!(object.as_ref(), JavaExpr::This { .. })
                    && self.class_fields.contains_key(field) =>
            {
                Some(field.as_str())
            }
            _ => None,
        };
        let Some(fname) = field_name else { return };
        let Some(fdecl) = self.class_fields.get(fname) else {
            return;
        };
        if fdecl.is_final || fdecl.is_volatile || java_simple_type(&fdecl.ty).starts_with("Atomic")
        {
            return;
        }
        if !state.held.is_empty() {
            let has_explicit_lock = state
                .held
                .keys()
                .any(|k| k != "<this>" && k != "<class>" && !k.ends_with(".class"));
            if has_explicit_lock || is_rmw {
                self.locked_mutated_fields
                    .entry(fname.to_string())
                    .or_default()
                    .insert(self.method.name.clone());
                for lk in state.held.keys() {
                    if lk != "<this>" && lk != "<class>" && !lk.ends_with(".class") {
                        self.locked_field_locks
                            .entry(fname.to_string())
                            .or_default()
                            .entry(lk.clone())
                            .or_default()
                            .insert(self.method.name.clone());
                    }
                }
            }
        } else {
            self.unlocked_mutated_fields
                .entry(fname.to_string())
                .or_default()
                .push((self.method.name.clone(), line));
        }
    }

    fn check_dcl_pattern(&mut self, cond: &JavaExpr, then_body: &[JavaStmt], line: usize) {
        // Detect classic Java Double-Checked Locking (JLS §17.4.5 / CWE-609):
        // `if (f == null) { synchronized (...) { if (f == null) { f = ...; } } }` where `!f.is_volatile`!
        let outer_null_field = java_extract_null_check_field(cond, self.class_fields, &self.shadowed);
        let Some(fname) = outer_null_field else {
            return;
        };
        let Some(fdecl) = self.class_fields.get(&fname) else {
            return;
        };
        if fdecl.is_volatile {
            return;
        }
        // Look inside `then_body` for `synchronized (...) { if (fname == null) { fname = ... } }`
        for st in then_body {
            if let JavaStmt::Synchronized { body, .. } = st {
                for inner in body {
                    if let JavaStmt::If {
                        cond: icond,
                        then_body: ithen,
                        ..
                    } = inner
                        && java_extract_null_check_field(icond, self.class_fields, &self.shadowed)
                            .as_deref()
                            == Some(fname.as_str())
                        && java_stmts_assign_field(ithen, &fname)
                    {
                        self.analysis
                            .touching_methods
                            .entry(self.method.name.clone())
                            .or_insert(line);
                        self.analysis
                            .dcl_volatile_methods
                            .entry(self.method.name.clone())
                            .or_default()
                            .insert(fname.clone());
                        self.record_hazard(
                            "java_dcl_missing_volatile",
                            line,
                            &fname,
                            format!(
                                "Java `{}.{}()` performs double-checked locking on non-`volatile` field `{fname}` (unsafe publication under JLS §17.4.5)",
                                self.cls.name, self.method.name
                            ),
                            format!("Declare `{fname}` as `volatile` or synchronize the entire accessor method."),
                        );
                    }
                }
            }
        }
    }

    fn walk_expr(&mut self, expr: &JavaExpr, state: &mut JavaLockState) {
        match expr {
            JavaExpr::Assign {
                line,
                op,
                left,
                right,
            } => {
                self.walk_expr(right, state);
                let is_rmw = op != "="
                    || match left.as_ref() {
                        JavaExpr::Ident { name, .. } => java_expr_mentions_ident(right, name),
                        JavaExpr::FieldAccess { field, .. } => {
                            java_expr_mentions_ident(right, field)
                        }
                        _ => false,
                    };
                self.record_field_mutation(left, *line, state, is_rmw);
            }
            JavaExpr::Unary {
                line, op, expr: inner,
            } => {
                if matches!(op.as_str(), "++" | "--") {
                    self.record_field_mutation(inner, *line, state, true);
                }
                self.walk_expr(inner, state);
            }
            JavaExpr::Call {
                line,
                receiver,
                method,
                args,
            } => {
                if let Some((k, is_acq, mode, is_try, _)) = java_classify_lock_call(
                    receiver.as_deref(),
                    method,
                    self.class_fields,
                    &self.local_locks,
                    &self.shadowed,
                ) && !is_try
                {
                    if is_acq {
                        self.record_lock_acquire(state, &k, mode, *line, false);
                    } else {
                        self.record_lock_release(state, &k, *line);
                    }
                } else if receiver.is_none()
                    || matches!(receiver.as_deref(), Some(JavaExpr::This { .. }))
                {
                    if self.lock_set_enabled && method != &self.method.name {
                        self.intra_class_calls
                            .entry(method.clone())
                            .or_default()
                            .push((
                                self.method.name.clone(),
                                state.held.keys().cloned().collect(),
                            ));
                    }
                    if !state.held.is_empty()
                        && let Some(callee_locks) = self.method_direct_locks.get(method)
                    {
                        // 2-hop cross-method lock-order propagation (`outer -> callee_lock`)
                        for outer in state.held.keys() {
                            for inner in callee_locks {
                                if outer != inner {
                                    let mut gates = BTreeSet::new();
                                    for g in state.held.keys() {
                                        if g != outer && g != inner {
                                            gates.insert(g.clone());
                                        }
                                    }
                                    self.analysis.lock_order_edges.push(LockOrderEdge {
                                        outer: outer.clone(),
                                        inner: inner.clone(),
                                        gate_locks: gates,
                                        method: self.method.name.clone(),
                                        file: self.file.to_string(),
                                        line: *line,
                                    });
                                }
                            }
                        }
                    }
                } else if self.lock_set_enabled
                    && state.held.contains_key("<this>")
                    && let Some(JavaExpr::Ident { name: param_name, .. }) = receiver.as_deref()
                    && self
                        .param_types
                        .get(param_name)
                        .is_some_and(|pt| pt == &self.cls.name)
                    && self.synchronized_instance_methods.contains(method)
                {
                    // Cross-instance same-class `synchronized` AB-BA deadlock (Oracle Java tutorial
                    // / CWE-833): holding `this`'s monitor while calling a `synchronized` method on
                    // another instance `other` of the same class (`a.m(b)` vs `b.m(a)`!).
                    self.analysis
                        .touching_methods
                        .entry(self.method.name.clone())
                        .or_insert(*line);
                    self.analysis.lock_order_edges.push(LockOrderEdge {
                        outer: "<this>".to_string(),
                        inner: format!("<other:{param_name}>"),
                        gate_locks: BTreeSet::new(),
                        method: self.method.name.clone(),
                        file: self.file.to_string(),
                        line: *line,
                    });
                    self.analysis.lock_order_edges.push(LockOrderEdge {
                        outer: format!("<other:{param_name}>"),
                        inner: "<this>".to_string(),
                        gate_locks: BTreeSet::new(),
                        method: format!("{}.{method}", self.method.name),
                        file: self.file.to_string(),
                        line: *line,
                    });
                }
                if let Some(r) = receiver {
                    self.walk_expr(r, state);
                }
                for a in args {
                    self.walk_expr(a, state);
                }
            }
            JavaExpr::Binary { left, right, .. } => {
                self.walk_expr(left, state);
                self.walk_expr(right, state);
            }
            JavaExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                self.walk_expr(cond, state);
                self.walk_expr(then_expr, state);
                self.walk_expr(else_expr, state);
            }
            JavaExpr::New { args, .. } => {
                for a in args {
                    self.walk_expr(a, state);
                }
            }
            JavaExpr::Cast { expr, .. } | JavaExpr::InstanceOf { expr, .. } => {
                self.walk_expr(expr, state);
            }
            _ => {}
        }
    }

    fn walk_stmts(&mut self, stmts: &[JavaStmt], state: &mut JavaLockState) -> bool {
        for (idx, stmt) in stmts.iter().enumerate() {
            match stmt {
                JavaStmt::Block { stmts, .. } => {
                    if self.walk_stmts(stmts, state) {
                        return true;
                    }
                }
                JavaStmt::LocalVar { ty, decls, .. } => {
                    let lk_kind = classify_java_lock_type(ty);
                    for (name, init) in decls {
                        if let Some(expr) = init {
                            self.walk_expr(expr, state);
                            if matches!(expr, JavaExpr::New { ty: nty, .. } if java_simple_type(nty) == "Object")
                            {
                                self.local_fresh_objects.insert(name.clone());
                            }
                        }
                        if let Some(k) = lk_kind {
                            self.local_locks.insert(name.clone(), k);
                        }
                        self.shadowed.insert(name.clone());
                    }
                }
                JavaStmt::Expr { expr, .. } => {
                    // Check if the NEXT statement is `try { ... } finally { lock.unlock(); }`
                    // (standard Java idiom: `lock.lock(); try { ... } finally { lock.unlock(); }`)!
                    if let JavaExpr::Call {
                        line,
                        receiver,
                        method,
                        ..
                    } = expr
                        && let Some((k, true, mode, false, _)) = java_classify_lock_call(
                            receiver.as_deref(),
                            method,
                            self.class_fields,
                            &self.local_locks,
                            &self.shadowed,
                        )
                    {
                        // Check if a `try { ... } finally { k.unlock(); }` immediately follows
                        // (allowing consecutive lock acquisitions or self-contained try-catch blocks
                        // between acquiring `k` and entering the guarded `try-finally`).
                        let mut look = idx + 1;
                        while let Some(next_st) = stmts.get(look) {
                            match next_st {
                                JavaStmt::Try { finally_body, .. }
                                    if java_stmts_unlock_key(
                                        finally_body,
                                        &k,
                                        self.class_fields,
                                        &self.local_locks,
                                        &self.shadowed,
                                    ) =>
                                {
                                    break;
                                }
                                JavaStmt::Try { catches, .. } if !catches.is_empty() => {
                                    look += 1;
                                }
                                JavaStmt::Expr {
                                    expr:
                                        JavaExpr::Call {
                                            receiver: r2,
                                            method: m2,
                                            ..
                                        },
                                    ..
                                } if java_classify_lock_call(
                                    r2.as_deref(),
                                    m2,
                                    self.class_fields,
                                    &self.local_locks,
                                    &self.shadowed,
                                )
                                .is_some_and(|(_, is_acq, _, _, _)| is_acq) =>
                                {
                                    look += 1;
                                }
                                _ => break,
                            }
                        }
                        let protected_by_next_try_finally = matches!(
                            stmts.get(look),
                            Some(JavaStmt::Try { finally_body, .. })
                                if java_stmts_unlock_key(
                                    finally_body,
                                    &k,
                                    self.class_fields,
                                    &self.local_locks,
                                    &self.shadowed,
                                )
                        );
                        if protected_by_next_try_finally {
                            state.finally_protected.insert(k.clone());
                        }
                        // Check if this is a second consecutive lock() when already holding `k`!
                        let already_held = state.held.get(&k).is_some_and(|&(c, _)| c > 0);
                        self.record_lock_acquire(state, &k, mode, *line, false);
                        if already_held && !protected_by_next_try_finally {
                            // Also handle `lock.lock(); lock.lock(); try {} finally { lock.unlock(); }`
                            // which is caught cleanly in `check_exit_leaks` (cnt >= 1 after 1 unlock)!
                        }
                        continue;
                    }
                    self.walk_expr(expr, state);
                }
                JavaStmt::Synchronized { line, lock, body } => {
                    // Check locking on a freshly-allocated thread-local `new Object()` (CWE-667!)
                    if let Some(JavaExpr::Ident { name, .. }) = lock.as_ref()
                        && self.local_fresh_objects.contains(name)
                    {
                        self.analysis
                            .touching_methods
                            .entry(self.method.name.clone())
                            .or_insert(*line);
                        self.analysis
                            .improper_locking_methods
                            .entry(self.method.name.clone())
                            .or_default()
                            .insert(name.clone());
                        self.record_hazard(
                            "java_improper_locking",
                            *line,
                            name,
                            format!(
                                "Java `{}.{}()` synchronizes on thread-local object `{name}` (provides no mutual exclusion across threads)",
                                self.cls.name, self.method.name
                            ),
                            "Synchronize on a shared final monitor field rather than a method-local object.".to_string(),
                        );
                    }
                    let lock_key = lock
                        .as_ref()
                        .and_then(|l| {
                            java_resolve_lock_target(
                                l,
                                self.class_fields,
                                &self.local_locks,
                                &self.shadowed,
                            )
                            .map(|(k, _)| k)
                        })
                        .unwrap_or_else(|| "<this>".to_string());
                    self.record_lock_acquire(state, &lock_key, LockMode::Exclusive, *line, true);
                    let ret = self.walk_stmts(body, state);
                    // Monitor exits cleanly on block exit
                    if let Some((cnt, _)) = state.held.get_mut(&lock_key) {
                        *cnt = cnt.saturating_sub(1);
                        if *cnt == 0 {
                            state.held.remove(&lock_key);
                        }
                    }
                    if let Some(mc) = state.monitor_counts.get_mut(&lock_key) {
                        *mc = mc.saturating_sub(1);
                        if *mc == 0 {
                            state.monitor_counts.remove(&lock_key);
                        }
                    }
                    if ret {
                        return true;
                    }
                }
                JavaStmt::Try {
                    resources,
                    body,
                    catches,
                    finally_body,
                    ..
                } => {
                    let mut try_state = state.clone();
                    self.walk_stmts(resources, &mut try_state);
                    // Mark locks unlocked in `finally_body` as finally-protected during `body`
                    for k in self.class_fields.keys() {
                        if java_stmts_unlock_key(
                            finally_body,
                            k,
                            self.class_fields,
                            &self.local_locks,
                            &self.shadowed,
                        ) {
                            try_state.finally_protected.insert(k.clone());
                        }
                    }
                    for k in self.local_locks.keys() {
                        let lk = format!("local:{k}");
                        if java_stmts_unlock_key(
                            finally_body,
                            &lk,
                            self.class_fields,
                            &self.local_locks,
                            &self.shadowed,
                        ) {
                            try_state.finally_protected.insert(lk);
                        }
                    }
                    let b_ret = self.walk_stmts(body, &mut try_state);
                    for c in catches {
                        let mut cs = state.clone();
                        self.walk_stmts(&c.body, &mut cs);
                    }
                    // Replay `finally_body` on `try_state`
                    let mut fin_state = try_state;
                    self.walk_stmts(finally_body, &mut fin_state);
                    // Remove keys that were only marked protected for this try-finally
                    fin_state.finally_protected = state.finally_protected.clone();
                    *state = fin_state;
                    if b_ret {
                        // Subtract any OUTER enclosing `finally_protected` locks before exit check
                        let mut exit_s = state.clone();
                        for prot in &state.finally_protected {
                            if let Some((cnt, _)) = exit_s.held.get_mut(prot) {
                                *cnt = cnt.saturating_sub(1);
                                if *cnt == 0 {
                                    exit_s.held.remove(prot);
                                }
                            }
                        }
                        self.check_exit_leaks(&exit_s, self.method.end_line);
                        return true;
                    }
                }
                JavaStmt::If {
                    line,
                    cond,
                    then_body,
                    else_body,
                } => {
                    self.check_dcl_pattern(cond, then_body, *line);
                    // Handle `if (lock.tryLock()) { ... }`: lock is held ONLY inside `then_body`!
                    if let JavaExpr::Call {
                        receiver, method, ..
                    } = cond
                        && let Some((k, true, mode, true, _)) = java_classify_lock_call(
                            receiver.as_deref(),
                            method,
                            self.class_fields,
                            &self.local_locks,
                            &self.shadowed,
                        )
                    {
                        let mut ts = state.clone();
                        let try_fin_in_then = matches!(
                            then_body.first(),
                            Some(JavaStmt::Try { finally_body, .. })
                                if java_stmts_unlock_key(
                                    finally_body,
                                    &k,
                                    self.class_fields,
                                    &self.local_locks,
                                    &self.shadowed,
                                )
                        );
                        if try_fin_in_then {
                            ts.finally_protected.insert(k.clone());
                        }
                        self.record_lock_acquire(&mut ts, &k, mode, *line, false);
                        let t_ret = self.walk_stmts(then_body, &mut ts);
                        if !t_ret {
                            self.check_exit_leaks(&ts, *line);
                        }
                        let mut es = state.clone();
                        let e_ret = self.walk_stmts(else_body, &mut es);
                        if t_ret && e_ret {
                            return true;
                        }
                        continue;
                    }
                    self.walk_expr(cond, state);
                    let mut ts = state.clone();
                    let mut es = state.clone();
                    let t_ret = self.walk_stmts(then_body, &mut ts);
                    let e_ret = if else_body.is_empty() {
                        false
                    } else {
                        self.walk_stmts(else_body, &mut es)
                    };
                    if t_ret && e_ret {
                        return true;
                    } else if t_ret {
                        *state = es;
                    } else if e_ret {
                        *state = ts;
                    } else {
                        // Intersect held locks for conservative continuation
                        let merged: BTreeMap<String, (usize, LockMode)> = ts
                            .held
                            .iter()
                            .filter_map(|(k, &(c1, m))| {
                                es.held.get(k).map(|&(c2, _)| (k.clone(), (c1.min(c2), m)))
                            })
                            .collect();
                        state.held = merged;
                    }
                }
                JavaStmt::Loop { cond, body, .. } => {
                    if let Some(c) = cond {
                        self.walk_expr(c, state);
                    }
                    let mut ls = state.clone();
                    self.walk_stmts(body, &mut ls);
                }
                JavaStmt::Switch {
                    selector, cases, ..
                } => {
                    self.walk_expr(selector, state);
                    for c in cases {
                        let mut cs = state.clone();
                        self.walk_stmts(&c.body, &mut cs);
                    }
                }
                JavaStmt::Return { line, value } => {
                    if let Some(v) = value {
                        self.walk_expr(v, state);
                    }
                    // Only flag early-return leak if NOT inside an enclosing `try` whose `finally` unlocks it
                    let mut exit_s = state.clone();
                    for prot in &state.finally_protected {
                        if let Some((cnt, _)) = exit_s.held.get_mut(prot) {
                            *cnt = cnt.saturating_sub(1);
                            if *cnt == 0 {
                                exit_s.held.remove(prot);
                            }
                        }
                    }
                    self.check_exit_leaks(&exit_s, *line);
                    return true;
                }
                JavaStmt::Throw { line, expr } => {
                    self.walk_expr(expr, state);
                    let mut exit_s = state.clone();
                    for prot in &state.finally_protected {
                        if let Some((cnt, _)) = exit_s.held.get_mut(prot) {
                            *cnt = cnt.saturating_sub(1);
                            if *cnt == 0 {
                                exit_s.held.remove(prot);
                            }
                        }
                    }
                    self.check_exit_leaks(&exit_s, *line);
                    return true;
                }
                _ => {}
            }
        }
        false
    }
}

fn java_extract_null_check_field(
    cond: &JavaExpr,
    class_fields: &BTreeMap<String, &JavaFieldDecl>,
    shadowed: &BTreeSet<String>,
) -> Option<String> {
    let JavaExpr::Binary {
        op, left, right, ..
    } = cond
    else {
        return None;
    };
    if op != "==" {
        return None;
    }
    let candidate = if matches!(right.as_ref(), JavaExpr::Null { .. }) {
        left.as_ref()
    } else if matches!(left.as_ref(), JavaExpr::Null { .. }) {
        right.as_ref()
    } else {
        return None;
    };
    match candidate {
        JavaExpr::Ident { name, .. }
            if !shadowed.contains(name) && class_fields.contains_key(name) =>
        {
            Some(name.clone())
        }
        JavaExpr::FieldAccess { object, field, .. }
            if matches!(object.as_ref(), JavaExpr::This { .. })
                && class_fields.contains_key(field) =>
        {
            Some(field.clone())
        }
        _ => None,
    }
}

fn java_stmts_assign_field(stmts: &[JavaStmt], fname: &str) -> bool {
    stmts.iter().any(|s| match s {
        JavaStmt::Expr {
            expr: JavaExpr::Assign { left, .. },
            ..
        } => match left.as_ref() {
            JavaExpr::Ident { name, .. } => name == fname,
            JavaExpr::FieldAccess { object, field, .. } => {
                matches!(object.as_ref(), JavaExpr::This { .. }) && field == fname
            }
            _ => false,
        },
        JavaStmt::Block { stmts, .. } | JavaStmt::Synchronized { body: stmts, .. } => {
            java_stmts_assign_field(stmts, fname)
        }
        JavaStmt::If {
            then_body,
            else_body,
            ..
        } => java_stmts_assign_field(then_body, fname) || java_stmts_assign_field(else_body, fname),
        _ => false,
    })
}

// --- Java Local Resource, TempFile (CWE-404/459/772) & Transaction Lifecycle Analyzer ---

#[derive(Debug, Clone)]
struct JavaLocalResource {
    var_name: String,
    kind: JavaLocalResKind,
    open_line: usize,
    in_try_resources: bool,
}

fn java_collect_local_resources(
    stmts: &[JavaStmt],
    in_try_res: bool,
    local_types: &mut BTreeMap<String, String>,
    out: &mut Vec<JavaLocalResource>,
) {
    for s in stmts {
        match s {
            JavaStmt::LocalVar { line, ty, decls } => {
                for (name, init) in decls {
                    local_types.insert(name.clone(), ty.clone());
                    if let Some(expr) = init
                        && let Some(kind) = classify_java_resource_alloc(Some(ty), expr)
                    {
                        out.push(JavaLocalResource {
                            var_name: name.clone(),
                            kind,
                            open_line: *line,
                            in_try_resources: in_try_res,
                        });
                    }
                }
            }
            JavaStmt::Expr {
                line,
                expr: JavaExpr::Assign { left, right, .. },
            } => {
                if let JavaExpr::Ident { name, .. } = left.as_ref() {
                    let decl_ty = local_types.get(name).map(String::as_str);
                    if let Some(kind) = classify_java_resource_alloc(decl_ty, right) {
                        out.push(JavaLocalResource {
                            var_name: name.clone(),
                            kind,
                            open_line: *line,
                            in_try_resources: in_try_res,
                        });
                    }
                }
            }
            JavaStmt::Try {
                resources,
                body,
                catches,
                finally_body,
                ..
            } => {
                java_collect_local_resources(resources, true, local_types, out);
                java_collect_local_resources(body, false, local_types, out);
                for c in catches {
                    java_collect_local_resources(&c.body, false, local_types, out);
                }
                java_collect_local_resources(finally_body, false, local_types, out);
            }
            JavaStmt::Block { stmts, .. }
            | JavaStmt::Synchronized { body: stmts, .. }
            | JavaStmt::Loop { body: stmts, .. } => {
                java_collect_local_resources(stmts, false, local_types, out);
            }
            JavaStmt::If {
                then_body,
                else_body,
                ..
            } => {
                java_collect_local_resources(then_body, false, local_types, out);
                java_collect_local_resources(else_body, false, local_types, out);
            }
            JavaStmt::Switch { cases, .. } => {
                for c in cases {
                    java_collect_local_resources(&c.body, false, local_types, out);
                }
            }
            _ => {}
        }
    }
}

fn java_res_is_closed_or_deleted_in_stmts(
    stmts: &[JavaStmt],
    var: &str,
    kind: JavaLocalResKind,
    allow_delete_on_exit: bool,
) -> bool {
    fn expr_closes(
        e: &JavaExpr,
        var: &str,
        kind: JavaLocalResKind,
        allow_delete_on_exit: bool,
    ) -> bool {
        match e {
            JavaExpr::Call {
                receiver,
                method,
                args,
                ..
            } => {
                let is_close_method = match kind {
                    JavaLocalResKind::Closeable => method == "close",
                    JavaLocalResKind::TempFile => {
                        matches!(method.as_str(), "delete" | "deleteIfExists")
                            || (allow_delete_on_exit && method == "deleteOnExit")
                    }
                };
                if is_close_method {
                    if let Some(JavaExpr::Ident { name, .. }) = receiver.as_deref()
                        && name == var
                    {
                        return true;
                    }
                    // Static cleanup helper: `Files.delete(path)` / `Files.deleteIfExists(path)` / `IOUtils.closeQuietly(r)`
                    if args
                        .iter()
                        .any(|a| matches!(a, JavaExpr::Ident { name, .. } if name == var))
                    {
                        return true;
                    }
                }
                if kind == JavaLocalResKind::Closeable
                    && (method.contains("close") || method.contains("Close"))
                    && args
                        .iter()
                        .any(|a| matches!(a, JavaExpr::Ident { name, .. } if name == var))
                {
                    return true;
                }
                receiver
                    .as_deref()
                    .is_some_and(|r| expr_closes(r, var, kind, allow_delete_on_exit))
                    || args
                        .iter()
                        .any(|a| expr_closes(a, var, kind, allow_delete_on_exit))
            }
            JavaExpr::Unary { expr, .. } | JavaExpr::Cast { expr, .. } => {
                expr_closes(expr, var, kind, allow_delete_on_exit)
            }
            JavaExpr::Binary { left, right, .. } => {
                expr_closes(left, var, kind, allow_delete_on_exit)
                    || expr_closes(right, var, kind, allow_delete_on_exit)
            }
            JavaExpr::Assign { right, .. } => expr_closes(right, var, kind, allow_delete_on_exit),
            _ => false,
        }
    }

    stmts.iter().any(|s| match s {
        JavaStmt::Expr { expr, .. } => expr_closes(expr, var, kind, allow_delete_on_exit),
        JavaStmt::LocalVar { decls, .. } => decls.iter().any(|(_, init)| {
            init.as_ref()
                .is_some_and(|e| expr_closes(e, var, kind, allow_delete_on_exit))
        }),
        JavaStmt::Block { stmts, .. }
        | JavaStmt::Synchronized { body: stmts, .. }
        | JavaStmt::Loop { body: stmts, .. } => {
            java_res_is_closed_or_deleted_in_stmts(stmts, var, kind, allow_delete_on_exit)
        }
        JavaStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            expr_closes(cond, var, kind, allow_delete_on_exit)
                || java_res_is_closed_or_deleted_in_stmts(
                    then_body,
                    var,
                    kind,
                    allow_delete_on_exit,
                )
                || java_res_is_closed_or_deleted_in_stmts(
                    else_body,
                    var,
                    kind,
                    allow_delete_on_exit,
                )
        }
        JavaStmt::Try {
            body,
            catches,
            finally_body,
            ..
        } => {
            java_res_is_closed_or_deleted_in_stmts(body, var, kind, allow_delete_on_exit)
                || catches.iter().any(|c| {
                    java_res_is_closed_or_deleted_in_stmts(&c.body, var, kind, allow_delete_on_exit)
                })
                || java_res_is_closed_or_deleted_in_stmts(
                    finally_body,
                    var,
                    kind,
                    allow_delete_on_exit,
                )
        }
        JavaStmt::Switch { cases, .. } => cases.iter().any(|c| {
            java_res_is_closed_or_deleted_in_stmts(&c.body, var, kind, allow_delete_on_exit)
        }),
        _ => false,
    })
}

fn java_res_closed_in_any_finally(
    stmts: &[JavaStmt],
    var: &str,
    kind: JavaLocalResKind,
    allow_delete_on_exit: bool,
) -> bool {
    for s in stmts {
        match s {
            JavaStmt::Try {
                body,
                catches,
                finally_body,
                ..
            } => {
                if java_res_is_closed_or_deleted_in_stmts(
                    finally_body,
                    var,
                    kind,
                    allow_delete_on_exit,
                )
                    || java_res_closed_in_any_finally(body, var, kind, allow_delete_on_exit)
                    || catches.iter().any(|c| {
                        java_res_closed_in_any_finally(&c.body, var, kind, allow_delete_on_exit)
                    })
                {
                    return true;
                }
            }
            JavaStmt::Block { stmts, .. }
            | JavaStmt::Synchronized { body: stmts, .. }
            | JavaStmt::Loop { body: stmts, .. } => {
                if java_res_closed_in_any_finally(stmts, var, kind, allow_delete_on_exit) {
                    return true;
                }
            }
            JavaStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if java_res_closed_in_any_finally(then_body, var, kind, allow_delete_on_exit)
                    || java_res_closed_in_any_finally(else_body, var, kind, allow_delete_on_exit)
                {
                    return true;
                }
            }
            JavaStmt::Switch { cases, .. }
                if cases.iter().any(|c| {
                    java_res_closed_in_any_finally(&c.body, var, kind, allow_delete_on_exit)
                }) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// True if `var` escapes the method (returned, stored to field/array, or—for `Closeable`
/// streams only—passed into a wrapper resource `outer = new BufferedReader(var)` that IS safely
/// closed in `finally` or returned). Note: wrapping a `TempFile` in `new FileOutputStream(temp)`
/// NEVER deletes the underlying temporary file on disk when the stream closes!
fn java_res_escapes_or_wrapped_closed(
    stmts: &[JavaStmt],
    var: &str,
    kind: JavaLocalResKind,
    all_stmts: &[JavaStmt],
) -> bool {
    for s in stmts {
        match s {
            JavaStmt::Return {
                value: Some(val), ..
            } => {
                if java_expr_uses_ident_as_value(val, var) {
                    return true;
                }
            }
            JavaStmt::Expr {
                expr: JavaExpr::Assign { left, right, .. },
                ..
            } => {
                // Stored into field or array: `this.f = var` / `arr[i] = var`
                if matches!(left.as_ref(), JavaExpr::FieldAccess { .. } | JavaExpr::ArrayAccess { .. })
                    && java_expr_uses_ident_as_value(right, var)
                {
                    return true;
                }
                // Wrapped into another local closeable variable `outer = new Wrapper(var)`
                // (strictly for `Closeable`, NEVER for `TempFile`!)
                if kind == JavaLocalResKind::Closeable
                    && let JavaExpr::Ident { name: outer, .. } = left.as_ref()
                    && outer != var
                    && let JavaExpr::New { args, .. } = right.as_ref()
                    && args
                        .iter()
                        .any(|a| matches!(a, JavaExpr::Ident { name, .. } if name == var))
                    && (java_res_closed_in_any_finally(
                        all_stmts,
                        outer,
                        JavaLocalResKind::Closeable,
                        true,
                    )
                        || java_res_escapes_or_wrapped_closed(
                            all_stmts,
                            outer,
                            JavaLocalResKind::Closeable,
                            all_stmts,
                        ))
                {
                    return true;
                }
            }
            JavaStmt::LocalVar { decls, .. } => {
                if kind == JavaLocalResKind::Closeable {
                    for (outer, init) in decls {
                        if let Some(JavaExpr::New { args, .. }) = init
                            && outer != var
                            && args
                                .iter()
                                .any(|a| matches!(a, JavaExpr::Ident { name, .. } if name == var))
                            && (java_res_closed_in_any_finally(
                                all_stmts,
                                outer,
                                JavaLocalResKind::Closeable,
                                true,
                            ) || java_res_escapes_or_wrapped_closed(
                                all_stmts,
                                outer,
                                JavaLocalResKind::Closeable,
                                all_stmts,
                            ))
                        {
                            return true;
                        }
                    }
                }
            }
            JavaStmt::Block { stmts, .. }
            | JavaStmt::Synchronized { body: stmts, .. }
            | JavaStmt::Loop { body: stmts, .. } => {
                if java_res_escapes_or_wrapped_closed(stmts, var, kind, all_stmts) {
                    return true;
                }
            }
            JavaStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if java_res_escapes_or_wrapped_closed(then_body, var, kind, all_stmts)
                    || java_res_escapes_or_wrapped_closed(else_body, var, kind, all_stmts)
                {
                    return true;
                }
            }
            JavaStmt::Try {
                resources,
                body,
                catches,
                finally_body,
                ..
            } => {
                // If a `Closeable` is wrapped inside a try-with-resources
                // `try (BufferedReader br = new BufferedReader(var))` (never applies to `TempFile`!)
                if kind == JavaLocalResKind::Closeable {
                    for r in resources {
                        if let JavaStmt::LocalVar { decls, .. } = r {
                            for (_, init) in decls {
                                if let Some(e) = init
                                    && java_expr_uses_ident_as_value(e, var)
                                {
                                    return true;
                                }
                            }
                        }
                    }
                }
                if java_res_escapes_or_wrapped_closed(body, var, kind, all_stmts)
                    || catches
                        .iter()
                        .any(|c| java_res_escapes_or_wrapped_closed(&c.body, var, kind, all_stmts))
                    || java_res_escapes_or_wrapped_closed(finally_body, var, kind, all_stmts)
                {
                    return true;
                }
            }
            JavaStmt::Switch { cases, .. }
                if cases
                    .iter()
                    .any(|c| java_res_escapes_or_wrapped_closed(&c.body, var, kind, all_stmts)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn java_expr_uses_ident_as_value(expr: &JavaExpr, var: &str) -> bool {
    match expr {
        JavaExpr::Ident { name, .. } => name == var,
        JavaExpr::New { args, .. } => args.iter().any(|a| java_expr_uses_ident_as_value(a, var)),
        JavaExpr::Cast { expr, .. } | JavaExpr::Unary { expr, .. } => {
            java_expr_uses_ident_as_value(expr, var)
        }
        JavaExpr::Ternary {
            then_expr,
            else_expr,
            ..
        } => {
            java_expr_uses_ident_as_value(then_expr, var)
                || java_expr_uses_ident_as_value(else_expr, var)
        }
        JavaExpr::Call { args, .. } => args
            .iter()
            .any(|a| matches!(a, JavaExpr::Ident { name, .. } if name == var)),
        _ => false,
    }
}

fn java_stmts_call_delete_on_exit(stmts: &[JavaStmt], var: &str) -> bool {
    stmts.iter().any(|s| match s {
        JavaStmt::Expr {
            expr:
                JavaExpr::Call {
                    receiver: Some(r),
                    method,
                    ..
                },
            ..
        } => method == "deleteOnExit" && matches!(r.as_ref(), JavaExpr::Ident { name, .. } if name == var),
        JavaStmt::Block { stmts, .. }
        | JavaStmt::Synchronized { body: stmts, .. }
        | JavaStmt::Loop { body: stmts, .. } => java_stmts_call_delete_on_exit(stmts, var),
        JavaStmt::If {
            then_body,
            else_body,
            ..
        } => {
            java_stmts_call_delete_on_exit(then_body, var)
                || java_stmts_call_delete_on_exit(else_body, var)
        }
        JavaStmt::Try {
            body,
            catches,
            finally_body,
            ..
        } => {
            java_stmts_call_delete_on_exit(body, var)
                || catches
                    .iter()
                    .any(|c| java_stmts_call_delete_on_exit(&c.body, var))
                || java_stmts_call_delete_on_exit(finally_body, var)
        }
        _ => false,
    })
}

fn java_stmts_has_set_autocommit_false(stmts: &[JavaStmt]) -> Option<(String, usize)> {
    for s in stmts {
        match s {
            JavaStmt::Expr {
                line,
                expr:
                    JavaExpr::Call {
                        receiver: Some(r),
                        method,
                        args,
                        ..
                    },
            } if method == "setAutoCommit"
                && matches!(args.first(), Some(JavaExpr::Bool { value: false, .. })) =>
            {
                return Some((java_expr_compact(r), *line));
            }
            JavaStmt::Block { stmts, .. }
            | JavaStmt::Synchronized { body: stmts, .. }
            | JavaStmt::Loop { body: stmts, .. } => {
                if let Some(hit) = java_stmts_has_set_autocommit_false(stmts) {
                    return Some(hit);
                }
            }
            JavaStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if let Some(hit) = java_stmts_has_set_autocommit_false(then_body)
                    .or_else(|| java_stmts_has_set_autocommit_false(else_body))
                {
                    return Some(hit);
                }
            }
            JavaStmt::Try { body, .. } => {
                if let Some(hit) = java_stmts_has_set_autocommit_false(body) {
                    return Some(hit);
                }
            }
            _ => {}
        }
    }
    None
}

fn java_stmts_has_rollback_in_catch_or_finally(stmts: &[JavaStmt]) -> bool {
    fn has_rollback(stmts: &[JavaStmt]) -> bool {
        stmts.iter().any(|s| match s {
            JavaStmt::Expr {
                expr: JavaExpr::Call { method, .. },
                ..
            } => method == "rollback",
            JavaStmt::Block { stmts, .. }
            | JavaStmt::Synchronized { body: stmts, .. }
            | JavaStmt::Loop { body: stmts, .. } => has_rollback(stmts),
            JavaStmt::If {
                then_body,
                else_body,
                ..
            } => has_rollback(then_body) || has_rollback(else_body),
            JavaStmt::Try {
                body,
                catches,
                finally_body,
                ..
            } => {
                has_rollback(body)
                    || catches.iter().any(|c| has_rollback(&c.body))
                    || has_rollback(finally_body)
            }
            _ => false,
        })
    }
    stmts.iter().any(|s| match s {
        JavaStmt::Try {
            body,
            catches,
            finally_body,
            ..
        } => {
            catches.iter().any(|c| has_rollback(&c.body))
                || has_rollback(finally_body)
                || java_stmts_has_rollback_in_catch_or_finally(body)
        }
        JavaStmt::Block { stmts, .. } | JavaStmt::Synchronized { body: stmts, .. } => {
            java_stmts_has_rollback_in_catch_or_finally(stmts)
        }
        JavaStmt::If {
            then_body,
            else_body,
            ..
        } => {
            java_stmts_has_rollback_in_catch_or_finally(then_body)
                || java_stmts_has_rollback_in_catch_or_finally(else_body)
        }
        _ => false,
    })
}

/// Detect intra-method `java.util.concurrent.Semaphore` exception-path permit leaks:
/// returns `(sem_name, acquire_line)` when a method calls both `sem.acquire()`/`acquireUninterruptibly()`
/// and `sem.release()`, yet `sem.release()` is NOT in any `finally` block (so any exception or early
/// return permanently leaks a permit!). Zero user-identifier wordlists!
fn java_find_unprotected_semaphore_leaks(
    m: &JavaMethodDecl,
    class_fields: &BTreeMap<String, &JavaFieldDecl>,
) -> Vec<(String, usize)> {
    let mut sem_names: BTreeSet<String> = class_fields
        .iter()
        .filter(|(_, f)| is_java_semaphore_type(&f.ty))
        .map(|(k, _)| k.clone())
        .collect();
    for p in &m.params {
        if is_java_semaphore_type(&p.ty) {
            sem_names.insert(p.name.clone());
        }
    }
    fn collect_local_sems(stmts: &[JavaStmt], out: &mut BTreeSet<String>) {
        for s in stmts {
            match s {
                JavaStmt::LocalVar { ty, decls, .. } if is_java_semaphore_type(ty) => {
                    for (n, _) in decls {
                        out.insert(n.clone());
                    }
                }
                JavaStmt::Block { stmts, .. }
                | JavaStmt::Synchronized { body: stmts, .. }
                | JavaStmt::Loop { body: stmts, .. } => collect_local_sems(stmts, out),
                JavaStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    collect_local_sems(then_body, out);
                    collect_local_sems(else_body, out);
                }
                JavaStmt::Try {
                    body,
                    catches,
                    finally_body,
                    ..
                } => {
                    collect_local_sems(body, out);
                    for c in catches {
                        collect_local_sems(&c.body, out);
                    }
                    collect_local_sems(finally_body, out);
                }
                _ => {}
            }
        }
    }
    collect_local_sems(&m.body, &mut sem_names);
    if sem_names.is_empty() {
        return Vec::new();
    }

    fn resolve_sem(recv: Option<&JavaExpr>, sems: &BTreeSet<String>) -> Option<String> {
        match recv? {
            JavaExpr::Ident { name, .. } if sems.contains(name) => Some(name.clone()),
            JavaExpr::FieldAccess { object, field, .. }
                if matches!(object.as_ref(), JavaExpr::This { .. }) && sems.contains(field) =>
            {
                Some(field.clone())
            }
            _ => None,
        }
    }

    // Path-sensitive walk: only pair `sem.acquire*()` with a `sem.release()` reachable AFTER
    // the acquire on the SAME execution path (excludes mutually exclusive `if (delta < 0) acquire()
    // else release()` permit-resizing methods!).
    let mut unprotected_leaks: BTreeMap<String, usize> = BTreeMap::new();

    fn walk(
        stmts: &[JavaStmt],
        sems: &BTreeSet<String>,
        in_finally: bool,
        held: &mut BTreeMap<String, usize>,
        leaks: &mut BTreeMap<String, usize>,
    ) {
        for s in stmts {
            match s {
                JavaStmt::Expr {
                    line,
                    expr:
                        JavaExpr::Call {
                            receiver, method, ..
                        },
                } => {
                    if let Some(sk) = resolve_sem(receiver.as_deref(), sems) {
                        if matches!(method.as_str(), "acquire" | "acquireUninterruptibly") {
                            held.entry(sk).or_insert(*line);
                        } else if method == "release"
                            && let Some(acq_line) = held.remove(&sk)
                            && !in_finally
                        {
                            leaks.entry(sk).or_insert(acq_line);
                        }
                    }
                }
                JavaStmt::Block { stmts, .. }
                | JavaStmt::Synchronized { body: stmts, .. }
                | JavaStmt::Loop { body: stmts, .. } => {
                    walk(stmts, sems, in_finally, held, leaks);
                }
                JavaStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    let mut th = held.clone();
                    let mut eh = held.clone();
                    walk(then_body, sems, in_finally, &mut th, leaks);
                    walk(else_body, sems, in_finally, &mut eh, leaks);
                    // Only keep permits held across BOTH branches for subsequent statements
                    held.retain(|k, _| th.contains_key(k) && eh.contains_key(k));
                }
                JavaStmt::Try {
                    body,
                    catches,
                    finally_body,
                    ..
                } => {
                    let mut th = held.clone();
                    walk(body, sems, in_finally, &mut th, leaks);
                    for c in catches {
                        let mut ch = held.clone();
                        walk(&c.body, sems, in_finally, &mut ch, leaks);
                    }
                    walk(finally_body, sems, true, &mut th, leaks);
                    *held = th;
                }
                JavaStmt::Switch { cases, .. } => {
                    for c in cases {
                        let mut ch = held.clone();
                        walk(&c.body, sems, in_finally, &mut ch, leaks);
                    }
                }
                _ => {}
            }
        }
    }

    let mut held = BTreeMap::new();
    walk(&m.body, &sem_names, false, &mut held, &mut unprotected_leaks);
    unprotected_leaks.into_iter().collect()
}

pub(crate) fn analyze_java_class_protocol(
    cls: &JavaClassDecl,
    file: &str,
    lock_set_enabled: bool,
) -> StructSyncAnalysis {
    let mut sync_fields: BTreeMap<String, SyncFieldDecl> = BTreeMap::new();
    let mut class_fields: BTreeMap<String, &JavaFieldDecl> = BTreeMap::new();
    for f in &cls.fields {
        class_fields.insert(f.name.clone(), f);
        if let Some(kind) = classify_java_lock_type(&f.ty) {
            sync_fields.insert(
                f.name.clone(),
                SyncFieldDecl {
                    key: f.name.clone(),
                    display_name: f.name.clone(),
                    ty: f.ty.clone(),
                    kind,
                    is_embedded: false,
                    is_async_lock: false,
                },
            );
        }
    }

    let mut analysis = StructSyncAnalysis {
        type_name: cls.name.clone(),
        file: file.to_string(),
        line: cls.line,
        sync_fields,
        ..StructSyncAnalysis::default()
    };

    // Pass 1: Identify lock fields that have a dedicated unlock-only wrapper method on the class
    //         and collect each method's directly-acquired lock/monitor set for 2-hop AB-BA edges.
    let mut locks_with_separate_unlock_method = BTreeSet::new();
    let mut method_direct_locks: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut synchronized_instance_methods: BTreeSet<String> = BTreeSet::new();
    let mut private_methods: BTreeSet<String> = BTreeSet::new();
    for m in &cls.methods {
        if m.is_private {
            private_methods.insert(m.name.clone());
        }
        if !m.is_static && m.is_synchronized {
            synchronized_instance_methods.insert(m.name.clone());
        }
        let mut locked = BTreeSet::new();
        let mut unlocked = BTreeSet::new();
        java_method_has_any_lock(&m.body, &class_fields, &mut locked);
        java_method_has_any_unlock(&m.body, &class_fields, &mut unlocked);
        if m.is_synchronized {
            locked.insert(if m.is_static { "<class>" } else { "<this>" }.to_string());
        }
        fn collect_sync_monitors(
            stmts: &[JavaStmt],
            class_fields: &BTreeMap<String, &JavaFieldDecl>,
            out: &mut BTreeSet<String>,
        ) {
            let empty_loc = BTreeMap::new();
            let empty_shad = BTreeSet::new();
            for s in stmts {
                match s {
                    JavaStmt::Synchronized { lock, body, .. } => {
                        let lk = lock
                            .as_ref()
                            .and_then(|l| {
                                java_resolve_lock_target(l, class_fields, &empty_loc, &empty_shad)
                                    .map(|(k, _)| k)
                            })
                            .unwrap_or_else(|| "<this>".to_string());
                        out.insert(lk);
                        collect_sync_monitors(body, class_fields, out);
                    }
                    JavaStmt::Block { stmts, .. } | JavaStmt::Loop { body: stmts, .. } => {
                        collect_sync_monitors(stmts, class_fields, out);
                    }
                    JavaStmt::If {
                        then_body,
                        else_body,
                        ..
                    } => {
                        collect_sync_monitors(then_body, class_fields, out);
                        collect_sync_monitors(else_body, class_fields, out);
                    }
                    JavaStmt::Try {
                        body,
                        catches,
                        finally_body,
                        ..
                    } => {
                        collect_sync_monitors(body, class_fields, out);
                        for c in catches {
                            collect_sync_monitors(&c.body, class_fields, out);
                        }
                        collect_sync_monitors(finally_body, class_fields, out);
                    }
                    JavaStmt::Switch { cases, .. } => {
                        for c in cases {
                            collect_sync_monitors(&c.body, class_fields, out);
                        }
                    }
                    _ => {}
                }
            }
        }
        collect_sync_monitors(&m.body, &class_fields, &mut locked);
        for uk in unlocked {
            if !locked.contains(&uk) {
                locks_with_separate_unlock_method.insert(uk);
            }
        }
        if !locked.is_empty() {
            method_direct_locks.insert(m.name.clone(), locked);
        }
    }

    let mut seen = BTreeSet::new();
    let mut locked_mutated_fields: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut locked_field_locks: BTreeMap<String, BTreeMap<String, BTreeSet<String>>> =
        BTreeMap::new();
    let mut unlocked_mutated_fields: BTreeMap<String, Vec<(String, usize)>> = BTreeMap::new();
    let mut intra_class_calls: BTreeMap<String, Vec<(String, BTreeSet<String>)>> = BTreeMap::new();

    // Pass 2: Per-method Lock FSM, DCL, Local Resource/TempFile, Semaphore & Transaction Lifecycle FSM
    for m in &cls.methods {
        let mut m_unlocks = BTreeSet::new();
        java_method_has_any_unlock(&m.body, &class_fields, &mut m_unlocks);
        let mut state = JavaLockState::default();
        if m.is_synchronized {
            let mon = if m.is_static { "<class>" } else { "<this>" };
            state.held.insert(mon.to_string(), (1, LockMode::Exclusive));
        }
        let mut shadowed: BTreeSet<String> = m.params.iter().map(|p| p.name.clone()).collect();
        let mut local_locks: BTreeMap<String, SyncFieldKind> = BTreeMap::new();
        let mut param_types: BTreeMap<String, String> = BTreeMap::new();
        for p in &m.params {
            param_types.insert(p.name.clone(), java_simple_type(&p.ty).to_string());
            if let Some(k) = classify_java_lock_type(&p.ty) {
                local_locks.insert(p.name.clone(), k);
            }
        }
        let mut ctx = JavaProtocolCtx {
            cls,
            file,
            method: m,
            lock_set_enabled,
            class_fields: &class_fields,
            locks_with_separate_unlock_method: &locks_with_separate_unlock_method,
            method_direct_locks: &method_direct_locks,
            synchronized_instance_methods: &synchronized_instance_methods,
            param_types,
            local_locks,
            local_fresh_objects: BTreeSet::new(),
            shadowed: std::mem::take(&mut shadowed),
            method_has_any_unlock: m_unlocks,
            analysis: &mut analysis,
            seen: &mut seen,
            locked_mutated_fields: &mut locked_mutated_fields,
            locked_field_locks: &mut locked_field_locks,
            unlocked_mutated_fields: &mut unlocked_mutated_fields,
            intra_class_calls: &mut intra_class_calls,
        };
        let returned = ctx.walk_stmts(&m.body, &mut state);
        if !returned {
            ctx.check_exit_leaks(&state, m.end_line);
        }
        // Check unprotected `lock.lock(); ...; lock.unlock();` outside `finally`:
        // If `k` was acquired WITHOUT `finally` protection AND was later unlocked in the same
        // method outside `finally` (classic missing-finally lock leak on exception, CWE-667!).
        for (k, acq_line) in &state.unprotected_acquires {
            if !state.held.contains_key(k)
                && !k.starts_with('<')
                && !ctx.locks_with_separate_unlock_method.contains(k)
            {
                ctx.analysis
                    .lock_leak_methods
                    .entry(m.name.clone())
                    .or_default()
                    .insert(k.clone());
                ctx.record_hazard(
                    "java_lock_leak",
                    *acq_line,
                    k,
                    format!(
                        "Java `{}.{}()` acquires `{k}` and releases it outside a `finally` block (any exception leaks `{k}` permanently)",
                        cls.name, m.name
                    ),
                    format!("Move `{k}.unlock()` into a `finally` block immediately following `{k}.lock()`."),
                );
            }
        }

        // Local Resource & TempFile Lifecycle Check (CWE-404, CWE-459, CWE-772)
        let mut local_types: BTreeMap<String, String> = m
            .params
            .iter()
            .map(|p| (p.name.clone(), p.ty.clone()))
            .collect();
        let mut local_res = Vec::new();
        java_collect_local_resources(&m.body, false, &mut local_types, &mut local_res);
        if !local_res.is_empty() {
            analysis.touching_methods.entry(m.name.clone()).or_insert(m.line);
        }
        let mut reported_res = BTreeSet::new();
        for res in local_res {
            if res.in_try_resources || !reported_res.insert(res.var_name.clone()) {
                continue;
            }
            if java_res_escapes_or_wrapped_closed(&m.body, &res.var_name, res.kind, &m.body) {
                continue;
            }
            match res.kind {
                JavaLocalResKind::Closeable => {
                    if !java_res_closed_in_any_finally(&m.body, &res.var_name, res.kind, true) {
                        analysis
                            .local_resource_leak_methods
                            .entry(m.name.clone())
                            .or_default()
                            .insert(res.var_name.clone());
                        let dedup = (
                            "java_local_resource_leak".to_string(),
                            m.name.clone(),
                            res.var_name.clone(),
                        );
                        if seen.insert(dedup) {
                            analysis.hazards.push(SyncHazardRecord {
                                pattern: "java_local_resource_leak",
                                file: file.to_string(),
                                line: res.open_line,
                                method: m.name.clone(),
                                fields: vec![res.var_name.clone()],
                                summary: format!(
                                    "Java `{}.{}()` opens closeable resource `{}` without `try-with-resources` or closing it in a `finally` block (leaks on error/exit)",
                                    cls.name, m.name, res.var_name
                                ),
                                fix_hint: format!(
                                    "Manage `{}` with `try ({} = ...) {{ ... }}` or close it in a `finally` block.",
                                    res.var_name, res.var_name
                                ),
                            });
                        }
                    }
                }
                JavaLocalResKind::TempFile => {
                    let is_server_handler =
                        lock_set_enabled && java_method_is_server_request_handler(m);
                    let allow_delete_on_exit = !is_server_handler;
                    let called_delete_on_exit =
                        java_stmts_call_delete_on_exit(&m.body, &res.var_name);
                    let deleted = (allow_delete_on_exit && called_delete_on_exit)
                        || java_res_closed_in_any_finally(
                            &m.body,
                            &res.var_name,
                            res.kind,
                            allow_delete_on_exit,
                        )
                        || java_res_is_closed_or_deleted_in_stmts(
                            &m.body,
                            &res.var_name,
                            res.kind,
                            allow_delete_on_exit,
                        );
                    if !deleted {
                        analysis
                            .local_resource_leak_methods
                            .entry(m.name.clone())
                            .or_default()
                            .insert(res.var_name.clone());
                        let dedup = (
                            "java_temp_file_cleanup_leak".to_string(),
                            m.name.clone(),
                            res.var_name.clone(),
                        );
                        if seen.insert(dedup) {
                            let (summary, fix_hint) = if is_server_handler && called_delete_on_exit
                            {
                                (
                                    format!(
                                        "Java server handler `{}.{}()` relies on `{}.deleteOnExit()` instead of deleting `{}` in a `finally` block (CERT FIO03-J: leaks temp files and JVM DeleteOnExitHook memory until server shutdown)",
                                        cls.name, m.name, res.var_name, res.var_name
                                    ),
                                    format!(
                                        "Delete `{}` explicitly inside a `finally` block (`if ({} != null && {}.exists()) {{ {}.delete(); }}`).",
                                        res.var_name, res.var_name, res.var_name, res.var_name
                                    ),
                                )
                            } else {
                                (
                                    format!(
                                        "Java `{}.{}()` creates temporary file `{}` without calling `delete()` or `deleteOnExit()` (incomplete cleanup leak)",
                                        cls.name, m.name, res.var_name
                                    ),
                                    format!(
                                        "Delete `{}` inside a `finally` block (`{}.delete()`).",
                                        res.var_name, res.var_name
                                    ),
                                )
                            };
                            analysis.hazards.push(SyncHazardRecord {
                                pattern: "java_temp_file_cleanup_leak",
                                file: file.to_string(),
                                line: res.open_line,
                                method: m.name.clone(),
                                fields: vec![res.var_name.clone()],
                                summary,
                                fix_hint,
                            });
                        }
                    }
                }
            }
        }

        // Java `Semaphore` Exception-Path Permit Conservation (`acquire()` paired with `release()` outside `finally`)
        if lock_set_enabled {
            for (sem_name, acq_line) in java_find_unprotected_semaphore_leaks(m, &class_fields) {
                analysis
                    .touching_methods
                    .entry(m.name.clone())
                    .or_insert(acq_line);
                analysis
                    .lock_leak_methods
                    .entry(m.name.clone())
                    .or_default()
                    .insert(sem_name.clone());
                let dedup = (
                    "java_semaphore_permit_leak".to_string(),
                    m.name.clone(),
                    sem_name.clone(),
                );
                if seen.insert(dedup) {
                    analysis.hazards.push(SyncHazardRecord {
                        pattern: "java_semaphore_permit_leak",
                        file: file.to_string(),
                        line: acq_line,
                        method: m.name.clone(),
                        fields: vec![sem_name.clone()],
                        summary: format!(
                            "Java `{}.{}()` acquires a permit from Semaphore `{sem_name}` and calls `{sem_name}.release()` outside a `finally` block (any exception or early exit leaks the permit permanently)",
                            cls.name, m.name
                        ),
                        fix_hint: format!(
                            "Wrap the critical section in `try {{ ... }} finally {{ {sem_name}.release(); }}`."
                        ),
                    });
                }
            }
        }

        // Java Transaction Lifecycle (`setAutoCommit(false)` without `rollback()` in catch/finally)
        if let Some((conn_name, tx_line)) = java_stmts_has_set_autocommit_false(&m.body) {
            analysis.touching_methods.entry(m.name.clone()).or_insert(tx_line);
            if !java_stmts_has_rollback_in_catch_or_finally(&m.body) {
                analysis
                    .local_resource_leak_methods
                    .entry(m.name.clone())
                    .or_default()
                    .insert(conn_name.clone());
                let dedup = (
                    "java_tx_leak".to_string(),
                    m.name.clone(),
                    conn_name.clone(),
                );
                if seen.insert(dedup) {
                    analysis.hazards.push(SyncHazardRecord {
                        pattern: "java_tx_leak",
                        file: file.to_string(),
                        line: tx_line,
                        method: m.name.clone(),
                        fields: vec![conn_name.clone()],
                        summary: format!(
                            "Java `{}.{}()` disables auto-commit on `{conn_name}` without calling `rollback()` in `catch`/`finally`",
                            cls.name, m.name
                        ),
                        fix_hint: format!("Call `{conn_name}.rollback()` on error/catch paths."),
                    });
                }
            }
        }
    }

    // Pass 3: Asymmetric Lock-Protected Field Mutation (CWE-667) + 2-Hop Private Helper Lock
    // Inheritance & First-Class Kernel `guarded_by(L)` Projection (Issue #25):
    let mut inherited_private_locks: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    if lock_set_enabled {
        for _ in 0..5 {
            let mut next_inh: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            for (callee, call_sites) in &intra_class_calls {
                if !private_methods.contains(callee) || call_sites.is_empty() {
                    continue;
                }
                let mut inter: Option<BTreeSet<String>> = None;
                for (caller, held) in call_sites {
                    let mut eff = held.clone();
                    if let Some(caller_inh) = inherited_private_locks.get(caller) {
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
                    next_inh.insert(callee.clone(), lks);
                }
            }
            if next_inh == inherited_private_locks {
                break;
            }
            inherited_private_locks = next_inh;
        }
    }
    for (fname, locked_methods) in &locked_mutated_fields {
        if locked_methods.is_empty() {
            continue;
        }
        let unique_explicit_lock: Option<String> = if lock_set_enabled {
            locked_field_locks.get(fname).and_then(|lm| {
                if lm.len() == 1 {
                    lm.keys().next().cloned()
                } else {
                    None
                }
            })
        } else {
            None
        };
        if let Some(unlocked_sites) = unlocked_mutated_fields.get(fname) {
            for (umeth, uline) in unlocked_sites {
                // Skip private helper methods whose EVERY intra-class caller holds a lock!
                if lock_set_enabled
                    && private_methods.contains(umeth)
                    && inherited_private_locks
                        .get(umeth)
                        .is_some_and(|lks| !lks.is_empty())
                {
                    continue;
                }
                analysis
                    .touching_methods
                    .entry(umeth.clone())
                    .or_insert(*uline);
                analysis
                    .improper_locking_methods
                    .entry(umeth.clone())
                    .or_default()
                    .insert(fname.clone());
                if let Some(ref dom_lk) = unique_explicit_lock {
                    analysis
                        .lock_set_guarded_fields
                        .insert(fname.clone(), dom_lk.clone());
                    analysis.lock_set_violations.push(LockSetViolation {
                        method: umeth.clone(),
                        field: fname.clone(),
                        lock: dom_lk.clone(),
                        line: *uline,
                    });
                }
                let dedup = (
                    "java_improper_locking".to_string(),
                    umeth.clone(),
                    fname.clone(),
                );
                if seen.insert(dedup) {
                    analysis.hazards.push(SyncHazardRecord {
                        pattern: "java_improper_locking",
                        file: file.to_string(),
                        line: *uline,
                        method: umeth.clone(),
                        fields: vec![fname.clone()],
                        summary: format!(
                            "Java `{}.{umeth}()` mutates shared field `{fname}` without synchronization while other method(s) guard `{fname}` with a lock",
                            cls.name
                        ),
                        fix_hint: format!("Acquire the same lock/monitor before mutating `{fname}` in `{umeth}()`."),
                    });
                }
            }
        }
    }

    // Pass 4: AB-BA Lock-Order Inversion across methods (CWE-833 -> `--concurrency 2` BFS!)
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
                pattern: "java_abba_lock_order",
                file: e1.file.clone(),
                line: e1.line,
                method: format!("{},{}", e1.method, e2.method),
                fields: vec![a.clone(), b.clone()],
                summary: format!(
                    "Java class `{}` acquires locks in opposite orders: `{}()` locks `{a} -> {b}` while `{}()` locks `{b} -> {a}` (AB-BA deadlock)",
                    cls.name, e1.method, e2.method
                ),
                fix_hint: format!(
                    "Enforce a single global lock acquisition order (`{a}` before `{b}`) across all methods of `{}`.",
                    cls.name
                ),
            });
        }
    }

    analysis
}

pub fn scan_java_protocol_fsms(
    files: &[(&str, &str)],
    lock_set_enabled: bool,
    report: &mut AstScanReport,
) {
    let existing_matrices: BTreeSet<(String, String)> = report
        .matrices
        .iter()
        .map(|m| (normalize_rel_path(&m.file), m.type_name.clone()))
        .collect();

    for &(path, src) in files {
        let Ok(jf): Result<JavaFile, _> = parse_java_file(src) else {
            continue;
        };
        for cls in &jf.classes {
            let analysis = analyze_java_class_protocol(cls, path, lock_set_enabled);
            emit_sync_analysis_to_report(Language::Java, &analysis, &existing_matrices, report);
        }
    }
}

// ===========================================================================
// PART 2: PYTHON PROTOCOL FSM (Locks, Lock-across-await, Resources, Cancel)
// ===========================================================================

struct PyLineIdx {
    starts: Vec<usize>,
}

impl PyLineIdx {
    fn new(src: &str) -> Self {
        let mut starts = vec![0];
        for (i, b) in src.bytes().enumerate() {
            if b == b'\n' {
                starts.push(i + 1);
            }
        }
        Self { starts }
    }

    fn line_of(&self, offset: usize) -> usize {
        match self.starts.binary_search(&offset) {
            Ok(i) => i + 1,
            Err(i) => i.max(1),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PyLockKind {
    BlockingNonReentrant,
    BlockingReentrant,
    AsyncLock,
}

fn py_expr_dotted_name(expr: &Expr) -> String {
    match expr {
        Expr::Name(n) => n.id.to_string(),
        Expr::Attribute(a) => {
            let b = py_expr_dotted_name(&a.value);
            if b.is_empty() {
                a.attr.to_string()
            } else {
                format!("{b}.{}", a.attr)
            }
        }
        _ => String::new(),
    }
}

fn classify_py_lock_ctor(expr: &Expr) -> Option<PyLockKind> {
    let Expr::Call(call) = expr else { return None };
    let name = py_expr_dotted_name(&call.func);
    match name.as_str() {
        "threading.Lock" | "Lock" | "multiprocessing.Lock" | "_thread.allocate_lock" => {
            Some(PyLockKind::BlockingNonReentrant)
        }
        "threading.RLock" | "RLock" | "multiprocessing.RLock" => {
            Some(PyLockKind::BlockingReentrant)
        }
        "asyncio.Lock" | "anyio.Lock" | "trio.Lock" => Some(PyLockKind::AsyncLock),
        _ => None,
    }
}

fn is_py_local_resource_ctor(expr: &Expr) -> bool {
    let Expr::Call(call) = expr else {
        return false;
    };
    let name = py_expr_dotted_name(&call.func);
    matches!(
        name.as_str(),
        "open"
            | "io.open"
            | "sqlite3.connect"
            | "socket.socket"
            | "aiohttp.ClientSession"
            | "tempfile.NamedTemporaryFile"
            | "tempfile.TemporaryFile"
    )
}

fn py_resolve_self_lock(expr: &Expr, known_locks: &BTreeMap<String, PyLockKind>) -> Option<String> {
    if let Expr::Attribute(a) = expr
        && matches!(a.value.as_ref(), Expr::Name(n) if n.id.as_str() == "self")
        && known_locks.contains_key(a.attr.as_str())
    {
        return Some(a.attr.to_string());
    }
    if let Expr::Name(n) = expr
        && known_locks.contains_key(n.id.as_str())
    {
        return Some(n.id.to_string());
    }
    None
}

fn py_stmts_have_await(stmts: &[Stmt]) -> bool {
    fn expr_has_await(e: &Expr) -> bool {
        match e {
            Expr::Await(_) => true,
            Expr::Call(c) => {
                expr_has_await(&c.func)
                    || c.args.iter().any(expr_has_await)
                    || c.keywords.iter().any(|k| expr_has_await(&k.value))
            }
            Expr::Attribute(a) => expr_has_await(&a.value),
            Expr::BoolOp(b) => b.values.iter().any(expr_has_await),
            Expr::BinOp(b) => expr_has_await(&b.left) || expr_has_await(&b.right),
            Expr::UnaryOp(u) => expr_has_await(&u.operand),
            Expr::Compare(c) => expr_has_await(&c.left) || c.comparators.iter().any(expr_has_await),
            Expr::IfExp(i) => {
                expr_has_await(&i.test) || expr_has_await(&i.body) || expr_has_await(&i.orelse)
            }
            Expr::List(l) => l.elts.iter().any(expr_has_await),
            Expr::Tuple(t) => t.elts.iter().any(expr_has_await),
            Expr::Subscript(s) => expr_has_await(&s.value) || expr_has_await(&s.slice),
            _ => false,
        }
    }
    stmts.iter().any(|s| match s {
        Stmt::Expr(e) => expr_has_await(&e.value),
        Stmt::Assign(a) => expr_has_await(&a.value),
        Stmt::AnnAssign(a) => a.value.as_deref().is_some_and(expr_has_await),
        Stmt::AugAssign(a) => expr_has_await(&a.value),
        Stmt::Return(r) => r.value.as_deref().is_some_and(expr_has_await),
        Stmt::If(i) => {
            expr_has_await(&i.test)
                || py_stmts_have_await(&i.body)
                || py_stmts_have_await(&i.orelse)
        }
        Stmt::For(f) => py_stmts_have_await(&f.body) || py_stmts_have_await(&f.orelse),
        Stmt::AsyncFor(_) => true,
        Stmt::While(w) => {
            expr_has_await(&w.test)
                || py_stmts_have_await(&w.body)
                || py_stmts_have_await(&w.orelse)
        }
        Stmt::With(w) => py_stmts_have_await(&w.body),
        Stmt::AsyncWith(_) => true,
        Stmt::Try(t) => {
            py_stmts_have_await(&t.body)
                || py_stmts_have_await(&t.orelse)
                || py_stmts_have_await(&t.finalbody)
                || t.handlers.iter().any(|h| {
                    let ExceptHandler::ExceptHandler(eh) = h;
                    py_stmts_have_await(&eh.body)
                })
        }
        _ => false,
    })
}

fn py_stmts_have_raise(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Raise(_) => true,
        Stmt::If(i) => py_stmts_have_raise(&i.body) || py_stmts_have_raise(&i.orelse),
        Stmt::For(f) => py_stmts_have_raise(&f.body) || py_stmts_have_raise(&f.orelse),
        Stmt::While(w) => py_stmts_have_raise(&w.body) || py_stmts_have_raise(&w.orelse),
        Stmt::With(w) => py_stmts_have_raise(&w.body),
        Stmt::AsyncWith(w) => py_stmts_have_raise(&w.body),
        Stmt::Try(t) => {
            py_stmts_have_raise(&t.body)
                || py_stmts_have_raise(&t.orelse)
                || py_stmts_have_raise(&t.finalbody)
        }
        _ => false,
    })
}

fn py_handler_catches_cancelled_error(eh: &ast::ExceptHandlerExceptHandler) -> bool {
    let Some(ty) = eh.type_.as_deref() else {
        // Bare `except:` catches BaseException including asyncio.CancelledError!
        return true;
    };
    fn matches_cancel_ty(e: &Expr) -> bool {
        match e {
            Expr::Tuple(t) => t.elts.iter().any(matches_cancel_ty),
            _ => {
                let d = py_expr_dotted_name(e);
                matches!(
                    d.as_str(),
                    "BaseException" | "CancelledError" | "asyncio.CancelledError"
                )
            }
        }
    }
    matches_cancel_ty(ty)
}

fn py_stmts_call_method_on(stmts: &[Stmt], target: &str, method: &str) -> bool {
    fn expr_calls(e: &Expr, target: &str, method: &str) -> bool {
        if let Expr::Call(c) = e
            && let Expr::Attribute(a) = c.func.as_ref()
            && a.attr.as_str() == method
        {
            if let Expr::Name(n) = a.value.as_ref()
                && n.id.as_str() == target
            {
                return true;
            }
            if let Expr::Attribute(a2) = a.value.as_ref()
                && matches!(a2.value.as_ref(), Expr::Name(n) if n.id.as_str() == "self")
                && a2.attr.as_str() == target
            {
                return true;
            }
        }
        if let Expr::Await(aw) = e {
            return expr_calls(&aw.value, target, method);
        }
        false
    }
    stmts.iter().any(|s| match s {
        Stmt::Expr(e) => expr_calls(&e.value, target, method),
        Stmt::Assign(a) => expr_calls(&a.value, target, method),
        Stmt::If(i) => {
            py_stmts_call_method_on(&i.body, target, method)
                || py_stmts_call_method_on(&i.orelse, target, method)
        }
        Stmt::Try(t) => {
            py_stmts_call_method_on(&t.body, target, method)
                || py_stmts_call_method_on(&t.finalbody, target, method)
                || t.handlers.iter().any(|h| {
                    let ExceptHandler::ExceptHandler(eh) = h;
                    py_stmts_call_method_on(&eh.body, target, method)
                })
        }
        Stmt::With(w) => py_stmts_call_method_on(&w.body, target, method),
        Stmt::AsyncWith(w) => py_stmts_call_method_on(&w.body, target, method),
        _ => false,
    })
}

fn py_local_res_escapes(stmts: &[Stmt], var: &str) -> bool {
    fn expr_escapes(e: &Expr, var: &str) -> bool {
        match e {
            Expr::Name(n) => n.id.as_str() == var,
            Expr::Tuple(t) => t.elts.iter().any(|x| expr_escapes(x, var)),
            Expr::List(l) => l.elts.iter().any(|x| expr_escapes(x, var)),
            Expr::Dict(d) => d.values.iter().any(|x| expr_escapes(x, var)),
            Expr::Call(c) => {
                c.args
                    .iter()
                    .any(|a| matches!(a, Expr::Name(n) if n.id.as_str() == var))
                    || c.keywords
                        .iter()
                        .any(|k| matches!(&k.value, Expr::Name(n) if n.id.as_str() == var))
            }
            _ => false,
        }
    }
    stmts.iter().any(|s| match s {
        Stmt::Return(r) => r.value.as_deref().is_some_and(|e| expr_escapes(e, var)),
        Stmt::Expr(e) => match e.value.as_ref() {
            Expr::Yield(y) => y.value.as_deref().is_some_and(|v| expr_escapes(v, var)),
            _ => expr_escapes(&e.value, var),
        },
        Stmt::Assign(a) => {
            let stores_to_attr_or_sub = a
                .targets
                .iter()
                .any(|t| matches!(t, Expr::Attribute(_) | Expr::Subscript(_)));
            (stores_to_attr_or_sub && expr_escapes(&a.value, var))
                || matches!(&*a.value, Expr::Call(_) if expr_escapes(&a.value, var))
        }
        Stmt::If(i) => py_local_res_escapes(&i.body, var) || py_local_res_escapes(&i.orelse, var),
        Stmt::For(f) => py_local_res_escapes(&f.body, var) || py_local_res_escapes(&f.orelse, var),
        Stmt::While(w) => py_local_res_escapes(&w.body, var) || py_local_res_escapes(&w.orelse, var),
        Stmt::With(w) => py_local_res_escapes(&w.body, var),
        Stmt::AsyncWith(w) => py_local_res_escapes(&w.body, var),
        Stmt::Try(t) => {
            py_local_res_escapes(&t.body, var)
                || py_local_res_escapes(&t.orelse, var)
                || py_local_res_escapes(&t.finalbody, var)
                || t.handlers.iter().any(|h| {
                    let ExceptHandler::ExceptHandler(eh) = h;
                    py_local_res_escapes(&eh.body, var)
                })
        }
        _ => false,
    })
}

fn py_res_closed_in_finally(stmts: &[Stmt], var: &str) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Try(t) => {
            py_stmts_call_method_on(&t.finalbody, var, "close")
                || py_res_closed_in_finally(&t.body, var)
        }
        Stmt::If(i) => py_res_closed_in_finally(&i.body, var) || py_res_closed_in_finally(&i.orelse, var),
        Stmt::With(w) => py_res_closed_in_finally(&w.body, var),
        Stmt::AsyncWith(w) => py_res_closed_in_finally(&w.body, var),
        _ => false,
    })
}

#[allow(clippy::too_many_arguments)]
fn walk_py_func_protocols(
    owner_name: &str,
    method_name: &str,
    is_async: bool,
    file: &str,
    line_idx: &PyLineIdx,
    stmts: &[Stmt],
    known_locks: &BTreeMap<String, PyLockKind>,
    held_locks: &mut BTreeMap<String, PyLockKind>,
    locks_with_separate_release: &BTreeSet<String>,
    analysis: &mut StructSyncAnalysis,
    seen: &mut BTreeSet<(String, String, String)>,
) {
    let mut local_locks = known_locks.clone();
    let mut manual_held: BTreeMap<String, usize> = BTreeMap::new();
    let mut has_any_release = BTreeSet::new();
    for lk in known_locks.keys() {
        if py_stmts_call_method_on(stmts, lk, "release") {
            has_any_release.insert(lk.clone());
        }
    }

    for (idx, s) in stmts.iter().enumerate() {
        let line = line_idx.line_of(s.range().start().to_usize());
        match s {
            Stmt::Assign(a) => {
                if let [Expr::Name(lhs)] = a.targets.as_slice() {
                    if let Some(lk) = classify_py_lock_ctor(&a.value) {
                        local_locks.insert(lhs.id.to_string(), lk);
                    } else if is_py_local_resource_ctor(&a.value) {
                        let var = lhs.id.to_string();
                        let rest = &stmts[idx + 1..];
                        analysis
                            .touching_methods
                            .entry(method_name.to_string())
                            .or_insert(line);
                        if !py_local_res_escapes(rest, &var) && !py_res_closed_in_finally(rest, &var)
                        {
                            analysis
                                .local_resource_leak_methods
                                .entry(method_name.to_string())
                                .or_default()
                                .insert(var.clone());
                            let dedup = (
                                "py_local_resource_leak".to_string(),
                                method_name.to_string(),
                                var.clone(),
                            );
                            if seen.insert(dedup) {
                                analysis.hazards.push(SyncHazardRecord {
                                    pattern: "py_local_resource_leak",
                                    file: file.to_string(),
                                    line,
                                    method: method_name.to_string(),
                                    fields: vec![var.clone()],
                                    summary: format!(
                                        "Python `{owner_name}.{method_name}()` opens local resource `{var}` without `with`/`async with` or closing it in `finally`"
                                    ),
                                    fix_hint: format!(
                                        "Use a context manager (`with ... as {var}:`) or close `{var}` in a `finally:` block."
                                    ),
                                });
                            }
                        }
                    }
                }
            }
            Stmt::Expr(e) => {
                // Direct `lock.acquire()` / `lock.release()`
                if let Expr::Call(c) = e.value.as_ref()
                    && let Expr::Attribute(attr) = c.func.as_ref()
                    && let Some(lk) = py_resolve_self_lock(&attr.value, &local_locks)
                {
                    let lkind = local_locks[&lk];
                    if attr.attr.as_str() == "acquire" {
                        analysis
                            .touching_methods
                            .entry(method_name.to_string())
                            .or_insert(line);
                        if held_locks.contains_key(&lk)
                            && lkind == PyLockKind::BlockingNonReentrant
                        {
                            analysis
                                .double_lock_methods
                                .entry(method_name.to_string())
                                .or_default()
                                .insert(lk.clone());
                            let dedup = (
                                "py_double_lock".to_string(),
                                method_name.to_string(),
                                lk.clone(),
                            );
                            if seen.insert(dedup) {
                                analysis.hazards.push(SyncHazardRecord {
                                    pattern: "py_double_lock",
                                    file: file.to_string(),
                                    line,
                                    method: method_name.to_string(),
                                    fields: vec![lk.clone()],
                                    summary: format!(
                                        "Python `{owner_name}.{method_name}()` re-acquires non-reentrant lock `{lk}` while already holding it (deadlock)"
                                    ),
                                    fix_hint: format!("Release `{lk}` before re-acquiring or use a single `with` guard."),
                                });
                            }
                        } else {
                            for outer in held_locks.keys() {
                                if outer != &lk {
                                    analysis.lock_order_edges.push(LockOrderEdge {
                                        outer: outer.clone(),
                                        inner: lk.clone(),
                                        gate_locks: held_locks
                                            .keys()
                                            .filter(|g| *g != outer && *g != &lk)
                                            .cloned()
                                            .collect(),
                                        method: method_name.to_string(),
                                        file: file.to_string(),
                                        line,
                                    });
                                }
                            }
                            held_locks.insert(lk.clone(), lkind);
                            // Check if next stmt is `try: ... finally: lock.release()`
                            let next_finally_releases = matches!(
                                stmts.get(idx + 1),
                                Some(Stmt::Try(t)) if py_stmts_call_method_on(&t.finalbody, &lk, "release")
                            );
                            if !next_finally_releases {
                                manual_held.entry(lk).or_insert(line);
                            }
                        }
                    } else if attr.attr.as_str() == "release" {
                        held_locks.remove(&lk);
                        if let Some(acq_line) = manual_held.remove(&lk)
                            && !locks_with_separate_release.contains(&lk)
                        {
                            // Acquired and released outside `with`/`finally` -> leaks on exception!
                            analysis
                                .lock_leak_methods
                                .entry(method_name.to_string())
                                .or_default()
                                .insert(lk.clone());
                            let dedup = (
                                "py_lock_leak".to_string(),
                                method_name.to_string(),
                                lk.clone(),
                            );
                            if seen.insert(dedup) {
                                analysis.hazards.push(SyncHazardRecord {
                                    pattern: "py_lock_leak",
                                    file: file.to_string(),
                                    line: acq_line,
                                    method: method_name.to_string(),
                                    fields: vec![lk.clone()],
                                    summary: format!(
                                        "Python `{owner_name}.{method_name}()` acquires `{lk}` and releases it outside `with`/`finally` (exceptions leak `{lk}`)"
                                    ),
                                    fix_hint: format!("Use `with self.{lk}:` or release `{lk}` in a `finally:` block."),
                                });
                            }
                        }
                    }
                }
                if is_async && py_stmts_have_await(std::slice::from_ref(s)) {
                    for (hk, &hkind) in held_locks.iter() {
                        if matches!(
                            hkind,
                            PyLockKind::BlockingNonReentrant | PyLockKind::BlockingReentrant
                        ) {
                            analysis
                                .lock_across_await_methods
                                .entry(method_name.to_string())
                                .or_default()
                                .insert(hk.clone());
                            let dedup = (
                                "py_blocking_lock_across_await".to_string(),
                                method_name.to_string(),
                                hk.clone(),
                            );
                            if seen.insert(dedup) {
                                analysis.hazards.push(SyncHazardRecord {
                                    pattern: "py_blocking_lock_across_await",
                                    file: file.to_string(),
                                    line,
                                    method: method_name.to_string(),
                                    fields: vec![hk.clone()],
                                    summary: format!(
                                        "Python async `{owner_name}.{method_name}()` holds blocking threading lock `{hk}` across `await` (deadlocks the event loop)"
                                    ),
                                    fix_hint: format!("Replace `{hk}` with `asyncio.Lock()` or release `{hk}` before `await`."),
                                });
                            }
                        }
                    }
                }
            }
            Stmt::With(w) => {
                let mut acquired_here = Vec::new();
                for item in &w.items {
                    if let Some(lk) = py_resolve_self_lock(&item.context_expr, &local_locks) {
                        let lkind = local_locks[&lk];
                        analysis
                            .touching_methods
                            .entry(method_name.to_string())
                            .or_insert(line);
                        if held_locks.contains_key(&lk)
                            && lkind == PyLockKind::BlockingNonReentrant
                        {
                            analysis
                                .double_lock_methods
                                .entry(method_name.to_string())
                                .or_default()
                                .insert(lk.clone());
                            let dedup = (
                                "py_double_lock".to_string(),
                                method_name.to_string(),
                                lk.clone(),
                            );
                            if seen.insert(dedup) {
                                analysis.hazards.push(SyncHazardRecord {
                                    pattern: "py_double_lock",
                                    file: file.to_string(),
                                    line,
                                    method: method_name.to_string(),
                                    fields: vec![lk.clone()],
                                    summary: format!(
                                        "Python `{owner_name}.{method_name}()` nests `with` on non-reentrant lock `{lk}` (deadlock)"
                                    ),
                                    fix_hint: format!("Do not nest `with` on non-reentrant lock `{lk}`."),
                                });
                            }
                        } else {
                            for outer in held_locks.keys() {
                                if outer != &lk {
                                    analysis.lock_order_edges.push(LockOrderEdge {
                                        outer: outer.clone(),
                                        inner: lk.clone(),
                                        gate_locks: held_locks
                                            .keys()
                                            .filter(|g| *g != outer && *g != &lk)
                                            .cloned()
                                            .collect(),
                                        method: method_name.to_string(),
                                        file: file.to_string(),
                                        line,
                                    });
                                }
                            }
                            held_locks.insert(lk.clone(), lkind);
                            acquired_here.push(lk);
                        }
                    }
                }
                walk_py_func_protocols(
                    owner_name,
                    method_name,
                    is_async,
                    file,
                    line_idx,
                    &w.body,
                    &local_locks,
                    held_locks,
                    locks_with_separate_release,
                    analysis,
                    seen,
                );
                for lk in acquired_here {
                    held_locks.remove(&lk);
                }
            }
            Stmt::AsyncWith(w) => {
                let mut acquired_here = Vec::new();
                for item in &w.items {
                    if let Some(lk) = py_resolve_self_lock(&item.context_expr, &local_locks) {
                        let lkind = local_locks[&lk];
                        analysis
                            .touching_methods
                            .entry(method_name.to_string())
                            .or_insert(line);
                        if held_locks.contains_key(&lk) {
                            analysis
                                .double_lock_methods
                                .entry(method_name.to_string())
                                .or_default()
                                .insert(lk.clone());
                            let dedup = (
                                "py_double_lock".to_string(),
                                method_name.to_string(),
                                lk.clone(),
                            );
                            if seen.insert(dedup) {
                                analysis.hazards.push(SyncHazardRecord {
                                    pattern: "py_double_lock",
                                    file: file.to_string(),
                                    line,
                                    method: method_name.to_string(),
                                    fields: vec![lk.clone()],
                                    summary: format!(
                                        "Python `{owner_name}.{method_name}()` nests `async with` on non-reentrant lock `{lk}` (deadlock)"
                                    ),
                                    fix_hint: format!("Avoid nested `async with` on `{lk}`."),
                                });
                            }
                        } else {
                            for outer in held_locks.keys() {
                                if outer != &lk {
                                    analysis.lock_order_edges.push(LockOrderEdge {
                                        outer: outer.clone(),
                                        inner: lk.clone(),
                                        gate_locks: held_locks
                                            .keys()
                                            .filter(|g| *g != outer && *g != &lk)
                                            .cloned()
                                            .collect(),
                                        method: method_name.to_string(),
                                        file: file.to_string(),
                                        line,
                                    });
                                }
                            }
                            held_locks.insert(lk.clone(), lkind);
                            acquired_here.push(lk);
                        }
                    }
                }
                walk_py_func_protocols(
                    owner_name,
                    method_name,
                    is_async,
                    file,
                    line_idx,
                    &w.body,
                    &local_locks,
                    held_locks,
                    locks_with_separate_release,
                    analysis,
                    seen,
                );
                for lk in acquired_here {
                    held_locks.remove(&lk);
                }
            }
            Stmt::Try(t) => {
                // Python Async Cancellation Protocol FSM:
                // In `async def`, catching `BaseException` / bare `except:` / `CancelledError`
                // around an `await` WITHOUT `raise` swallows asyncio cancellation!
                if is_async && py_stmts_have_await(&t.body) {
                    let mut prior_reraised_cancel = false;
                    for h in &t.handlers {
                        let ExceptHandler::ExceptHandler(eh) = h;
                        let catches_cancel = py_handler_catches_cancelled_error(eh);
                        if catches_cancel && !prior_reraised_cancel {
                            if py_stmts_have_raise(&eh.body) {
                                prior_reraised_cancel = true;
                            } else {
                                let hline = line_idx.line_of(eh.range().start().to_usize());
                                analysis
                                    .touching_methods
                                    .entry(method_name.to_string())
                                    .or_insert(hline);
                                analysis
                                    .swallowed_cancel_methods
                                    .entry(method_name.to_string())
                                    .or_default()
                                    .insert("CancelledError".to_string());
                                let dedup = (
                                    "py_swallowed_cancelled_error".to_string(),
                                    method_name.to_string(),
                                    "CancelledError".to_string(),
                                );
                                if seen.insert(dedup) {
                                    analysis.hazards.push(SyncHazardRecord {
                                        pattern: "py_swallowed_cancelled_error",
                                        file: file.to_string(),
                                        line: hline,
                                        method: method_name.to_string(),
                                        fields: vec!["CancelledError".to_string()],
                                        summary: format!(
                                            "Python async `{owner_name}.{method_name}()` catches `BaseException`/`CancelledError` around `await` without re-raising (breaks cooperative task cancellation)"
                                        ),
                                        fix_hint: "Catch `Exception` instead of bare `except:`/`BaseException`, or explicitly re-raise `asyncio.CancelledError`.".to_string(),
                                    });
                                }
                            }
                        }
                    }
                }
                walk_py_func_protocols(
                    owner_name,
                    method_name,
                    is_async,
                    file,
                    line_idx,
                    &t.body,
                    &local_locks,
                    held_locks,
                    locks_with_separate_release,
                    analysis,
                    seen,
                );
                for h in &t.handlers {
                    let ExceptHandler::ExceptHandler(eh) = h;
                    walk_py_func_protocols(
                        owner_name,
                        method_name,
                        is_async,
                        file,
                        line_idx,
                        &eh.body,
                        &local_locks,
                        held_locks,
                        locks_with_separate_release,
                        analysis,
                        seen,
                    );
                }
                walk_py_func_protocols(
                    owner_name,
                    method_name,
                    is_async,
                    file,
                    line_idx,
                    &t.finalbody,
                    &local_locks,
                    held_locks,
                    locks_with_separate_release,
                    analysis,
                    seen,
                );
            }
            Stmt::If(i) => {
                let mut h1 = held_locks.clone();
                let mut h2 = held_locks.clone();
                walk_py_func_protocols(
                    owner_name,
                    method_name,
                    is_async,
                    file,
                    line_idx,
                    &i.body,
                    &local_locks,
                    &mut h1,
                    locks_with_separate_release,
                    analysis,
                    seen,
                );
                walk_py_func_protocols(
                    owner_name,
                    method_name,
                    is_async,
                    file,
                    line_idx,
                    &i.orelse,
                    &local_locks,
                    &mut h2,
                    locks_with_separate_release,
                    analysis,
                    seen,
                );
            }
            Stmt::For(f) => {
                let mut hf = held_locks.clone();
                walk_py_func_protocols(
                    owner_name,
                    method_name,
                    is_async,
                    file,
                    line_idx,
                    &f.body,
                    &local_locks,
                    &mut hf,
                    locks_with_separate_release,
                    analysis,
                    seen,
                );
            }
            Stmt::While(w) => {
                let mut hw = held_locks.clone();
                walk_py_func_protocols(
                    owner_name,
                    method_name,
                    is_async,
                    file,
                    line_idx,
                    &w.body,
                    &local_locks,
                    &mut hw,
                    locks_with_separate_release,
                    analysis,
                    seen,
                );
            }
            Stmt::Return(_) => {
                for (lk, acq_line) in &manual_held {
                    if has_any_release.contains(lk) || !locks_with_separate_release.contains(lk) {
                        analysis
                            .lock_leak_methods
                            .entry(method_name.to_string())
                            .or_default()
                            .insert(lk.clone());
                        let dedup = (
                            "py_lock_leak".to_string(),
                            method_name.to_string(),
                            lk.clone(),
                        );
                        if seen.insert(dedup) {
                            analysis.hazards.push(SyncHazardRecord {
                                pattern: "py_lock_leak",
                                file: file.to_string(),
                                line: *acq_line,
                                method: method_name.to_string(),
                                fields: vec![lk.clone()],
                                summary: format!(
                                    "Python `{owner_name}.{method_name}()` returns while holding `{lk}` without `with`/`finally` release"
                                ),
                                fix_hint: format!("Use `with self.{lk}:` or release `{lk}` in `finally:`."),
                            });
                        }
                    }
                }
            }
            _ => {
                if is_async && py_stmts_have_await(std::slice::from_ref(s)) {
                    for (hk, &hkind) in held_locks.iter() {
                        if matches!(
                            hkind,
                            PyLockKind::BlockingNonReentrant | PyLockKind::BlockingReentrant
                        ) {
                            analysis
                                .lock_across_await_methods
                                .entry(method_name.to_string())
                                .or_default()
                                .insert(hk.clone());
                            let dedup = (
                                "py_blocking_lock_across_await".to_string(),
                                method_name.to_string(),
                                hk.clone(),
                            );
                            if seen.insert(dedup) {
                                analysis.hazards.push(SyncHazardRecord {
                                    pattern: "py_blocking_lock_across_await",
                                    file: file.to_string(),
                                    line,
                                    method: method_name.to_string(),
                                    fields: vec![hk.clone()],
                                    summary: format!(
                                        "Python async `{owner_name}.{method_name}()` holds blocking threading lock `{hk}` across `await` (deadlocks the event loop)"
                                    ),
                                    fix_hint: format!("Use `asyncio.Lock()` or release `{hk}` before `await`."),
                                });
                            }
                        }
                    }
                }
            }
        }
    }

    // Check locks still manually held at end of method
    for (lk, acq_line) in manual_held {
        if has_any_release.contains(&lk) || !locks_with_separate_release.contains(&lk) {
            analysis
                .lock_leak_methods
                .entry(method_name.to_string())
                .or_default()
                .insert(lk.clone());
            let dedup = (
                "py_lock_leak".to_string(),
                method_name.to_string(),
                lk.clone(),
            );
            if seen.insert(dedup) {
                analysis.hazards.push(SyncHazardRecord {
                    pattern: "py_lock_leak",
                    file: file.to_string(),
                    line: acq_line,
                    method: method_name.to_string(),
                    fields: vec![lk.clone()],
                    summary: format!(
                        "Python `{owner_name}.{method_name}()` exits while still holding `{lk}` without `release()`"
                    ),
                    fix_hint: format!("Use `with self.{lk}:` or release `{lk}` in `finally:`."),
                });
            }
        }
    }
}

pub(crate) fn analyze_py_class_protocol(
    cls: &ast::StmtClassDef,
    file: &str,
    src: &str,
) -> StructSyncAnalysis {
    let line_idx = PyLineIdx::new(src);
    let cls_name = cls.name.to_string();
    let cls_line = line_idx.line_of(cls.range().start().to_usize());

    let mut known_locks: BTreeMap<String, PyLockKind> = BTreeMap::new();
    let mut sync_fields: BTreeMap<String, SyncFieldDecl> = BTreeMap::new();
    for s in &cls.body {
        if let Stmt::FunctionDef(f) = s
            && f.name.as_str() == "__init__"
        {
            for st in &f.body {
                if let Stmt::Assign(a) = st
                    && let [Expr::Attribute(attr)] = a.targets.as_slice()
                    && matches!(attr.value.as_ref(), Expr::Name(n) if n.id.as_str() == "self")
                    && let Some(lk) = classify_py_lock_ctor(&a.value)
                {
                    let fname = attr.attr.to_string();
                    known_locks.insert(fname.clone(), lk);
                    sync_fields.insert(
                        fname.clone(),
                        SyncFieldDecl {
                            key: fname.clone(),
                            display_name: fname,
                            ty: py_expr_dotted_name(&a.value),
                            kind: SyncFieldKind::Mutex,
                            is_embedded: false,
                            is_async_lock: lk == PyLockKind::AsyncLock,
                        },
                    );
                }
            }
        }
    }

    let mut analysis = StructSyncAnalysis {
        type_name: cls_name.clone(),
        file: file.to_string(),
        line: cls_line,
        sync_fields,
        ..StructSyncAnalysis::default()
    };

    let mut locks_with_separate_release = BTreeSet::new();
    for s in &cls.body {
        let body = match s {
            Stmt::FunctionDef(f) => Some(f.body.as_slice()),
            Stmt::AsyncFunctionDef(f) => Some(f.body.as_slice()),
            _ => None,
        };
        if let Some(b) = body {
            for lk in known_locks.keys() {
                if py_stmts_call_method_on(b, lk, "release")
                    && !py_stmts_call_method_on(b, lk, "acquire")
                {
                    locks_with_separate_release.insert(lk.clone());
                }
            }
        }
    }

    let mut seen = BTreeSet::new();
    for s in &cls.body {
        match s {
            Stmt::FunctionDef(f) => {
                let mut held = BTreeMap::new();
                walk_py_func_protocols(
                    &cls_name,
                    f.name.as_str(),
                    false,
                    file,
                    &line_idx,
                    &f.body,
                    &known_locks,
                    &mut held,
                    &locks_with_separate_release,
                    &mut analysis,
                    &mut seen,
                );
            }
            Stmt::AsyncFunctionDef(f) => {
                let mut held = BTreeMap::new();
                walk_py_func_protocols(
                    &cls_name,
                    f.name.as_str(),
                    true,
                    file,
                    &line_idx,
                    &f.body,
                    &known_locks,
                    &mut held,
                    &locks_with_separate_release,
                    &mut analysis,
                    &mut seen,
                );
            }
            _ => {}
        }
    }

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
                pattern: "py_abba_lock_order",
                file: e1.file.clone(),
                line: e1.line,
                method: format!("{},{}", e1.method, e2.method),
                fields: vec![a.clone(), b.clone()],
                summary: format!(
                    "Python class `{cls_name}` acquires locks in opposite orders: `{}()` locks `self.{a} -> self.{b}` while `{}()` locks `self.{b} -> self.{a}` (AB-BA deadlock)",
                    e1.method, e2.method
                ),
                fix_hint: format!("Acquire `self.{a}` before `self.{b}` consistently across all methods."),
            });
        }
    }

    analysis
}

pub fn scan_py_protocol_fsms(files: &[(&str, &str)], report: &mut AstScanReport) {
    let existing_matrices: BTreeSet<(String, String)> = report
        .matrices
        .iter()
        .map(|m| (normalize_rel_path(&m.file), m.type_name.clone()))
        .collect();

    for &(path, src) in files {
        let Ok(Mod::Module(m)) = parse_python(src, Mode::Module, path) else {
            continue;
        };
        let line_idx = PyLineIdx::new(src);
        for stmt in &m.body {
            match stmt {
                Stmt::ClassDef(cls) => {
                    let analysis = analyze_py_class_protocol(cls, path, src);
                    emit_sync_analysis_to_report(
                        Language::Python,
                        &analysis,
                        &existing_matrices,
                        report,
                    );
                }
                Stmt::FunctionDef(f) => {
                    let mut analysis = StructSyncAnalysis {
                        type_name: "<module>".to_string(),
                        file: path.to_string(),
                        line: line_idx.line_of(f.range().start().to_usize()),
                        ..StructSyncAnalysis::default()
                    };
                    let mut held = BTreeMap::new();
                    let mut seen = BTreeSet::new();
                    walk_py_func_protocols(
                        "<module>",
                        f.name.as_str(),
                        false,
                        path,
                        &line_idx,
                        &f.body,
                        &BTreeMap::new(),
                        &mut held,
                        &BTreeSet::new(),
                        &mut analysis,
                        &mut seen,
                    );
                    for h in analysis.hazards {
                        report.findings.push(AstFinding {
                            severity: Severity::High,
                            kind: FindingKind::SyncPrimitiveHazard,
                            patterns: vec![h.pattern.to_string()],
                            language: Language::Python,
                            file: h.file,
                            line: h.line,
                            type_name: "<module>".to_string(),
                            method_name: Some(h.method),
                            caller_scope: None,
                            fields: h.fields,
                            summary: h.summary,
                            fix_hint: h.fix_hint,
                        });
                    }
                }
                Stmt::AsyncFunctionDef(f) => {
                    let mut analysis = StructSyncAnalysis {
                        type_name: "<module>".to_string(),
                        file: path.to_string(),
                        line: line_idx.line_of(f.range().start().to_usize()),
                        ..StructSyncAnalysis::default()
                    };
                    let mut held = BTreeMap::new();
                    let mut seen = BTreeSet::new();
                    walk_py_func_protocols(
                        "<module>",
                        f.name.as_str(),
                        true,
                        path,
                        &line_idx,
                        &f.body,
                        &BTreeMap::new(),
                        &mut held,
                        &BTreeSet::new(),
                        &mut analysis,
                        &mut seen,
                    );
                    for h in analysis.hazards {
                        report.findings.push(AstFinding {
                            severity: Severity::High,
                            kind: FindingKind::SyncPrimitiveHazard,
                            patterns: vec![h.pattern.to_string()],
                            language: Language::Python,
                            file: h.file,
                            line: h.line,
                            type_name: "<module>".to_string(),
                            method_name: Some(h.method),
                            caller_scope: None,
                            fields: h.fields,
                            summary: h.summary,
                            fix_hint: h.fix_hint,
                        });
                    }
                }
                _ => {}
            }
        }
    }
}

// ===========================================================================
// PART 3: TYPESCRIPT / JS PROTOCOL FSM (Unsettled Promise & Local FileHandle)
// ===========================================================================

fn ts_line_of(src: &str, byte_offset: u32) -> usize {
    let off = (byte_offset as usize).min(src.len());
    src[..off].bytes().filter(|&b| b == b'\n').count() + 1
}

fn ts_expr_mentions_any(
    expr: &Expression<'_>,
    targets: &[&str],
    cf_fp_refinement: bool,
) -> bool {
    match expr {
        Expression::Identifier(id) => targets.contains(&id.name.as_str()),
        Expression::CallExpression(c) => {
            ts_expr_mentions_any(&c.callee, targets, cf_fp_refinement)
                || c.arguments.iter().any(|a| {
                    a.as_expression()
                        .is_some_and(|e| ts_expr_mentions_any(e, targets, cf_fp_refinement))
                })
        }
        Expression::NewExpression(n) => {
            ts_expr_mentions_any(&n.callee, targets, cf_fp_refinement)
                || n.arguments.iter().any(|a| {
                    a.as_expression()
                        .is_some_and(|e| ts_expr_mentions_any(e, targets, cf_fp_refinement))
                })
        }
        Expression::ArrowFunctionExpression(af) => {
            ts_arrow_body_mentions_any(&af.body, targets, cf_fp_refinement)
        }
        Expression::FunctionExpression(f) => f
            .body
            .as_ref()
            .is_some_and(|b| ts_stmts_mention_any(&b.statements, targets, cf_fp_refinement)),
        Expression::AwaitExpression(a) => {
            ts_expr_mentions_any(&a.argument, targets, cf_fp_refinement)
        }
        Expression::UnaryExpression(u) => {
            ts_expr_mentions_any(&u.argument, targets, cf_fp_refinement)
        }
        Expression::BinaryExpression(b) => {
            ts_expr_mentions_any(&b.left, targets, cf_fp_refinement)
                || ts_expr_mentions_any(&b.right, targets, cf_fp_refinement)
        }
        Expression::LogicalExpression(l) => {
            ts_expr_mentions_any(&l.left, targets, cf_fp_refinement)
                || ts_expr_mentions_any(&l.right, targets, cf_fp_refinement)
        }
        Expression::ConditionalExpression(c) => {
            ts_expr_mentions_any(&c.test, targets, cf_fp_refinement)
                || ts_expr_mentions_any(&c.consequent, targets, cf_fp_refinement)
                || ts_expr_mentions_any(&c.alternate, targets, cf_fp_refinement)
        }
        Expression::ParenthesizedExpression(p) => {
            ts_expr_mentions_any(&p.expression, targets, cf_fp_refinement)
        }
        Expression::SequenceExpression(s) => s
            .expressions
            .iter()
            .any(|e| ts_expr_mentions_any(e, targets, cf_fp_refinement)),
        Expression::AssignmentExpression(a) => {
            ts_expr_mentions_any(&a.right, targets, cf_fp_refinement)
        }
        Expression::ObjectExpression(o) => o.properties.iter().any(|p| match p {
            oxc_ast::ast::ObjectPropertyKind::ObjectProperty(op) => {
                ts_expr_mentions_any(&op.value, targets, cf_fp_refinement)
            }
            oxc_ast::ast::ObjectPropertyKind::SpreadProperty(sp) => {
                ts_expr_mentions_any(&sp.argument, targets, cf_fp_refinement)
            }
            oxc_ast::ast::ObjectPropertyKind::MethodProperty(mp) => mp
                .value
                .body
                .as_ref()
                .is_some_and(|b| ts_stmts_mention_any(&b.statements, targets, cf_fp_refinement)),
        }),
        Expression::ArrayExpression(a) => a.elements.iter().any(|el| {
            el.as_expression()
                .is_some_and(|e| ts_expr_mentions_any(e, targets, cf_fp_refinement))
        }),
        Expression::StaticMemberExpression(m) => {
            ts_expr_mentions_any(&m.object, targets, cf_fp_refinement)
        }
        Expression::ComputedMemberExpression(m) => {
            ts_expr_mentions_any(&m.object, targets, cf_fp_refinement)
                || ts_expr_mentions_any(&m.expression, targets, cf_fp_refinement)
        }
        Expression::TSAsExpression(t) => {
            ts_expr_mentions_any(&t.expression, targets, cf_fp_refinement)
        }
        Expression::TSNonNullExpression(t) => {
            ts_expr_mentions_any(&t.expression, targets, cf_fp_refinement)
        }
        Expression::TSSatisfiesExpression(t) if cf_fp_refinement => {
            ts_expr_mentions_any(&t.expression, targets, cf_fp_refinement)
        }
        Expression::TSTypeAssertion(t) if cf_fp_refinement => {
            ts_expr_mentions_any(&t.expression, targets, cf_fp_refinement)
        }
        Expression::TSInstantiationExpression(t) if cf_fp_refinement => {
            ts_expr_mentions_any(&t.expression, targets, cf_fp_refinement)
        }
        Expression::ChainExpression(ch) if cf_fp_refinement => match &ch.expression {
            oxc_ast::ast::ChainElement::CallExpression(c) => {
                ts_expr_mentions_any(&c.callee, targets, cf_fp_refinement)
                    || c.arguments.iter().any(|a| {
                        a.as_expression()
                            .is_some_and(|e| ts_expr_mentions_any(e, targets, cf_fp_refinement))
                    })
            }
            oxc_ast::ast::ChainElement::StaticMemberExpression(m) => {
                ts_expr_mentions_any(&m.object, targets, cf_fp_refinement)
            }
            oxc_ast::ast::ChainElement::ComputedMemberExpression(m) => {
                ts_expr_mentions_any(&m.object, targets, cf_fp_refinement)
                    || ts_expr_mentions_any(&m.expression, targets, cf_fp_refinement)
            }
            oxc_ast::ast::ChainElement::TSNonNullExpression(t) => {
                ts_expr_mentions_any(&t.expression, targets, cf_fp_refinement)
            }
            _ => false,
        },
        _ => false,
    }
}

fn ts_arrow_body_mentions_any(
    body: &ArrowFunctionBody<'_>,
    targets: &[&str],
    cf_fp_refinement: bool,
) -> bool {
    match body {
        ArrowFunctionBody::FunctionBody(fb) => {
            ts_stmts_mention_any(&fb.statements, targets, cf_fp_refinement)
        }
        _ => body
            .as_expression()
            .is_some_and(|expr| ts_expr_mentions_any(expr, targets, cf_fp_refinement)),
    }
}

fn ts_stmts_mention_any(
    stmts: &[Statement<'_>],
    targets: &[&str],
    cf_fp_refinement: bool,
) -> bool {
    stmts.iter().any(|s| match s {
        Statement::ExpressionStatement(e) => {
            ts_expr_mentions_any(&e.expression, targets, cf_fp_refinement)
        }
        Statement::ReturnStatement(r) => r
            .argument
            .as_ref()
            .is_some_and(|e| ts_expr_mentions_any(e, targets, cf_fp_refinement)),
        Statement::BlockStatement(b) => ts_stmts_mention_any(&b.body, targets, cf_fp_refinement),
        Statement::IfStatement(i) => {
            ts_expr_mentions_any(&i.test, targets, cf_fp_refinement)
                || ts_stmts_mention_any(std::slice::from_ref(&i.consequent), targets, cf_fp_refinement)
                || i.alternate.as_ref().is_some_and(|a| {
                    ts_stmts_mention_any(std::slice::from_ref(a), targets, cf_fp_refinement)
                })
        }
        Statement::TryStatement(t) => {
            ts_stmts_mention_any(&t.block.body, targets, cf_fp_refinement)
                || t.handler
                    .as_ref()
                    .is_some_and(|h| ts_stmts_mention_any(&h.body.body, targets, cf_fp_refinement))
                || t.finalizer
                    .as_ref()
                    .is_some_and(|f| ts_stmts_mention_any(&f.body, targets, cf_fp_refinement))
        }
        Statement::VariableDeclaration(v) => v.declarations.iter().any(|d| {
            d.init
                .as_ref()
                .is_some_and(|e| ts_expr_mentions_any(e, targets, cf_fp_refinement))
        }),
        Statement::ForStatement(f) => {
            ts_stmts_mention_any(std::slice::from_ref(&f.body), targets, cf_fp_refinement)
        }
        Statement::WhileStatement(w) => {
            ts_stmts_mention_any(std::slice::from_ref(&w.body), targets, cf_fp_refinement)
        }
        Statement::SwitchStatement(sw) => sw
            .cases
            .iter()
            .any(|c| ts_stmts_mention_any(&c.consequent, targets, cf_fp_refinement)),
        _ => false,
    })
}

/// Checks if a `new Promise((p0, p1) => { stmts })` executor has an explicit early `return;`
/// path that exits WITHOUT settling (`p0(...)`/`p1(...)`) and WITHOUT passing `p0`/`p1` to a
/// callback/listener/timer before returning! 100% alpha-invariant (uses positional param names).
fn ts_promise_executor_has_unsettled_early_return(
    stmts: &[Statement<'_>],
    settlers: &[&str],
    settled_so_far: bool,
    cf_fp_refinement: bool,
) -> bool {
    let mut settled = settled_so_far;
    for s in stmts {
        match s {
            Statement::ReturnStatement(r) => {
                let settles_here = r
                    .argument
                    .as_ref()
                    .is_some_and(|e| ts_expr_mentions_any(e, settlers, cf_fp_refinement));
                if !settled && !settles_here {
                    return true;
                }
                return false;
            }
            Statement::ThrowStatement(_) => {
                // Synchronous throw inside `new Promise(...)` automatically rejects the Promise!
                return false;
            }
            Statement::BlockStatement(b) => {
                if ts_promise_executor_has_unsettled_early_return(
                    &b.body,
                    settlers,
                    settled,
                    cf_fp_refinement,
                ) {
                    return true;
                }
                if ts_stmts_mention_any(&b.body, settlers, cf_fp_refinement) {
                    settled = true;
                }
            }
            Statement::IfStatement(i) => {
                if ts_promise_executor_has_unsettled_early_return(
                    std::slice::from_ref(&i.consequent),
                    settlers,
                    settled,
                    cf_fp_refinement,
                ) {
                    return true;
                }
                if let Some(alt) = &i.alternate
                    && ts_promise_executor_has_unsettled_early_return(
                        std::slice::from_ref(alt),
                        settlers,
                        settled,
                        cf_fp_refinement,
                    )
                {
                    return true;
                }
            }
            Statement::TryStatement(t) => {
                if ts_promise_executor_has_unsettled_early_return(
                    &t.block.body,
                    settlers,
                    settled,
                    cf_fp_refinement,
                ) {
                    return true;
                }
                if let Some(h) = &t.handler
                    && ts_promise_executor_has_unsettled_early_return(
                        &h.body.body,
                        settlers,
                        settled,
                        cf_fp_refinement,
                    )
                {
                    return true;
                }
            }
            Statement::ExpressionStatement(e) => {
                if ts_expr_mentions_any(&e.expression, settlers, cf_fp_refinement) {
                    settled = true;
                }
            }
            Statement::VariableDeclaration(v)
                if v.declarations.iter().any(|d| {
                    d.init
                        .as_ref()
                        .is_some_and(|e| ts_expr_mentions_any(e, settlers, cf_fp_refinement))
                }) =>
            {
                settled = true;
            }
            _ => {}
        }
    }
    false
}

fn ts_extract_promise_settler_names<'a>(
    params: &'a oxc_ast::ast::FormalParameters<'a>,
) -> Vec<&'a str> {
    let mut names = Vec::new();
    for p in params.items.iter().take(2) {
        if let BindingPattern::BindingIdentifier(id) = &p.pattern {
            names.push(id.name.as_str());
        }
    }
    names
}

#[allow(clippy::too_many_arguments)]
fn ts_check_expr_unsettled_promise(
    expr: &Expression<'_>,
    owner: &str,
    method: &str,
    file: &str,
    src: &str,
    cf_fp_refinement: bool,
    analysis: &mut StructSyncAnalysis,
    seen: &mut BTreeSet<(String, String, String)>,
) {
    match expr {
        Expression::NewExpression(ne) => {
            if let Expression::Identifier(id) = &ne.callee
                && id.name.as_str() == "Promise"
                && let Some(arg0) = ne.arguments.first().and_then(|a| a.as_expression())
            {
                let (settlers, body_stmts, span_start) = match arg0 {
                    Expression::ArrowFunctionExpression(af) => match &af.body {
                        ArrowFunctionBody::FunctionBody(fb) => (
                            ts_extract_promise_settler_names(&af.params),
                            Some(fb.statements.as_slice()),
                            af.span.start,
                        ),
                        _ => (Vec::new(), None, af.span.start),
                    },
                    Expression::FunctionExpression(f) => (
                        ts_extract_promise_settler_names(&f.params),
                        f.body.as_ref().map(|b| b.statements.as_slice()),
                        f.span.start,
                    ),
                    _ => (Vec::new(), None, ne.span.start),
                };
                if !settlers.is_empty()
                    && let Some(bstmts) = body_stmts
                {
                    let line = ts_line_of(src, span_start);
                    analysis
                        .touching_methods
                        .entry(method.to_string())
                        .or_insert(line);
                    if ts_promise_executor_has_unsettled_early_return(
                        bstmts,
                        &settlers,
                        false,
                        cf_fp_refinement,
                    ) {
                        analysis
                            .unsettled_promise_methods
                            .entry(method.to_string())
                            .or_default()
                            .insert("Promise".to_string());
                        let dedup = (
                            "ts_unsettled_promise".to_string(),
                            method.to_string(),
                            "Promise".to_string(),
                        );
                        if seen.insert(dedup) {
                            analysis.hazards.push(SyncHazardRecord {
                                pattern: "ts_unsettled_promise",
                                file: file.to_string(),
                                line,
                                method: method.to_string(),
                                fields: vec!["Promise".to_string()],
                                summary: format!(
                                    "TypeScript `{owner}.{method}()` returns early inside `new Promise(...)` without settling it (forever-pending Promise deadlock)"
                                ),
                                fix_hint: "Call the resolve or reject callback before returning from every branch inside `new Promise(...)`.".to_string(),
                            });
                        }
                    }
                }
            }
            for a in &ne.arguments {
                if let Some(e) = a.as_expression() {
                    ts_check_expr_unsettled_promise(
                        e,
                        owner,
                        method,
                        file,
                        src,
                        cf_fp_refinement,
                        analysis,
                        seen,
                    );
                }
            }
        }
        Expression::CallExpression(c) => {
            ts_check_expr_unsettled_promise(
                &c.callee,
                owner,
                method,
                file,
                src,
                cf_fp_refinement,
                analysis,
                seen,
            );
            for a in &c.arguments {
                if let Some(e) = a.as_expression() {
                    ts_check_expr_unsettled_promise(
                        e,
                        owner,
                        method,
                        file,
                        src,
                        cf_fp_refinement,
                        analysis,
                        seen,
                    );
                }
            }
        }
        Expression::AwaitExpression(a) => {
            ts_check_expr_unsettled_promise(
                &a.argument,
                owner,
                method,
                file,
                src,
                cf_fp_refinement,
                analysis,
                seen,
            );
        }
        Expression::ParenthesizedExpression(p) => {
            ts_check_expr_unsettled_promise(
                &p.expression,
                owner,
                method,
                file,
                src,
                cf_fp_refinement,
                analysis,
                seen,
            );
        }
        Expression::AssignmentExpression(a) => {
            ts_check_expr_unsettled_promise(
                &a.right,
                owner,
                method,
                file,
                src,
                cf_fp_refinement,
                analysis,
                seen,
            );
        }
        Expression::ConditionalExpression(c) => {
            ts_check_expr_unsettled_promise(
                &c.consequent,
                owner,
                method,
                file,
                src,
                cf_fp_refinement,
                analysis,
                seen,
            );
            ts_check_expr_unsettled_promise(
                &c.alternate,
                owner,
                method,
                file,
                src,
                cf_fp_refinement,
                analysis,
                seen,
            );
        }
        _ => {}
    }
}

fn ts_is_fs_promises_open_call(expr: &Expression<'_>) -> bool {
    let inner = match expr {
        Expression::AwaitExpression(a) => &a.argument,
        other => other,
    };
    let Expression::CallExpression(c) = inner else {
        return false;
    };
    let Expression::StaticMemberExpression(m) = &c.callee else {
        return false;
    };
    if m.property.name.as_str() != "open" {
        return false;
    }
    match &m.object {
        Expression::Identifier(id) => matches!(id.name.as_str(), "fsPromises" | "fsp"),
        Expression::StaticMemberExpression(m2) => {
            m2.property.name.as_str() == "promises"
                && matches!(&m2.object, Expression::Identifier(id) if id.name.as_str() == "fs")
        }
        _ => false,
    }
}

fn ts_stmts_close_var_in_finally(stmts: &[Statement<'_>], var: &str) -> bool {
    fn stmts_call_close(stmts: &[Statement<'_>], var: &str) -> bool {
        stmts.iter().any(|s| match s {
            Statement::ExpressionStatement(e) => {
                let inner = match &e.expression {
                    Expression::AwaitExpression(a) => &a.argument,
                    other => other,
                };
                matches!(
                    inner,
                    Expression::CallExpression(c)
                        if matches!(
                            &c.callee,
                            Expression::StaticMemberExpression(m)
                                if m.property.name.as_str() == "close"
                                    && matches!(&m.object, Expression::Identifier(id) if id.name.as_str() == var)
                        )
                )
            }
            Statement::BlockStatement(b) => stmts_call_close(&b.body, var),
            Statement::IfStatement(i) => {
                stmts_call_close(std::slice::from_ref(&i.consequent), var)
                    || i.alternate
                        .as_ref()
                        .is_some_and(|a| stmts_call_close(std::slice::from_ref(a), var))
            }
            Statement::TryStatement(t) => {
                stmts_call_close(&t.block.body, var)
                    || t.finalizer
                        .as_ref()
                        .is_some_and(|f| stmts_call_close(&f.body, var))
            }
            _ => false,
        })
    }
    stmts.iter().any(|s| match s {
        Statement::TryStatement(t) => {
            t.finalizer
                .as_ref()
                .is_some_and(|f| stmts_call_close(&f.body, var))
                || ts_stmts_close_var_in_finally(&t.block.body, var)
        }
        Statement::BlockStatement(b) => ts_stmts_close_var_in_finally(&b.body, var),
        _ => false,
    })
}

fn ts_var_escapes_return_or_field(stmts: &[Statement<'_>], var: &str) -> bool {
    stmts.iter().any(|s| match s {
        Statement::ReturnStatement(r) => r
            .argument
            .as_ref()
            .is_some_and(|e| matches!(e, Expression::Identifier(id) if id.name.as_str() == var)),
        Statement::ExpressionStatement(e) => {
            matches!(
                &e.expression,
                Expression::AssignmentExpression(a)
                    if matches!(&a.right, Expression::Identifier(id) if id.name.as_str() == var)
            )
        }
        Statement::BlockStatement(b) => ts_var_escapes_return_or_field(&b.body, var),
        Statement::IfStatement(i) => {
            ts_var_escapes_return_or_field(std::slice::from_ref(&i.consequent), var)
                || i.alternate
                    .as_ref()
                    .is_some_and(|a| ts_var_escapes_return_or_field(std::slice::from_ref(a), var))
        }
        Statement::TryStatement(t) => ts_var_escapes_return_or_field(&t.block.body, var),
        _ => false,
    })
}

#[allow(clippy::too_many_arguments)]
fn walk_ts_stmts_protocols(
    stmts: &[Statement<'_>],
    owner: &str,
    method: &str,
    file: &str,
    src: &str,
    cf_fp_refinement: bool,
    analysis: &mut StructSyncAnalysis,
    seen: &mut BTreeSet<(String, String, String)>,
) {
    for (idx, s) in stmts.iter().enumerate() {
        match s {
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(init) = &d.init {
                        ts_check_expr_unsettled_promise(
                            init,
                            owner,
                            method,
                            file,
                            src,
                            cf_fp_refinement,
                            analysis,
                            seen,
                        );
                        if ts_is_fs_promises_open_call(init)
                            && let BindingPattern::BindingIdentifier(id) = &d.id
                        {
                            let var = id.name.as_str();
                            let rest = &stmts[idx + 1..];
                            let line = ts_line_of(src, d.span.start);
                            analysis
                                .touching_methods
                                .entry(method.to_string())
                                .or_insert(line);
                            if !ts_var_escapes_return_or_field(rest, var)
                                && !ts_stmts_close_var_in_finally(rest, var)
                            {
                                analysis
                                    .local_resource_leak_methods
                                    .entry(method.to_string())
                                    .or_default()
                                    .insert(var.to_string());
                                let dedup = (
                                    "ts_local_resource_leak".to_string(),
                                    method.to_string(),
                                    var.to_string(),
                                );
                                if seen.insert(dedup) {
                                    analysis.hazards.push(SyncHazardRecord {
                                        pattern: "ts_local_resource_leak",
                                        file: file.to_string(),
                                        line,
                                        method: method.to_string(),
                                        fields: vec![var.to_string()],
                                        summary: format!(
                                            "TypeScript `{owner}.{method}()` opens FileHandle `{var}` without closing it in a `finally` block"
                                        ),
                                        fix_hint: format!("Wrap usage of `{var}` in `try {{ ... }} finally {{ await {var}.close(); }}`."),
                                    });
                                }
                            }
                        }
                    }
                }
            }
            Statement::ReturnStatement(r) => {
                if let Some(arg) = &r.argument {
                    ts_check_expr_unsettled_promise(
                        arg,
                        owner,
                        method,
                        file,
                        src,
                        cf_fp_refinement,
                        analysis,
                        seen,
                    );
                }
            }
            Statement::ExpressionStatement(e) => {
                ts_check_expr_unsettled_promise(
                    &e.expression,
                    owner,
                    method,
                    file,
                    src,
                    cf_fp_refinement,
                    analysis,
                    seen,
                );
            }
            Statement::BlockStatement(b) => {
                walk_ts_stmts_protocols(
                    &b.body,
                    owner,
                    method,
                    file,
                    src,
                    cf_fp_refinement,
                    analysis,
                    seen,
                );
            }
            Statement::IfStatement(i) => {
                walk_ts_stmts_protocols(
                    std::slice::from_ref(&i.consequent),
                    owner,
                    method,
                    file,
                    src,
                    cf_fp_refinement,
                    analysis,
                    seen,
                );
                if let Some(alt) = &i.alternate {
                    walk_ts_stmts_protocols(
                        std::slice::from_ref(alt),
                        owner,
                        method,
                        file,
                        src,
                        cf_fp_refinement,
                        analysis,
                        seen,
                    );
                }
            }
            Statement::TryStatement(t) => {
                walk_ts_stmts_protocols(
                    &t.block.body,
                    owner,
                    method,
                    file,
                    src,
                    cf_fp_refinement,
                    analysis,
                    seen,
                );
                if let Some(h) = &t.handler {
                    walk_ts_stmts_protocols(
                        &h.body.body,
                        owner,
                        method,
                        file,
                        src,
                        cf_fp_refinement,
                        analysis,
                        seen,
                    );
                }
                if let Some(f) = &t.finalizer {
                    walk_ts_stmts_protocols(
                        &f.body,
                        owner,
                        method,
                        file,
                        src,
                        cf_fp_refinement,
                        analysis,
                        seen,
                    );
                }
            }
            Statement::ForStatement(f) => {
                walk_ts_stmts_protocols(
                    std::slice::from_ref(&f.body),
                    owner,
                    method,
                    file,
                    src,
                    cf_fp_refinement,
                    analysis,
                    seen,
                );
            }
            Statement::WhileStatement(w) => {
                walk_ts_stmts_protocols(
                    std::slice::from_ref(&w.body),
                    owner,
                    method,
                    file,
                    src,
                    cf_fp_refinement,
                    analysis,
                    seen,
                );
            }
            _ => {}
        }
    }
}

pub(crate) fn analyze_ts_class_protocol_with_options(
    cls: &Class<'_>,
    file: &str,
    src: &str,
    cf_fp_refinement: bool,
) -> StructSyncAnalysis {
    let cls_name = cls
        .id
        .as_ref()
        .map(|id| id.name.to_string())
        .unwrap_or_else(|| "AnonymousClass".to_string());
    let mut analysis = StructSyncAnalysis {
        type_name: cls_name.clone(),
        file: file.to_string(),
        line: ts_line_of(src, cls.span.start),
        ..StructSyncAnalysis::default()
    };
    let mut seen = BTreeSet::new();
    for elem in &cls.body.body {
        if let ClassElement::MethodDefinition(m) = elem
            && let Some(mname) = match &m.key {
                oxc_ast::ast::PropertyKey::StaticIdentifier(id) => Some(id.name.as_str()),
                oxc_ast::ast::PropertyKey::PrivateIdentifier(id) => Some(id.name.as_str()),
                _ => None,
            }
            && let Some(body) = &m.value.body
        {
            walk_ts_stmts_protocols(
                &body.statements,
                &cls_name,
                mname,
                file,
                src,
                cf_fp_refinement,
                &mut analysis,
                &mut seen,
            );
        }
    }
    analysis
}

pub(crate) fn analyze_ts_class_protocol(
    cls: &Class<'_>,
    file: &str,
    src: &str,
) -> StructSyncAnalysis {
    analyze_ts_class_protocol_with_options(cls, file, src, true)
}

pub(crate) fn analyze_ts_type_in_source(
    file: &str,
    src: &str,
    target_type: &str,
) -> Option<StructSyncAnalysis> {
    let alloc = Allocator::default();
    let st = SourceType::from_path(Path::new(file)).unwrap_or_else(|_| SourceType::ts());
    let parsed = Parser::new(&alloc, src, st).parse();
    for stmt in &parsed.program.body {
        match stmt {
            Statement::ClassDeclaration(c)
                if c.id.as_ref().is_some_and(|i| i.name.as_str() == target_type) =>
            {
                return Some(analyze_ts_class_protocol(c, file, src));
            }
            Statement::ExportDeclaration(ed) => {
                if let Declaration::ClassDeclaration(c) = &ed.declaration
                    && c.id.as_ref().is_some_and(|i| i.name.as_str() == target_type)
                {
                    return Some(analyze_ts_class_protocol(c, file, src));
                }
            }
            Statement::ExportDefaultDeclaration(ed) => {
                if let oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) =
                    &ed.declaration
                    && c.id.as_ref().is_some_and(|i| i.name.as_str() == target_type)
                {
                    return Some(analyze_ts_class_protocol(c, file, src));
                }
            }
            _ => {}
        }
    }
    None
}

pub fn scan_ts_protocol_fsms(files: &[(&str, &str)], report: &mut AstScanReport) {
    scan_ts_protocol_fsms_with_options(files, true, report);
}

pub fn scan_ts_protocol_fsms_with_options(
    files: &[(&str, &str)],
    cf_fp_refinement: bool,
    report: &mut AstScanReport,
) {
    let existing_matrices: BTreeSet<(String, String)> = report
        .matrices
        .iter()
        .map(|m| (normalize_rel_path(&m.file), m.type_name.clone()))
        .collect();

    for &(path, src) in files {
        let alloc = Allocator::default();
        let st = SourceType::from_path(Path::new(path)).unwrap_or_else(|_| SourceType::ts());
        let parsed = Parser::new(&alloc, src, st).parse();

        let scan_fn = |fname: &str, f: &Function<'_>, report: &mut AstScanReport| {
            let Some(body) = &f.body else { return };
            let mut analysis = StructSyncAnalysis {
                type_name: "<module>".to_string(),
                file: path.to_string(),
                line: ts_line_of(src, f.span.start),
                ..StructSyncAnalysis::default()
            };
            let mut seen = BTreeSet::new();
            walk_ts_stmts_protocols(
                &body.statements,
                "<module>",
                fname,
                path,
                src,
                cf_fp_refinement,
                &mut analysis,
                &mut seen,
            );
            for h in analysis.hazards {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::SyncPrimitiveHazard,
                    patterns: vec![h.pattern.to_string()],
                    language: Language::TypeScript,
                    file: h.file,
                    line: h.line,
                    type_name: "<module>".to_string(),
                    method_name: Some(h.method),
                    caller_scope: None,
                    fields: h.fields,
                    summary: h.summary,
                    fix_hint: h.fix_hint,
                });
            }
        };

        for stmt in &parsed.program.body {
            match stmt {
                Statement::ClassDeclaration(c) => {
                    let analysis =
                        analyze_ts_class_protocol_with_options(c, path, src, cf_fp_refinement);
                    emit_sync_analysis_to_report(
                        Language::TypeScript,
                        &analysis,
                        &existing_matrices,
                        report,
                    );
                }
                Statement::ExportDeclaration(ed) => match &ed.declaration {
                    Declaration::ClassDeclaration(c) => {
                        let analysis =
                            analyze_ts_class_protocol_with_options(c, path, src, cf_fp_refinement);
                        emit_sync_analysis_to_report(
                            Language::TypeScript,
                            &analysis,
                            &existing_matrices,
                            report,
                        );
                    }
                    Declaration::FunctionDeclaration(f) => {
                        let fname = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("fn");
                        scan_fn(fname, f, report);
                    }
                    _ => {}
                },
                Statement::ExportDefaultDeclaration(ed) => match &ed.declaration {
                    oxc_ast::ast::ExportDefaultDeclarationKind::ClassDeclaration(c) => {
                        let analysis =
                            analyze_ts_class_protocol_with_options(c, path, src, cf_fp_refinement);
                        emit_sync_analysis_to_report(
                            Language::TypeScript,
                            &analysis,
                            &existing_matrices,
                            report,
                        );
                    }
                    oxc_ast::ast::ExportDefaultDeclarationKind::FunctionDeclaration(f) => {
                        let fname = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("default");
                        scan_fn(fname, f, report);
                    }
                    _ => {}
                },
                Statement::FunctionDeclaration(f) => {
                    let fname = f.id.as_ref().map(|i| i.name.as_str()).unwrap_or("fn");
                    scan_fn(fname, f, report);
                }
                _ => {}
            }
        }
    }
}

// ===========================================================================
// PART 4: GO LOCAL RESOURCE & TRANSACTION LIFECYCLE PARITY
// ===========================================================================

#[derive(Debug, Clone)]
pub(crate) struct GoLocalResourceLeak {
    pub var_name: String,
    pub open_line: usize,
    pub cleanup_method: &'static str,
}

fn classify_go_local_resource_open(expr: &GoExpr) -> Option<&'static str> {
    let GoExpr::Call { callee, .. } = expr else {
        return None;
    };
    let GoExpr::Selector { base, field, .. } = callee.as_ref() else {
        return None;
    };
    let base_name = match base.as_ref() {
        GoExpr::Ident { name, .. } => name.as_str(),
        _ => "",
    };
    match (base_name, field.as_str()) {
        ("os", "Open" | "OpenFile" | "Create" | "CreateTemp") => Some("Close"),
        ("sql", "Open") => Some("Close"),
        ("time", "NewTicker") => Some("Stop"),
        (_, "Begin" | "BeginTx") => Some("Rollback"),
        _ => None,
    }
}

fn go_stmts_defer_or_call_method(stmts: &[GoStmt], var: &str, method: &str) -> bool {
    fn expr_matches(e: &GoExpr, var: &str, method: &str) -> bool {
        match e {
            GoExpr::Call { callee, args, .. } => {
                if let GoExpr::Selector { base, field, .. } = callee.as_ref()
                    && matches!(base.as_ref(), GoExpr::Ident { name, .. } if name == var)
                    && (field == method || (method == "Rollback" && field == "Commit"))
                {
                    return true;
                }
                if let GoExpr::FuncLit { body, .. } = callee.as_ref()
                    && go_stmts_defer_or_call_method(body, var, method)
                {
                    return true;
                }
                args.iter().any(|a| expr_matches(a, var, method))
            }
            _ => false,
        }
    }
    stmts.iter().any(|s| match s {
        GoStmt::Defer { call, .. } => expr_matches(call, var, method),
        GoStmt::Expr { expr, .. } => expr_matches(expr, var, method),
        GoStmt::ShortVarDecl { rhs, .. } | GoStmt::Assign { rhs, .. } => {
            rhs.iter().any(|e| expr_matches(e, var, method))
        }
        GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
            go_stmts_defer_or_call_method(stmts, var, method)
        }
        GoStmt::If {
            init,
            then_body,
            else_body,
            ..
        } => {
            init.as_deref()
                .is_some_and(|st| go_stmts_defer_or_call_method(std::slice::from_ref(st), var, method))
                || go_stmts_defer_or_call_method(then_body, var, method)
                || go_stmts_defer_or_call_method(else_body, var, method)
        }
        GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => cases
            .iter()
            .any(|c| go_stmts_defer_or_call_method(&c.body, var, method)),
        _ => false,
    })
}

fn go_local_res_escapes(stmts: &[GoStmt], var: &str) -> bool {
    fn expr_escapes(e: &GoExpr, var: &str) -> bool {
        match e {
            GoExpr::Ident { name, .. } => name == var,
            GoExpr::CompositeLit { fields, .. } => {
                fields.iter().any(|(_, v)| expr_escapes(v, var))
            }
            GoExpr::Call { callee, args, .. } => {
                // Passing `var` to an external helper (e.g. `io.Copy`, `defer close(var)`, etc.)
                // Only treat returning/storing or passing to goroutine as escaping ownership!
                if let GoExpr::FuncLit { body, .. } = callee.as_ref() {
                    return go_local_res_escapes(body, var);
                }
                let _ = args;
                false
            }
            _ => false,
        }
    }
    stmts.iter().any(|s| match s {
        GoStmt::Return { values, .. } => values.iter().any(|v| expr_escapes(v, var)),
        GoStmt::Assign { lhs, rhs, .. } => {
            lhs.iter()
                .any(|l| matches!(l, GoExpr::Selector { .. } | GoExpr::Index { .. }))
                && rhs.iter().any(|r| expr_escapes(r, var))
        }
        GoStmt::GoSpawn { .. } => true, // conservative when goroutines may own the handle
        GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
            go_local_res_escapes(stmts, var)
        }
        GoStmt::If {
            then_body,
            else_body,
            ..
        } => go_local_res_escapes(then_body, var) || go_local_res_escapes(else_body, var),
        GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => {
            cases.iter().any(|c| go_local_res_escapes(&c.body, var))
        }
        _ => false,
    })
}

fn go_is_err_not_nil_guard(stmt: &GoStmt, err_var: &str) -> bool {
    matches!(
        stmt,
        GoStmt::If {
            cond: GoExpr::Binary { op, left, right, .. },
            ..
        } if op == "!="
            && ((matches!(left.as_ref(), GoExpr::Ident { name, .. } if name == err_var)
                && matches!(right.as_ref(), GoExpr::Nil { .. }))
                || (matches!(right.as_ref(), GoExpr::Ident { name, .. } if name == err_var)
                    && matches!(left.as_ref(), GoExpr::Nil { .. })))
    )
}

pub(crate) fn analyze_go_func_local_resource_leaks(
    func: &GoFuncDecl,
) -> (bool, Vec<GoLocalResourceLeak>) {
    let mut saw_any = false;
    let mut leaks = Vec::new();
    let stmts = &func.body;
    for (idx, s) in stmts.iter().enumerate() {
        let GoStmt::ShortVarDecl { line, lhs, rhs } = s else {
            continue;
        };
        if rhs.len() != 1 || lhs.is_empty() {
            continue;
        }
        let Some(cleanup) = classify_go_local_resource_open(&rhs[0]) else {
            continue;
        };
        let var = &lhs[0];
        if var == "_" {
            continue;
        }
        saw_any = true;
        let err_var = lhs.get(1).map(String::as_str);
        // Skip the immediate `if err != nil { return err }` guard right after `f, err := os.Open(...)`
        let mut start_idx = idx + 1;
        if let Some(ev) = err_var
            && ev != "_"
            && let Some(next_st) = stmts.get(start_idx)
            && go_is_err_not_nil_guard(next_st, ev)
        {
            start_idx += 1;
        }
        let rest = &stmts[start_idx..];
        if go_local_res_escapes(rest, var) {
            continue;
        }
        // Check if `defer f.Close()` / `defer t.Stop()` / `defer tx.Rollback()` exists in `rest`
        let has_defer = rest.iter().any(|st| {
            matches!(st, GoStmt::Defer { .. })
                && go_stmts_defer_or_call_method(std::slice::from_ref(st), var, cleanup)
        });
        if has_defer {
            continue;
        }
        // Flag if `var` is NEVER closed/stopped/rolled-back OR has an early return before cleanup
        let ever_cleaned = go_stmts_defer_or_call_method(rest, var, cleanup);
        let has_early_return_before_clean = if !ever_cleaned {
            true
        } else {
            // Check if any `if { ... return }` appears before the cleanup call in `rest`
            let mut found_leak = false;
            for st in rest {
                if go_stmts_defer_or_call_method(std::slice::from_ref(st), var, cleanup) {
                    break;
                }
                if let GoStmt::If { then_body, .. } = st
                    && then_body.iter().any(|x| matches!(x, GoStmt::Return { .. }))
                    && !go_stmts_defer_or_call_method(then_body, var, cleanup)
                {
                    found_leak = true;
                    break;
                }
            }
            found_leak
        };
        if has_early_return_before_clean {
            leaks.push(GoLocalResourceLeak {
                var_name: var.clone(),
                open_line: *line,
                cleanup_method: cleanup,
            });
        }
    }
    (saw_any, leaks)
}

// ===========================================================================
// PART 4b: GO `sync.WaitGroup` LINEAR COUNTER PROTOCOL FSM (P3, Zero-Wordlist)
// ===========================================================================

#[derive(Debug, Clone)]
pub(crate) struct GoWaitGroupBug {
    pub pattern: &'static str,
    pub wg_var: String,
    pub line: usize,
    pub summary: String,
    pub fix_hint: String,
}

fn go_expr_is_wg_call(expr: &GoExpr, target_method: &str) -> Option<String> {
    let GoExpr::Call { callee, .. } = expr else {
        return None;
    };
    let GoExpr::Selector { base, field, .. } = callee.as_ref() else {
        return None;
    };
    if field != target_method {
        return None;
    }
    match base.as_ref() {
        GoExpr::Ident { name, .. } => Some(name.clone()),
        GoExpr::Selector {
            base: root,
            field: fld,
            ..
        } => {
            if let GoExpr::Ident { name: r, .. } = root.as_ref() {
                Some(format!("{r}.{fld}"))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn go_stmts_collect_wg_calls(stmts: &[GoStmt], target_method: &str, out: &mut Vec<(String, usize)>) {
    for s in stmts {
        match s {
            GoStmt::Expr { line, expr } => {
                if let Some(v) = go_expr_is_wg_call(expr, target_method) {
                    out.push((v, *line));
                }
            }
            GoStmt::Defer { line, call } => {
                if let Some(v) = go_expr_is_wg_call(call, target_method) {
                    out.push((v, *line));
                } else if let GoExpr::Call { callee, .. } = call
                    && let GoExpr::FuncLit { body, .. } = callee.as_ref()
                {
                    go_stmts_collect_wg_calls(body, target_method, out);
                }
            }
            GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
                go_stmts_collect_wg_calls(stmts, target_method, out);
            }
            GoStmt::If {
                then_body,
                else_body,
                ..
            } => {
                go_stmts_collect_wg_calls(then_body, target_method, out);
                go_stmts_collect_wg_calls(else_body, target_method, out);
            }
            GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => {
                for c in cases {
                    go_stmts_collect_wg_calls(&c.body, target_method, out);
                }
            }
            _ => {}
        }
    }
}

fn go_body_can_return_without_wg_done(stmts: &[GoStmt], wg_key: &str) -> bool {
    let mut deferred_done = false;
    let mut done_called = false;
    for s in stmts {
        match s {
            GoStmt::Defer { .. } => {
                let mut calls = Vec::new();
                go_stmts_collect_wg_calls(std::slice::from_ref(s), "Done", &mut calls);
                if calls.iter().any(|(v, _)| v == wg_key) {
                    deferred_done = true;
                }
            }
            GoStmt::Expr { expr, .. } => {
                if go_expr_is_wg_call(expr, "Done").as_deref() == Some(wg_key) {
                    done_called = true;
                }
            }
            GoStmt::Return { .. } => {
                if !deferred_done && !done_called {
                    return true;
                }
            }
            GoStmt::If {
                then_body,
                else_body,
                ..
            } if !deferred_done && !done_called => {
                let t_leak = then_body.iter().any(|x| matches!(x, GoStmt::Return { .. }))
                    && !{
                        let mut c = Vec::new();
                        go_stmts_collect_wg_calls(then_body, "Done", &mut c);
                        c.iter().any(|(v, _)| v == wg_key)
                    };
                let e_leak = else_body.iter().any(|x| matches!(x, GoStmt::Return { .. }))
                    && !{
                        let mut c = Vec::new();
                        go_stmts_collect_wg_calls(else_body, "Done", &mut c);
                        c.iter().any(|(v, _)| v == wg_key)
                    };
                if t_leak || e_leak {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Zero-wordlist Go `sync.WaitGroup` protocol analyzer:
/// 1. `go_waitgroup_add_in_goroutine`: `wg.Add(...)` invoked inside `go func() { ... }()`
///    where `wg` is also paired with `.Done()` / `.Wait()` (classic Go race/deadlock!).
/// 2. `go_waitgroup_missing_done`: `wg.Add(...)` followed by `go func() { ... }()` that calls
///    `wg.Done()` without `defer` and has an early `return` skipping `wg.Done()`.
pub(crate) fn analyze_go_func_waitgroup_bugs(func: &GoFuncDecl) -> (bool, Vec<GoWaitGroupBug>) {
    let mut saw_any = false;
    let mut bugs = Vec::new();
    let mut seen = BTreeSet::new();

    let mut wg_vars: BTreeSet<String> = BTreeSet::new();
    for s in &func.body {
        if let GoStmt::VarDecl { names, ty, .. } = s
            && ty.as_deref().is_some_and(|t| t.contains("WaitGroup"))
        {
            for n in names {
                wg_vars.insert(n.clone());
            }
        }
    }
    let mut done_calls = Vec::new();
    let mut wait_calls = Vec::new();
    go_stmts_collect_wg_calls(&func.body, "Done", &mut done_calls);
    go_stmts_collect_wg_calls(&func.body, "Wait", &mut wait_calls);
    for (v, _) in done_calls.iter().chain(wait_calls.iter()) {
        wg_vars.insert(v.clone());
    }

    fn walk_spawns(
        stmts: &[GoStmt],
        wg_vars: &mut BTreeSet<String>,
        saw_any: &mut bool,
        bugs: &mut Vec<GoWaitGroupBug>,
        seen: &mut BTreeSet<(&'static str, String, usize)>,
    ) {
        let mut added_before: BTreeSet<String> = BTreeSet::new();
        for s in stmts {
            match s {
                GoStmt::Expr { expr, .. } => {
                    if let Some(v) = go_expr_is_wg_call(expr, "Add") {
                        added_before.insert(v);
                    }
                }
                GoStmt::GoSpawn { call, .. } => {
                    if let GoExpr::Call { callee, .. } = call
                        && let GoExpr::FuncLit { body, .. } = callee.as_ref()
                    {
                        let mut inner_adds = Vec::new();
                        let mut inner_dones = Vec::new();
                        go_stmts_collect_wg_calls(body, "Add", &mut inner_adds);
                        go_stmts_collect_wg_calls(body, "Done", &mut inner_dones);
                        for (v, _) in &inner_dones {
                            wg_vars.insert(v.clone());
                            *saw_any = true;
                        }
                        for (v, line) in &inner_adds {
                            if wg_vars.contains(v) {
                                *saw_any = true;
                                if seen.insert(("go_waitgroup_add_in_goroutine", v.clone(), *line)) {
                                    bugs.push(GoWaitGroupBug {
                                        pattern: "go_waitgroup_add_in_goroutine",
                                        wg_var: v.clone(),
                                        line: *line,
                                        summary: format!(
                                            "calls `{v}.Add(...)` inside spawned `go func()` (races with `{v}.Wait()`)"
                                        ),
                                        fix_hint: format!(
                                            "Move `{v}.Add(...)` immediately BEFORE the `go func()` statement."
                                        ),
                                    });
                                }
                            }
                        }
                        for (v, line) in &inner_dones {
                            if added_before.contains(v)
                                && go_body_can_return_without_wg_done(body, v)
                                && seen.insert(("go_waitgroup_missing_done", v.clone(), *line))
                            {
                                bugs.push(GoWaitGroupBug {
                                    pattern: "go_waitgroup_missing_done",
                                    wg_var: v.clone(),
                                    line: *line,
                                    summary: format!(
                                        "goroutine can return early without calling `{v}.Done()` (causes `{v}.Wait()` deadlock)"
                                    ),
                                    fix_hint: format!(
                                        "Use `defer {v}.Done()` at the top of the spawned goroutine."
                                    ),
                                });
                            }
                        }
                    }
                }
                GoStmt::Block { stmts, .. } | GoStmt::For { body: stmts, .. } => {
                    walk_spawns(stmts, wg_vars, saw_any, bugs, seen);
                }
                GoStmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    walk_spawns(then_body, wg_vars, saw_any, bugs, seen);
                    walk_spawns(else_body, wg_vars, saw_any, bugs, seen);
                }
                GoStmt::Switch { cases, .. } | GoStmt::Select { cases, .. } => {
                    for c in cases {
                        walk_spawns(&c.body, wg_vars, saw_any, bugs, seen);
                    }
                }
                _ => {}
            }
        }
    }

    walk_spawns(&func.body, &mut wg_vars, &mut saw_any, &mut bugs, &mut seen);
    (saw_any, bugs)
}
