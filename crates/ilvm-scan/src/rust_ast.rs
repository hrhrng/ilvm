use std::collections::{BTreeMap, BTreeSet};

use syn::spanned::Spanned;
use syn::visit::{self, Visit};
use syn::{
    Attribute, Block, Expr, ExprAssign, ExprMethodCall, ExprTry, Fields, ImplItem, Item, ItemImpl,
    Stmt, Type,
};

use crate::model::{
    AstFinding, AstScanReport, AstStateField, FindingKind, Language, MethodFieldSummary, Severity,
    TypeStateMatrix, is_constructor_name, is_dto_or_config_name, is_teardown_method_name,
};

struct RustStructInfo {
    line: usize,
    suppressed_clippy_bools: bool,
    fields: BTreeMap<String, (String, &'static str)>,
}

/// Pure, zero-I/O Rust AST + intra-procedural CFG analyzer powered by `syn`.
pub fn scan_rust_file(file: &str, src: &str, report: &mut AstScanReport) {
    report.files_scanned += 1;
    report.rust_files += 1;

    let parsed = match syn::parse_file(src) {
        Ok(f) => f,
        Err(err) => {
            report
                .parse_errors
                .push(format!("{file}: rust parse error: {err}"));
            return;
        }
    };

    let mut structs: BTreeMap<String, RustStructInfo> = BTreeMap::new();
    let mut impls: Vec<&ItemImpl> = Vec::new();
    collect_prod_items(&parsed.items, &mut structs, &mut impls);

    // Per-struct analysis state
    let mut field_tracks: BTreeMap<String, BTreeMap<String, AstStateField>> = BTreeMap::new();
    let mut method_tracks: BTreeMap<String, Vec<MethodFieldSummary>> = BTreeMap::new();
    let mut has_drop_map: BTreeMap<String, bool> = BTreeMap::new();
    let mut is_future_driver: BTreeMap<String, bool> = BTreeMap::new();

    for (sname, sinfo) in &structs {
        let mut fmap = BTreeMap::new();
        for (fname, (fty, fkind)) in &sinfo.fields {
            fmap.insert(
                fname.clone(),
                AstStateField {
                    name: fname.clone(),
                    ty: fty.clone(),
                    kind: (*fkind).to_string(),
                    populated_in: BTreeSet::new(),
                    cleared_in: BTreeSet::new(),
                    read_in: BTreeSet::new(),
                },
            );
        }
        field_tracks.insert(sname.clone(), fmap);
        method_tracks.insert(sname.clone(), Vec::new());
    }

    // Walk every impl block and bind exact method -> struct field reads/writes/CFG hazards
    for item_impl in &impls {
        let Some(struct_name) = extract_impl_type_name(&item_impl.self_ty) else {
            continue;
        };
        let trait_name = item_impl
            .trait_
            .as_ref()
            .and_then(|(_, path, _)| path.segments.last().map(|s| s.ident.to_string()));
        let is_drop_impl = trait_name.as_deref() == Some("Drop");
        let is_future_impl = trait_name.as_deref() == Some("Future");

        if is_drop_impl {
            has_drop_map.insert(struct_name.clone(), true);
        }
        if is_future_impl {
            is_future_driver.insert(struct_name.clone(), true);
        }

        let known_fields: BTreeMap<String, &'static str> = structs
            .get(&struct_name)
            .map(|s| {
                s.fields
                    .iter()
                    .map(|(k, (_, kind))| (k.clone(), *kind))
                    .collect()
            })
            .unwrap_or_default();

        for impl_item in &item_impl.items {
            let ImplItem::Fn(method) = impl_item else {
                continue;
            };
            if has_cfg_test(&method.attrs) {
                continue;
            }
            let mname = method.sig.ident.to_string();
            let mline = method.sig.ident.span().start().line;
            let is_async = method.sig.asyncness.is_some();
            let is_ctor = is_constructor_name(&mname);
            let is_teardown = is_drop_impl || is_teardown_method_name(&mname);

            let mut cfg = MethodCfgAnalysis::new(&known_fields);
            cfg.analyze_block(&method.block);

            // Update struct-level matrices if this struct was indexed
            if let Some(fmap) = field_tracks.get_mut(&struct_name) {
                for f in &cfg.populates {
                    if let Some(sf) = fmap.get_mut(f)
                        && !is_ctor
                    {
                        sf.populated_in.insert(mname.clone());
                    }
                }
                for f in &cfg.clears {
                    if let Some(sf) = fmap.get_mut(f) {
                        sf.cleared_in.insert(mname.clone());
                    }
                }
                for f in &cfg.reads {
                    if let Some(sf) = fmap.get_mut(f) {
                        sf.read_in.insert(mname.clone());
                    }
                }
                if let Some(mlist) = method_tracks.get_mut(&struct_name) {
                    mlist.push(MethodFieldSummary {
                        method_name: mname.clone(),
                        line: mline,
                        is_async,
                        is_constructor: is_ctor,
                        is_teardown,
                        reads: cfg.reads.clone(),
                        populates: cfg.populates.clone(),
                        clears: cfg.clears.clone(),
                        await_points: cfg.await_points,
                        early_exits: cfg.early_exits,
                    });
                }
            }

            // Emit Pass C: Early-return `?` state tear findings
            if !cfg.early_return_torn_fields.is_empty() && !is_ctor {
                let fields: Vec<String> = cfg.early_return_torn_fields.iter().cloned().collect();
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::EarlyReturnStateTear,
                    language: Language::Rust,
                    file: file.to_string(),
                    line: cfg.first_tear_line.unwrap_or(mline),
                    type_name: struct_name.clone(),
                    method_name: Some(mname.clone()),
                    fields: fields.clone(),
                    summary: format!(
                        "`{}::{}` mutates [{}] before an unguarded `?` early return without rollback/cleanup",
                        struct_name,
                        mname,
                        fields.join(", ")
                    ),
                    fix_hint: "Use an RAII guard, `.inspect_err(...)` cleanup, or defer state mutation until after fallible `?` calls succeed.".to_string(),
                });
            }

            // Pass C2: Future::poll unguarded `?` while sibling branches perform close/terminate
            if is_future_impl
                && mname == "poll"
                && cfg.has_close_or_terminate_call
                && let Some((try_line, call_name)) = cfg.unguarded_driver_try.clone()
            {
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::EarlyReturnStateTear,
                    language: Language::Rust,
                    file: file.to_string(),
                    line: try_line,
                    type_name: struct_name.clone(),
                    method_name: Some(mname.clone()),
                    fields: vec![call_name.clone()],
                    summary: format!(
                        "`Future::poll` on `{struct_name}` returns early via `{call_name}(...)?` without closing/cleaning connection state on error"
                    ),
                    fix_hint: "Attach `.inspect_err(|_| { ...close/cleanup... })?` before propagating the error out of `poll`.".to_string(),
                });
            }

            // Emit Pass D: Intra-procedural async `.await` cancel-safety CFG findings
            if is_async && !cfg.await_cancel_torn_fields.is_empty() {
                let fields: Vec<String> = cfg.await_cancel_torn_fields.iter().cloned().collect();
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::AsyncAwaitCancelUnsafe,
                    language: Language::Rust,
                    file: file.to_string(),
                    line: cfg.first_await_hazard_line.unwrap_or(mline),
                    type_name: struct_name.clone(),
                    method_name: Some(mname.clone()),
                    fields: fields.clone(),
                    summary: format!(
                        "async `{}::{}` mutates [{}] before `.await` and clears/finalizes after `.await` — dropping the Future at `.await` leaves torn/leaked state",
                        struct_name,
                        mname,
                        fields.join(", ")
                    ),
                    fix_hint: "Guard the pre-`.await` mutation with a `Drop` guard (RAII) or split into explicit persisted checkpoints (Begin -> Effect -> Commit).".to_string(),
                });
            }

            // Pass D2: Async spawn/acquire before `.await`, published/registered only after `.await`
            if is_async && !cfg.async_unhanded_resources.is_empty() {
                let vars: Vec<String> = cfg.async_unhanded_resources.iter().cloned().collect();
                report.findings.push(AstFinding {
                    severity: Severity::High,
                    kind: FindingKind::AsyncAwaitCancelUnsafe,
                    language: Language::Rust,
                    file: file.to_string(),
                    line: cfg.first_await_hazard_line.unwrap_or(mline),
                    type_name: struct_name.clone(),
                    method_name: Some(mname.clone()),
                    fields: vars.clone(),
                    summary: format!(
                        "async `{}::{}` spawns/acquires [{}] before `.await` and registers/publishes after `.await` — cancelling at `.await` can orphan the live resource",
                        struct_name,
                        mname,
                        vars.join(", ")
                    ),
                    fix_hint: "Encode explicit startup handoff state (e.g., `StartupHandoff::Abandoned` on `Drop`) or register an abort guard before `.await`.".to_string(),
                });
            }
        }
    }

    // Build per-struct matrices and emit Pass A (Implicit Multi-Flag FSM) & Pass B (Asymmetric Cleanup)
    for (sname, sinfo) in &structs {
        let Some(fmap) = field_tracks.get(sname) else {
            continue;
        };
        let methods = method_tracks.get(sname).cloned().unwrap_or_default();
        let has_drop = *has_drop_map.get(sname).unwrap_or(&false);
        let has_teardown = has_drop || methods.iter().any(|m| m.is_teardown);

        let relevant_fields: Vec<AstStateField> = fmap
            .values()
            .filter(|sf| {
                if sf.kind == "option" || sf.kind == "collection" || sf.kind == "handle" {
                    sf.is_mutated() || (sf.kind == "handle" && *is_future_driver.get(sname).unwrap_or(&false))
                } else {
                    sf.is_mutated() || is_lifecycle_bool_name(&sf.name)
                }
            })
            .cloned()
            .collect();

        let mutated_fields: Vec<&AstStateField> =
            relevant_fields.iter().filter(|f| f.is_mutated()).collect();

        if mutated_fields.len() >= 2
            || (sinfo.suppressed_clippy_bools && !mutated_fields.is_empty() && relevant_fields.len() >= 2)
        {
            let bits = mutated_fields.len().max(relevant_fields.len()).min(30) as u32;
            let combo_states = 1u64 << bits;
            let field_names: Vec<String> = relevant_fields
                .iter()
                .map(|f| format!("{}:{}", f.name, f.kind))
                .collect();

            report.findings.push(AstFinding {
                severity: Severity::High,
                kind: FindingKind::ImplicitMultiFlagStateMachine,
                language: Language::Rust,
                file: file.to_string(),
                line: sinfo.line,
                type_name: sname.clone(),
                method_name: None,
                fields: field_names.clone(),
                summary: format!(
                    "struct `{sname}` encodes ~{combo_states} implicit states across {} mutated fields{} [{}]",
                    mutated_fields.len(),
                    if sinfo.suppressed_clippy_bools {
                        " (with #[allow(clippy::struct_excessive_bools)])"
                    } else {
                        ""
                    },
                    field_names.join(", ")
                ),
                fix_hint: format!(
                    "Consolidate coupled flags/handles into an explicit enum FSM (run `ilvm fsm-scan --scaffold {sname}` for a starter `.ilvm` spec)."
                ),
            });

            report.matrices.push(TypeStateMatrix {
                file: file.to_string(),
                line: sinfo.line,
                language: Language::Rust,
                type_name: sname.clone(),
                suppressed_clippy_bools: sinfo.suppressed_clippy_bools,
                has_teardown_method: has_teardown,
                state_fields: relevant_fields.clone(),
                methods: methods.clone(),
                combo_states,
            });
        }

        // Pass B: Asymmetric Init/Teardown Cleanup
        // Look at resource/collection/option/bool fields populated in active methods vs cleared in teardown methods
        let teardown_methods: Vec<&MethodFieldSummary> =
            methods.iter().filter(|m| m.is_teardown).collect();
        if !teardown_methods.is_empty() {
            let mut cleared_in_teardown: BTreeSet<String> = BTreeSet::new();
            for tm in &teardown_methods {
                cleared_in_teardown.extend(tm.clears.iter().cloned());
            }
            let populated_resources: Vec<String> = relevant_fields
                .iter()
                .filter(|f| {
                    matches!(f.kind.as_str(), "option" | "collection" | "handle")
                        && !f.populated_in.is_empty()
                })
                .map(|f| f.name.clone())
                .collect();

            if !populated_resources.is_empty() && !cleared_in_teardown.is_empty() {
                let uncleaned: Vec<String> = populated_resources
                    .into_iter()
                    .filter(|name| !cleared_in_teardown.contains(name))
                    .collect();
                if !uncleaned.is_empty() {
                    let td_names: Vec<&str> = teardown_methods
                        .iter()
                        .map(|m| m.method_name.as_str())
                        .collect();
                    report.findings.push(AstFinding {
                        severity: Severity::High,
                        kind: FindingKind::AsymmetricCleanup,
                        language: Language::Rust,
                        file: file.to_string(),
                        line: sinfo.line,
                        type_name: sname.clone(),
                        method_name: Some(td_names.join(",")),
                        fields: uncleaned.clone(),
                        summary: format!(
                            "struct `{sname}` teardown [{}] clears some fields but never releases populated resource(s) [{}]",
                            td_names.join(", "),
                            uncleaned.join(", ")
                        ),
                        fix_hint: "Clear/take/drain every populated handle or tracking map in Drop/cleanup paths to prevent resource leaks.".to_string(),
                    });
                }
            }
        }
    }
}

fn collect_prod_items<'a>(
    items: &'a [Item],
    structs: &mut BTreeMap<String, RustStructInfo>,
    impls: &mut Vec<&'a ItemImpl>,
) {
    for item in items {
        match item {
            Item::Mod(m) => {
                if has_cfg_test(&m.attrs) {
                    continue;
                }
                if let Some((_, sub_items)) = &m.content {
                    collect_prod_items(sub_items, structs, impls);
                }
            }
            Item::Struct(s) => {
                if has_cfg_test(&s.attrs) {
                    continue;
                }
                let name = s.ident.to_string();
                if is_dto_or_config_name(&name) {
                    continue;
                }
                if let Fields::Named(named) = &s.fields {
                    let mut fields = BTreeMap::new();
                    for f in &named.named {
                        if let Some(ident) = &f.ident {
                            let fname = ident.to_string();
                            let fty = compact_type(&f.ty);
                            if let Some(kind) = classify_rust_field(&fname, &fty) {
                                fields.insert(fname, (fty, kind));
                            }
                        }
                    }
                    if !fields.is_empty() {
                        structs.insert(
                            name,
                            RustStructInfo {
                                line: s.ident.span().start().line,
                                suppressed_clippy_bools: has_clippy_excessive_bools(&s.attrs),
                                fields,
                            },
                        );
                    }
                }
            }
            Item::Impl(imp) => {
                if has_cfg_test(&imp.attrs) {
                    continue;
                }
                impls.push(imp);
            }
            _ => {}
        }
    }
}

fn has_cfg_test(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        if !a.path().is_ident("cfg") {
            return false;
        }
        let s = tokens_compact(&a.meta);
        s.contains("test") && !s.contains("not(test)")
    })
}

fn has_clippy_excessive_bools(attrs: &[Attribute]) -> bool {
    attrs
        .iter()
        .any(|a| tokens_compact(&a.meta).contains("struct_excessive_bools"))
}

fn tokens_compact<T: QuoteLikeDisplay>(val: &T) -> String {
    val.to_compact_string()
}

trait QuoteLikeDisplay {
    fn to_compact_string(&self) -> String;
}

impl QuoteLikeDisplay for syn::Meta {
    fn to_compact_string(&self) -> String {
        match self {
            syn::Meta::Path(p) => path_to_string(p),
            syn::Meta::List(ml) => format!("{}({})", path_to_string(&ml.path), ml.tokens),
            syn::Meta::NameValue(nv) => path_to_string(&nv.path),
        }
    }
}

fn path_to_string(p: &syn::Path) -> String {
    p.segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn compact_type(ty: &Type) -> String {
    match ty {
        Type::Path(tp) => {
            let mut segs = Vec::new();
            for s in &tp.path.segments {
                let mut part = s.ident.to_string();
                if let syn::PathArguments::AngleBracketed(ab) = &s.arguments {
                    let args: Vec<String> = ab
                        .args
                        .iter()
                        .filter_map(|a| match a {
                            syn::GenericArgument::Type(inner) => Some(compact_type(inner)),
                            _ => None,
                        })
                        .collect();
                    if !args.is_empty() {
                        part.push('<');
                        part.push_str(&args.join(", "));
                        part.push('>');
                    }
                }
                segs.push(part);
            }
            segs.join("::")
        }
        Type::Reference(r) => format!("&{}", compact_type(&r.elem)),
        Type::TraitObject(_) => "dyn".to_string(),
        _ => "Other".to_string(),
    }
}

fn extract_impl_type_name(ty: &Type) -> Option<String> {
    if let Type::Path(tp) = ty {
        tp.path.segments.last().map(|s| s.ident.to_string())
    } else {
        None
    }
}

fn classify_rust_field(name: &str, ty: &str) -> Option<&'static str> {
    const STATIC_ATTRS: &[&str] = &[
        "is_dir",
        "is_file",
        "is_symlink",
        "is_read_only",
        "is_readonly",
        "is_root_device",
        "is_ephemeral",
        "is_executable",
        "is_hidden",
        "is_chunked",
        "is_websocket_upgrade",
    ];
    if STATIC_ATTRS.contains(&name) {
        return None;
    }
    if ty == "bool" {
        return Some("bool");
    }
    if ty.contains("AtomicBool") {
        return Some("atomic_bool");
    }
    if ty.contains("OnceLock") || ty.contains("OnceCell") {
        return Some("once_lock");
    }
    if ty.contains("HashMap")
        || ty.contains("FxHashMap")
        || ty.contains("BTreeMap")
        || ty.contains("HashSet")
        || ty.contains("BTreeSet")
        || ty.contains("DashMap")
    {
        return Some("collection");
    }
    if ty.starts_with("Option<") && ty.ends_with('>') {
        let inner = &ty["Option<".len()..ty.len() - 1];
        if !matches!(
            inner,
            "String" | "u8" | "u16" | "u32" | "u64" | "usize" | "i32" | "i64" | "f64" | "bool"
        ) {
            return Some("option");
        }
    }
    if ty.contains("JoinHandle")
        || ty.contains("AbortHandle")
        || ty.contains("UdpSender")
        || ty.contains("Child")
        || ty.contains("Timer")
    {
        return Some("handle");
    }
    None
}

fn is_lifecycle_bool_name(name: &str) -> bool {
    const HINTS: &[&str] = &[
        "is_",
        "has_",
        "in_flight",
        "pending",
        "active",
        "draining",
        "drained",
        "closed",
        "closing",
        "stopped",
        "stopping",
        "started",
        "starting",
        "migrating",
        "fenced",
        "paused",
        "dirty",
        "flushed",
        "ready",
        "sealed",
        "attached",
        "detached",
        "committed",
        "aborted",
        "cancelled",
        "canceled",
        "shutdown",
        "terminating",
        "alive",
        "initialized",
        "mounted",
        "evicted",
        "failed",
        "finalized",
    ];
    HINTS.iter().any(|h| name.contains(h))
}

struct MethodCfgAnalysis<'a> {
    known_fields: &'a BTreeMap<String, &'static str>,
    reads: BTreeSet<String>,
    populates: BTreeSet<String>,
    clears: BTreeSet<String>,
    await_points: usize,
    early_exits: usize,

    // Intra-procedural CFG tracking
    currently_mutated: BTreeSet<String>,
    mutated_before_await: BTreeSet<String>,
    early_return_torn_fields: BTreeSet<String>,
    first_tear_line: Option<usize>,
    await_cancel_torn_fields: BTreeSet<String>,
    first_await_hazard_line: Option<usize>,

    // Spawn/acquire -> await -> publish/register tracking (catches codex#64833 style bugs)
    spawned_before_await: BTreeSet<String>,
    async_unhanded_resources: BTreeSet<String>,
    seen_await: bool,

    // Future::poll driver `?` tracking (catches quinn#2857 style bugs)
    has_close_or_terminate_call: bool,
    unguarded_driver_try: Option<(usize, String)>,
}

impl<'a> MethodCfgAnalysis<'a> {
    fn new(known_fields: &'a BTreeMap<String, &'static str>) -> Self {
        Self {
            known_fields,
            reads: BTreeSet::new(),
            populates: BTreeSet::new(),
            clears: BTreeSet::new(),
            await_points: 0,
            early_exits: 0,
            currently_mutated: BTreeSet::new(),
            mutated_before_await: BTreeSet::new(),
            early_return_torn_fields: BTreeSet::new(),
            first_tear_line: None,
            await_cancel_torn_fields: BTreeSet::new(),
            first_await_hazard_line: None,
            spawned_before_await: BTreeSet::new(),
            async_unhanded_resources: BTreeSet::new(),
            seen_await: false,
            has_close_or_terminate_call: false,
            unguarded_driver_try: None,
        }
    }

    fn analyze_block(&mut self, block: &Block) {
        for stmt in &block.stmts {
            self.analyze_stmt(stmt);
        }
    }

    fn analyze_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Local(local) => {
                if let Some(init) = &local.init {
                    // Check if binding spawns/creates a live resource before an `.await`
                    if let Some(var_name) = extract_pat_ident(&local.pat)
                        && expr_looks_like_resource_spawn(&init.expr)
                    {
                        self.spawned_before_await.insert(var_name);
                    }
                    self.analyze_expr(&init.expr);
                    if let Some((_, diverge)) = &init.diverge {
                        self.analyze_expr(diverge);
                    }
                }
            }
            Stmt::Expr(expr, _) => {
                self.analyze_expr(expr);
            }
            _ => {}
        }
    }

    fn analyze_expr(&mut self, expr: &Expr) {
        // Walk sub-expressions in execution order via a dedicated visitor
        let mut v = StmtOrderVisitor { cfg: self };
        v.visit_expr(expr);
    }

    fn record_populate(&mut self, field: &str) {
        if self.known_fields.contains_key(field) {
            self.populates.insert(field.to_string());
            self.currently_mutated.insert(field.to_string());
        }
    }

    fn record_clear(&mut self, field: &str, line: usize) {
        if self.known_fields.contains_key(field) {
            self.clears.insert(field.to_string());
            self.currently_mutated.remove(field);
            // If this field was populated BEFORE an `.await` and is cleared AFTER that `.await`,
            // dropping the future at `.await` skips this cleanup!
            if self.mutated_before_await.contains(field) {
                self.await_cancel_torn_fields.insert(field.to_string());
                if self.first_await_hazard_line.is_none() {
                    self.first_await_hazard_line = Some(line);
                }
            }
        }
    }

    fn record_read(&mut self, field: &str) {
        if self.known_fields.contains_key(field) {
            self.reads.insert(field.to_string());
        }
    }

    fn on_await_point(&mut self, line: usize) {
        self.await_points += 1;
        self.seen_await = true;
        if !self.currently_mutated.is_empty() {
            for f in &self.currently_mutated {
                self.mutated_before_await.insert(f.clone());
            }
            if self.first_await_hazard_line.is_none() {
                self.first_await_hazard_line = Some(line);
            }
        }
    }

    fn on_try_expr(&mut self, try_expr: &ExprTry) {
        self.early_exits += 1;
        let line = try_expr.question_token.span().start().line;
        let guarded_by_err_handler = expr_has_err_cleanup_chain(&try_expr.expr);

        if !guarded_by_err_handler && !self.currently_mutated.is_empty() {
            for f in &self.currently_mutated {
                self.early_return_torn_fields.insert(f.clone());
            }
            if self.first_tear_line.is_none() {
                self.first_tear_line = Some(line);
            }
        }

        if !guarded_by_err_handler
            && self.unguarded_driver_try.is_none()
            && let Some(call_name) = extract_driver_call_name(&try_expr.expr)
        {
            self.unguarded_driver_try = Some((line, call_name));
        }
    }
}

struct StmtOrderVisitor<'a, 'b> {
    cfg: &'a mut MethodCfgAnalysis<'b>,
}

impl<'ast> Visit<'ast> for StmtOrderVisitor<'_, '_> {
    fn visit_expr_assign(&mut self, node: &'ast ExprAssign) {
        // Evaluate RHS first (execution order in Rust)
        self.visit_expr(&node.right);

        if let Some(field) = extract_self_field(&node.left) {
            if expr_is_clear_value(&node.right) {
                self.cfg
                    .record_clear(&field, node.left.span().start().line);
            } else {
                self.cfg.record_populate(&field);
            }
        } else {
            self.visit_expr(&node.left);
        }
    }

    fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
        let mname = node.method.to_string();
        let line = node.method.span().start().line;

        if matches!(
            mname.as_str(),
            "terminate" | "close" | "implicit_close" | "abort" | "shutdown" | "abandon_start"
        ) {
            self.cfg.has_close_or_terminate_call = true;
        }

        // Check post-await handoff/publish of a spawned resource (codex#64833 pattern)
        if self.cfg.seen_await
            && (mname.starts_with("publish")
                || mname.starts_with("register")
                || mname == "insert"
                || mname == "set"
                || mname == "mark_managed")
        {
            for arg in &node.args {
                for ident in collect_expr_idents(arg) {
                    if self.cfg.spawned_before_await.contains(&ident) {
                        self.cfg.async_unhanded_resources.insert(ident);
                        if self.cfg.first_await_hazard_line.is_none() {
                            self.cfg.first_await_hazard_line = Some(line);
                        }
                    }
                }
            }
        }

        // Check `self.<field>.<mutating_method>(...)` (also works through `.lock().unwrap()`)
        if let Some(field) = extract_self_field_through_lock(&node.receiver) {
            match mname.as_str() {
                "take" | "remove" | "clear" | "drain" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_clear(&field, line);
                    return;
                }
                "insert" | "replace" | "get_or_insert" | "get_or_insert_with" | "push"
                | "push_back" | "set" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    self.cfg.record_populate(&field);
                    return;
                }
                "store" | "swap" => {
                    for arg in &node.args {
                        self.visit_expr(arg);
                    }
                    let is_false = node.args.first().is_some_and(expr_is_clear_value);
                    if is_false {
                        self.cfg.record_clear(&field, line);
                    } else {
                        self.cfg.record_populate(&field);
                    }
                    return;
                }
                _ => {
                    self.cfg.record_read(&field);
                }
            }
        }

        visit::visit_expr_method_call(self, node);
    }

    fn visit_expr_field(&mut self, node: &'ast syn::ExprField) {
        if let Some(field) = extract_self_field(&Expr::Field(node.clone())) {
            self.cfg.record_read(&field);
        }
        visit::visit_expr_field(self, node);
    }

    fn visit_expr_await(&mut self, node: &'ast syn::ExprAwait) {
        self.visit_expr(&node.base);
        self.cfg
            .on_await_point(node.await_token.span().start().line);
    }

    fn visit_expr_try(&mut self, node: &'ast ExprTry) {
        self.visit_expr(&node.expr);
        self.cfg.on_try_expr(node);
    }

    fn visit_expr_return(&mut self, node: &'ast syn::ExprReturn) {
        self.cfg.early_exits += 1;
        visit::visit_expr_return(self, node);
    }

    fn visit_expr_closure(&mut self, _node: &'ast syn::ExprClosure) {
        // Do not attribute inner closure awaits/returns to the outer method CFG
    }
}

fn extract_self_field(expr: &Expr) -> Option<String> {
    let Expr::Field(ef) = expr else {
        return None;
    };
    let syn::Member::Named(ident) = &ef.member else {
        return None;
    };
    if is_self_expr(&ef.base) {
        Some(ident.to_string())
    } else {
        None
    }
}

fn extract_self_field_through_lock(expr: &Expr) -> Option<String> {
    if let Some(f) = extract_self_field(expr) {
        return Some(f);
    }
    // Handle `self.<field>.lock().unwrap()` or `self.<field>.lock().await`
    if let Expr::MethodCall(mc) = expr {
        let m = mc.method.to_string();
        if matches!(m.as_str(), "lock" | "unwrap" | "expect" | "as_mut" | "borrow_mut") {
            return extract_self_field_through_lock(&mc.receiver);
        }
    }
    if let Expr::Await(aw) = expr {
        return extract_self_field_through_lock(&aw.base);
    }
    None
}

fn is_self_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Path(p) => p.path.is_ident("self"),
        Expr::Paren(p) => is_self_expr(&p.expr),
        _ => false,
    }
}

fn expr_is_clear_value(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(lit) => matches!(lit.lit, syn::Lit::Bool(ref b) if !b.value),
        Expr::Path(p) => p
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "None"),
        Expr::Paren(p) => expr_is_clear_value(&p.expr),
        _ => false,
    }
}

fn expr_has_err_cleanup_chain(expr: &Expr) -> bool {
    match expr {
        Expr::MethodCall(mc) => {
            let m = mc.method.to_string();
            if matches!(m.as_str(), "inspect_err" | "map_err" | "or_else") {
                return true;
            }
            expr_has_err_cleanup_chain(&mc.receiver)
        }
        Expr::Await(aw) => expr_has_err_cleanup_chain(&aw.base),
        Expr::Paren(p) => expr_has_err_cleanup_chain(&p.expr),
        _ => false,
    }
}

fn extract_driver_call_name(expr: &Expr) -> Option<String> {
    if let Expr::MethodCall(mc) = expr {
        let m = mc.method.to_string();
        if m.starts_with("drive_") || m.starts_with("poll_") || m.starts_with("flush_") {
            return Some(m);
        }
    }
    None
}

fn extract_pat_ident(pat: &syn::Pat) -> Option<String> {
    match pat {
        syn::Pat::Ident(pi) => Some(pi.ident.to_string()),
        syn::Pat::Type(pt) => extract_pat_ident(&pt.pat),
        _ => None,
    }
}

fn expr_looks_like_resource_spawn(expr: &Expr) -> bool {
    let mut found = false;
    struct SpawnFinder<'a>(&'a mut bool);
    impl<'ast> Visit<'ast> for SpawnFinder<'_> {
        fn visit_expr_call(&mut self, node: &'ast syn::ExprCall) {
            if let Expr::Path(p) = &*node.func
                && let Some(seg) = p.path.segments.last()
            {
                let name = seg.ident.to_string();
                if name.contains("spawn")
                    || name.contains("start_process")
                    || name.contains("open_session")
                {
                    *self.0 = true;
                }
            }
            visit::visit_expr_call(self, node);
        }
        fn visit_expr_method_call(&mut self, node: &'ast ExprMethodCall) {
            let name = node.method.to_string();
            if name == "spawn"
                || name.starts_with("spawn_")
                || name.starts_with("open_session")
                || name.starts_with("start_process")
            {
                *self.0 = true;
            }
            visit::visit_expr_method_call(self, node);
        }
    }
    SpawnFinder(&mut found).visit_expr(expr);
    found
}

fn collect_expr_idents(expr: &Expr) -> Vec<String> {
    let mut out = Vec::new();
    struct IdentCollector<'a>(&'a mut Vec<String>);
    impl<'ast> Visit<'ast> for IdentCollector<'_> {
        fn visit_expr_path(&mut self, node: &'ast syn::ExprPath) {
            if let Some(id) = node.path.get_ident() {
                self.0.push(id.to_string());
            }
        }
    }
    IdentCollector(&mut out).visit_expr(expr);
    out
}
