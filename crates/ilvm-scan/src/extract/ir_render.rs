use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::model::Language;
use super::annotations::escape_ilvm_str;
use super::assertions::cond_has_external_param;
use super::util::*;
use super::{AbsCond, AbsStmt, ExtractedField, ExtractedFieldDomain, ExtractedFsm};

// ---------------------------------------------------------------------------
// Normalization & Valid `.ilvm` Code Renderer
// ---------------------------------------------------------------------------

pub(super) fn retain_used_ext_params(
    stmts: &[AbsStmt],
    params: Vec<(String, String)>,
) -> Vec<(String, String)> {
    let mut used = BTreeSet::new();
    collect_used_ext_params_stmts(stmts, &mut used);
    params
        .into_iter()
        .filter(|(name, _)| used.contains(name))
        .collect()
}

pub(super) fn collect_used_ext_params_stmts(stmts: &[AbsStmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_used_ext_params_cond(cond, out);
                collect_used_ext_params_stmts(then_body, out);
                collect_used_ext_params_stmts(else_body, out);
            }
            AbsStmt::IoCheckpoint {
                on_error,
                on_cancel,
                ..
            } => {
                collect_used_ext_params_stmts(on_error, out);
                collect_used_ext_params_stmts(on_cancel, out);
            }
            _ => {}
        }
    }
}

pub(super) fn collect_used_ext_params_cond(cond: &AbsCond, out: &mut BTreeSet<String>) {
    match cond {
        AbsCond::ExternalParam { param_name, .. } => {
            out.insert(param_name.clone());
        }
        AbsCond::Not(inner) => collect_used_ext_params_cond(inner, out),
        AbsCond::And(l, r) | AbsCond::Or(l, r) => {
            collect_used_ext_params_cond(l, out);
            collect_used_ext_params_cond(r, out);
        }
        _ => {}
    }
}

pub(super) fn classify_rust_field_kind(base_ty: &str) -> Option<&'static str> {
    match base_ty {
        "bool" => Some("bool"),
        "AtomicBool" => Some("atomic_bool"),
        "Option" => Some("option"),
        "JoinHandle" | "AbortHandle" | "Child" | "OwnedFd" | "RawFd" | "Waker" => Some("handle"),
        "OnceLock" | "OnceCell" => Some("once_lock"),
        "HashMap" | "BTreeMap" | "HashSet" | "BTreeSet" | "VecDeque" | "DashMap" | "IndexMap" => {
            Some("collection")
        }
        _ => None,
    }
}

pub(super) fn cond_uses_state_field(cond: &AbsCond) -> bool {
    match cond {
        AbsCond::FieldBool { .. }
        | AbsCond::FieldEnumEq { .. }
        | AbsCond::FieldEnumNe { .. }
        | AbsCond::FieldCmp { .. } => true,
        AbsCond::Not(inner) => cond_uses_state_field(inner),
        AbsCond::And(l, r) | AbsCond::Or(l, r) => {
            cond_uses_state_field(l) || cond_uses_state_field(r)
        }
        AbsCond::ExternalParam { .. } => false,
    }
}

pub(super) fn has_return_stmt(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => has_return_stmt(then_body) || has_return_stmt(else_body),
        _ => false,
    })
}

/// Keep an `if` branch when either arm mutates state/performs I/O, OR when it short-circuits
/// via `return` (trailing dead returns with no following statements are pruned later by
/// `prune_noop_stmts`).
pub(super) fn branch_is_meaningful(_cond: &AbsCond, then_body: &[AbsStmt], else_body: &[AbsStmt]) -> bool {
    has_effect_or_assign(then_body)
        || has_effect_or_assign(else_body)
        || has_return_stmt(then_body)
        || has_return_stmt(else_body)
}

pub(super) fn collect_referenced_fields_stmts(stmts: &[AbsStmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, .. } => {
                out.insert(ilvm_field.clone());
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_referenced_fields_cond(cond, out);
                collect_referenced_fields_stmts(then_body, out);
                collect_referenced_fields_stmts(else_body, out);
            }
            AbsStmt::IoCheckpoint {
                on_error,
                on_cancel,
                ..
            } => {
                collect_referenced_fields_stmts(on_error, out);
                collect_referenced_fields_stmts(on_cancel, out);
            }
            _ => {}
        }
    }
}

pub(super) fn collect_referenced_fields_cond(cond: &AbsCond, out: &mut BTreeSet<String>) {
    match cond {
        AbsCond::FieldBool { ilvm_field, .. }
        | AbsCond::FieldEnumEq { ilvm_field, .. }
        | AbsCond::FieldEnumNe { ilvm_field, .. } => {
            out.insert(ilvm_field.clone());
        }
        AbsCond::FieldCmp { left, right, .. } => {
            out.insert(left.clone());
            out.insert(right.clone());
        }
        AbsCond::Not(inner) => collect_referenced_fields_cond(inner, out),
        AbsCond::And(l, r) | AbsCond::Or(l, r) => {
            collect_referenced_fields_cond(l, out);
            collect_referenced_fields_cond(r, out);
        }
        AbsCond::ExternalParam { .. } => {}
    }
}

/// Pure structural sink-teardown fallback (zero identifier wordlists):
/// a method is a teardown when it clears >= 1 resource field (`= false`) and never populates any resource (`= true`).
pub(super) fn is_structural_teardown_body(stmts: &[AbsStmt], fields: &[ExtractedField]) -> bool {
    let res_names: BTreeSet<&str> = fields
        .iter()
        .filter(|f| f.is_resource)
        .map(|f| f.ilvm_name.as_str())
        .collect();
    if res_names.is_empty() {
        return false;
    }
    let mut clears_res = false;
    let mut pops_res = false;
    scan_res_polarity(stmts, &res_names, false, &mut clears_res, &mut pops_res);
    clears_res && !pops_res
}

pub(super) fn scan_res_polarity(
    stmts: &[AbsStmt],
    res_names: &BTreeSet<&str>,
    under_external_guard: bool,
    clears_res: &mut bool,
    pops_res: &mut bool,
) {
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } if res_names.contains(ilvm_field.as_str()) => {
                if expr == "false" && !under_external_guard {
                    *clears_res = true;
                } else if expr == "true" {
                    *pops_res = true;
                }
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let next_ext = under_external_guard || cond_has_external_param(cond);
                scan_res_polarity(then_body, res_names, next_ext, clears_res, pops_res);
                scan_res_polarity(else_body, res_names, next_ext, clears_res, pops_res);
            }
            _ => {}
        }
    }
}

pub(super) fn has_effect_or_assign(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::Assign { .. } | AbsStmt::IoCheckpoint { .. } => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => has_effect_or_assign(then_body) || has_effect_or_assign(else_body),
        AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => false,
    })
}

pub(super) fn has_field_assign(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::Assign { .. } => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => has_field_assign(then_body) || has_field_assign(else_body),
        AbsStmt::IoCheckpoint {
            on_error,
            on_cancel,
            ..
        } => has_field_assign(on_error) || has_field_assign(on_cancel),
        AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => false,
    })
}

pub(super) fn contains_checkpoint_matching(stmts: &[AbsStmt], sync_only: bool) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::IoCheckpoint { reason, .. } => reason.starts_with("sync_") == sync_only,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => {
            contains_checkpoint_matching(then_body, sync_only)
                || contains_checkpoint_matching(else_body, sync_only)
        }
        _ => false,
    })
}

pub(super) fn contains_checkpoint(stmts: &[AbsStmt]) -> bool {
    stmts.iter().any(|s| match s {
        AbsStmt::IoCheckpoint { .. } => true,
        AbsStmt::If {
            then_body,
            else_body,
            ..
        } => contains_checkpoint(then_body) || contains_checkpoint(else_body),
        _ => false,
    })
}

pub(super) fn prune_noop_stmts(stmts: Vec<AbsStmt>) -> Vec<AbsStmt> {
    let mut out = Vec::new();
    for s in stmts {
        match s {
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let t = prune_noop_stmts(then_body);
                let e = prune_noop_stmts(else_body);
                if t.is_empty() && e.is_empty() {
                    continue;
                }
                out.push(AbsStmt::If {
                    cond,
                    then_body: t,
                    else_body: e,
                });
            }
            AbsStmt::IoCheckpoint {
                line,
                reason,
                on_error,
                on_cancel,
            } => {
                out.push(AbsStmt::IoCheckpoint {
                    line,
                    reason,
                    on_error: prune_noop_stmts(on_error),
                    on_cancel: prune_noop_stmts(on_cancel),
                });
            }
            AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => {
                out.push(s);
                break; // statements after unconditional return are dead
            }
            other => out.push(other),
        }
    }
    // Prune trailing pure-return external-cond branches that guard zero subsequent statements.
    while let Some(AbsStmt::If {
        cond,
        then_body,
        else_body,
    }) = out.last()
    {
        if !cond_uses_state_field(cond)
            && !has_effect_or_assign(then_body)
            && !has_effect_or_assign(else_body)
        {
            out.pop();
        } else {
            break;
        }
    }
    out
}

/// Ensure every `If` branch containing an `IoCheckpoint` does NOT leave a subsequent `IoCheckpoint`
/// in the trailing sibling slice (preventing `lower_seq` from lowering the same tail label twice).
pub(super) fn linearize_branch_checkpoints(stmts: &[AbsStmt]) -> Vec<AbsStmt> {
    let mut out = Vec::new();
    for (i, s) in stmts.iter().enumerate() {
        match s {
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let tail = &stmts[i + 1..];
                if (contains_checkpoint(then_body) || contains_checkpoint(else_body))
                    && contains_checkpoint(tail)
                {
                    // Inline tail into both non-returning branches so each branch gets unique labels on render
                    let mut tb = then_body.clone();
                    if !ends_with_abs_return(&tb) {
                        tb.extend_from_slice(tail);
                    }
                    let mut eb = else_body.clone();
                    if !ends_with_abs_return(&eb) {
                        eb.extend_from_slice(tail);
                    }
                    out.push(AbsStmt::If {
                        cond: cond.clone(),
                        then_body: linearize_branch_checkpoints(&tb),
                        else_body: linearize_branch_checkpoints(&eb),
                    });
                    return out;
                }
                out.push(AbsStmt::If {
                    cond: cond.clone(),
                    then_body: linearize_branch_checkpoints(then_body),
                    else_body: linearize_branch_checkpoints(else_body),
                });
            }
            other => out.push(other.clone()),
        }
    }
    out
}

pub(super) fn ends_with_abs_return(stmts: &[AbsStmt]) -> bool {
    matches!(stmts.last(), Some(AbsStmt::ReturnOk | AbsStmt::ReturnErr(_)))
}

/// Find fields that are acquired (`= true`) before an `IoCheckpoint` and ALWAYS released (`= false`)
/// on the normal `Ok` completion path of every flow that touches them (paired acquire-release).
/// Leaving such a field `true` at `Idle` indicates an error/cancel state tear.
pub(super) fn find_paired_transient_fields(fsm: &ExtractedFsm) -> Vec<String> {
    let mut paired = Vec::new();
    for fld in &fsm.fields {
        if fld.source_name.starts_with("<sync:") {
            continue;
        }
        if !matches!(
            fld.domain,
            ExtractedFieldDomain::Bool
                | ExtractedFieldDomain::Presence
                | ExtractedFieldDomain::Occupancy
        ) || fld.init_expr != "false"
        {
            continue;
        }
        let mut saw_paired_around_io = false;
        let mut any_ok_leaves_true = false;
        for flow in &fsm.flows {
            let mut last_val_on_ok: Option<&str> = None;
            let mut set_before_io = false;
            let mut cleared_after_io = false;
            let mut seen_io = false;
            scan_ok_path_field_lifecycle(
                &flow.body,
                &fld.ilvm_name,
                &mut seen_io,
                &mut set_before_io,
                &mut cleared_after_io,
                &mut last_val_on_ok,
            );
            if set_before_io && cleared_after_io {
                saw_paired_around_io = true;
            }
            if last_val_on_ok == Some("true") {
                any_ok_leaves_true = true;
            }
        }
        if saw_paired_around_io && !any_ok_leaves_true {
            paired.push(fld.ilvm_name.clone());
        }
    }
    paired
}

pub(super) fn scan_ok_path_field_lifecycle<'a>(
    stmts: &'a [AbsStmt],
    field: &str,
    seen_io: &mut bool,
    set_before_io: &mut bool,
    cleared_after_io: &mut bool,
    last_val: &mut Option<&'a str>,
) {
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } if ilvm_field == field => {
                if !*seen_io && expr == "true" {
                    *set_before_io = true;
                }
                if *seen_io && expr == "false" {
                    *cleared_after_io = true;
                }
                *last_val = Some(expr.as_str());
            }
            AbsStmt::IoCheckpoint { .. } => {
                *seen_io = true;
            }
            AbsStmt::If {
                then_body,
                else_body,
                ..
            } => {
                let mut then_seen_io = *seen_io;
                let mut then_set = *set_before_io;
                let mut then_cleared = false;
                let mut then_last = *last_val;
                scan_ok_path_field_lifecycle(
                    then_body,
                    field,
                    &mut then_seen_io,
                    &mut then_set,
                    &mut then_cleared,
                    &mut then_last,
                );
                let mut else_seen_io = *seen_io;
                let mut else_set = *set_before_io;
                let mut else_cleared = false;
                let mut else_last = *last_val;
                scan_ok_path_field_lifecycle(
                    else_body,
                    field,
                    &mut else_seen_io,
                    &mut else_set,
                    &mut else_cleared,
                    &mut else_last,
                );
                *seen_io = then_seen_io || else_seen_io;
                *set_before_io = then_set || else_set;
                if then_cleared && else_cleared {
                    *cleared_after_io = true;
                }
                if then_last == Some("true") || else_last == Some("true") {
                    *last_val = Some("true");
                } else if then_last == Some("false") && else_last == Some("false") {
                    *last_val = Some("false");
                } else if then_last.is_some() && else_body.is_empty() && *last_val == Some("true")
                {
                    *last_val = Some("true");
                } else if let Some(v) = then_last.or(else_last) {
                    *last_val = Some(v);
                }
            }
            _ => {}
        }
    }
}

pub(crate) fn render_extracted_ilvm(fsm: &ExtractedFsm) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Auto-extracted by `ilvm fsm-extract` from {}:{} ({}, {})",
        fsm.file,
        fsm.line,
        fsm.type_name,
        fsm.language.as_str()
    );
    let _ = writeln!(
        out,
        "// Control-plane abstraction of pure & impure code (zero TLA+/JVM required)."
    );
    let _ = writeln!(out, "module {} version 1\n", fsm.module_name);

    // 1. Enums
    for (ename, variants) in &fsm.enums {
        let _ = writeln!(out, "type {ename} = enum {{ {} }}", variants.join(", "));
    }
    if !fsm.enums.is_empty() {
        out.push('\n');
    }

    // 2. State schema
    let state_ident = sanitize_pascal_ident(&fsm.type_name, "S");
    let _ = writeln!(out, "state {state_ident} {{");
    for fld in &fsm.fields {
        let ty = match &fld.domain {
            ExtractedFieldDomain::Bool
            | ExtractedFieldDomain::Presence
            | ExtractedFieldDomain::Occupancy => "bool",
            ExtractedFieldDomain::Enum { enum_name, .. } => enum_name.as_str(),
        };
        let ghost_prefix = if fld.source_name.starts_with("<sync:") {
            "ghost "
        } else {
            ""
        };
        let guarded_prefix = fld
            .guarded_by
            .as_deref()
            .map(|lk| format!("guarded_by({lk}) "))
            .unwrap_or_default();
        let _ = writeln!(
            out,
            "  {ghost_prefix}{guarded_prefix}{}: {} = {}, // src: {}",
            fld.ilvm_name, ty, fld.init_expr, fld.source_name
        );
    }
    let has_rust_lifetime_end = fsm.language == Language::Rust
        && fsm
            .flows
            .iter()
            .any(|f| f.is_drop || f.consumes_self_terminally);
    if fsm.has_teardown {
        let _ = writeln!(out, "  ghost torn_down: bool = false,");
    }
    if has_rust_lifetime_end {
        let _ = writeln!(out, "  ghost dropped: bool = false,");
    }
    let _ = writeln!(out, "}}\n");

    // 3. Effects
    let any_io = fsm
        .flows
        .iter()
        .any(|f| contains_checkpoint_matching(&f.body, false));
    let any_sync = fsm
        .flows
        .iter()
        .any(|f| contains_checkpoint_matching(&f.body, true));
    let _ = writeln!(out, "effects {{");
    if any_io {
        let _ = writeln!(out, "  mutating io_step() -> ();");
    }
    if any_sync {
        let _ = writeln!(out, "  mutating sync_step() -> ();");
    }
    let _ = writeln!(out, "}}\n");

    // 4. Auto-synthesized Safety Invariants & Formal Cancel-Recovery Liveness
    if fsm.has_teardown {
        let res_fields: Vec<&ExtractedField> = fsm.fields.iter().filter(|f| f.is_resource).collect();
        if !res_fields.is_empty() {
            let checks: Vec<String> = res_fields
                .iter()
                .map(|f| format!("!{}", f.ilvm_name))
                .collect();
            let _ = writeln!(
                out,
                "invariant INV_TEARDOWN_CLEAN \"Teardown must release all tracked handles and collections\" {{"
            );
            let _ = writeln!(out, "  torn_down => ({})", checks.join(" && "));
            let _ = writeln!(out, "}}\n");
        }
    }

    for paired_field in find_paired_transient_fields(fsm) {
        let is_adopted_single_flight = fsm.adopted_fields.contains(&paired_field)
            && !fsm.overwritten_presence_fields.contains(&paired_field);
        if is_adopted_single_flight {
            // Single-flight handle adopted via `get_or_insert` / `get_or_insert_with` across
            // `.await`: NEVER skip verification — prove exact Streett Strong-Fairness recovery
            // (`has_x ~> !has_x`), which fails immediately if any guard or early exit breaks
            // adoption/drain!
            let live_id = format!(
                "LIVE_CANCEL_RECOVERY_{}",
                paired_field.to_ascii_uppercase()
            );
            let _ = writeln!(
                out,
                "eventually strong_fair {live_id} \"Adopted single-flight handle `{paired_field}` must drain back to None under strong fairness after cancel\" {{"
            );
            let _ = writeln!(out, "  {paired_field} ~> !{paired_field}");
            let _ = writeln!(out, "}}\n");
        } else {
            let inv_id = format!(
                "INV_CANCEL_SAFE_{}",
                paired_field.to_ascii_uppercase()
            );
            let _ = writeln!(
                out,
                "invariant {inv_id} \"In-flight transient state `{paired_field}` must not remain torn after error/cancel\" {{"
            );
            let _ = writeln!(out, "  !{paired_field}");
            let _ = writeln!(out, "}}\n");
        }
    }

    // 4b. User-declared (`@ilvm-invariant` / `--invariant`) and sound mined (`assert!` / `debug_assert!`) invariants
    for inv in &fsm.user_invariants {
        let desc = escape_ilvm_str(&inv.description);
        let _ = writeln!(out, "invariant {} \"{desc}\" {{", inv.id);
        let _ = writeln!(out, "  {}", inv.expr);
        let _ = writeln!(out, "}}\n");
    }

    // 4c. User-declared (`@ilvm-eventually`) temporal liveness properties (never skipped; checked via WF/SF Streett)
    for lv in &fsm.user_liveness {
        let desc = escape_ilvm_str(&lv.description);
        let _ = writeln!(out, "eventually {} {} \"{desc}\" {{", lv.fairness, lv.id);
        if let Some(trig) = &lv.trigger {
            let _ = writeln!(out, "  {trig} ~> {}", lv.goal);
        } else {
            let _ = writeln!(out, "  {}", lv.goal);
        }
        let _ = writeln!(out, "}}\n");
    }

    // 5. Flows
    // Formal Product Decomposition (100% orthogonal sync verification):
    // `sync_check_*` flows only touch `<sync:*>` ghost fields and are guarded to run at the
    // canonical initial business state (`biz_init_pred`), while regular business flows run when
    // all `<sync:*>` fields remain quiescent (`sync_quiescent_pred`). This guarantees ZERO
    // state-space multiplication and ZERO perturbation to business-state `LIVELOCK_TRAP`,
    // `TERMINAL_RESURRECTION`, `DEADLOCK`, or `FAULT_BROKEN_INVARIANT` checks!
    let has_sync_check_flows = fsm
        .flows
        .iter()
        .any(|f| f.ilvm_name.starts_with("sync_check_"));
    let sync_quiescent_pred: String = if has_sync_check_flows {
        fsm.fields
            .iter()
            .filter(|f| f.source_name.starts_with("<sync:") && f.guarded_by.is_none())
            .map(|f| format!("!{}", f.ilvm_name))
            .collect::<Vec<_>>()
            .join(" && ")
    } else {
        String::new()
    };
    let biz_init_pred: String = if has_sync_check_flows {
        let mut parts: Vec<String> = Vec::new();
        if fsm.has_teardown {
            parts.push("!torn_down".to_string());
        }
        for f in &fsm.fields {
            if f.source_name.starts_with("<sync:") {
                continue;
            }
            match &f.domain {
                ExtractedFieldDomain::Bool
                | ExtractedFieldDomain::Presence
                | ExtractedFieldDomain::Occupancy => {
                    if f.init_expr == "true" {
                        parts.push(f.ilvm_name.clone());
                    } else {
                        parts.push(format!("!{}", f.ilvm_name));
                    }
                }
                ExtractedFieldDomain::Enum { .. } => {
                    parts.push(format!("{} == {}", f.ilvm_name, f.init_expr));
                }
            }
        }
        parts.join(" && ")
    } else {
        String::new()
    };

    let mut cp_counter = 0usize;
    for flow in &fsm.flows {
        let params_str: Vec<String> = flow
            .ext_params
            .iter()
            .map(|(p, _)| format!("{p}: bool"))
            .collect();
        let _ = writeln!(
            out,
            "// src: {}() at line {}{}",
            flow.source_name,
            flow.line,
            if flow.is_async { " [async]" } else { "" }
        );
        let is_sync_check = flow.ilvm_name.starts_with("sync_check_");
        let mut req_parts: Vec<String> = Vec::new();
        if has_rust_lifetime_end {
            req_parts.push("!dropped".to_string());
        }
        if is_sync_check {
            if !biz_init_pred.is_empty() {
                req_parts.push(biz_init_pred.clone());
            }
        } else if !sync_quiescent_pred.is_empty() {
            req_parts.push(sync_quiescent_pred.clone());
        }
        let req_clause = if req_parts.is_empty() {
            String::new()
        } else {
            format!(" requires {}", req_parts.join(" && "))
        };
        let ends_rust_lifetime =
            has_rust_lifetime_end && (flow.is_drop || flow.consumes_self_terminally);
        let _ = writeln!(
            out,
            "flow {}({}){req_clause} {{",
            flow.ilvm_name,
            params_str.join(", ")
        );
        let normalized = linearize_branch_checkpoints(&flow.body);
        let mut mutated_so_far = false;
        // Guarded idempotent teardown (`if !closed { ... }` / `if self._cm is not None: ...`
        // with empty `else`): mark `torn_down = true;` on the active teardown branch rather than
        // unconditionally on the skipped no-op branch.
        let guarded_idempotent_teardown = flow.is_teardown
            && !ends_rust_lifetime
            && matches!(
                normalized.as_slice(),
                [AbsStmt::If { else_body, .. }] if else_body.is_empty()
            );
        if guarded_idempotent_teardown
            && let [AbsStmt::If { cond, then_body, .. }] = normalized.as_slice()
        {
            let _ = writeln!(out, "  if {} {{", render_cond(cond));
            let mut m_then = false;
            render_stmts(
                then_body,
                4,
                true,
                false,
                &mut m_then,
                &mut cp_counter,
                &mut out,
            );
            if !ends_with_abs_return(then_body) {
                let _ = writeln!(out, "    torn_down = true;");
            }
            let _ = writeln!(out, "  }}");
        } else {
            render_stmts(
                &normalized,
                2,
                flow.is_teardown,
                ends_rust_lifetime,
                &mut mutated_so_far,
                &mut cp_counter,
                &mut out,
            );
            if flow.is_teardown && !ends_with_abs_return(&normalized) {
                let _ = writeln!(out, "  torn_down = true;");
            }
            if ends_rust_lifetime && !ends_with_abs_return(&normalized) {
                let _ = writeln!(out, "  dropped = true;");
            }
        }
        let _ = writeln!(out, "}}\n");
    }

    out
}

pub(super) fn render_stmts(
    stmts: &[AbsStmt],
    indent: usize,
    is_teardown: bool,
    ends_rust_lifetime: bool,
    mutated_so_far: &mut bool,
    cp_counter: &mut usize,
    out: &mut String,
) {
    let pad = " ".repeat(indent);
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } => {
                *mutated_so_far = true;
                let _ = writeln!(out, "{pad}{ilvm_field} = {expr};");
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let _ = writeln!(out, "{pad}if {} {{", render_cond(cond));
                let mut m_then = *mutated_so_far;
                render_stmts(
                    then_body,
                    indent + 2,
                    is_teardown,
                    ends_rust_lifetime,
                    &mut m_then,
                    cp_counter,
                    out,
                );
                if else_body.is_empty() {
                    let _ = writeln!(out, "{pad}}}");
                    *mutated_so_far |= m_then;
                } else {
                    let _ = writeln!(out, "{pad}}} else {{");
                    let mut m_else = *mutated_so_far;
                    render_stmts(
                        else_body,
                        indent + 2,
                        is_teardown,
                        ends_rust_lifetime,
                        &mut m_else,
                        cp_counter,
                        out,
                    );
                    let _ = writeln!(out, "{pad}}}");
                    *mutated_so_far |= m_then || m_else;
                }
            }
            AbsStmt::IoCheckpoint {
                line,
                reason,
                on_error,
                on_cancel,
            } => {
                *cp_counter += 1;
                let lbl = format!("io_{}_L{}", *cp_counter, line);
                let eff_name = if reason.starts_with("sync_") {
                    "sync_step"
                } else {
                    "io_step"
                };
                let _ = writeln!(out, "{pad}// {reason} @ line {line}");
                let _ = writeln!(out, "{pad}@{lbl}");
                let _ = writeln!(out, "{pad}perform {eff_name}() on {{");
                let _ = write!(out, "{pad}  Rejected  => {{ ");
                render_inline_arm(on_error, "io_err", ends_rust_lifetime, out);
                let _ = writeln!(out, " }}");
                let _ = write!(out, "{pad}  Ambiguous => {{ ");
                render_inline_arm(on_cancel, "io_cancel", ends_rust_lifetime, out);
                let _ = writeln!(out, " }}");
                let _ = writeln!(out, "{pad}}};");
            }
            AbsStmt::ReturnOk => {
                if is_teardown && *mutated_so_far {
                    let _ = writeln!(out, "{pad}torn_down = true;");
                }
                if ends_rust_lifetime {
                    let _ = writeln!(out, "{pad}dropped = true;");
                }
                let _ = writeln!(out, "{pad}return Ok(());");
            }
            AbsStmt::ReturnErr(msg) => {
                if is_teardown && *mutated_so_far {
                    let _ = writeln!(out, "{pad}torn_down = true;");
                }
                if ends_rust_lifetime {
                    let _ = writeln!(out, "{pad}dropped = true;");
                }
                let _ = writeln!(out, "{pad}return Err(\"{msg}\");");
            }
        }
    }
}

pub(super) fn render_inline_stmts(
    stmts: &[AbsStmt],
    ends_rust_lifetime: bool,
    out: &mut String,
) -> bool {
    for s in stmts {
        match s {
            AbsStmt::Assign { ilvm_field, expr } => {
                let _ = write!(out, "{ilvm_field} = {expr}; ");
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let _ = write!(out, "if {} {{ ", render_cond(cond));
                let then_ret = render_inline_stmts(then_body, ends_rust_lifetime, out);
                let _ = write!(out, "}} ");
                if !else_body.is_empty() {
                    let _ = write!(out, "else {{ ");
                    let else_ret = render_inline_stmts(else_body, ends_rust_lifetime, out);
                    let _ = write!(out, "}} ");
                    if then_ret && else_ret {
                        return true;
                    }
                }
            }
            AbsStmt::ReturnOk => {
                if ends_rust_lifetime {
                    let _ = write!(out, "dropped = true; ");
                }
                let _ = write!(out, "return Ok(()); ");
                return true;
            }
            AbsStmt::ReturnErr(msg) => {
                if ends_rust_lifetime {
                    let _ = write!(out, "dropped = true; ");
                }
                let _ = write!(out, "return Err(\"{msg}\"); ");
                return true;
            }
            AbsStmt::IoCheckpoint { .. } => {}
        }
    }
    false
}

pub(super) fn render_inline_arm(
    stmts: &[AbsStmt],
    fallback_err: &str,
    ends_rust_lifetime: bool,
    out: &mut String,
) {
    let has_ret = render_inline_stmts(stmts, ends_rust_lifetime, out);
    if !has_ret {
        if ends_rust_lifetime {
            let _ = write!(out, "dropped = true; ");
        }
        let _ = write!(out, "return Err(\"{fallback_err}\");");
    }
}

pub(super) fn render_cond(cond: &AbsCond) -> String {
    match cond {
        AbsCond::FieldBool {
            ilvm_field,
            expected,
        } => {
            if *expected {
                ilvm_field.clone()
            } else {
                format!("!{ilvm_field}")
            }
        }
        AbsCond::FieldEnumEq {
            ilvm_field,
            variant,
        } => format!("{ilvm_field} == {variant}"),
        AbsCond::FieldEnumNe {
            ilvm_field,
            variant,
        } => format!("{ilvm_field} != {variant}"),
        AbsCond::FieldCmp { left, right, eq } => {
            if *eq {
                format!("{left} == {right}")
            } else {
                format!("{left} != {right}")
            }
        }
        AbsCond::Not(inner) => format!("!({})", render_cond(inner)),
        AbsCond::And(l, r) => format!("({} && {})", render_cond(l), render_cond(r)),
        AbsCond::Or(l, r) => format!("({} || {})", render_cond(l), render_cond(r)),
        AbsCond::ExternalParam { param_name, .. } => param_name.clone(),
    }
}

pub(crate) fn byte_offset_to_line(src: &str, offset: usize) -> usize {
    let clamped = offset.min(src.len());
    src[..clamped].bytes().filter(|&b| b == b'\n').count() + 1
}

