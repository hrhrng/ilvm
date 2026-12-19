use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    BinOp, ClusterInvariantKind, Diagnostic, EffectDecl, EffectKind, Expr, FnDecl, Module, Param,
    QuantifierDomain, Span, StateField, Stmt, TypeExpr, UnaryOp,
};
use crate::diagnostics::suggest_similar;

#[derive(Debug, Clone)]
pub struct TypeEnv {
    pub enums: BTreeMap<String, Vec<String>>,
    pub structs: BTreeMap<String, Vec<Param>>,
    pub opaques: BTreeSet<String>,
    pub functions: BTreeMap<String, FnDecl>,
    /// Unique variant name -> enum type name (only when unambiguous).
    pub unique_variants: BTreeMap<String, String>,
    pub fields: BTreeMap<String, StateField>,
    pub effects: BTreeMap<String, EffectDecl>,
}

pub fn validate_module(module: &Module) -> Result<TypeEnv, Vec<Diagnostic>> {
    let mut errors = Vec::new();
    let mut enums: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut structs: BTreeMap<String, Vec<Param>> = BTreeMap::new();
    let mut opaques: BTreeSet<String> = BTreeSet::new();
    let mut functions: BTreeMap<String, FnDecl> = BTreeMap::new();
    let mut variant_owners: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for td in &module.types {
        if td.variants.is_empty() {
            errors.push(Diagnostic::new(
                Some(td.span),
                "E_EMPTY_ENUM",
                format!("enum '{}' must declare at least one variant", td.name),
            ));
        }
        if enums.contains_key(&td.name) {
            errors.push(Diagnostic::new(
                Some(td.span),
                "E_DUP_TYPE",
                format!("duplicate type '{}'", td.name),
            ));
            continue;
        }
        let mut seen_v = BTreeSet::new();
        for v in &td.variants {
            if !seen_v.insert(v.clone()) {
                errors.push(Diagnostic::new(
                    Some(td.span),
                    "E_DUP_VARIANT",
                    format!("duplicate variant '{}' in enum '{}'", v, td.name),
                ));
            }
            variant_owners
                .entry(v.clone())
                .or_default()
                .push(td.name.clone());
        }
        enums.insert(td.name.clone(), td.variants.clone());
    }

    for sd in &module.structs {
        if sd.fields.is_empty() {
            errors.push(Diagnostic::new(
                Some(sd.span),
                "E_EMPTY_STRUCT",
                format!("struct '{}' must declare at least one field", sd.name),
            ));
        }
        if enums.contains_key(&sd.name) || structs.contains_key(&sd.name) {
            errors.push(Diagnostic::new(
                Some(sd.span),
                "E_DUP_TYPE",
                format!("duplicate type '{}'", sd.name),
            ));
            continue;
        }
        let mut seen_f = BTreeSet::new();
        for f in &sd.fields {
            if !seen_f.insert(f.name.clone()) {
                errors.push(Diagnostic::new(
                    Some(f.span),
                    "E_DUP_FIELD",
                    format!("duplicate field '{}' in struct '{}'", f.name, sd.name),
                ));
            }
        }
        structs.insert(sd.name.clone(), sd.fields.clone());
    }

    for od in &module.opaques {
        if enums.contains_key(&od.name)
            || structs.contains_key(&od.name)
            || !opaques.insert(od.name.clone())
        {
            errors.push(Diagnostic::new(
                Some(od.span),
                "E_DUP_TYPE",
                format!("duplicate type '{}'", od.name),
            ));
        }
    }

    // Validate struct field types now that all enums, structs & opaques are registered
    for sd in &module.structs {
        for f in &sd.fields {
            check_type_exists(&f.ty, &enums, &structs, &opaques, f.span, &mut errors);
        }
    }

    for fd in &module.functions {
        if let Some(prev) = functions.get(&fd.name) {
            errors.push(
                Diagnostic::new(
                    Some(fd.span),
                    "E_DUP_FN",
                    format!("duplicate pure function '{}'", fd.name),
                )
                .with_secondary(None, prev.span, format!("first declared `{}` here", fd.name)),
            );
            continue;
        }
        for p in &fd.params {
            check_type_exists(&p.ty, &enums, &structs, &opaques, p.span, &mut errors);
        }
        check_type_exists(&fd.ret, &enums, &structs, &opaques, fd.span, &mut errors);
        functions.insert(fd.name.clone(), fd.clone());
    }

    let mut unique_variants = BTreeMap::new();
    for (v, owners) in variant_owners {
        if owners.len() == 1 {
            unique_variants.insert(v, owners[0].clone());
        }
    }

    let mut fields: BTreeMap<String, StateField> = BTreeMap::new();
    for field in &module.state.fields {
        check_type_exists(&field.ty, &enums, &structs, &opaques, field.span, &mut errors);
        if field.monotonic && field.ty != TypeExpr::U64 {
            errors.push(Diagnostic::new(
                Some(field.span),
                "E_MONOTONIC_TYPE",
                format!(
                    "monotonic field '{}' must have type 'u64', found '{}'",
                    field.name, field.ty
                ),
            ));
        }
        if field.lease {
            let valid_lease = matches!(&field.ty, TypeExpr::Named(ename)
                if enums.get(ename).is_some_and(|vs| {
                    vs.iter().any(|v| v == "Valid")
                        && vs.iter().any(|v| v == "Expired")
                        && vs.iter().any(|v| v == "Uncertain")
                }));
            if !valid_lease {
                errors.push(Diagnostic::new(
                    Some(field.span),
                    "E_LEASE_TYPE",
                    format!(
                        "lease field '{}' must have an enum type with variants Valid, Expired, and Uncertain (found '{}')",
                        field.name, field.ty
                    ),
                ));
            }
        }
        if let Some(prev) = fields.get(&field.name) {
            errors.push(
                Diagnostic::new(
                    Some(field.span),
                    "E_DUP_FIELD",
                    format!("duplicate state field '{}'", field.name),
                )
                .with_secondary(
                    None,
                    prev.span,
                    format!("first declared `{}` here", field.name),
                ),
            );
        } else {
            fields.insert(field.name.clone(), field.clone());
        }
    }

    // Validate `hidden` cannot be combined with `ghost`
    for field in &module.state.fields {
        if field.hidden && field.ghost {
            errors.push(Diagnostic::new(
                Some(field.span),
                "E_HIDDEN_GHOST",
                format!(
                    "field '{}' cannot be both 'hidden' and 'ghost' (ghost fields are already verification-only)",
                    field.name
                ),
            ));
        }
    }

    // Validate `guarded_by(<lock_field>)` lock-set declarations: lock field must exist, be `bool`, and != self
    for field in &module.state.fields {
        if let Some(lock_name) = &field.guarded_by {
            if lock_name == &field.name {
                errors.push(Diagnostic::new(
                    Some(field.span),
                    "E_GUARDED_BY_SELF",
                    format!("field '{}' cannot be guarded_by itself", field.name),
                ));
            } else {
                match fields.get(lock_name) {
                    None => {
                        let mut d = Diagnostic::new(
                            Some(field.span),
                            "E_GUARDED_BY_UNKNOWN_LOCK",
                            format!(
                                "field '{}' declares guarded_by({lock_name}), but state has no field '{lock_name}'",
                                field.name
                            ),
                        );
                        if let Some(cand) = suggest_similar(
                            lock_name,
                            fields
                                .values()
                                .filter(|f| f.ty == TypeExpr::Bool)
                                .map(|f| f.name.as_str()),
                        ) {
                            d = d.with_hint(format!(
                                "did you mean `guarded_by({cand})`? Otherwise declare `bool` lock field `{lock_name}` in `state`"
                            ));
                        }
                        errors.push(d);
                    }
                    Some(lf) if lf.ty != TypeExpr::Bool => errors.push(Diagnostic::new(
                        Some(field.span),
                        "E_GUARDED_BY_LOCK_TYPE",
                        format!(
                            "guarded_by({lock_name}) on field '{}' requires '{lock_name}' to have type 'bool' (found '{}')",
                            field.name, lf.ty
                        ),
                    )),
                    Some(_) => {}
                }
            }
        }
    }

    let mut effects: BTreeMap<String, EffectDecl> = BTreeMap::new();
    for eff in &module.effects {
        if eff.stale_allowed && eff.kind != EffectKind::ReadOnly {
            errors.push(Diagnostic::new(
                Some(eff.span),
                "E_STALE_ON_MUTATING",
                format!(
                    "'stale_allowed' qualifier is only valid on 'readonly' effects, not mutating effect '{}'",
                    eff.name
                ),
            ));
        }
        for rev_field in &eff.reveals {
            match fields.get(rev_field) {
                None => {
                    let mut d = Diagnostic::new(
                        Some(eff.span),
                        "E_REVEALS_UNKNOWN_FIELD",
                        format!(
                            "effect '{}' declares reveals({rev_field}), but state has no field '{rev_field}'",
                            eff.name
                        ),
                    );
                    if let Some(cand) = suggest_similar(
                        rev_field,
                        fields
                            .values()
                            .filter(|f| f.hidden)
                            .map(|f| f.name.as_str()),
                    ) {
                        d = d.with_hint(format!(
                            "did you mean `reveals({cand})`? Otherwise declare `hidden {rev_field}` in `state`"
                        ));
                    }
                    errors.push(d);
                }
                Some(sf) if !sf.hidden => errors.push(Diagnostic::new(
                    Some(eff.span),
                    "E_REVEALS_NOT_HIDDEN",
                    format!(
                        "effect '{}' declares reveals({rev_field}), but state field '{rev_field}' is not marked 'hidden'",
                        eff.name
                    ),
                )),
                Some(_) => {}
            }
        }
        if let Some(ref key_param) = eff.idempotent_key {
            if eff.kind != EffectKind::Mutating {
                errors.push(Diagnostic::new(
                    Some(eff.span),
                    "E_IDEMPOTENT_ON_READONLY",
                    format!(
                        "'idempotent({key_param})' is only valid on 'mutating' effects, not readonly effect '{}'",
                        eff.name
                    ),
                ));
            }
            if let Some(kp) = eff.params.iter().find(|p| &p.name == key_param) {
                if type_contains_opaque(&kp.ty, &structs, &opaques) {
                    errors.push(Diagnostic::new(
                        Some(eff.span),
                        "E_OPAQUE_KEY",
                        format!(
                            "idempotency key '{key_param}' in effect '{}' cannot be an opaque type (must be discrete/comparable)",
                            eff.name
                        ),
                    ));
                }
            } else {
                errors.push(Diagnostic::new(
                    Some(eff.span),
                    "E_UNKNOWN_IDEMPOTENT_KEY",
                    format!(
                        "idempotency key '{key_param}' is not a parameter of effect '{}'",
                        eff.name
                    ),
                ));
            }
        }
        for p in &eff.params {
            check_type_exists(&p.ty, &enums, &structs, &opaques, p.span, &mut errors);
        }
        check_type_exists(&eff.ret, &enums, &structs, &opaques, eff.span, &mut errors);
        if let Some(ref rej_ty) = eff.rejects {
            check_type_exists(rej_ty, &enums, &structs, &opaques, eff.span, &mut errors);
            let is_enum = matches!(rej_ty, TypeExpr::Named(n) if enums.contains_key(n));
            if !is_enum {
                errors.push(Diagnostic::new(
                    Some(eff.span),
                    "E_REJECTS_TYPE",
                    format!(
                        "effect '{}' 'rejects' clause must be an enum type, found '{rej_ty}'",
                        eff.name
                    ),
                ));
            }
        }
        if let Some(prev) = effects.get(&eff.name) {
            errors.push(
                Diagnostic::new(
                    Some(eff.span),
                    "E_DUP_EFFECT",
                    format!("duplicate effect '{}'", eff.name),
                )
                .with_secondary(
                    None,
                    prev.span,
                    format!("first declared `{}` here", eff.name),
                ),
            );
        } else {
            effects.insert(eff.name.clone(), eff.clone());
        }
    }

    let env = TypeEnv {
        enums,
        structs,
        opaques,
        functions,
        unique_variants,
        fields,
        effects,
    };

    // Validate pure function bodies (pure: no state fields unless passed explicitly as params!)
    for fd in &module.functions {
        let mut fn_locals = BTreeMap::new();
        for p in &fd.params {
            fn_locals.insert(p.name.clone(), p.ty.clone());
        }
        match infer_expr(&fd.body, &env, &fn_locals, Some(&fd.ret), fd.span) {
            Ok(inferred) if inferred == fd.ret => {}
            Ok(inferred) => errors.push(Diagnostic::new(
                Some(fd.span),
                if is_secret_leak(&inferred, &fd.ret) {
                    "E_SECRET_LEAK"
                } else {
                    "E_FN_RET_TYPE"
                },
                format!(
                    "pure function '{}' expects return type '{}', got '{}'",
                    fd.name, fd.ret, inferred
                ),
            )),
            Err(d) => errors.push(d),
        }
    }

    // Validate state field initializers
    let empty_locals: BTreeMap<String, TypeExpr> = BTreeMap::new();
    for field in &module.state.fields {
        match infer_expr(&field.init, &env, &empty_locals, Some(&field.ty), field.span) {
            Ok(inferred) => {
                if inferred != field.ty {
                    errors.push(Diagnostic::new(
                        Some(field.span),
                        if is_secret_leak(&inferred, &field.ty) {
                            "E_SECRET_LEAK"
                        } else {
                            "E_INIT_TYPE"
                        },
                        format!(
                            "field '{}' expects '{}', got '{}'",
                            field.name, field.ty, inferred
                        ),
                    ));
                }
            }
            Err(d) => errors.push(d),
        }
    }

    // Validate effect apply blocks
    let empty_caps: BTreeSet<String> = BTreeSet::new();
    let mut dummy_cp_locals = BTreeMap::new();
    for eff in &module.effects {
        let mut locals = BTreeMap::new();
        for p in &eff.params {
            locals.insert(p.name.clone(), p.ty.clone());
        }
        let mut labels = BTreeSet::new();
        validate_stmts(
            &eff.apply,
            &env,
            &mut locals,
            &mut labels,
            &mut dummy_cp_locals,
            &empty_caps,
            false,
            &mut errors,
        );
    }

    // Validate invariants
    let mut inv_ids: BTreeMap<String, Span> = BTreeMap::new();
    for inv in &module.invariants {
        if let Some(&prev_span) = inv_ids.get(&inv.id) {
            errors.push(
                Diagnostic::new(
                    Some(inv.span),
                    "E_DUP_INVARIANT",
                    format!("duplicate invariant '{}'", inv.id),
                )
                .with_secondary(None, prev_span, format!("first declared `{}` here", inv.id)),
            );
        } else {
            inv_ids.insert(inv.id.clone(), inv.span);
        }
        match infer_expr(&inv.expr, &env, &empty_locals, Some(&TypeExpr::Bool), inv.span) {
            Ok(TypeExpr::Bool) => {}
            Ok(ty) => errors.push(Diagnostic::new(
                Some(inv.span),
                "E_INV_TYPE",
                format!("invariant '{}' must evaluate to bool, found '{}'", inv.id, ty),
            )),
            Err(d) => errors.push(d),
        }
    }

    // Validate liveness properties (`eventually`)
    for prop in &module.liveness {
        if let Some(&prev_span) = inv_ids.get(&prop.id) {
            errors.push(
                Diagnostic::new(
                    Some(prop.span),
                    "E_DUP_LIVENESS",
                    format!("duplicate property/invariant '{}'", prop.id),
                )
                .with_secondary(
                    None,
                    prev_span,
                    format!("first declared `{}` here", prop.id),
                ),
            );
        } else {
            inv_ids.insert(prop.id.clone(), prop.span);
        }
        if let Some(trig) = &prop.trigger {
            match infer_expr(trig, &env, &empty_locals, Some(&TypeExpr::Bool), prop.span) {
                Ok(TypeExpr::Bool) => {}
                Ok(ty) => errors.push(Diagnostic::new(
                    Some(prop.span),
                    "E_LIVENESS_TYPE",
                    format!(
                        "liveness '{}' trigger must evaluate to bool, found '{}'",
                        prop.id, ty
                    ),
                )),
                Err(d) => errors.push(d),
            }
        }
        match infer_expr(
            &prop.goal,
            &env,
            &empty_locals,
            Some(&TypeExpr::Bool),
            prop.span,
        ) {
            Ok(TypeExpr::Bool) => {}
            Ok(ty) => errors.push(Diagnostic::new(
                Some(prop.span),
                "E_LIVENESS_TYPE",
                format!(
                    "liveness '{}' goal must evaluate to bool, found '{}'",
                    prop.id, ty
                ),
            )),
            Err(d) => errors.push(d),
        }
    }

    // Validate flows
    let mut flow_names: BTreeMap<String, Span> = BTreeMap::new();
    let mut global_labels = BTreeSet::new();
    let mut cp_locals: BTreeMap<String, BTreeMap<String, TypeExpr>> = BTreeMap::new();
    for flow in &module.flows {
        if let Some(&prev_span) = flow_names.get(&flow.name) {
            errors.push(
                Diagnostic::new(
                    Some(flow.span),
                    "E_DUP_FLOW",
                    format!("duplicate flow '{}'", flow.name),
                )
                .with_secondary(
                    None,
                    prev_span,
                    format!("first declared `{}` here", flow.name),
                ),
            );
        } else {
            flow_names.insert(flow.name.clone(), flow.span);
        }
        for rev_field in &flow.reveals {
            match env.fields.get(rev_field) {
                None => {
                    let mut d = Diagnostic::new(
                        Some(flow.span),
                        "E_REVEALS_UNKNOWN_FIELD",
                        format!(
                            "flow '{}' declares reveals({rev_field}), but state has no field '{rev_field}'",
                            flow.name
                        ),
                    );
                    if let Some(cand) = suggest_similar(
                        rev_field,
                        env.fields
                            .values()
                            .filter(|f| f.hidden)
                            .map(|f| f.name.as_str()),
                    ) {
                        d = d.with_hint(format!(
                            "did you mean `reveals({cand})`? Otherwise declare `hidden {rev_field}` in `state`"
                        ));
                    }
                    errors.push(d);
                }
                Some(sf) if !sf.hidden => errors.push(Diagnostic::new(
                    Some(flow.span),
                    "E_REVEALS_NOT_HIDDEN",
                    format!(
                        "flow '{}' declares reveals({rev_field}), but state field '{rev_field}' is not marked 'hidden'",
                        flow.name
                    ),
                )),
                Some(_) => {}
            }
        }
        let mut locals = BTreeMap::new();
        for p in &flow.params {
            check_type_exists(
                &p.ty,
                &env.enums,
                &env.structs,
                &env.opaques,
                p.span,
                &mut errors,
            );
            locals.insert(p.name.clone(), p.ty.clone());
        }
        if let Some(req) = &flow.requires {
            match infer_expr(req, &env, &locals, Some(&TypeExpr::Bool), flow.span) {
                Ok(TypeExpr::Bool) => {}
                Ok(ty) => errors.push(Diagnostic::new(
                    Some(flow.span),
                    "E_REQ_TYPE",
                    format!(
                        "flow '{}' requires clause must evaluate to bool, found '{}'",
                        flow.name, ty
                    ),
                )),
                Err(d) => errors.push(d),
            }
        }
        let flow_caps: BTreeSet<String> = flow.required_caps.iter().cloned().collect();
        validate_stmts(
            &flow.body,
            &env,
            &mut locals,
            &mut global_labels,
            &mut cp_locals,
            &flow_caps,
            true,
            &mut errors,
        );
    }

    // Validate checkpoint interrupts (`on <signal> while @<label> { ... }`)
    let mut seen_interrupts = BTreeSet::new();
    for intr in &module.interrupts {
        if !seen_interrupts.insert((intr.checkpoint.clone(), intr.name.clone())) {
            errors.push(Diagnostic::new(
                Some(intr.span),
                "E_DUP_INTERRUPT",
                format!(
                    "duplicate interrupt '{}' on checkpoint '@{}'",
                    intr.name, intr.checkpoint
                ),
            ));
        }
        if !global_labels.contains(&intr.checkpoint) {
            errors.push(Diagnostic::new(
                Some(intr.span),
                "E_UNKNOWN_INTERRUPT_CHECKPOINT",
                format!(
                    "interrupt '{}' targets unknown checkpoint '@{}'",
                    intr.name, intr.checkpoint
                ),
            ));
            continue;
        }
        let mut intr_locals = cp_locals.get(&intr.checkpoint).cloned().unwrap_or_default();
        let mut dummy_labels = BTreeSet::new();
        let mut dummy_cp = BTreeMap::new();
        validate_stmts(
            &intr.body,
            &env,
            &mut intr_locals,
            &mut dummy_labels,
            &mut dummy_cp,
            &empty_caps,
            false,
            &mut errors,
        );
    }

    // Validate optional `cluster N { ... }` topology, routes, durable fields, and global properties
    if let Some(cluster) = &module.cluster {
        let flow_map: BTreeMap<&str, &crate::ast::FlowDecl> = module
            .flows
            .iter()
            .map(|f| (f.name.as_str(), f))
            .collect();
        for route in &cluster.routes {
            let Some(eff) = env.effects.get(&route.effect) else {
                errors.push(Diagnostic::new(
                    Some(route.span),
                    "E_CLUSTER_UNKNOWN_EFFECT",
                    format!("cluster route references unknown effect '{}'", route.effect),
                ));
                continue;
            };
            let Some(tf) = flow_map.get(route.target_flow.as_str()) else {
                errors.push(Diagnostic::new(
                    Some(route.span),
                    "E_CLUSTER_UNKNOWN_FLOW",
                    format!(
                        "cluster route references unknown target flow '{}'",
                        route.target_flow
                    ),
                ));
                continue;
            };
            if eff.params.len() != tf.params.len() {
                errors.push(Diagnostic::new(
                    Some(route.span),
                    "E_CLUSTER_ROUTE_ARITY",
                    format!(
                        "cluster route '{}' -> '{}' arity mismatch: effect takes {} arg(s), flow takes {}",
                        route.effect,
                        route.target_flow,
                        eff.params.len(),
                        tf.params.len()
                    ),
                ));
            } else {
                for (ep, fp) in eff.params.iter().zip(tf.params.iter()) {
                    if ep.ty != fp.ty {
                        errors.push(Diagnostic::new(
                            Some(route.span),
                            "E_CLUSTER_ROUTE_TYPE",
                            format!(
                                "cluster route '{}' -> '{}' parameter type mismatch: '{}' vs '{}'",
                                route.effect, route.target_flow, ep.ty, fp.ty
                            ),
                        ));
                    }
                }
            }
        }
        for df in &cluster.durable_fields {
            if !env.fields.contains_key(df) {
                errors.push(Diagnostic::new(
                    Some(cluster.span),
                    "E_CLUSTER_UNKNOWN_FIELD",
                    format!("cluster durable field '{df}' does not exist in state"),
                ));
            }
        }
        let mut cluster_ids = BTreeSet::new();
        for cinv in &cluster.invariants {
            if !cluster_ids.insert(cinv.id.clone()) {
                errors.push(Diagnostic::new(
                    Some(cinv.span),
                    "E_DUP_CLUSTER_INV",
                    format!("duplicate cluster invariant '{}'", cinv.id),
                ));
            }
            match &cinv.kind {
                ClusterInvariantKind::AtMostOne { pred }
                | ClusterInvariantKind::AllNodes { pred } => {
                    match infer_expr(pred, &env, &empty_locals, Some(&TypeExpr::Bool), cinv.span) {
                        Ok(TypeExpr::Bool) => {}
                        Ok(ty) => errors.push(Diagnostic::new(
                            Some(cinv.span),
                            "E_CLUSTER_INV_TYPE",
                            format!(
                                "cluster invariant '{}' predicate must be bool, found '{}'",
                                cinv.id, ty
                            ),
                        )),
                        Err(d) => errors.push(d),
                    }
                }
                ClusterInvariantKind::Agreement { guard, value } => {
                    match infer_expr(guard, &env, &empty_locals, Some(&TypeExpr::Bool), cinv.span) {
                        Ok(TypeExpr::Bool) => {}
                        Ok(ty) => errors.push(Diagnostic::new(
                            Some(cinv.span),
                            "E_CLUSTER_INV_TYPE",
                            format!(
                                "cluster agreement '{}' guard must be bool, found '{}'",
                                cinv.id, ty
                            ),
                        )),
                        Err(d) => errors.push(d),
                    }
                    if let Err(d) = infer_expr(value, &env, &empty_locals, None, cinv.span) {
                        errors.push(d);
                    }
                }
                ClusterInvariantKind::QuorumSupport {
                    guard,
                    witness,
                    min_nodes,
                } => {
                    if *min_nodes == 0 || *min_nodes > cluster.node_count {
                        errors.push(Diagnostic::new(
                            Some(cinv.span),
                            "E_CLUSTER_QUORUM_BOUND",
                            format!(
                                "cluster quorum_support({}) must be in 1..={}",
                                min_nodes, cluster.node_count
                            ),
                        ));
                    }
                    for (role, e) in [("guard", guard), ("witness", witness)] {
                        match infer_expr(e, &env, &empty_locals, Some(&TypeExpr::Bool), cinv.span) {
                            Ok(TypeExpr::Bool) => {}
                            Ok(ty) => errors.push(Diagnostic::new(
                                Some(cinv.span),
                                "E_CLUSTER_INV_TYPE",
                                format!(
                                    "cluster quorum_support '{}' {role} must be bool, found '{}'",
                                    cinv.id, ty
                                ),
                            )),
                            Err(d) => errors.push(d),
                        }
                    }
                }
            }
        }
        for clive in &cluster.liveness {
            if !cluster_ids.insert(clive.id.clone()) {
                errors.push(Diagnostic::new(
                    Some(clive.span),
                    "E_DUP_CLUSTER_LIVENESS",
                    format!("duplicate cluster property '{}'", clive.id),
                ));
            }
            if let Some((_, trig)) = &clive.trigger {
                match infer_expr(trig, &env, &empty_locals, Some(&TypeExpr::Bool), clive.span) {
                    Ok(TypeExpr::Bool) => {}
                    Ok(ty) => errors.push(Diagnostic::new(
                        Some(clive.span),
                        "E_CLUSTER_LIVENESS_TYPE",
                        format!(
                            "cluster liveness '{}' trigger must be bool, found '{}'",
                            clive.id, ty
                        ),
                    )),
                    Err(d) => errors.push(d),
                }
            }
            match infer_expr(
                &clive.goal,
                &env,
                &empty_locals,
                Some(&TypeExpr::Bool),
                clive.span,
            ) {
                Ok(TypeExpr::Bool) => {}
                Ok(ty) => errors.push(Diagnostic::new(
                    Some(clive.span),
                    "E_CLUSTER_LIVENESS_TYPE",
                    format!(
                        "cluster liveness '{}' goal must be bool, found '{}'",
                        clive.id, ty
                    ),
                )),
                Err(d) => errors.push(d),
            }
        }
    }

    if errors.is_empty() {
        Ok(env)
    } else {
        Err(errors)
    }
}

fn is_secret_leak(actual: &TypeExpr, expected: &TypeExpr) -> bool {
    matches!(actual, TypeExpr::Secret(_)) && !matches!(expected, TypeExpr::Secret(_))
}

fn type_contains_opaque(
    ty: &TypeExpr,
    structs: &BTreeMap<String, Vec<Param>>,
    opaques: &BTreeSet<String>,
) -> bool {
    match ty {
        TypeExpr::Bool | TypeExpr::U64 | TypeExpr::String | TypeExpr::Unit => false,
        TypeExpr::Set(i) | TypeExpr::Option(i) | TypeExpr::Secret(i) => {
            type_contains_opaque(i, structs, opaques)
        }
        TypeExpr::Map(k, v) => {
            type_contains_opaque(k, structs, opaques) || type_contains_opaque(v, structs, opaques)
        }
        TypeExpr::Named(name) => {
            if opaques.contains(name) {
                true
            } else if let Some(sfields) = structs.get(name) {
                sfields
                    .iter()
                    .any(|f| type_contains_opaque(&f.ty, structs, opaques))
            } else {
                false
            }
        }
    }
}

fn check_type_exists(
    ty: &TypeExpr,
    enums: &BTreeMap<String, Vec<String>>,
    structs: &BTreeMap<String, Vec<Param>>,
    opaques: &BTreeSet<String>,
    span: Span,
    errors: &mut Vec<Diagnostic>,
) {
    match ty {
        TypeExpr::Bool | TypeExpr::U64 | TypeExpr::String | TypeExpr::Unit => {}
        TypeExpr::Set(inner) => {
            check_type_exists(inner, enums, structs, opaques, span, errors);
            if type_contains_opaque(inner, structs, opaques) {
                errors.push(Diagnostic::new(
                    Some(span),
                    "E_OPAQUE_KEY",
                    format!("set element type '{inner}' cannot contain an opaque type (data-independent control plane)"),
                ));
            }
        }
        TypeExpr::Option(inner) | TypeExpr::Secret(inner) => {
            check_type_exists(inner, enums, structs, opaques, span, errors);
        }
        TypeExpr::Map(k, v) => {
            check_type_exists(k, enums, structs, opaques, span, errors);
            if type_contains_opaque(k, structs, opaques) {
                errors.push(Diagnostic::new(
                    Some(span),
                    "E_OPAQUE_KEY",
                    format!("map key type '{k}' cannot contain an opaque type (map values may be opaque)"),
                ));
            }
            check_type_exists(v, enums, structs, opaques, span, errors);
        }
        TypeExpr::Named(name) => {
            if !enums.contains_key(name) && !structs.contains_key(name) && !opaques.contains(name) {
                let mut d = Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_TYPE",
                    format!("unknown type '{name}'"),
                );
                let all_types = enums
                    .keys()
                    .chain(structs.keys())
                    .chain(opaques.iter())
                    .map(String::as_str);
                if let Some(cand) = suggest_similar(name, all_types) {
                    d = d.with_hint(format!(
                        "did you mean type `{cand}`? Otherwise declare or `import` `{name}`"
                    ));
                }
                errors.push(d);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn validate_stmts(
    stmts: &[Stmt],
    env: &TypeEnv,
    locals: &mut BTreeMap<String, TypeExpr>,
    labels: &mut BTreeSet<String>,
    cp_locals: &mut BTreeMap<String, BTreeMap<String, TypeExpr>>,
    flow_caps: &BTreeSet<String>,
    allow_perform: bool,
    errors: &mut Vec<Diagnostic>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, expr, span } => {
                match infer_expr(expr, env, locals, None, *span) {
                    Ok(ty) => {
                        locals.insert(name.clone(), ty);
                    }
                    Err(d) => errors.push(d),
                }
            }
            Stmt::Assign { field, expr, span } => {
                let Some(sf) = env.fields.get(field) else {
                    let mut d = Diagnostic::new(
                        Some(*span),
                        "E_UNKNOWN_FIELD",
                        format!("unknown state field '{field}'"),
                    );
                    if let Some(cand) =
                        suggest_similar(field, env.fields.keys().map(String::as_str))
                    {
                        d = d.with_hint(format!("did you mean state field `{cand}`?"));
                    }
                    errors.push(d);
                    continue;
                };
                // Static CALM monotonicity check
                if sf.monotonic && is_obviously_decreasing(field, expr) {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_MONOTONIC_DECREASE",
                        format!(
                            "monotonic field '{field}' cannot be decremented or reset (violates CALM monotonicity)"
                        ),
                    ));
                }
                match infer_expr(expr, env, locals, Some(&sf.ty), *span) {
                    Ok(ty) if ty == sf.ty => {}
                    Ok(ty) => errors.push(Diagnostic::new(
                        Some(*span),
                        if is_secret_leak(&ty, &sf.ty) {
                            "E_SECRET_LEAK"
                        } else {
                            "E_ASSIGN_TYPE"
                        },
                        format!("field '{field}' expects '{}', got '{}'", sf.ty, ty),
                    )),
                    Err(d) => errors.push(d),
                }
            }
            Stmt::SetInsert { field, expr, span } => {
                let Some(sf) = env.fields.get(field) else {
                    let mut d = Diagnostic::new(
                        Some(*span),
                        "E_UNKNOWN_FIELD",
                        format!("unknown state field '{field}'"),
                    );
                    if let Some(cand) =
                        suggest_similar(field, env.fields.keys().map(String::as_str))
                    {
                        d = d.with_hint(format!("did you mean state field `{cand}`?"));
                    }
                    errors.push(d);
                    continue;
                };
                match &sf.ty {
                    TypeExpr::Set(elem_ty) => {
                        match infer_expr(expr, env, locals, Some(elem_ty), *span) {
                            Ok(ty) if &ty == elem_ty.as_ref() => {}
                            Ok(ty) => errors.push(Diagnostic::new(
                                Some(*span),
                                if is_secret_leak(&ty, elem_ty) {
                                    "E_SECRET_LEAK"
                                } else {
                                    "E_SET_ELEM_TYPE"
                                },
                                format!("set field '{field}' expects element '{}', got '{}'", elem_ty, ty),
                            )),
                            Err(d) => errors.push(d),
                        }
                    }
                    other => errors.push(Diagnostic::new(
                        Some(*span),
                        "E_NOT_A_SET",
                        format!("field '{field}' has type '{other}', not set<T>"),
                    )),
                }
            }
            Stmt::MapInsert {
                field,
                key,
                value,
                span,
            } => {
                let Some(sf) = env.fields.get(field) else {
                    let mut d = Diagnostic::new(
                        Some(*span),
                        "E_UNKNOWN_FIELD",
                        format!("unknown state field '{field}'"),
                    );
                    if let Some(cand) =
                        suggest_similar(field, env.fields.keys().map(String::as_str))
                    {
                        d = d.with_hint(format!("did you mean state field `{cand}`?"));
                    }
                    errors.push(d);
                    continue;
                };
                match &sf.ty {
                    TypeExpr::Map(k_ty, v_ty) => {
                        match infer_expr(key, env, locals, Some(k_ty), *span) {
                            Ok(ty) if &ty == k_ty.as_ref() => {}
                            Ok(ty) => errors.push(Diagnostic::new(
                                Some(*span),
                                "E_MAP_KEY_TYPE",
                                format!("map field '{field}' expects key '{}', got '{}'", k_ty, ty),
                            )),
                            Err(d) => errors.push(d),
                        }
                        match infer_expr(value, env, locals, Some(v_ty), *span) {
                            Ok(ty) if &ty == v_ty.as_ref() => {}
                            Ok(ty) => errors.push(Diagnostic::new(
                                Some(*span),
                                if is_secret_leak(&ty, v_ty) {
                                    "E_SECRET_LEAK"
                                } else {
                                    "E_MAP_VAL_TYPE"
                                },
                                format!("map field '{field}' expects value '{}', got '{}'", v_ty, ty),
                            )),
                            Err(d) => errors.push(d),
                        }
                    }
                    other => errors.push(Diagnostic::new(
                        Some(*span),
                        "E_NOT_A_MAP",
                        format!("field '{field}' has type '{other}', not map<K, V>"),
                    )),
                }
            }
            Stmt::SetRemove { field, expr, span } => {
                let Some(sf) = env.fields.get(field) else {
                    let mut d = Diagnostic::new(
                        Some(*span),
                        "E_UNKNOWN_FIELD",
                        format!("unknown state field '{field}'"),
                    );
                    if let Some(cand) =
                        suggest_similar(field, env.fields.keys().map(String::as_str))
                    {
                        d = d.with_hint(format!("did you mean state field `{cand}`?"));
                    }
                    errors.push(d);
                    continue;
                };
                match &sf.ty {
                    TypeExpr::Set(elem_ty) => {
                        match infer_expr(expr, env, locals, Some(elem_ty), *span) {
                            Ok(ty) if &ty == elem_ty.as_ref() => {}
                            Ok(ty) => errors.push(Diagnostic::new(
                                Some(*span),
                                "E_SET_ELEM_TYPE",
                                format!("set field '{field}' expects element '{}', got '{}'", elem_ty, ty),
                            )),
                            Err(d) => errors.push(d),
                        }
                    }
                    TypeExpr::Map(k_ty, _) => {
                        match infer_expr(expr, env, locals, Some(k_ty), *span) {
                            Ok(ty) if &ty == k_ty.as_ref() => {}
                            Ok(ty) => errors.push(Diagnostic::new(
                                Some(*span),
                                "E_MAP_KEY_TYPE",
                                format!("map field '{field}' expects key '{}', got '{}'", k_ty, ty),
                            )),
                            Err(d) => errors.push(d),
                        }
                    }
                    other => errors.push(Diagnostic::new(
                        Some(*span),
                        "E_NOT_A_SET",
                        format!("field '{field}' has type '{other}', not set<T> or map<K, V>"),
                    )),
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                match infer_expr(cond, env, locals, Some(&TypeExpr::Bool), *span) {
                    Ok(TypeExpr::Bool) => {}
                    Ok(ty) => errors.push(Diagnostic::new(
                        Some(*span),
                        "E_COND_TYPE",
                        format!("if condition must be bool, got '{ty}'"),
                    )),
                    Err(d) => errors.push(d),
                }
                let mut then_locals = locals.clone();
                validate_stmts(
                    then_body,
                    env,
                    &mut then_locals,
                    labels,
                    cp_locals,
                    flow_caps,
                    allow_perform,
                    errors,
                );
                let mut else_locals = locals.clone();
                validate_stmts(
                    else_body,
                    env,
                    &mut else_locals,
                    labels,
                    cp_locals,
                    flow_caps,
                    allow_perform,
                    errors,
                );
            }
            Stmt::For {
                var,
                domain,
                body,
                span,
            } => {
                let elem_ty = match domain {
                    QuantifierDomain::EnumType(ename) => {
                        if env.enums.contains_key(ename) {
                            Some(TypeExpr::Named(ename.clone()))
                        } else {
                            let mut d = Diagnostic::new(
                                Some(*span),
                                "E_UNKNOWN_TYPE",
                                format!("unknown finite enum type '{ename}' in 'for' loop"),
                            );
                            if let Some(cand) =
                                suggest_similar(ename, env.enums.keys().map(String::as_str))
                            {
                                d = d.with_hint(format!("did you mean enum `{cand}`?"));
                            }
                            errors.push(d);
                            None
                        }
                    }
                    QuantifierDomain::Expr(dom_expr) => {
                        if let Expr::Ident(name) = dom_expr.as_ref()
                            && !locals.contains_key(name)
                            && !env.fields.contains_key(name)
                            && env.enums.contains_key(name)
                        {
                            Some(TypeExpr::Named(name.clone()))
                        } else {
                            match infer_expr(dom_expr, env, locals, None, *span) {
                                Ok(TypeExpr::Set(inner))
                                    if matches!(inner.as_ref(), TypeExpr::Bool)
                                        || matches!(inner.as_ref(), TypeExpr::Named(e) if env.enums.contains_key(e)) =>
                                {
                                    Some(*inner)
                                }
                                Ok(TypeExpr::Map(k, _))
                                    if matches!(k.as_ref(), TypeExpr::Bool)
                                        || matches!(k.as_ref(), TypeExpr::Named(e) if env.enums.contains_key(e)) =>
                                {
                                    Some(*k)
                                }
                                Ok(other) => {
                                    errors.push(Diagnostic::new(
                                        Some(*span),
                                        "E_FOR_DOMAIN",
                                        format!(
                                            "finite 'for' loop domain must be an enum type, set<Enum|bool>, or map<Enum|bool, V>, got '{other}'"
                                        ),
                                    ));
                                    None
                                }
                                Err(d) => {
                                    errors.push(d);
                                    None
                                }
                            }
                        }
                    }
                };
                if let Some(et) = elem_ty {
                    let mut body_locals = locals.clone();
                    body_locals.insert(var.clone(), et);
                    // For loops are atomic finite unrolls: disallow `@checkpoint perform` / `quorum` inside body.
                    validate_stmts(
                        body,
                        env,
                        &mut body_locals,
                        labels,
                        cp_locals,
                        flow_caps,
                        false,
                        errors,
                    );
                }
            }
            Stmt::Perform {
                label,
                bind,
                effect,
                args,
                handlers,
                span,
            } => {
                if !allow_perform {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_PERFORM_IN_APPLY",
                        "'perform' is not allowed inside an effect apply or interrupt block",
                    ));
                    continue;
                }
                if !labels.insert(label.clone()) {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_DUP_LABEL",
                        format!(
                            "duplicate checkpoint label '@{label}' (checkpoint names must be unique for durable persistence & upgrades)"
                        ),
                    ));
                }
                cp_locals.insert(label.clone(), locals.clone());
                let Some(eff) = env.effects.get(effect) else {
                    let mut d = Diagnostic::new(
                        Some(*span),
                        "E_UNDECLARED_EFFECT",
                        format!(
                            "effect '{effect}' is not declared in 'effects {{ ... }}' whitelist"
                        ),
                    );
                    if let Some(cand) =
                        suggest_similar(effect, env.effects.keys().map(String::as_str))
                    {
                        d = d.with_hint(format!(
                            "did you mean effect `{cand}`? Otherwise declare `{effect}` in `effects {{ ... }}`"
                        ));
                    }
                    errors.push(d);
                    continue;
                };
                if let Some(ref req_cap) = eff.requires_cap
                    && !flow_caps.contains(req_cap)
                {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_MISSING_CAPABILITY",
                        format!(
                            "effect '{}' at '@{}' requires capability '{}' (declare 'requires_cap({})' on the enclosing flow)",
                            eff.name, label, req_cap, req_cap
                        ),
                    ));
                }
                if args.len() != eff.params.len() {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_EFFECT_ARITY",
                        format!(
                            "effect '{}' expects {} argument(s), got {}",
                            eff.name,
                            eff.params.len(),
                            args.len()
                        ),
                    ));
                } else {
                    for (arg, param) in args.iter().zip(eff.params.iter()) {
                        match infer_expr(arg, env, locals, Some(&param.ty), *span) {
                            Ok(ty) if ty == param.ty => {}
                            Ok(ty) => errors.push(Diagnostic::new(
                                Some(*span),
                                if is_secret_leak(&ty, &param.ty) {
                                    "E_SECRET_LEAK"
                                } else {
                                    "E_EFFECT_ARG_TYPE"
                                },
                                format!(
                                    "effect '{}' param '{}' expects '{}', got '{}'",
                                    eff.name, param.name, param.ty, ty
                                ),
                            )),
                            Err(d) => errors.push(d),
                        }
                    }
                }

                // Fail-Closed check: mutating effects MUST explicitly handle Ambiguous AND Rejected
                let covers_rejected = handlers.iter().any(|h| h.pattern.covers_rejected());
                let covers_ambiguous = handlers.iter().any(|h| h.pattern.covers_ambiguous());
                if eff.kind == EffectKind::Mutating && !covers_ambiguous {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_MISSING_AMBIGUOUS_HANDLER",
                        format!(
                            "mutating effect '{}' at '@{}' must explicitly handle 'Ambiguous' outcome (fail-closed policy)",
                            eff.name, label
                        ),
                    ));
                }
                if !covers_rejected {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_MISSING_REJECTED_HANDLER",
                        format!(
                            "effect '{}' at '@{}' must handle 'Rejected' outcome (or '_')",
                            eff.name, label
                        ),
                    ));
                }

                for arm in handlers {
                    let mut arm_locals = locals.clone();
                    if let Some(err_var) = arm.pattern.rejected_bind() {
                        if let Some(ref rej_ty) = eff.rejects {
                            arm_locals.insert(err_var.to_string(), rej_ty.clone());
                        } else {
                            errors.push(Diagnostic::new(
                                Some(arm.span),
                                "E_UNTYPED_REJECTED_BIND",
                                format!(
                                    "cannot bind 'Rejected({err_var})': effect '{}' does not declare 'rejects <ErrEnum>'",
                                    eff.name
                                ),
                            ));
                        }
                    }
                    validate_stmts(
                        &arm.body,
                        env,
                        &mut arm_locals,
                        labels,
                        cp_locals,
                        flow_caps,
                        allow_perform,
                        errors,
                    );
                }

                if let Some(bname) = bind {
                    locals.insert(bname.clone(), eff.ret.clone());
                }
            }
            Stmt::Quorum {
                label,
                required,
                total,
                branches,
                handlers,
                span,
            } => {
                if !allow_perform {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_PERFORM_IN_APPLY",
                        "'quorum' is not allowed inside an effect apply or interrupt block",
                    ));
                    continue;
                }
                if !labels.insert(label.clone()) {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_DUP_LABEL",
                        format!(
                            "duplicate checkpoint label '@{label}' (checkpoint names must be unique for durable persistence & upgrades)"
                        ),
                    ));
                }
                cp_locals.insert(label.clone(), locals.clone());
                if *total == 0 || *total > 64 || *required == 0 || *required > *total {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_QUORUM_BOUNDS",
                        format!(
                            "quorum({required} of {total}) at '@{label}' must satisfy 1 <= k <= n <= 64"
                        ),
                    ));
                }
                if branches.len() != *total {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_QUORUM_COUNT",
                        format!(
                            "quorum({required} of {total}) at '@{label}' declares {} branch(es), expected {total}",
                            branches.len()
                        ),
                    ));
                }

                let mut any_mutating = false;
                for branch in branches {
                    let Some(eff) = env.effects.get(&branch.effect) else {
                        errors.push(Diagnostic::new(
                            Some(branch.span),
                            "E_UNDECLARED_EFFECT",
                            format!(
                                "effect '{}' is not declared in 'effects {{ ... }}' whitelist",
                                branch.effect
                            ),
                        ));
                        continue;
                    };
                    if let Some(ref req_cap) = eff.requires_cap
                        && !flow_caps.contains(req_cap)
                    {
                        errors.push(Diagnostic::new(
                            Some(branch.span),
                            "E_MISSING_CAPABILITY",
                            format!(
                                "effect '{}' in quorum '@{}' requires capability '{}' (declare 'requires_cap({})' on the enclosing flow)",
                                eff.name, label, req_cap, req_cap
                            ),
                        ));
                    }
                    if eff.kind == EffectKind::Mutating {
                        any_mutating = true;
                    }
                    if branch.args.len() != eff.params.len() {
                        errors.push(Diagnostic::new(
                            Some(branch.span),
                            "E_EFFECT_ARITY",
                            format!(
                                "effect '{}' expects {} argument(s), got {}",
                                eff.name,
                                eff.params.len(),
                                branch.args.len()
                            ),
                        ));
                    } else {
                        for (arg, param) in branch.args.iter().zip(eff.params.iter()) {
                            match infer_expr(arg, env, locals, Some(&param.ty), branch.span) {
                                Ok(ty) if ty == param.ty => {}
                                Ok(ty) => errors.push(Diagnostic::new(
                                    Some(branch.span),
                                    if is_secret_leak(&ty, &param.ty) {
                                        "E_SECRET_LEAK"
                                    } else {
                                        "E_EFFECT_ARG_TYPE"
                                    },
                                    format!(
                                        "effect '{}' param '{}' expects '{}', got '{}'",
                                        eff.name, param.name, param.ty, ty
                                    ),
                                )),
                                Err(d) => errors.push(d),
                            }
                        }
                    }
                }

                let covers_failed = handlers.iter().any(|h| h.pattern.covers_failed());
                let covers_ambiguous = handlers.iter().any(|h| h.pattern.covers_ambiguous());
                if any_mutating && !covers_ambiguous {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_MISSING_AMBIGUOUS_HANDLER",
                        format!(
                            "mutating quorum at '@{label}' must explicitly handle 'Ambiguous' outcome (fail-closed policy)"
                        ),
                    ));
                }
                if !covers_failed {
                    errors.push(Diagnostic::new(
                        Some(*span),
                        "E_MISSING_REJECTED_HANDLER",
                        format!(
                            "quorum at '@{label}' must handle 'QuorumFailed' outcome (or '_')"
                        ),
                    ));
                }

                for arm in handlers {
                    let mut arm_locals = locals.clone();
                    validate_stmts(
                        &arm.body,
                        env,
                        &mut arm_locals,
                        labels,
                        cp_locals,
                        flow_caps,
                        allow_perform,
                        errors,
                    );
                }
            }
            Stmt::Return { value, span } => {
                if let crate::ast::ReturnValue::OkExpr(e) = value
                    && let Err(d) = infer_expr(e, env, locals, None, *span)
                {
                    errors.push(d);
                }
            }
        }
    }
}

fn is_obviously_decreasing(field: &str, expr: &Expr) -> bool {
    match expr {
        Expr::U64(0) => true,
        Expr::Binary {
            op: BinOp::Sub,
            left,
            ..
        } => matches!(left.as_ref(), Expr::Ident(id) if id == field),
        _ => false,
    }
}

pub fn infer_expr(
    expr: &Expr,
    env: &TypeEnv,
    locals: &BTreeMap<String, TypeExpr>,
    expected: Option<&TypeExpr>,
    span: Span,
) -> Result<TypeExpr, Diagnostic> {
    match expr {
        Expr::Bool(_) => Ok(TypeExpr::Bool),
        Expr::U64(_) => Ok(TypeExpr::U64),
        Expr::Str(_) => Ok(TypeExpr::String),
        Expr::Unit => Ok(TypeExpr::Unit),
        Expr::None => {
            if let Some(TypeExpr::Option(inner)) = expected {
                Ok(TypeExpr::Option(inner.clone()))
            } else {
                Err(Diagnostic::new(
                    Some(span),
                    "E_TYPE_INFER",
                    "cannot infer type for 'None' without an expected option<T> context",
                ))
            }
        }
        Expr::Some(inner) => {
            let exp_inner = match expected {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            let ty = infer_expr(inner, env, locals, exp_inner, span)?;
            Ok(TypeExpr::Option(Box::new(ty)))
        }
        Expr::Secret(inner) => {
            let exp_inner = match expected {
                Some(TypeExpr::Secret(t)) => Some(t.as_ref()),
                _ => None,
            };
            let ty = infer_expr(inner, env, locals, exp_inner, span)?;
            Ok(TypeExpr::Secret(Box::new(ty)))
        }
        Expr::Opaque(opt_name) => match opt_name {
            Some(tname) => {
                if env.opaques.contains(tname) {
                    Ok(TypeExpr::Named(tname.clone()))
                } else {
                    Err(Diagnostic::new(
                        Some(span),
                        "E_UNKNOWN_OPAQUE",
                        format!("unknown opaque type '{tname}' (declare `type {tname} = opaque`)"),
                    ))
                }
            }
            None => {
                if let Some(TypeExpr::Named(tname)) = expected
                    && env.opaques.contains(tname)
                {
                    Ok(TypeExpr::Named(tname.clone()))
                } else {
                    Err(Diagnostic::new(
                        Some(span),
                        "E_TYPE_INFER",
                        "cannot infer opaque type for 'opaque()' without an expected opaque type context; write 'opaque(TypeName)'",
                    ))
                }
            }
        },
        Expr::SetLit(elems) => {
            if elems.is_empty() {
                if let Some(TypeExpr::Set(inner)) = expected {
                    return Ok(TypeExpr::Set(inner.clone()));
                }
                if let Some(TypeExpr::Map(k, v)) = expected {
                    return Ok(TypeExpr::Map(k.clone(), v.clone()));
                }
                return Err(Diagnostic::new(
                    Some(span),
                    "E_TYPE_INFER",
                    "cannot infer type for empty literal '{}' without expected set<T> or map<K, V>",
                ));
            }
            let exp_elem = match expected {
                Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                _ => None,
            };
            let first = infer_expr(&elems[0], env, locals, exp_elem, span)?;
            for e in &elems[1..] {
                let ty = infer_expr(e, env, locals, Some(&first), span)?;
                if ty != first {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_SET_LIT_MISMATCH",
                        format!("mismatched types in set literal: '{first}' vs '{ty}'"),
                    ));
                }
            }
            Ok(TypeExpr::Set(Box::new(first)))
        }
        Expr::MapLit(entries) => {
            if entries.is_empty() {
                if let Some(TypeExpr::Map(k, v)) = expected {
                    return Ok(TypeExpr::Map(k.clone(), v.clone()));
                }
                return Err(Diagnostic::new(
                    Some(span),
                    "E_TYPE_INFER",
                    "cannot infer type for empty map literal without expected map<K, V>",
                ));
            }
            let (exp_k, exp_v) = match expected {
                Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                _ => (None, None),
            };
            let k0 = infer_expr(&entries[0].0, env, locals, exp_k, span)?;
            let v0 = infer_expr(&entries[0].1, env, locals, exp_v, span)?;
            for (k, v) in &entries[1..] {
                let kt = infer_expr(k, env, locals, Some(&k0), span)?;
                let vt = infer_expr(v, env, locals, Some(&v0), span)?;
                if kt != k0 || vt != v0 {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_MAP_LIT_MISMATCH",
                        format!(
                            "mismatched types in map literal: expected ({k0}, {v0}), got ({kt}, {vt})"
                        ),
                    ));
                }
            }
            Ok(TypeExpr::Map(Box::new(k0), Box::new(v0)))
        }
        Expr::StructLit {
            struct_name,
            fields,
        } => {
            let Some(decl_fields) = env.structs.get(struct_name) else {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_TYPE",
                    format!("unknown struct '{struct_name}'"),
                ));
            };
            let mut provided = BTreeMap::new();
            for (fname, fexpr) in fields {
                provided.insert(fname.as_str(), fexpr);
            }
            for df in decl_fields {
                let Some(fexpr) = provided.remove(df.name.as_str()) else {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_STRUCT_MISSING_FIELD",
                        format!("struct '{struct_name}' literal missing field '{}'", df.name),
                    ));
                };
                let fty = infer_expr(fexpr, env, locals, Some(&df.ty), span)?;
                if fty != df.ty {
                    return Err(Diagnostic::new(
                        Some(span),
                        if is_secret_leak(&fty, &df.ty) {
                            "E_SECRET_LEAK"
                        } else {
                            "E_STRUCT_FIELD_TYPE"
                        },
                        format!(
                            "struct '{struct_name}' field '{}' expects '{}', got '{}'",
                            df.name, df.ty, fty
                        ),
                    ));
                }
            }
            if let Some((extra, _)) = provided.into_iter().next() {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_STRUCT_UNKNOWN_FIELD",
                    format!("struct '{struct_name}' has no field '{extra}'"),
                ));
            }
            Ok(TypeExpr::Named(struct_name.clone()))
        }
        Expr::FieldAccess { receiver, field } => {
            let recv_ty = infer_expr(receiver, env, locals, None, span)?;
            if let TypeExpr::Named(sname) = &recv_ty
                && let Some(sfields) = env.structs.get(sname)
            {
                if let Some(sf) = sfields.iter().find(|f| f.name == *field) {
                    return Ok(sf.ty.clone());
                }
                return Err(Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_STRUCT_FIELD",
                    format!("struct '{sname}' has no field '{field}'"),
                ));
            }
            Err(Diagnostic::new(
                Some(span),
                "E_FIELD_ACCESS",
                format!("type '{recv_ty}' has no field '{field}'"),
            ))
        }
        Expr::FnCall { name, args } => {
            let Some(fdecl) = env.functions.get(name) else {
                let mut d = Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_FN",
                    format!("unknown pure function '{name}'"),
                );
                if let Some(cand) =
                    suggest_similar(name, env.functions.keys().map(String::as_str))
                {
                    d = d.with_hint(format!("did you mean pure function `{cand}`?"));
                }
                return Err(d);
            };
            if args.len() != fdecl.params.len() {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_FN_ARITY",
                    format!(
                        "pure function '{name}' expects {} argument(s), got {}",
                        fdecl.params.len(),
                        args.len()
                    ),
                ));
            }
            for (arg, param) in args.iter().zip(fdecl.params.iter()) {
                let ty = infer_expr(arg, env, locals, Some(&param.ty), span)?;
                if ty != param.ty {
                    return Err(Diagnostic::new(
                        Some(span),
                        if is_secret_leak(&ty, &param.ty) {
                            "E_SECRET_LEAK"
                        } else {
                            "E_FN_ARG_TYPE"
                        },
                        format!(
                            "pure function '{name}' param '{}' expects '{}', got '{}'",
                            param.name, param.ty, ty
                        ),
                    ));
                }
            }
            Ok(fdecl.ret.clone())
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let cty = infer_expr(cond, env, locals, Some(&TypeExpr::Bool), span)?;
            if cty != TypeExpr::Bool {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_COND_TYPE",
                    format!("if expression condition must be bool, got '{cty}'"),
                ));
            }
            let tt = infer_expr(then_expr, env, locals, expected, span)?;
            let et = infer_expr(else_expr, env, locals, Some(&tt), span)?;
            if tt != et {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_IF_EXPR_MISMATCH",
                    format!("if expression branches have mismatched types: '{tt}' vs '{et}'"),
                ));
            }
            Ok(tt)
        }
        Expr::Quantifier {
            var, domain, body, ..
        } => {
            let elem_ty = match domain {
                QuantifierDomain::EnumType(ename) => {
                    if !env.enums.contains_key(ename) {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_QUANT_DOMAIN",
                            format!("quantifier domain '{ename}' is not a declared finite enum"),
                        ));
                    }
                    TypeExpr::Named(ename.clone())
                }
                QuantifierDomain::Expr(dom_expr) => {
                    match infer_expr(dom_expr, env, locals, None, span)? {
                        TypeExpr::Set(elem) => *elem,
                        TypeExpr::Map(k, _) => *k,
                        other => {
                            return Err(Diagnostic::new(
                                Some(span),
                                "E_QUANT_DOMAIN",
                                format!(
                                    "quantifier 'in' domain must be set<T> or map<K, V>, got '{other}'"
                                ),
                            ));
                        }
                    }
                }
            };
            let mut q_locals = locals.clone();
            q_locals.insert(var.clone(), elem_ty);
            let bty = infer_expr(body, env, &q_locals, Some(&TypeExpr::Bool), span)?;
            if bty != TypeExpr::Bool {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_QUANT_BODY",
                    format!("quantifier body must evaluate to bool, got '{bty}'"),
                ));
            }
            Ok(TypeExpr::Bool)
        }
        Expr::Ident(name) => {
            if let Some(ty) = locals.get(name) {
                return Ok(ty.clone());
            }
            if let Some(sf) = env.fields.get(name) {
                return Ok(sf.ty.clone());
            }
            if let Some(TypeExpr::Named(ename)) = expected
                && let Some(variants) = env.enums.get(ename)
                && variants.iter().any(|v| v == name)
            {
                return Ok(TypeExpr::Named(ename.clone()));
            }
            if let Some(ename) = env.unique_variants.get(name) {
                return Ok(TypeExpr::Named(ename.clone()));
            }
            let mut d = Diagnostic::new(
                Some(span),
                "E_UNKNOWN_IDENT",
                format!("unknown identifier '{name}'"),
            );
            let candidates = locals
                .keys()
                .chain(env.fields.keys())
                .chain(env.unique_variants.keys())
                .map(String::as_str);
            if let Some(cand) = suggest_similar(name, candidates) {
                d = d.with_hint(format!("did you mean `{cand}`?"));
            }
            Err(d)
        }
        Expr::EnumVariant { enum_name, variant } => {
            let Some(variants) = env.enums.get(enum_name) else {
                let mut d = Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_TYPE",
                    format!("unknown enum '{enum_name}'"),
                );
                if let Some(cand) = suggest_similar(enum_name, env.enums.keys().map(String::as_str))
                {
                    d = d.with_hint(format!("did you mean enum `{cand}`?"));
                }
                return Err(d);
            };
            if !variants.iter().any(|v| v == variant) {
                let mut d = Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_VARIANT",
                    format!("enum '{enum_name}' has no variant '{variant}'"),
                );
                if let Some(cand) = suggest_similar(variant, variants.iter().map(String::as_str)) {
                    d = d.with_hint(format!(
                        "did you mean `{enum_name}::{cand}`? (variants: {})",
                        variants.join(", ")
                    ));
                }
                return Err(d);
            }
            Ok(TypeExpr::Named(enum_name.clone()))
        }
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => {
            let ty = infer_expr(expr, env, locals, Some(&TypeExpr::Bool), span)?;
            if ty != TypeExpr::Bool {
                return Err(Diagnostic::new(
                    Some(span),
                    "E_UNARY_TYPE",
                    format!("'!' expects bool, got '{ty}'"),
                ));
            }
            Ok(TypeExpr::Bool)
        }
        Expr::Binary { op, left, right } => match op {
            BinOp::And | BinOp::Or | BinOp::Implies => {
                let lt = infer_expr(left, env, locals, Some(&TypeExpr::Bool), span)?;
                let rt = infer_expr(right, env, locals, Some(&TypeExpr::Bool), span)?;
                if lt != TypeExpr::Bool || rt != TypeExpr::Bool {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_BINOP_TYPE",
                        format!("logical operator expects bool operands, got '{lt}' and '{rt}'"),
                    ));
                }
                Ok(TypeExpr::Bool)
            }
            BinOp::Add | BinOp::Sub => {
                let lt = infer_expr(left, env, locals, Some(&TypeExpr::U64), span)?;
                let rt = infer_expr(right, env, locals, Some(&TypeExpr::U64), span)?;
                if lt != TypeExpr::U64 || rt != TypeExpr::U64 {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_BINOP_TYPE",
                        format!("arithmetic operator expects u64 operands, got '{lt}' and '{rt}'"),
                    ));
                }
                Ok(TypeExpr::U64)
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let lt = infer_expr(left, env, locals, Some(&TypeExpr::U64), span)?;
                let rt = infer_expr(right, env, locals, Some(&TypeExpr::U64), span)?;
                if lt != TypeExpr::U64 || rt != TypeExpr::U64 {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_BINOP_TYPE",
                        format!("ordering comparison expects u64 operands, got '{lt}' and '{rt}'"),
                    ));
                }
                Ok(TypeExpr::Bool)
            }
            BinOp::Eq | BinOp::Ne => {
                let lt = infer_expr(left, env, locals, None, span)?;
                let rt = infer_expr(right, env, locals, Some(&lt), span)?;
                if lt != rt {
                    return Err(Diagnostic::new(
                        Some(span),
                        "E_BINOP_TYPE",
                        format!("equality comparison type mismatch: '{lt}' vs '{rt}'"),
                    ));
                }
                // Wolper Data Independence: opaque payload values cannot be compared for value
                // equality; only Option<Opaque> presence checks (`x == None` / `x != None`) are allowed.
                let involves_opaque = type_contains_opaque(&lt, &env.structs, &env.opaques);
                if involves_opaque {
                    let is_none_presence_check = matches!(&lt, TypeExpr::Option(_))
                        && (matches!(left.as_ref(), Expr::None)
                            || matches!(right.as_ref(), Expr::None));
                    if !is_none_presence_check {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_OPAQUE_COMPARE",
                            format!(
                                "cannot compare opaque type '{lt}' for value equality (only `option<T> == None` / `!= None` presence checks are permitted for data independence)"
                            ),
                        ));
                    }
                }
                Ok(TypeExpr::Bool)
            }
        },
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let recv_ty = infer_expr(receiver, env, locals, None, span)?;
            match (recv_ty, method.as_str()) {
                (TypeExpr::Set(_), "len") | (TypeExpr::Map(_, _), "len") => {
                    if !args.is_empty() {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARITY",
                            "'.len()' takes 0 arguments",
                        ));
                    }
                    Ok(TypeExpr::U64)
                }
                (TypeExpr::Set(elem_ty), "contains") => {
                    if args.len() != 1 {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARITY",
                            "'.contains(x)' takes 1 argument",
                        ));
                    }
                    let arg_ty = infer_expr(&args[0], env, locals, Some(&elem_ty), span)?;
                    if arg_ty != *elem_ty {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARG_TYPE",
                            format!("'.contains()' expects '{}', got '{}'", elem_ty, arg_ty),
                        ));
                    }
                    Ok(TypeExpr::Bool)
                }
                (TypeExpr::Map(k_ty, _), "contains_key") => {
                    if args.len() != 1 {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARITY",
                            "'.contains_key(k)' takes 1 argument",
                        ));
                    }
                    let arg_ty = infer_expr(&args[0], env, locals, Some(&k_ty), span)?;
                    if arg_ty != *k_ty {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARG_TYPE",
                            format!("'.contains_key()' expects '{}', got '{}'", k_ty, arg_ty),
                        ));
                    }
                    Ok(TypeExpr::Bool)
                }
                (TypeExpr::Map(k_ty, v_ty), "get") => {
                    if args.len() != 1 {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARITY",
                            "'.get(k)' takes 1 argument",
                        ));
                    }
                    let arg_ty = infer_expr(&args[0], env, locals, Some(&k_ty), span)?;
                    if arg_ty != *k_ty {
                        return Err(Diagnostic::new(
                            Some(span),
                            "E_METHOD_ARG_TYPE",
                            format!("'.get()' expects '{}', got '{}'", k_ty, arg_ty),
                        ));
                    }
                    Ok(TypeExpr::Option(v_ty))
                }
                (ty, other) => Err(Diagnostic::new(
                    Some(span),
                    "E_UNKNOWN_METHOD",
                    format!("type '{ty}' has no method '.{other}()'"),
                )),
            }
        }
    }
}

/// Static Type-and-Effect Shadow Non-Interference Preset (`INV-ILVM-36`, 0 new core syntax).
///
/// Reuses existing `mutating` vs. `readonly` + `requires_cap(...)` to verify that shadowed
/// flows cannot trigger non-shadow-safe mutating side effects (e.g., double-billing or
/// double rate-limiting). A `mutating` effect is permitted on a shadow path ONLY if it is
/// explicitly marked `idempotent(...)` AND guarded by a capability listed in `allowed_shadow_caps`.
pub fn check_shadow_safety(
    ir: &crate::ir::IrModule,
    shadow_flows: &[String],
    allowed_shadow_caps: &[String],
) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    let allowed_caps: BTreeSet<&str> = allowed_shadow_caps.iter().map(String::as_str).collect();
    let flow_filter: BTreeSet<&str> = shadow_flows.iter().map(String::as_str).collect();

    if !flow_filter.is_empty() {
        let known_flows: BTreeSet<&str> = ir.flows.iter().map(|f| f.name.as_str()).collect();
        for sf in &flow_filter {
            if !known_flows.contains(sf) {
                let mut d = Diagnostic::new(
                    Some(Span { line: 1, col: 1 }),
                    "E_SHADOW_UNKNOWN_FLOW",
                    format!(
                        "shadow safety check references unknown flow '{sf}' on module '{}'",
                        ir.name
                    ),
                );
                if let Some(cand) = suggest_similar(sf, known_flows.iter().copied()) {
                    d = d.with_hint(format!(
                        "did you mean `--shadow-flow {cand}`? (available flows: {})",
                        known_flows.iter().copied().collect::<Vec<_>>().join(", ")
                    ));
                }
                errors.push(d);
            }
        }
    }

    for flow in &ir.flows {
        if !flow_filter.is_empty() && !flow_filter.contains(flow.name.as_str()) {
            continue;
        }
        for cp in &flow.checkpoints {
            let eff_names: Vec<&str> = if let Some(q) = &cp.quorum {
                q.branches.iter().map(|b| b.effect.as_str()).collect()
            } else {
                vec![cp.effect.as_str()]
            };
            for ename in eff_names {
                if let Some(eff) = ir.effects.get(ename)
                    && eff.kind == EffectKind::Mutating
                {
                    let cap_allowed = eff
                        .requires_cap
                        .as_deref()
                        .is_some_and(|c| allowed_caps.contains(c));
                    let shadow_safe = eff.idempotent_key.is_some() && cap_allowed;
                    if !shadow_safe {
                        errors.push(Diagnostic::new(
                            Some(eff.span),
                            "E_SHADOW_MUTATING_EFFECT",
                            format!(
                                "shadow flow '{}' reaches mutating effect '{}' at '@{}' (only `readonly` effects or `idempotent` effects with an allowed shadow capability are permitted on shadow paths)",
                                flow.name, eff.name, cp.label
                            ),
                        ));
                    }
                }
            }
        }
    }

    errors
}
