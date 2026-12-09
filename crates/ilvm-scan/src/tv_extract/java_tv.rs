//! Independent Java AST Translation-Validation extractor backed by `tree-sitter-java`.
//!
//! Parses the ACTUAL emitted `.java` file (`<State>.initial()`, `checkInvariants`,
//! `Machine.step(Input)`, `InMemoryPort.execute(Effect, <State>)`) directly from the
//! tree-sitter Java syntax tree.

use std::collections::{BTreeMap, BTreeSet};

use ilvm_core::ast::TypeExpr;
use ilvm_core::tv::{
    TvBinOp, TvEffectApply, TvExpr, TvExtractedModel, TvFlowArm, TvFrameCtor, TvInvariantCheck,
    TvLanguage, TvOutcomeKind, TvQuorumArm, TvResumeArm, TvStmt, TvTypeSchema, to_camel_case,
};
use tree_sitter::{Node, Parser};

pub fn extract_java_tv(
    source_label: &str,
    src: &str,
    schema: &TvTypeSchema,
) -> Result<TvExtractedModel, String> {
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_java::LANGUAGE.into())
        .map_err(|e| format!("tree-sitter-java init error: {e}"))?;
    let tree = parser
        .parse(src, None)
        .ok_or_else(|| "tree-sitter-java failed to parse source".to_string())?;
    let root = tree.root_node();
    let bytes = src.as_bytes();

    let mut model = TvExtractedModel {
        language: TvLanguage::Java,
        source_label: source_label.to_string(),
        bitmask_sets: Vec::new(),
        initial_fields: BTreeMap::new(),
        invariants: Vec::new(),
        flow_arms: Vec::new(),
        resume_arms: Vec::new(),
        interrupt_arms: Vec::new(),
        quorum_arms: Vec::new(),
        effect_applies: Vec::new(),
        parse_warnings: Vec::new(),
    };

    // Walk outer & inner classes
    walk_java_classes(root, bytes, schema, &mut model);

    Ok(model)
}

fn txt<'a>(n: Node<'a>, bytes: &'a [u8]) -> &'a str {
    n.utf8_text(bytes).unwrap_or("")
}

fn unquote_java(s: &str) -> String {
    let t = s.trim();
    if t.starts_with('"') && t.ends_with('"') && t.len() >= 2 {
        t[1..t.len() - 1].replace("\\\"", "\"")
    } else {
        t.to_string()
    }
}

fn unwrap_java_parens<'a>(mut n: Node<'a>) -> Node<'a> {
    while n.kind() == "parenthesized_expression" {
        if let Some(c) = n.named_child(0) {
            n = c;
        } else {
            break;
        }
    }
    n
}

fn walk_java_classes(
    node: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    model: &mut TvExtractedModel,
) {
    // Pass 1: find `<State>` constructor field order from any nested class named `schema.state_name`
    let mut state_field_order: Vec<String> = Vec::new();
    find_java_state_ctor_order(node, bytes, schema, &mut state_field_order);
    walk_java_classes_inner(node, bytes, schema, &state_field_order, model);
}

fn find_java_state_ctor_order(
    node: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<String>,
) {
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        if ch.kind() == "class_declaration" {
            let cname = ch
                .child_by_field_name("name")
                .map(|n| txt(n, bytes))
                .unwrap_or("");
            if let Some(body) = ch.child_by_field_name("body") {
                if cname == schema.state_name && out.is_empty() {
                    let mut bc = body.walk();
                    for mem in body.named_children(&mut bc) {
                        if mem.kind() == "constructor_declaration"
                            && let Some(params) = mem.child_by_field_name("parameters")
                        {
                            let mut pc = params.walk();
                            for p in params.named_children(&mut pc) {
                                if let Some(pn) = p.child_by_field_name("name")
                                    && let Some(canon) = schema.resolve_field(txt(pn, bytes).trim())
                                {
                                    out.push(canon);
                                }
                            }
                        }
                    }
                }
                find_java_state_ctor_order(body, bytes, schema, out);
            }
        }
    }
}

fn walk_java_classes_inner(
    node: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    state_field_order: &[String],
    model: &mut TvExtractedModel,
) {
    let mut c = node.walk();
    for ch in node.named_children(&mut c) {
        if ch.kind() == "class_declaration" {
            let cname = ch
                .child_by_field_name("name")
                .map(|n| txt(n, bytes))
                .unwrap_or("");
            if let Some(body) = ch.child_by_field_name("body") {
                let mut bc = body.walk();
                for member in body.named_children(&mut bc) {
                    if member.kind() == "method_declaration" {
                        let mname = member
                            .child_by_field_name("name")
                            .map(|n| txt(n, bytes))
                            .unwrap_or("");
                        let Some(mbody) = member.child_by_field_name("body") else {
                            continue;
                        };
                        if (cname == schema.state_name && mname == "initial")
                            || mname == "initialState"
                        {
                            extract_java_initial(
                                mbody,
                                bytes,
                                schema,
                                state_field_order,
                                &mut model.initial_fields,
                            );
                        } else if mname == "checkInvariants" && cname != "Machine" {
                            extract_java_invariants(mbody, bytes, schema, &mut model.invariants);
                        } else if cname == "Machine" && mname == "step" {
                            extract_java_step(mbody, bytes, schema, model);
                        } else if cname == "InMemoryPort" && mname == "execute" {
                            extract_java_port(mbody, bytes, schema, &mut model.effect_applies);
                        }
                    } else if member.kind() == "class_declaration" {
                        walk_java_single_class(
                            member,
                            bytes,
                            schema,
                            state_field_order,
                            model,
                        );
                    }
                }
            }
        }
    }
}

fn walk_java_single_class(
    ch: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    state_field_order: &[String],
    model: &mut TvExtractedModel,
) {
    let cname = ch
        .child_by_field_name("name")
        .map(|n| txt(n, bytes))
        .unwrap_or("");
    if let Some(body) = ch.child_by_field_name("body") {
        let mut bc = body.walk();
        for member in body.named_children(&mut bc) {
            if member.kind() == "method_declaration" {
                let mname = member
                    .child_by_field_name("name")
                    .map(|n| txt(n, bytes))
                    .unwrap_or("");
                let Some(mbody) = member.child_by_field_name("body") else {
                    continue;
                };
                if (cname == schema.state_name && mname == "initial") || mname == "initialState" {
                    extract_java_initial(
                        mbody,
                        bytes,
                        schema,
                        state_field_order,
                        &mut model.initial_fields,
                    );
                } else if mname == "checkInvariants" && cname != "Machine" {
                    extract_java_invariants(mbody, bytes, schema, &mut model.invariants);
                } else if cname == "Machine" && mname == "step" {
                    extract_java_step(mbody, bytes, schema, model);
                } else if cname == "InMemoryPort" && mname == "execute" {
                    extract_java_port(mbody, bytes, schema, &mut model.effect_applies);
                }
            } else if member.kind() == "class_declaration" {
                walk_java_single_class(member, bytes, schema, state_field_order, model);
            }
        }
    }
}

fn java_block_stmts<'a>(block: Node<'a>) -> Vec<Node<'a>> {
    let mut out = Vec::new();
    let mut c = block.walk();
    for ch in block.named_children(&mut c) {
        out.push(ch);
    }
    out
}

fn java_switch_group_stmts<'a>(grp: Node<'a>) -> Vec<Node<'a>> {
    let mut out = Vec::new();
    let mut c = grp.walk();
    for ch in grp.named_children(&mut c) {
        if ch.kind() == "switch_label" {
            continue;
        }
        if ch.kind() == "block" {
            out.extend(java_block_stmts(ch));
        } else {
            out.push(ch);
        }
    }
    out
}

fn java_switch_label_text<'a>(grp: Node<'a>, bytes: &'a [u8]) -> Option<&'a str> {
    let mut c = grp.walk();
    for ch in grp.named_children(&mut c) {
        if ch.kind() == "switch_label"
            && let Some(expr) = ch.named_child(0)
        {
            return Some(txt(expr, bytes).trim());
        }
    }
    None
}

fn extract_java_initial(
    body: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    state_field_order: &[String],
    out: &mut BTreeMap<String, TvExpr>,
) {
    let empty_locals = BTreeSet::new();
    let field_order: Vec<String> = if !state_field_order.is_empty() {
        state_field_order.to_vec()
    } else {
        schema.fields.keys().cloned().collect()
    };

    for st in java_block_stmts(body) {
        if st.kind() == "return_statement"
            && let Some(re) = st.named_child(0)
            && re.kind() == "object_creation_expression"
            && let Some(args) = re.child_by_field_name("arguments")
        {
            let mut ac = args.walk();
            for (idx, arg) in args.named_children(&mut ac).enumerate() {
                if let Some(fname) = field_order.get(idx) {
                    let hint = schema.fields.get(fname);
                    out.insert(
                        fname.clone(),
                        lift_java_expr(arg, bytes, schema, &empty_locals, hint),
                    );
                }
            }
        }
    }
}

fn extract_java_invariants(
    body: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvInvariantCheck>,
) {
    let empty_locals = BTreeSet::new();
    for st in java_block_stmts(body) {
        if st.kind() == "if_statement"
            && let Some(cond) = st.child_by_field_name("condition")
            && let Some(cons) = st.child_by_field_name("consequence")
        {
            let cu = unwrap_java_parens(cond);
            if cu.kind() == "unary_expression"
                && txt(cu, bytes).trim_start().starts_with('!')
                && let Some(inner) = cu.child_by_field_name("operand")
                && let Some(id) = find_java_first_string_arg(cons, bytes)
            {
                out.push(TvInvariantCheck {
                    id,
                    expr: lift_java_expr(inner, bytes, schema, &empty_locals, Some(&TypeExpr::Bool)),
                });
            }
        }
    }
}

fn find_java_first_string_arg(node: Node<'_>, bytes: &[u8]) -> Option<String> {
    let s = txt(node, bytes);
    let idx = s.find("InvariantViolation(\"")?;
    let rest = &s[idx + "InvariantViolation(\"".len()..];
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

fn is_java_throw_illegal_state(node: Node<'_>, bytes: &[u8]) -> bool {
    txt(node, bytes).contains("throw new IllegalStateException(")
}

fn extract_java_step(
    body: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    model: &mut TvExtractedModel,
) {
    for st in java_block_stmts(body) {
        if st.kind() != "switch_expression" {
            continue;
        }
        let Some(sw_body) = st.child_by_field_name("body") else {
            continue;
        };
        let mut c = sw_body.walk();
        for grp in sw_body.named_children(&mut c) {
            if grp.kind() != "switch_block_statement_group" {
                continue;
            }
            let Some(label) = java_switch_label_text(grp, bytes) else {
                continue;
            };
            let gstmts = java_switch_group_stmts(grp);
            if label == "Resume" {
                extract_java_resume(&gstmts, bytes, schema, &mut model.resume_arms);
            } else if label == "ResumeBranch" {
                extract_java_resume_branch(&gstmts, bytes, schema, &mut model.quorum_arms);
            } else if let Some(flow_name) = schema.flow_variants.get(label) {
                model
                    .flow_arms
                    .push(extract_java_flow_arm(flow_name, &gstmts, bytes, schema));
            } else if let Some(intr_name) = schema.interrupt_variants.get(label) {
                extract_java_interrupt(intr_name, &gstmts, bytes, schema, &mut model.interrupt_arms);
            }
        }
    }
}

fn extract_java_flow_arm(
    flow_name: &str,
    stmts: &[Node<'_>],
    bytes: &[u8],
    schema: &TvTypeSchema,
) -> TvFlowArm {
    let mut requires_idle = false;
    let mut params = Vec::new();
    let mut locals = BTreeSet::new();
    let mut local_aliases: BTreeMap<String, String> = BTreeMap::new();
    let mut guards = Vec::new();
    let mut lifted = Vec::new();

    for &st in stmts {
        if st.kind() == "if_statement"
            && st.child_by_field_name("alternative").is_none()
            && let Some(cons) = st.child_by_field_name("consequence")
            && is_java_throw_illegal_state(cons, bytes)
            && let Some(cond) = st.child_by_field_name("condition")
        {
            let ct = txt(unwrap_java_parens(cond), bytes).trim();
            if ct == "activeFrame != null" {
                requires_idle = true;
                continue;
            }
            let cu = unwrap_java_parens(cond);
            if cu.kind() == "unary_expression"
                && txt(cu, bytes).trim_start().starts_with('!')
                && let Some(inner) = cu.child_by_field_name("operand")
            {
                guards.push(lift_java_expr_mapped(
                    inner,
                    bytes,
                    schema,
                    &locals,
                    &local_aliases,
                    Some(&TypeExpr::Bool),
                ));
                continue;
            }
            guards.push(TvExpr::Not(Box::new(lift_java_expr_mapped(
                cond,
                bytes,
                schema,
                &locals,
                &local_aliases,
                Some(&TypeExpr::Bool),
            ))));
            continue;
        }
        if st.kind() == "local_variable_declaration"
            && let Some((vname, init_node)) = java_var_decl(st, bytes)
        {
            let rt = txt(init_node, bytes).trim();
            if let Some(fld) = rt.strip_prefix("input.") {
                let canon = schema
                    .flow_param_aliases
                    .get(flow_name)
                    .and_then(|m| m.get(fld).or_else(|| m.get(&vname)).cloned())
                    .unwrap_or_else(|| vname.clone());
                params.push(canon.clone());
                locals.insert(canon.clone());
                local_aliases.insert(vname, canon);
                continue;
            }
        }
        lift_java_stmt(
            st,
            bytes,
            schema,
            &mut locals,
            &mut local_aliases,
            &mut lifted,
            None,
        );
    }

    TvFlowArm {
        flow_name: flow_name.to_string(),
        requires_idle,
        params,
        guards,
        stmts: lifted,
    }
}

fn java_var_decl<'a>(st: Node<'a>, bytes: &'a [u8]) -> Option<(String, Node<'a>)> {
    let mut c = st.walk();
    for ch in st.named_children(&mut c) {
        if ch.kind() == "variable_declarator" {
            let name = ch.child_by_field_name("name").map(|n| txt(n, bytes).trim().to_string())?;
            let val = ch.child_by_field_name("value")?;
            return Some((name, val));
        }
    }
    None
}

fn extract_java_resume(
    stmts: &[Node<'_>],
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvResumeArm>,
) {
    for &st in stmts {
        if st.kind() != "switch_expression" {
            continue;
        }
        let Some(sw_body) = st.child_by_field_name("body") else {
            continue;
        };
        let mut c = sw_body.walk();
        for grp in sw_body.named_children(&mut c) {
            if grp.kind() != "switch_block_statement_group" {
                continue;
            }
            let Some(label) = java_switch_label_text(grp, bytes) else {
                continue;
            };
            let step_str = unquote_java(label);
            let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() else {
                continue;
            };
            let inner = java_switch_group_stmts(grp);
            let mut cap_vars = Vec::new();
            let mut base_aliases: BTreeMap<String, String> = BTreeMap::new();
            for ist in inner {
                if ist.kind() == "local_variable_declaration"
                    && let Some((vn, init_n)) = java_var_decl(ist, bytes)
                    && let Some(ffld) = txt(init_n, bytes).trim().strip_prefix("frame.")
                {
                    let canon = schema
                        .cp_local_aliases
                        .get(&cp_label)
                        .and_then(|m| m.get(ffld).or_else(|| m.get(&vn)).cloned())
                        .unwrap_or_else(|| vn.clone());
                    cap_vars.push(canon.clone());
                    base_aliases.insert(vn, canon);
                } else if ist.kind() == "switch_expression"
                    && let Some(obody) = ist.child_by_field_name("body")
                {
                    let mut oc = obody.walk();
                    for ogrp in obody.named_children(&mut oc) {
                        if ogrp.kind() != "switch_block_statement_group" {
                            continue;
                        }
                        let Some(olabel) = java_switch_label_text(ogrp, bytes) else {
                            continue;
                        };
                        let oinner = java_switch_group_stmts(ogrp);
                        let mut locals: BTreeSet<String> = cap_vars.iter().cloned().collect();
                        let mut aliases = base_aliases.clone();
                        let mut bind_var: Option<String> = None;
                        let mut code_var: Option<String> = None;
                        let mut lifted = Vec::new();
                        let mut pending_frame: Option<(String, TvFrameCtor)> = None;

                        for ost in oinner {
                            if ost.kind() == "local_variable_declaration"
                                && let Some((vn, init_n)) = java_var_decl(ost, bytes)
                            {
                                let rt = txt(init_n, bytes).trim();
                                if rt.starts_with("input.outcome.") {
                                    // Map camelCase Java bind var to snake_case if needed
                                    let canon_b = camel_to_snake(&vn);
                                    if rt.ends_with("Code") {
                                        code_var = Some(canon_b.clone());
                                    } else {
                                        bind_var = Some(canon_b.clone());
                                    }
                                    locals.insert(canon_b.clone());
                                    aliases.insert(vn, canon_b);
                                    continue;
                                }
                            }
                            lift_java_stmt(
                                ost,
                                bytes,
                                schema,
                                &mut locals,
                                &mut aliases,
                                &mut lifted,
                                Some(&mut pending_frame),
                            );
                        }

                        let outcome = if olabel == "Rejected" {
                            TvOutcomeKind::Rejected {
                                effect_name: None,
                                code_var,
                            }
                        } else if olabel == "Ambiguous" {
                            TvOutcomeKind::Ambiguous
                        } else if olabel == "Cancel" {
                            TvOutcomeKind::Cancel
                        } else if olabel == "StaleRead" {
                            TvOutcomeKind::StaleRead { bind_var }
                        } else if let Some(en) = schema.outcome_ok_variants.get(olabel) {
                            TvOutcomeKind::EffectOk {
                                effect_name: en.clone(),
                                bind_var,
                            }
                        } else if let Some(en) = schema.outcome_rej_variants.get(olabel) {
                            TvOutcomeKind::Rejected {
                                effect_name: Some(en.clone()),
                                code_var,
                            }
                        } else {
                            continue;
                        };

                        out.push(TvResumeArm {
                            checkpoint_label: cp_label.clone(),
                            captured_vars: cap_vars.clone(),
                            outcome,
                            stmts: lifted,
                        });
                    }
                }
            }
        }
    }
}

fn extract_java_interrupt(
    intr_name: &str,
    stmts: &[Node<'_>],
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvResumeArm>,
) {
    for &st in stmts {
        if st.kind() != "switch_expression" {
            continue;
        }
        let Some(sw_body) = st.child_by_field_name("body") else {
            continue;
        };
        let mut c = sw_body.walk();
        for grp in sw_body.named_children(&mut c) {
            if grp.kind() != "switch_block_statement_group" {
                continue;
            }
            let Some(label) = java_switch_label_text(grp, bytes) else {
                continue;
            };
            let step_str = unquote_java(label);
            let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() else {
                continue;
            };
            let inner = java_switch_group_stmts(grp);
            let mut cap_vars = Vec::new();
            let mut locals = BTreeSet::new();
            let mut aliases = BTreeMap::new();
            let mut lifted = Vec::new();
            let mut pending_frame = None;
            for ist in inner {
                if ist.kind() == "local_variable_declaration"
                    && let Some((vn, init_n)) = java_var_decl(ist, bytes)
                    && let Some(ffld) = txt(init_n, bytes).trim().strip_prefix("frame.")
                {
                    let canon = schema
                        .cp_local_aliases
                        .get(&cp_label)
                        .and_then(|m| m.get(ffld).or_else(|| m.get(&vn)).cloned())
                        .unwrap_or_else(|| vn.clone());
                    cap_vars.push(canon.clone());
                    locals.insert(canon.clone());
                    aliases.insert(vn, canon);
                    continue;
                }
                lift_java_stmt(
                    ist,
                    bytes,
                    schema,
                    &mut locals,
                    &mut aliases,
                    &mut lifted,
                    Some(&mut pending_frame),
                );
            }
            out.push(TvResumeArm {
                checkpoint_label: cp_label,
                captured_vars: cap_vars,
                outcome: TvOutcomeKind::Interrupt {
                    name: intr_name.to_string(),
                },
                stmts: lifted,
            });
        }
    }
}

fn extract_java_resume_branch(
    stmts: &[Node<'_>],
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvQuorumArm>,
) {
    for &st in stmts {
        if st.kind() != "switch_expression" {
            continue;
        }
        let Some(sw_body) = st.child_by_field_name("body") else {
            continue;
        };
        let mut c = sw_body.walk();
        for grp in sw_body.named_children(&mut c) {
            if grp.kind() != "switch_block_statement_group" {
                continue;
            }
            let Some(label) = java_switch_label_text(grp, bytes) else {
                continue;
            };
            let step_str = unquote_java(label);
            let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() else {
                continue;
            };
            let inner = java_switch_group_stmts(grp);
            let mut cap_vars = Vec::new();
            let mut base_aliases = BTreeMap::new();
            let mut required_k = 0u64;
            let mut branch_count = 0usize;
            let mut checks_bounds = false;
            let mut checks_dup_bit = false;
            let mut on_met_stmts = Vec::new();
            let mut on_amb_stmts = Vec::new();
            let mut on_fail_stmts = Vec::new();

            for ist in inner {
                if ist.kind() == "local_variable_declaration"
                    && let Some((vn, init_n)) = java_var_decl(ist, bytes)
                    && let Some(ffld) = txt(init_n, bytes).trim().strip_prefix("frame.")
                    && !ffld.starts_with("quorum")
                {
                    let canon = schema
                        .cp_local_aliases
                        .get(&cp_label)
                        .and_then(|m| m.get(ffld).or_else(|| m.get(&vn)).cloned())
                        .unwrap_or_else(|| vn.clone());
                    cap_vars.push(canon.clone());
                    base_aliases.insert(vn, canon);
                } else if ist.kind() == "if_statement"
                    && let Some(cond) = ist.child_by_field_name("condition")
                {
                    let ct = txt(unwrap_java_parens(cond), bytes).trim();
                    if ct.contains("input.branch >=") {
                        if let Some(ns) = ct.split(">=").nth(1)
                            && let Ok(n) = ns.trim().parse::<usize>()
                        {
                            branch_count = n;
                            checks_bounds = true;
                        }
                        continue;
                    }
                    if ct.contains("quorumOkMask") && ct.contains("& bit) != 0L") {
                        checks_dup_bit = true;
                        continue;
                    }
                    if ct.starts_with("okCnt >=") {
                        if let Some(ks) = ct.split(">=").nth(1)
                            && let Ok(kv) = ks.trim().parse::<u64>()
                        {
                            required_k = kv;
                        }
                        if let Some(cons) = ist.child_by_field_name("consequence") {
                            let mut loc_met: BTreeSet<String> = cap_vars.iter().cloned().collect();
                            let mut al = base_aliases.clone();
                            let mut pf = None;
                            for s in java_block_stmts(cons) {
                                lift_java_stmt(
                                    s,
                                    bytes,
                                    schema,
                                    &mut loc_met,
                                    &mut al,
                                    &mut on_met_stmts,
                                    Some(&mut pf),
                                );
                            }
                        }
                        if let Some(alt) = ist.child_by_field_name("alternative")
                            && alt.kind() == "if_statement"
                            && let Some(fcons) = alt.child_by_field_name("consequence")
                        {
                            for fs in java_block_stmts(fcons) {
                                if fs.kind() == "if_statement" {
                                    if let Some(acons) = fs.child_by_field_name("consequence") {
                                        let mut loc_amb: BTreeSet<String> =
                                            cap_vars.iter().cloned().collect();
                                        let mut al = base_aliases.clone();
                                        let mut pf = None;
                                        for s in java_block_stmts(acons) {
                                            lift_java_stmt(
                                                s,
                                                bytes,
                                                schema,
                                                &mut loc_amb,
                                                &mut al,
                                                &mut on_amb_stmts,
                                                Some(&mut pf),
                                            );
                                        }
                                    }
                                    if let Some(falt) = fs.child_by_field_name("alternative") {
                                        let mut loc_fail: BTreeSet<String> =
                                            cap_vars.iter().cloned().collect();
                                        let mut al = base_aliases.clone();
                                        let mut pf = None;
                                        for s in java_block_stmts(falt) {
                                            lift_java_stmt(
                                                s,
                                                bytes,
                                                schema,
                                                &mut loc_fail,
                                                &mut al,
                                                &mut on_fail_stmts,
                                                Some(&mut pf),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            out.push(TvQuorumArm {
                checkpoint_label: cp_label,
                captured_vars: cap_vars,
                required_k,
                branch_count,
                checks_bounds,
                checks_dup_bit,
                on_met_stmts,
                on_amb_stmts,
                on_fail_stmts,
            });
        }
    }
}

fn extract_java_port(
    body: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvEffectApply>,
) {
    for st in java_block_stmts(body) {
        if st.kind() != "switch_expression" {
            continue;
        }
        let Some(sw_body) = st.child_by_field_name("body") else {
            continue;
        };
        let mut c = sw_body.walk();
        for grp in sw_body.named_children(&mut c) {
            if grp.kind() != "switch_block_statement_group" {
                continue;
            }
            let Some(label) = java_switch_label_text(grp, bytes) else {
                continue;
            };
            let Some(eff_name) = schema.effect_variants.get(label).cloned() else {
                continue;
            };
            for ist in java_switch_group_stmts(grp) {
                if ist.kind() == "if_statement"
                    && let Some(cond) = ist.child_by_field_name("condition")
                    && txt(cond, bytes).contains("EffectOutcomeKind.")
                    && txt(cond, bytes).contains("Ok")
                    && let Some(cons) = ist.child_by_field_name("consequence")
                {
                    let mut params = Vec::new();
                    let mut locals = BTreeSet::new();
                    let mut aliases = BTreeMap::new();
                    let mut apply_on_ok = Vec::new();
                    for cs in java_block_stmts(cons) {
                        if cs.kind() == "local_variable_declaration"
                            && let Some((vn, init_n)) = java_var_decl(cs, bytes)
                            && txt(init_n, bytes).trim().starts_with("eff.")
                        {
                            let canon = camel_to_snake(&vn);
                            params.push(canon.clone());
                            locals.insert(canon.clone());
                            aliases.insert(vn, canon);
                            continue;
                        }
                        lift_java_stmt(
                            cs,
                            bytes,
                            schema,
                            &mut locals,
                            &mut aliases,
                            &mut apply_on_ok,
                            None,
                        );
                    }
                    if !apply_on_ok.is_empty() {
                        out.push(TvEffectApply {
                            effect_name: eff_name.clone(),
                            params,
                            apply_on_ok,
                            apply_on_ambiguous: Vec::new(),
                        });
                    }
                }
            }
        }
    }
}

fn lift_java_stmt(
    st: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &mut BTreeSet<String>,
    aliases: &mut BTreeMap<String, String>,
    out: &mut Vec<TvStmt>,
    mut pending_frame: Option<&mut Option<(String, TvFrameCtor)>>,
) {
    match st.kind() {
        "local_variable_declaration" => {
            if let Some((vn, init_n)) = java_var_decl(st, bytes) {
                // `CheckpointFrame nextFrame = new CheckpointFrame("v1_bump");`
                if init_n.kind() == "object_creation_expression"
                    && txt(init_n, bytes).contains("new CheckpointFrame(")
                    && let Some(args) = init_n.child_by_field_name("arguments")
                    && let Some(a0) = args.named_child(0)
                {
                    let step_str = unquote_java(txt(a0, bytes));
                    if let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() {
                        let ctor = TvFrameCtor {
                            checkpoint_label: cp_label,
                            fields: Vec::new(),
                            is_quorum: false,
                        };
                        if let Some(pf) = pending_frame.as_deref_mut() {
                            *pf = Some((vn, ctor));
                        } else {
                            // Store directly on flow-level pending frame via synthetic local
                            // (flow arms pass None; handle inline below if needed!)
                            out.push(TvStmt::SetFrame { frame: Some(ctor) });
                        }
                        return;
                    }
                }
                let canon = camel_to_snake(&vn);
                let e = lift_java_expr_mapped(init_n, bytes, schema, locals, aliases, None);
                locals.insert(canon.clone());
                aliases.insert(vn, canon.clone());
                out.push(TvStmt::Let {
                    name: canon,
                    expr: e,
                });
            }
        }
        "expression_statement" => {
            let Some(ex) = st.named_child(0) else { return };
            match ex.kind() {
                "assignment_expression" => {
                    let (Some(lhs), Some(rhs)) = (
                        ex.child_by_field_name("left"),
                        ex.child_by_field_name("right"),
                    ) else {
                        return;
                    };
                    let lt = txt(lhs, bytes).trim();
                    let rt = txt(rhs, bytes).trim();
                    if lt == "activeFrame" {
                        if rt == "null" {
                            out.push(TvStmt::SetFrame { frame: None });
                        } else if let Some(pf) = pending_frame.as_deref_mut()
                            && let Some((_, ctor)) = pf.take()
                        {
                            out.push(TvStmt::SetFrame { frame: Some(ctor) });
                        }
                        return;
                    }
                    if lt == "finished" {
                        out.push(TvStmt::SetFinished);
                        return;
                    }
                    // `nextFrame.bumpOld = old;`
                    if let Some((obj, fld)) = lt.split_once('.') {
                        if obj == "nextFrame" || obj == "restored" {
                            let val_e = lift_java_expr_mapped(
                                rhs, bytes, schema, locals, aliases, None,
                            );
                            if let Some(pf) = pending_frame.as_deref_mut()
                                && let Some((_, ctor)) = pf.as_mut()
                            {
                                if fld.starts_with("quorum") {
                                    ctor.is_quorum = true;
                                } else {
                                    let canon_l = schema
                                        .cp_local_aliases
                                        .get(&ctor.checkpoint_label)
                                        .and_then(|m| m.get(fld).cloned())
                                        .unwrap_or_else(|| camel_to_snake(fld));
                                    ctor.fields.push((canon_l, val_e));
                                }
                                return;
                            }
                            // Flow arm inline update of last SetFrame
                            if let Some(TvStmt::SetFrame { frame: Some(ctor) }) = out.last_mut() {
                                if fld.starts_with("quorum") {
                                    ctor.is_quorum = true;
                                } else {
                                    let canon_l = schema
                                        .cp_local_aliases
                                        .get(&ctor.checkpoint_label)
                                        .and_then(|m| m.get(fld).cloned())
                                        .unwrap_or_else(|| camel_to_snake(fld));
                                    ctor.fields.push((canon_l, val_e));
                                }
                                return;
                            }
                        }
                        if obj == "state"
                            && let Some(canon_f) = schema.resolve_field(fld)
                        {
                            let hint = schema.fields.get(&canon_f);
                            out.push(TvStmt::AssignField {
                                field: canon_f,
                                expr: lift_java_expr_mapped(
                                    rhs, bytes, schema, locals, aliases, hint,
                                ),
                            });
                        }
                    }
                }
                "method_invocation" => {
                    let mname = ex
                        .child_by_field_name("name")
                        .map(|n| txt(n, bytes).trim())
                        .unwrap_or("");
                    let obj = ex.child_by_field_name("object");
                    let args_n = ex.child_by_field_name("arguments");
                    let args: Vec<Node<'_>> = args_n
                        .map(|a| {
                            let mut c = a.walk();
                            a.named_children(&mut c).collect()
                        })
                        .unwrap_or_default();
                    if let Some(obj_n) = obj {
                        let ot = txt(obj_n, bytes).trim();
                        if ot == "effects" && mname == "add" && args.len() == 1 {
                            if let Some((en, eargs)) =
                                lift_java_effect_call(args[0], bytes, schema, locals, aliases)
                            {
                                out.push(TvStmt::EmitEffect {
                                    effect_name: en,
                                    args: eargs,
                                });
                            }
                            return;
                        }
                        if let Some(fld) = ot.strip_prefix("state.")
                            && let Some(canon_f) = schema.resolve_field(fld)
                        {
                            let elem_hint = match schema.fields.get(&canon_f) {
                                Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                                _ => None,
                            };
                            if mname == "add" && args.len() == 1 {
                                out.push(TvStmt::SetInsert {
                                    field: canon_f,
                                    elem: lift_java_expr_mapped(
                                        args[0], bytes, schema, locals, aliases, elem_hint,
                                    ),
                                });
                            } else if mname == "remove" && args.len() == 1 {
                                out.push(TvStmt::SetRemove {
                                    field: canon_f,
                                    elem: lift_java_expr_mapped(
                                        args[0], bytes, schema, locals, aliases, elem_hint,
                                    ),
                                });
                            } else if mname == "put" && args.len() == 2 {
                                let (kh, vh) = match schema.fields.get(&canon_f) {
                                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                                    _ => (None, None),
                                };
                                out.push(TvStmt::MapInsert {
                                    field: canon_f,
                                    key: lift_java_expr_mapped(
                                        args[0], bytes, schema, locals, aliases, kh,
                                    ),
                                    val: lift_java_expr_mapped(
                                        args[1], bytes, schema, locals, aliases, vh,
                                    ),
                                });
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        "if_statement" => {
            let Some(cond) = st.child_by_field_name("condition") else {
                return;
            };
            let c = lift_java_expr_mapped(
                cond,
                bytes,
                schema,
                locals,
                aliases,
                Some(&TypeExpr::Bool),
            );
            let mut then_locals = locals.clone();
            let mut then_aliases = aliases.clone();
            let mut then_stmts = Vec::new();
            let mut pf1 = None;
            if let Some(cons) = st.child_by_field_name("consequence") {
                if cons.kind() == "block" {
                    for s in java_block_stmts(cons) {
                        lift_java_stmt(
                            s,
                            bytes,
                            schema,
                            &mut then_locals,
                            &mut then_aliases,
                            &mut then_stmts,
                            Some(&mut pf1),
                        );
                    }
                } else {
                    lift_java_stmt(
                        cons,
                        bytes,
                        schema,
                        &mut then_locals,
                        &mut then_aliases,
                        &mut then_stmts,
                        Some(&mut pf1),
                    );
                }
            }
            let mut else_stmts = Vec::new();
            if let Some(alt) = st.child_by_field_name("alternative") {
                let mut else_locals = locals.clone();
                let mut else_aliases = aliases.clone();
                let mut pf2 = None;
                if alt.kind() == "block" {
                    for s in java_block_stmts(alt) {
                        lift_java_stmt(
                            s,
                            bytes,
                            schema,
                            &mut else_locals,
                            &mut else_aliases,
                            &mut else_stmts,
                            Some(&mut pf2),
                        );
                    }
                } else {
                    lift_java_stmt(
                        alt,
                        bytes,
                        schema,
                        &mut else_locals,
                        &mut else_aliases,
                        &mut else_stmts,
                        Some(&mut pf2),
                    );
                }
            }
            out.push(TvStmt::If {
                cond: c,
                then_stmts,
                else_stmts,
            });
        }
        "throw_statement" => {
            out.push(TvStmt::Reject("throw".to_string()));
        }
        "block" => {
            for s in java_block_stmts(st) {
                lift_java_stmt(s, bytes, schema, locals, aliases, out, pending_frame.as_deref_mut());
            }
        }
        _ => {}
    }
}

fn lift_java_effect_call(
    n: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
) -> Option<(String, Vec<(String, TvExpr)>)> {
    if n.kind() != "method_invocation" {
        return None;
    }
    let mname = n.child_by_field_name("name").map(|x| txt(x, bytes).trim())?;
    let eff_name = schema
        .effect_variants
        .values()
        .find(|e| to_camel_case(e) == mname || e.as_str() == mname)?
        .clone();
    let param_names = schema.effect_params.get(&eff_name).cloned().unwrap_or_default();
    let mut args = Vec::new();
    if let Some(an) = n.child_by_field_name("arguments") {
        let mut c = an.walk();
        for (idx, a) in an.named_children(&mut c).enumerate() {
            let pname = param_names
                .get(idx)
                .cloned()
                .unwrap_or_else(|| format!("arg{idx}"));
            args.push((
                pname,
                lift_java_expr_mapped(a, bytes, schema, locals, aliases, None),
            ));
        }
    }
    Some((eff_name, args))
}

fn lift_java_expr(
    n: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
    type_hint: Option<&TypeExpr>,
) -> TvExpr {
    lift_java_expr_mapped(n, bytes, schema, locals, &BTreeMap::new(), type_hint)
}

fn lift_java_expr_mapped(
    n: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
    type_hint: Option<&TypeExpr>,
) -> TvExpr {
    let n = unwrap_java_parens(n);
    match n.kind() {
        "true" => TvExpr::BoolLit(true),
        "false" => TvExpr::BoolLit(false),
        "null_literal" => TvExpr::NoneLit,
        "decimal_integer_literal" => {
            let t = txt(n, bytes).trim().trim_end_matches(['L', 'l']);
            TvExpr::IntLit(t.parse::<u64>().unwrap_or(0))
        }
        "string_literal" => TvExpr::StrLit(unquote_java(txt(n, bytes))),
        "cast_expression" => {
            if let Some(val) = n.child_by_field_name("value") {
                lift_java_expr_mapped(val, bytes, schema, locals, aliases, type_hint)
            } else {
                TvExpr::Unrecognized(txt(n, bytes).to_string())
            }
        }
        "identifier" => {
            let id = txt(n, bytes).trim();
            if let Some(mapped) = aliases.get(id) {
                return TvExpr::LocalVar(mapped.clone());
            }
            let sn = camel_to_snake(id);
            if locals.contains(&sn) {
                return TvExpr::LocalVar(sn);
            }
            TvExpr::LocalVar(id.to_string())
        }
        "field_access" => {
            let (Some(obj), Some(fld)) = (
                n.child_by_field_name("object"),
                n.child_by_field_name("field"),
            ) else {
                return TvExpr::Unrecognized(txt(n, bytes).to_string());
            };
            let ot = txt(obj, bytes).trim();
            let ft = txt(fld, bytes).trim();
            if ot == "state"
                && let Some(canon_f) = schema.resolve_field(ft)
            {
                return TvExpr::StateField(canon_f);
            }
            if let Some((en, var)) = schema.resolve_enum_variant(Some(ot), ft) {
                return TvExpr::EnumLit {
                    enum_name: en,
                    variant: var,
                };
            }
            TvExpr::FieldAccess {
                base: Box::new(lift_java_expr_mapped(
                    obj, bytes, schema, locals, aliases, None,
                )),
                field: camel_to_snake(ft),
            }
        }
        "unary_expression" => {
            let t = txt(n, bytes).trim_start();
            if t.starts_with('!')
                && let Some(op) = n.child_by_field_name("operand")
            {
                return TvExpr::Not(Box::new(lift_java_expr_mapped(
                    op,
                    bytes,
                    schema,
                    locals,
                    aliases,
                    Some(&TypeExpr::Bool),
                )));
            }
            TvExpr::Unrecognized(t.to_string())
        }
        "binary_expression" => {
            let (Some(l), Some(opn), Some(r)) = (
                n.child_by_field_name("left"),
                n.child_by_field_name("operator"),
                n.child_by_field_name("right"),
            ) else {
                return TvExpr::Unrecognized(txt(n, bytes).to_string());
            };
            let op = match txt(opn, bytes).trim() {
                "==" => TvBinOp::Eq,
                "!=" => TvBinOp::Ne,
                "<" => TvBinOp::Lt,
                "<=" => TvBinOp::Le,
                ">" => TvBinOp::Gt,
                ">=" => TvBinOp::Ge,
                "&&" => TvBinOp::And,
                "||" => TvBinOp::Or,
                "+" => TvBinOp::Add,
                "-" => TvBinOp::Sub,
                _ => return TvExpr::Unrecognized(txt(n, bytes).to_string()),
            };
            TvExpr::BinOp {
                op,
                lhs: Box::new(lift_java_expr_mapped(l, bytes, schema, locals, aliases, None)),
                rhs: Box::new(lift_java_expr_mapped(r, bytes, schema, locals, aliases, None)),
            }
        }
        "ternary_expression" => {
            let (Some(c), Some(t), Some(e)) = (
                n.child_by_field_name("condition"),
                n.child_by_field_name("consequence"),
                n.child_by_field_name("alternative"),
            ) else {
                return TvExpr::Unrecognized(txt(n, bytes).to_string());
            };
            TvExpr::IfExpr {
                cond: Box::new(lift_java_expr_mapped(
                    c,
                    bytes,
                    schema,
                    locals,
                    aliases,
                    Some(&TypeExpr::Bool),
                )),
                then_expr: Box::new(lift_java_expr_mapped(
                    t, bytes, schema, locals, aliases, type_hint,
                )),
                else_expr: Box::new(lift_java_expr_mapped(
                    e, bytes, schema, locals, aliases, type_hint,
                )),
            }
        }
        "object_creation_expression" => {
            let ty_t = n
                .child_by_field_name("type")
                .map(|x| txt(x, bytes).trim())
                .unwrap_or("");
            let args: Vec<Node<'_>> = n
                .child_by_field_name("arguments")
                .map(|a| {
                    let mut c = a.walk();
                    a.named_children(&mut c).collect()
                })
                .unwrap_or_default();
            if ty_t.starts_with("LinkedHashMap") {
                return TvExpr::MapEmpty;
            }
            if ty_t.starts_with("LinkedHashSet") {
                let enum_name = match type_hint {
                    Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                        TypeExpr::Named(en) => en.clone(),
                        _ => String::new(),
                    },
                    _ => String::new(),
                };
                if args.is_empty() {
                    return TvExpr::SetEmpty { enum_name };
                }
                // `new LinkedHashSet<>(Arrays.asList(NodeId.NodeA, ...))`
                if args.len() == 1 && args[0].kind() == "method_invocation" {
                    let elems: Vec<TvExpr> = args[0]
                        .child_by_field_name("arguments")
                        .map(|ia| {
                            let mut ic = ia.walk();
                            ia.named_children(&mut ic)
                                .map(|el| {
                                    lift_java_expr_mapped(el, bytes, schema, locals, aliases, None)
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                    if elems.is_empty() {
                        return TvExpr::SetEmpty { enum_name };
                    }
                    return TvExpr::SetLit { enum_name, elems };
                }
            }
            if ty_t.starts_with("Secret") && args.len() == 1 {
                return TvExpr::SecretWrap(Box::new(lift_java_expr_mapped(
                    args[0], bytes, schema, locals, aliases, None,
                )));
            }
            if let Some(sfields) = schema.structs.get(ty_t) {
                let fields = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        let fnm = sfields
                            .get(i)
                            .cloned()
                            .unwrap_or_else(|| format!("f{i}"));
                        (
                            fnm,
                            lift_java_expr_mapped(*a, bytes, schema, locals, aliases, None),
                        )
                    })
                    .collect();
                return TvExpr::StructLit {
                    struct_name: ty_t.to_string(),
                    fields,
                };
            }
            TvExpr::Unrecognized(txt(n, bytes).to_string())
        }
        "method_invocation" => {
            let mname = n
                .child_by_field_name("name")
                .map(|x| txt(x, bytes).trim())
                .unwrap_or("");
            let obj = n.child_by_field_name("object");
            let args: Vec<Node<'_>> = n
                .child_by_field_name("arguments")
                .map(|a| {
                    let mut c = a.walk();
                    a.named_children(&mut c).collect()
                })
                .unwrap_or_default();
            if let Some(obj_n) = obj {
                let ot = txt(obj_n, bytes).trim();
                if ot == "Objects" && mname == "equals" && args.len() == 2 {
                    return TvExpr::BinOp {
                        op: TvBinOp::Eq,
                        lhs: Box::new(lift_java_expr_mapped(
                            args[0], bytes, schema, locals, aliases, None,
                        )),
                        rhs: Box::new(lift_java_expr_mapped(
                            args[1], bytes, schema, locals, aliases, None,
                        )),
                    };
                }
                if ot == "Math" && mname == "max" && args.len() == 2 {
                    return lift_java_expr_mapped(args[1], bytes, schema, locals, aliases, type_hint);
                }
                if ot == "Optional" && mname == "empty" {
                    return TvExpr::NoneLit;
                }
                if ot == "Optional" && (mname == "of" || mname == "ofNullable") && args.len() == 1 {
                    return TvExpr::SomeExpr(Box::new(lift_java_expr_mapped(
                        args[0], bytes, schema, locals, aliases, None,
                    )));
                }
                if ot == "Secret" && mname == "of" && args.len() == 1 {
                    return TvExpr::SecretWrap(Box::new(lift_java_expr_mapped(
                        args[0], bytes, schema, locals, aliases, None,
                    )));
                }
                if mname == "size" && args.is_empty() {
                    return TvExpr::SetLen(Box::new(lift_java_expr_mapped(
                        obj_n, bytes, schema, locals, aliases, None,
                    )));
                }
                if mname == "contains" && args.len() == 1 {
                    return TvExpr::SetContains {
                        target: Box::new(lift_java_expr_mapped(
                            obj_n, bytes, schema, locals, aliases, None,
                        )),
                        elem: Box::new(lift_java_expr_mapped(
                            args[0], bytes, schema, locals, aliases, None,
                        )),
                    };
                }
                if mname == "containsKey" && args.len() == 1 {
                    return TvExpr::MapContainsKey {
                        target: Box::new(lift_java_expr_mapped(
                            obj_n, bytes, schema, locals, aliases, None,
                        )),
                        key: Box::new(lift_java_expr_mapped(
                            args[0], bytes, schema, locals, aliases, None,
                        )),
                    };
                }
                if mname == "get" && args.len() == 1 {
                    return TvExpr::MapGet {
                        target: Box::new(lift_java_expr_mapped(
                            obj_n, bytes, schema, locals, aliases, None,
                        )),
                        key: Box::new(lift_java_expr_mapped(
                            args[0], bytes, schema, locals, aliases, None,
                        )),
                    };
                }
                if mname == "isPresent" && args.is_empty() {
                    return TvExpr::OptionIsSome(Box::new(lift_java_expr_mapped(
                        obj_n, bytes, schema, locals, aliases, None,
                    )));
                }
                if mname == "isEmpty" && args.is_empty() {
                    return TvExpr::OptionIsNone(Box::new(lift_java_expr_mapped(
                        obj_n, bytes, schema, locals, aliases, None,
                    )));
                }
                if mname == "exposeForAuthorizedEffect" && args.is_empty() {
                    return lift_java_expr_mapped(obj_n, bytes, schema, locals, aliases, type_hint);
                }
                if (mname == "allMatch" || mname == "anyMatch")
                    && args.len() == 1
                    && args[0].kind() == "lambda_expression"
                    && let Some(q) = extract_java_quantifier(
                        mname == "allMatch",
                        obj_n,
                        args[0],
                        bytes,
                        schema,
                        locals,
                        aliases,
                    )
                {
                    return q;
                }
            }
            if (mname == "ilvmSub" || mname == "ilvmSubU64") && args.len() == 2 {
                return TvExpr::BinOp {
                    op: TvBinOp::Sub,
                    lhs: Box::new(lift_java_expr_mapped(
                        args[0], bytes, schema, locals, aliases, None,
                    )),
                    rhs: Box::new(lift_java_expr_mapped(
                        args[1], bytes, schema, locals, aliases, None,
                    )),
                };
            }
            if mname == "ilvmSetOf" {
                let enum_name = match type_hint {
                    Some(TypeExpr::Set(inner)) => match inner.as_ref() {
                        TypeExpr::Named(en) => en.clone(),
                        _ => String::new(),
                    },
                    _ => String::new(),
                };
                if args.is_empty() {
                    return TvExpr::SetEmpty { enum_name };
                }
                let elems = args
                    .iter()
                    .map(|a| lift_java_expr_mapped(*a, bytes, schema, locals, aliases, None))
                    .collect();
                return TvExpr::SetLit { enum_name, elems };
            }
            if let Some(canon) = schema.fn_aliases.get(mname) {
                return TvExpr::FnCall {
                    name: canon.clone(),
                    args: args
                        .iter()
                        .map(|a| lift_java_expr_mapped(*a, bytes, schema, locals, aliases, None))
                        .collect(),
                };
            }
            TvExpr::Unrecognized(txt(n, bytes).to_string())
        }
        _ => TvExpr::Unrecognized(txt(n, bytes).to_string()),
    }
}

fn camel_to_snake(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for (i, ch) in s.chars().enumerate() {
        if ch.is_ascii_uppercase() {
            if i > 0 {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
}

fn extract_java_quantifier(
    is_forall: bool,
    stream_obj: Node<'_>,
    lambda: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
) -> Option<TvExpr> {
    let param_n = lambda.child_by_field_name("parameters")?;
    let var = txt(param_n, bytes)
        .trim()
        .trim_matches(|c| c == '(' || c == ')')
        .trim()
        .to_string();
    let body_n = lambda.child_by_field_name("body")?;

    // Unwrap `.stream()` or `Arrays.stream(E.values())` or `(dom).keySet().stream()`
    let domain = if stream_obj.kind() == "method_invocation" {
        let sm = stream_obj
            .child_by_field_name("name")
            .map(|x| txt(x, bytes).trim())
            .unwrap_or("");
        if sm == "stream" {
            let so = stream_obj.child_by_field_name("object")?;
            if txt(so, bytes).trim() == "Arrays" {
                let a0 = stream_obj.child_by_field_name("arguments")?.named_child(0)?;
                let ename = a0
                    .child_by_field_name("object")
                    .map(|x| txt(x, bytes).trim().to_string())?;
                TvExpr::EnumAll(ename)
            } else if so.kind() == "method_invocation"
                && so
                    .child_by_field_name("name")
                    .map(|x| txt(x, bytes).trim())
                    == Some("keySet")
            {
                let inner = so.child_by_field_name("object")?;
                lift_java_expr_mapped(inner, bytes, schema, locals, aliases, None)
            } else {
                lift_java_expr_mapped(so, bytes, schema, locals, aliases, None)
            }
        } else {
            return None;
        }
    } else {
        return None;
    };

    let mut q_locals = locals.clone();
    q_locals.insert(var.clone());
    let body = lift_java_expr_mapped(body_n, bytes, schema, &q_locals, aliases, Some(&TypeExpr::Bool));
    Some(TvExpr::Quantifier {
        is_forall,
        var,
        domain: Box::new(domain),
        body: Box::new(body),
    })
}
