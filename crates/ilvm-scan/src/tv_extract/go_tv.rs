//! Independent Go AST Translation-Validation extractor backed by `tree-sitter-go`.
//!
//! Parses the ACTUAL emitted `.go` file (`InitialState`, `CheckInvariants`, `(*Machine).Step`,
//! `(*InMemoryPort).Execute`) directly from the tree-sitter Go syntax tree.

use std::collections::{BTreeMap, BTreeSet};

use ilvm_core::ast::TypeExpr;
use ilvm_core::tv::{
    TvBinOp, TvEffectApply, TvExpr, TvExtractedModel, TvFlowArm, TvFrameCtor, TvInvariantCheck,
    TvLanguage, TvOutcomeKind, TvQuorumArm, TvResumeArm, TvStmt, TvTypeSchema,
};
use tree_sitter::{Node, Parser};

pub fn extract_go_tv(
    source_label: &str,
    src: &str,
    schema: &TvTypeSchema,
) -> Result<TvExtractedModel, String> {
    let mut parser = Parser::new();
    parser
        .set_language(&tree_sitter_go::LANGUAGE.into())
        .map_err(|e| format!("tree-sitter-go init error: {e}"))?;
    let tree = parser
        .parse(src, None)
        .ok_or_else(|| "tree-sitter-go failed to parse source".to_string())?;
    let root = tree.root_node();

    let mut model = TvExtractedModel {
        language: TvLanguage::Go,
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

    let bytes = src.as_bytes();
    let mut cursor = root.walk();
    for child in root.named_children(&mut cursor) {
        match child.kind() {
            "function_declaration" => {
                let name = child
                    .child_by_field_name("name")
                    .map(|n| txt(n, bytes))
                    .unwrap_or_default();
                let Some(body) = child.child_by_field_name("body") else {
                    continue;
                };
                if name == "InitialState" {
                    extract_go_initial(body, bytes, schema, &mut model.initial_fields);
                } else if name == "CheckInvariants" {
                    extract_go_invariants(body, bytes, schema, &mut model.invariants);
                }
            }
            "method_declaration" => {
                let name = child
                    .child_by_field_name("name")
                    .map(|n| txt(n, bytes))
                    .unwrap_or_default();
                let recv = child
                    .child_by_field_name("receiver")
                    .map(|n| txt(n, bytes))
                    .unwrap_or_default();
                let Some(body) = child.child_by_field_name("body") else {
                    continue;
                };
                if recv.contains("Machine") && name == "Step" {
                    extract_go_step(body, bytes, schema, &mut model);
                } else if recv.contains("InMemoryPort") && name == "Execute" {
                    extract_go_port(body, bytes, schema, &mut model.effect_applies);
                }
            }
            _ => {}
        }
    }

    Ok(model)
}

fn txt<'a>(node: Node<'a>, bytes: &'a [u8]) -> &'a str {
    node.utf8_text(bytes).unwrap_or("")
}

fn unquote_go(s: &str) -> String {
    let t = s.trim();
    if (t.starts_with('"') && t.ends_with('"')) || (t.starts_with('`') && t.ends_with('`')) {
        t[1..t.len() - 1].replace("\\\"", "\"")
    } else {
        t.to_string()
    }
}

fn unwrap_go_parens<'a>(mut n: Node<'a>) -> Node<'a> {
    while n.kind() == "parenthesized_expression" {
        if let Some(c) = n.named_child(0) {
            n = c;
        } else {
            break;
        }
    }
    n
}

fn block_stmts<'a>(block: Node<'a>) -> Vec<Node<'a>> {
    let mut out = Vec::new();
    let mut c = block.walk();
    for ch in block.named_children(&mut c) {
        if ch.kind() == "statement_list" {
            let mut sc = ch.walk();
            for st in ch.named_children(&mut sc) {
                out.push(st);
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn extract_go_initial(
    body: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut BTreeMap<String, TvExpr>,
) {
    let empty_locals = BTreeSet::new();
    for st in block_stmts(body) {
        if st.kind() == "return_statement"
            && let Some(el) = st.named_child(0)
            && let Some(expr) = if el.kind() == "expression_list" {
                el.named_child(0)
            } else {
                Some(el)
            }
            && expr.kind() == "composite_literal"
            && let Some(lv) = expr.child_by_field_name("body")
        {
            let mut c = lv.walk();
            for ke in lv.named_children(&mut c) {
                if ke.kind() == "keyed_element" && ke.named_child_count() >= 2 {
                    let k = txt(ke.named_child(0).unwrap(), bytes).trim();
                    let val_node = ke.named_child(1).unwrap();
                    let vnode = if val_node.kind() == "literal_element" {
                        val_node.named_child(0).unwrap_or(val_node)
                    } else {
                        val_node
                    };
                    if let Some(canon_f) = schema.resolve_field(k) {
                        let hint = schema.fields.get(&canon_f);
                        out.insert(
                            canon_f,
                            lift_go_expr(vnode, bytes, schema, &empty_locals, hint),
                        );
                    }
                }
            }
        }
    }
}

fn extract_go_invariants(
    body: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvInvariantCheck>,
) {
    let empty_locals = BTreeSet::new();
    for st in block_stmts(body) {
        if st.kind() == "if_statement"
            && let Some(cond) = st.child_by_field_name("condition")
            && let Some(cons) = st.child_by_field_name("consequence")
        {
            let cu = unwrap_go_parens(cond);
            if cu.kind() == "unary_expression"
                && txt(cu, bytes).trim_start().starts_with('!')
                && let Some(inner) = cu.child_by_field_name("operand")
                && let Some(id) = find_go_inv_id(cons, bytes)
            {
                out.push(TvInvariantCheck {
                    id,
                    expr: lift_go_expr(inner, bytes, schema, &empty_locals, Some(&TypeExpr::Bool)),
                });
            }
        }
    }
}

fn find_go_inv_id(node: Node<'_>, bytes: &[u8]) -> Option<String> {
    let s = txt(node, bytes);
    let idx = s.find("ID:")?;
    let rest = s[idx + 3..].trim_start();
    if let Some(r2) = rest.strip_prefix('"')
        && let Some(end) = r2.find('"')
    {
        return Some(r2[..end].to_string());
    }
    None
}

fn extract_go_step(
    body: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    model: &mut TvExtractedModel,
) {
    for st in block_stmts(body) {
        if st.kind() != "expression_switch_statement" {
            continue;
        }
        let mut c = st.walk();
        for ch in st.named_children(&mut c) {
            if ch.kind() != "expression_case" {
                continue;
            }
            let Some(val_n) = ch.child_by_field_name("value") else {
                continue;
            };
            let case_key = txt(val_n, bytes).trim();
            let cstmts = case_body_stmts(ch);
            if case_key == "InputResume" {
                extract_go_resume(&cstmts, bytes, schema, &mut model.resume_arms);
            } else if case_key == "InputResumeBranch" {
                extract_go_resume_branch(&cstmts, bytes, schema, &mut model.quorum_arms);
            } else if let Some(flow_name) = schema.flow_variants.get(case_key) {
                model
                    .flow_arms
                    .push(extract_go_flow_arm(flow_name, &cstmts, bytes, schema));
            } else if let Some(intr_name) = schema.interrupt_variants.get(case_key) {
                extract_go_interrupt(intr_name, &cstmts, bytes, schema, &mut model.interrupt_arms);
            }
        }
    }
}

fn case_body_stmts<'a>(case_node: Node<'a>) -> Vec<Node<'a>> {
    let mut out = Vec::new();
    let mut c = case_node.walk();
    for ch in case_node.named_children(&mut c) {
        if ch.kind() == "expression_list" {
            continue;
        }
        if ch.kind() == "statement_list" {
            let mut sc = ch.walk();
            for st in ch.named_children(&mut sc) {
                out.push(st);
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn is_go_return_err(node: Node<'_>, bytes: &[u8]) -> bool {
    let t = txt(node, bytes);
    t.contains("return ") && t.contains("errors.New(")
}

fn extract_go_flow_arm(
    flow_name: &str,
    stmts: &[Node<'_>],
    bytes: &[u8],
    schema: &TvTypeSchema,
) -> TvFlowArm {
    let mut requires_idle = false;
    let mut params = Vec::new();
    let mut locals = BTreeSet::new();
    let mut guards = Vec::new();
    let mut lifted = Vec::new();

    for &st in stmts {
        if st.kind() == "if_statement"
            && st.child_by_field_name("alternative").is_none()
            && let Some(cons) = st.child_by_field_name("consequence")
            && is_go_return_err(cons, bytes)
            && let Some(cond) = st.child_by_field_name("condition")
        {
            let ct = txt(cond, bytes).trim();
            if ct == "activeFrame != nil" {
                requires_idle = true;
                continue;
            }
            let cu = unwrap_go_parens(cond);
            if cu.kind() == "unary_expression"
                && txt(cu, bytes).trim_start().starts_with('!')
                && let Some(inner) = cu.child_by_field_name("operand")
            {
                guards.push(lift_go_expr(
                    inner,
                    bytes,
                    schema,
                    &locals,
                    Some(&TypeExpr::Bool),
                ));
                continue;
            }
            guards.push(TvExpr::Not(Box::new(lift_go_expr(
                cond,
                bytes,
                schema,
                &locals,
                Some(&TypeExpr::Bool),
            ))));
            continue;
        }
        if st.kind() == "short_var_declaration"
            && let (Some(lhs), Some(rhs)) = (
                st.child_by_field_name("left"),
                st.child_by_field_name("right"),
            )
        {
            let lt = txt(lhs, bytes).trim();
            let rt = txt(rhs, bytes).trim();
            if rt.starts_with("input.") {
                params.push(lt.to_string());
                locals.insert(lt.to_string());
                continue;
            }
        }
        lift_go_stmt(st, bytes, schema, &mut locals, &mut lifted);
    }

    TvFlowArm {
        flow_name: flow_name.to_string(),
        requires_idle,
        params,
        guards,
        stmts: lifted,
    }
}

fn extract_go_resume(
    stmts: &[Node<'_>],
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvResumeArm>,
) {
    for &st in stmts {
        if st.kind() != "expression_switch_statement" {
            continue;
        }
        let mut c = st.walk();
        for ch in st.named_children(&mut c) {
            if ch.kind() != "expression_case" {
                continue;
            }
            let Some(val_n) = ch.child_by_field_name("value") else {
                continue;
            };
            let step_str = unquote_go(txt(val_n, bytes));
            let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() else {
                continue;
            };
            let inner = case_body_stmts(ch);
            let mut cap_vars = Vec::new();
            for ist in inner {
                if ist.kind() == "short_var_declaration"
                    && let (Some(lhs), Some(rhs)) = (
                        ist.child_by_field_name("left"),
                        ist.child_by_field_name("right"),
                    )
                    && txt(rhs, bytes).trim().starts_with("frame.")
                {
                    cap_vars.push(txt(lhs, bytes).trim().to_string());
                } else if ist.kind() == "expression_switch_statement" {
                    let mut oc = ist.walk();
                    for ocase in ist.named_children(&mut oc) {
                        if ocase.kind() != "expression_case" {
                            continue;
                        }
                        let Some(ov) = ocase.child_by_field_name("value") else {
                            continue;
                        };
                        let okind_str = txt(ov, bytes).trim();
                        let oinner = case_body_stmts(ocase);
                        let mut locals: BTreeSet<String> = cap_vars.iter().cloned().collect();
                        let mut bind_var: Option<String> = None;
                        let mut code_var: Option<String> = None;
                        let mut lifted = Vec::new();

                        for ost in oinner {
                            if ost.kind() == "short_var_declaration"
                                && let (Some(lhs), Some(rhs)) = (
                                    ost.child_by_field_name("left"),
                                    ost.child_by_field_name("right"),
                                )
                            {
                                let lt = txt(lhs, bytes).trim();
                                let rt = txt(rhs, bytes).trim();
                                if rt.starts_with("input.Outcome.") {
                                    if rt.ends_with("Code") {
                                        code_var = Some(lt.to_string());
                                    } else {
                                        bind_var = Some(lt.to_string());
                                    }
                                    locals.insert(lt.to_string());
                                    continue;
                                }
                            }
                            lift_go_stmt(ost, bytes, schema, &mut locals, &mut lifted);
                        }

                        let outcome = if okind_str == "OutcomeRejected" {
                            TvOutcomeKind::Rejected {
                                effect_name: None,
                                code_var,
                            }
                        } else if okind_str == "OutcomeAmbiguous" {
                            TvOutcomeKind::Ambiguous
                        } else if okind_str == "OutcomeCancel" {
                            TvOutcomeKind::Cancel
                        } else if okind_str == "OutcomeStaleRead" {
                            TvOutcomeKind::StaleRead { bind_var }
                        } else if let Some(en) = schema.outcome_ok_variants.get(okind_str) {
                            TvOutcomeKind::EffectOk {
                                effect_name: en.clone(),
                                bind_var,
                            }
                        } else if let Some(en) = schema.outcome_rej_variants.get(okind_str) {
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

fn extract_go_interrupt(
    intr_name: &str,
    stmts: &[Node<'_>],
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvResumeArm>,
) {
    for &st in stmts {
        if st.kind() != "expression_switch_statement" {
            continue;
        }
        let mut c = st.walk();
        for ch in st.named_children(&mut c) {
            if ch.kind() != "expression_case" {
                continue;
            }
            let Some(val_n) = ch.child_by_field_name("value") else {
                continue;
            };
            let step_str = unquote_go(txt(val_n, bytes));
            let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() else {
                continue;
            };
            let inner = case_body_stmts(ch);
            let mut cap_vars = Vec::new();
            let mut locals = BTreeSet::new();
            let mut lifted = Vec::new();
            for ist in inner {
                if ist.kind() == "short_var_declaration"
                    && let (Some(lhs), Some(rhs)) = (
                        ist.child_by_field_name("left"),
                        ist.child_by_field_name("right"),
                    )
                    && txt(rhs, bytes).trim().starts_with("frame.")
                {
                    let vn = txt(lhs, bytes).trim().to_string();
                    cap_vars.push(vn.clone());
                    locals.insert(vn);
                    continue;
                }
                lift_go_stmt(ist, bytes, schema, &mut locals, &mut lifted);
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

fn extract_go_resume_branch(
    stmts: &[Node<'_>],
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvQuorumArm>,
) {
    for &st in stmts {
        if st.kind() != "expression_switch_statement" {
            continue;
        }
        let mut c = st.walk();
        for ch in st.named_children(&mut c) {
            if ch.kind() != "expression_case" {
                continue;
            }
            let Some(val_n) = ch.child_by_field_name("value") else {
                continue;
            };
            let step_str = unquote_go(txt(val_n, bytes));
            let Some(cp_label) = schema.cp_variants.get(&step_str).cloned() else {
                continue;
            };
            let inner = case_body_stmts(ch);
            let mut cap_vars = Vec::new();
            let mut required_k = 0u64;
            let mut branch_count = 0usize;
            let mut checks_bounds = false;
            let mut checks_dup_bit = false;
            let mut on_met_stmts = Vec::new();
            let mut on_amb_stmts = Vec::new();
            let mut on_fail_stmts = Vec::new();

            for ist in inner {
                if ist.kind() == "short_var_declaration"
                    && let (Some(lhs), Some(rhs)) = (
                        ist.child_by_field_name("left"),
                        ist.child_by_field_name("right"),
                    )
                {
                    let lt = txt(lhs, bytes).trim();
                    let rt = txt(rhs, bytes).trim();
                    if rt.starts_with("frame.") && !rt.contains("Quorum") {
                        cap_vars.push(lt.to_string());
                    }
                } else if ist.kind() == "if_statement"
                    && let Some(cond) = ist.child_by_field_name("condition")
                {
                    let ct = txt(cond, bytes).trim();
                    if ct.contains("input.Branch") && ct.contains(">=") {
                        if let Some(n_str) = ct.split(">=").nth(1)
                            && let Ok(n) = n_str.trim().parse::<usize>()
                        {
                            branch_count = n;
                            checks_bounds = true;
                        }
                        continue;
                    }
                    if ct.contains("QuorumOkMask") && ct.contains("&bit != 0") {
                        checks_dup_bit = true;
                        continue;
                    }
                    if ct.starts_with("okCnt >=") {
                        if let Some(k_str) = ct.split(">=").nth(1)
                            && let Ok(kv) = k_str.trim().parse::<u64>()
                        {
                            required_k = kv;
                        }
                        if let Some(cons) = ist.child_by_field_name("consequence") {
                            let mut loc_met: BTreeSet<String> = cap_vars.iter().cloned().collect();
                            for s in block_stmts(cons) {
                                lift_go_stmt(s, bytes, schema, &mut loc_met, &mut on_met_stmts);
                            }
                        }
                        if let Some(alt) = ist.child_by_field_name("alternative")
                            && alt.kind() == "if_statement"
                            && let Some(fcons) = alt.child_by_field_name("consequence")
                        {
                            for fs in block_stmts(fcons) {
                                if fs.kind() == "if_statement" {
                                    if let Some(acons) = fs.child_by_field_name("consequence") {
                                        let mut loc_amb: BTreeSet<String> =
                                            cap_vars.iter().cloned().collect();
                                        for s in block_stmts(acons) {
                                            lift_go_stmt(
                                                s,
                                                bytes,
                                                schema,
                                                &mut loc_amb,
                                                &mut on_amb_stmts,
                                            );
                                        }
                                    }
                                    if let Some(falt) = fs.child_by_field_name("alternative") {
                                        let mut loc_fail: BTreeSet<String> =
                                            cap_vars.iter().cloned().collect();
                                        for s in block_stmts(falt) {
                                            lift_go_stmt(
                                                s,
                                                bytes,
                                                schema,
                                                &mut loc_fail,
                                                &mut on_fail_stmts,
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

fn extract_go_port(
    body: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    out: &mut Vec<TvEffectApply>,
) {
    for st in block_stmts(body) {
        if st.kind() != "expression_switch_statement" {
            continue;
        }
        let mut c = st.walk();
        for ch in st.named_children(&mut c) {
            if ch.kind() != "expression_case" {
                continue;
            }
            let Some(val_n) = ch.child_by_field_name("value") else {
                continue;
            };
            let eff_v = txt(val_n, bytes).trim();
            let Some(eff_name) = schema.effect_variants.get(eff_v).cloned() else {
                continue;
            };
            for ist in case_body_stmts(ch) {
                if ist.kind() == "if_statement"
                    && let Some(cond) = ist.child_by_field_name("condition")
                    && txt(cond, bytes).contains("Outcome")
                    && txt(cond, bytes).contains("Ok")
                    && let Some(cons) = ist.child_by_field_name("consequence")
                {
                    let mut params = Vec::new();
                    let mut locals = BTreeSet::new();
                    let mut apply_on_ok = Vec::new();
                    for cs in block_stmts(cons) {
                        if cs.kind() == "short_var_declaration"
                            && let (Some(lhs), Some(rhs)) = (
                                cs.child_by_field_name("left"),
                                cs.child_by_field_name("right"),
                            )
                            && txt(rhs, bytes).trim().starts_with("eff.")
                        {
                            let pn = txt(lhs, bytes).trim().to_string();
                            params.push(pn.clone());
                            locals.insert(pn);
                            continue;
                        }
                        lift_go_stmt(cs, bytes, schema, &mut locals, &mut apply_on_ok);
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

fn lift_go_stmt(
    st: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &mut BTreeSet<String>,
    out: &mut Vec<TvStmt>,
) {
    match st.kind() {
        "short_var_declaration" => {
            let (Some(lhs), Some(rhs)) = (
                st.child_by_field_name("left"),
                st.child_by_field_name("right"),
            ) else {
                return;
            };
            let lt = txt(lhs, bytes).trim();
            if lt == "_" || lt.starts_with("__") {
                return;
            }
            let rnode = if rhs.kind() == "expression_list" {
                rhs.named_child(0).unwrap_or(rhs)
            } else {
                rhs
            };
            let e = lift_go_expr(rnode, bytes, schema, locals, None);
            locals.insert(lt.to_string());
            out.push(TvStmt::Let {
                name: lt.to_string(),
                expr: e,
            });
        }
        "assignment_statement" => {
            let (Some(lhs), Some(rhs)) = (
                st.child_by_field_name("left"),
                st.child_by_field_name("right"),
            ) else {
                return;
            };
            let lnode = if lhs.kind() == "expression_list" {
                lhs.named_child(0).unwrap_or(lhs)
            } else {
                lhs
            };
            let rnode = if rhs.kind() == "expression_list" {
                rhs.named_child(0).unwrap_or(rhs)
            } else {
                rhs
            };
            let lt = txt(lnode, bytes).trim();
            if lt == "_" {
                return;
            }
            if lt == "activeFrame" {
                let frame = lift_go_frame(rnode, bytes, schema, locals);
                out.push(TvStmt::SetFrame { frame });
                return;
            }
            if lt == "finished" {
                out.push(TvStmt::SetFinished);
                return;
            }
            if lt == "effects" {
                // `effects = append(effects, Effect{Kind: Effect..., ...})`
                if rnode.kind() == "call_expression"
                    && let Some(args) = rnode.child_by_field_name("arguments")
                    && args.named_child_count() >= 2
                    && let Some((en, eargs)) =
                        lift_go_effect(args.named_child(1).unwrap(), bytes, schema, locals)
                {
                    out.push(TvStmt::EmitEffect {
                        effect_name: en,
                        args: eargs,
                    });
                }
                return;
            }
            // `state.<Field>[k] = v`
            if lnode.kind() == "index_expression"
                && let (Some(op), Some(idx)) = (
                    lnode.child_by_field_name("operand"),
                    lnode.child_by_field_name("index"),
                )
                && let Some(canon_f) = extract_go_state_field(op, bytes, schema)
            {
                let (kh, vh) = match schema.fields.get(&canon_f) {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                out.push(TvStmt::MapInsert {
                    field: canon_f,
                    key: lift_go_expr(idx, bytes, schema, locals, kh),
                    val: lift_go_expr(rnode, bytes, schema, locals, vh),
                });
                return;
            }
            // `state.<Field> = ...`
            if let Some(canon_f) = extract_go_state_field(lnode, bytes, schema) {
                // `state.LiveNodes = ilvmSetInsert(state.LiveNodes, x)` or `ilvmSetRemove`
                if rnode.kind() == "call_expression"
                    && let Some(fn_n) = rnode.child_by_field_name("function")
                    && let Some(args) = rnode.child_by_field_name("arguments")
                    && args.named_child_count() >= 2
                {
                    let fn_t = txt(fn_n, bytes).trim();
                    let elem_hint = match schema.fields.get(&canon_f) {
                        Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                        _ => None,
                    };
                    if fn_t == "ilvmSetInsert" {
                        out.push(TvStmt::SetInsert {
                            field: canon_f,
                            elem: lift_go_expr(
                                args.named_child(1).unwrap(),
                                bytes,
                                schema,
                                locals,
                                elem_hint,
                            ),
                        });
                        return;
                    } else if fn_t == "ilvmSetRemove" {
                        out.push(TvStmt::SetRemove {
                            field: canon_f,
                            elem: lift_go_expr(
                                args.named_child(1).unwrap(),
                                bytes,
                                schema,
                                locals,
                                elem_hint,
                            ),
                        });
                        return;
                    }
                }
                let hint = schema.fields.get(&canon_f);
                out.push(TvStmt::AssignField {
                    field: canon_f,
                    expr: lift_go_expr(rnode, bytes, schema, locals, hint),
                });
            }
        }
        "if_statement" => {
            let Some(cond) = st.child_by_field_name("condition") else {
                return;
            };
            let c = lift_go_expr(cond, bytes, schema, locals, Some(&TypeExpr::Bool));
            let mut then_locals = locals.clone();
            let mut then_stmts = Vec::new();
            if let Some(cons) = st.child_by_field_name("consequence") {
                for s in block_stmts(cons) {
                    lift_go_stmt(s, bytes, schema, &mut then_locals, &mut then_stmts);
                }
            }
            let mut else_stmts = Vec::new();
            if let Some(alt) = st.child_by_field_name("alternative") {
                let mut else_locals = locals.clone();
                if alt.kind() == "block" {
                    for s in block_stmts(alt) {
                        lift_go_stmt(s, bytes, schema, &mut else_locals, &mut else_stmts);
                    }
                } else {
                    lift_go_stmt(alt, bytes, schema, &mut else_locals, &mut else_stmts);
                }
            }
            out.push(TvStmt::If {
                cond: c,
                then_stmts,
                else_stmts,
            });
        }
        "return_statement" if is_go_return_err(st, bytes) => {
            out.push(TvStmt::Reject("return_err".to_string()));
        }
        _ => {}
    }
}

fn extract_go_state_field(n: Node<'_>, bytes: &[u8], schema: &TvTypeSchema) -> Option<String> {
    if n.kind() == "selector_expression"
        && let (Some(op), Some(fld)) = (
            n.child_by_field_name("operand"),
            n.child_by_field_name("field"),
        )
        && txt(op, bytes).trim() == "state"
    {
        return schema.resolve_field(txt(fld, bytes).trim());
    }
    None
}

fn lift_go_frame(
    n: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<TvFrameCtor> {
    let t = txt(n, bytes).trim();
    if t == "nil" {
        return None;
    }
    let inner = if n.kind() == "unary_expression" {
        n.child_by_field_name("operand")?
    } else {
        n
    };
    if inner.kind() != "composite_literal" {
        return None;
    }
    let lv = inner.child_by_field_name("body")?;
    let mut cp_label: Option<String> = None;
    let mut raw_fields: Vec<(String, Node<'_>)> = Vec::new();
    let mut is_quorum = false;

    let mut c = lv.walk();
    for ke in lv.named_children(&mut c) {
        if ke.kind() == "keyed_element" && ke.named_child_count() >= 2 {
            let k = txt(ke.named_child(0).unwrap(), bytes).trim();
            let v = ke.named_child(1).unwrap();
            let vn = if v.kind() == "literal_element" {
                v.named_child(0).unwrap_or(v)
            } else {
                v
            };
            if k == "Step" {
                cp_label = schema.cp_variants.get(&unquote_go(txt(vn, bytes))).cloned();
            } else if k.starts_with("Quorum") {
                is_quorum = true;
            } else {
                raw_fields.push((k.to_string(), vn));
            }
        }
    }
    let cp = cp_label?;
    let aliases = schema.cp_local_aliases.get(&cp);
    let mut fields = Vec::new();
    for (k, vn) in raw_fields {
        let canon = aliases
            .and_then(|m| m.get(&k).cloned())
            .unwrap_or(k);
        fields.push((canon, lift_go_expr(vn, bytes, schema, locals, None)));
    }
    Some(TvFrameCtor {
        checkpoint_label: cp,
        fields,
        is_quorum,
    })
}

fn lift_go_effect(
    n: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<(String, Vec<(String, TvExpr)>)> {
    if n.kind() != "composite_literal" {
        return None;
    }
    let lv = n.child_by_field_name("body")?;
    let mut eff_name = None;
    let mut args = Vec::new();
    let mut c = lv.walk();
    for ke in lv.named_children(&mut c) {
        if ke.kind() == "keyed_element" && ke.named_child_count() >= 2 {
            let k = txt(ke.named_child(0).unwrap(), bytes).trim();
            let v = ke.named_child(1).unwrap();
            let vn = if v.kind() == "literal_element" {
                v.named_child(0).unwrap_or(v)
            } else {
                v
            };
            if k == "Kind" {
                eff_name = schema.effect_variants.get(txt(vn, bytes).trim()).cloned();
            } else {
                args.push((k.to_string(), lift_go_expr(vn, bytes, schema, locals, None)));
            }
        }
    }
    Some((eff_name?, args))
}

fn lift_go_expr(
    n: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
    _type_hint: Option<&TypeExpr>,
) -> TvExpr {
    let n = unwrap_go_parens(n);
    match n.kind() {
        "true" => TvExpr::BoolLit(true),
        "false" => TvExpr::BoolLit(false),
        "nil" => TvExpr::NoneLit,
        "int_literal" => TvExpr::IntLit(txt(n, bytes).trim().parse::<u64>().unwrap_or(0)),
        "interpreted_string_literal" | "raw_string_literal" => {
            TvExpr::StrLit(unquote_go(txt(n, bytes)))
        }
        "identifier" => {
            let id = txt(n, bytes).trim();
            if id == "true" {
                return TvExpr::BoolLit(true);
            }
            if id == "false" {
                return TvExpr::BoolLit(false);
            }
            if id == "nil" {
                return TvExpr::NoneLit;
            }
            if let Some((en, var)) = schema.resolve_enum_variant(None, id) {
                return TvExpr::EnumLit {
                    enum_name: en,
                    variant: var,
                };
            }
            if locals.contains(id) {
                return TvExpr::LocalVar(id.to_string());
            }
            TvExpr::LocalVar(id.to_string())
        }
        "selector_expression" => {
            if let Some(sf) = extract_go_state_field(n, bytes, schema) {
                return TvExpr::StateField(sf);
            }
            if let (Some(op), Some(fld)) = (
                n.child_by_field_name("operand"),
                n.child_by_field_name("field"),
            ) {
                let raw_fld = txt(fld, bytes).trim();
                let resolved = schema
                    .resolve_field(raw_fld)
                    .or_else(|| {
                        schema.structs.values().find_map(|fs| {
                            fs.iter()
                                .find(|f| {
                                    ilvm_core::ir::to_pascal_case(f) == raw_fld
                                        || f.as_str() == raw_fld
                                })
                                .cloned()
                        })
                    })
                    .unwrap_or_else(|| raw_fld.to_string());
                return TvExpr::FieldAccess {
                    base: Box::new(lift_go_expr(op, bytes, schema, locals, None)),
                    field: resolved,
                };
            }
            TvExpr::Unrecognized(txt(n, bytes).to_string())
        }
        "unary_expression" => {
            let t = txt(n, bytes).trim_start();
            let Some(op) = n.child_by_field_name("operand") else {
                return TvExpr::Unrecognized(t.to_string());
            };
            if t.starts_with('!') {
                TvExpr::Not(Box::new(lift_go_expr(
                    op,
                    bytes,
                    schema,
                    locals,
                    Some(&TypeExpr::Bool),
                )))
            } else if t.starts_with('&') || t.starts_with('*') {
                lift_go_expr(op, bytes, schema, locals, _type_hint)
            } else {
                TvExpr::Unrecognized(t.to_string())
            }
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
                lhs: Box::new(lift_go_expr(l, bytes, schema, locals, None)),
                rhs: Box::new(lift_go_expr(r, bytes, schema, locals, None)),
            }
        }
        "composite_literal" => {
            let ty_t = n
                .child_by_field_name("type")
                .map(|x| txt(x, bytes).trim())
                .unwrap_or("");
            if ty_t.starts_with("map[") {
                return TvExpr::MapEmpty;
            }
            if let Some(rest) = ty_t.strip_prefix("[]") {
                let ename = rest.trim().to_string();
                let mut elems = Vec::new();
                if let Some(lv) = n.child_by_field_name("body") {
                    let mut c = lv.walk();
                    for ch in lv.named_children(&mut c) {
                        let vn = if ch.kind() == "literal_element" {
                            ch.named_child(0).unwrap_or(ch)
                        } else {
                            ch
                        };
                        elems.push(lift_go_expr(vn, bytes, schema, locals, None));
                    }
                }
                if elems.is_empty() {
                    return TvExpr::SetEmpty { enum_name: ename };
                }
                return TvExpr::SetLit {
                    enum_name: ename,
                    elems,
                };
            }
            if schema.structs.contains_key(ty_t)
                && let Some(lv) = n.child_by_field_name("body")
            {
                let mut fields = Vec::new();
                let mut c = lv.walk();
                for ke in lv.named_children(&mut c) {
                    if ke.kind() == "keyed_element" && ke.named_child_count() >= 2 {
                        let k = txt(ke.named_child(0).unwrap(), bytes).trim();
                        let v = ke.named_child(1).unwrap();
                        let vn = if v.kind() == "literal_element" {
                            v.named_child(0).unwrap_or(v)
                        } else {
                            v
                        };
                        let fk = schema
                            .structs
                            .get(ty_t)
                            .and_then(|fs| {
                                fs.iter()
                                    .find(|f| ilvm_core::ir::to_pascal_case(f) == k || f.as_str() == k)
                                    .cloned()
                            })
                            .unwrap_or_else(|| k.to_string());
                        fields.push((fk, lift_go_expr(vn, bytes, schema, locals, None)));
                    }
                }
                return TvExpr::StructLit {
                    struct_name: ty_t.to_string(),
                    fields,
                };
            }
            TvExpr::Unrecognized(txt(n, bytes).to_string())
        }
        "call_expression" => {
            let Some(fn_n) = n.child_by_field_name("function") else {
                return TvExpr::Unrecognized(txt(n, bytes).to_string());
            };
            let fn_t = txt(fn_n, bytes).trim();
            let args_n = n.child_by_field_name("arguments");
            let args: Vec<Node<'_>> = args_n
                .map(|a| {
                    let mut c = a.walk();
                    a.named_children(&mut c).collect()
                })
                .unwrap_or_default();
            if (fn_t == "uint64" || fn_t == "int" || fn_t == "string") && args.len() == 1 {
                return lift_go_expr(args[0], bytes, schema, locals, _type_hint);
            }
            if fn_t == "len" && args.len() == 1 {
                return TvExpr::SetLen(Box::new(lift_go_expr(
                    args[0], bytes, schema, locals, None,
                )));
            }
            if fn_t == "ilvmSetContains" && args.len() == 2 {
                return TvExpr::SetContains {
                    target: Box::new(lift_go_expr(args[0], bytes, schema, locals, None)),
                    elem: Box::new(lift_go_expr(args[1], bytes, schema, locals, None)),
                };
            }
            if fn_t == "ilvmMapContainsKey" && args.len() == 2 {
                return TvExpr::MapContainsKey {
                    target: Box::new(lift_go_expr(args[0], bytes, schema, locals, None)),
                    key: Box::new(lift_go_expr(args[1], bytes, schema, locals, None)),
                };
            }
            if fn_t.ends_with(".Expose")
                && args.is_empty()
                && let Some(op) = fn_n.child_by_field_name("operand")
            {
                return lift_go_expr(op, bytes, schema, locals, _type_hint);
            }
            // Quantifier IIFE: `func() bool { for ... := range ... { if ... { return ... } }; return ... }()`
            if fn_n.kind() == "func_literal"
                && args.is_empty()
                && let Some(q) = extract_go_quantifier_iife(fn_n, bytes, schema, locals)
            {
                return q;
            }
            if (fn_t == "ilvmSub" || fn_t == "ilvmSubU64") && args.len() == 2 {
                return TvExpr::BinOp {
                    op: TvBinOp::Sub,
                    lhs: Box::new(lift_go_expr(args[0], bytes, schema, locals, None)),
                    rhs: Box::new(lift_go_expr(args[1], bytes, schema, locals, None)),
                };
            }
            if fn_t == "NewSecret" && args.len() == 1 {
                return TvExpr::SecretWrap(Box::new(lift_go_expr(
                    args[0], bytes, schema, locals, None,
                )));
            }
            if fn_t == "ilvmSome" && args.len() == 1 {
                return TvExpr::SomeExpr(Box::new(lift_go_expr(
                    args[0], bytes, schema, locals, None,
                )));
            }
            if fn_t == "make" && !args.is_empty() && txt(args[0], bytes).starts_with("map[") {
                return TvExpr::MapEmpty;
            }
            if let Some(canon) = schema.fn_aliases.get(fn_t) {
                return TvExpr::FnCall {
                    name: canon.clone(),
                    args: args
                        .iter()
                        .map(|a| lift_go_expr(*a, bytes, schema, locals, None))
                        .collect(),
                };
            }
            TvExpr::Unrecognized(txt(n, bytes).to_string())
        }
        "index_expression" => {
            if let (Some(op), Some(idx)) = (
                n.child_by_field_name("operand"),
                n.child_by_field_name("index"),
            ) {
                return TvExpr::MapGet {
                    target: Box::new(lift_go_expr(op, bytes, schema, locals, None)),
                    key: Box::new(lift_go_expr(idx, bytes, schema, locals, None)),
                };
            }
            TvExpr::Unrecognized(txt(n, bytes).to_string())
        }
        _ => TvExpr::Unrecognized(txt(n, bytes).to_string()),
    }
}

fn extract_go_quantifier_iife(
    fn_lit: Node<'_>,
    bytes: &[u8],
    schema: &TvTypeSchema,
    locals: &BTreeSet<String>,
) -> Option<TvExpr> {
    let body = fn_lit.child_by_field_name("body")?;
    let stmts = block_stmts(body);
    let for_st = stmts.iter().find(|s| s.kind() == "for_statement")?;
    let ret_st = stmts.iter().find(|s| s.kind() == "return_statement")?;
    let is_forall = txt(*ret_st, bytes).contains("true");
    // Find `range_clause` inside `for_statement`
    let mut fc = for_st.walk();
    let range_clause = for_st
        .named_children(&mut fc)
        .find(|ch| ch.kind() == "range_clause")?;
    let lhs_n = range_clause.child_by_field_name("left")?;
    let rhs_n = range_clause.child_by_field_name("right")?;
    let lhs_t = txt(lhs_n, bytes).trim();
    let var = lhs_t
        .split(',')
        .next_back()
        .map(str::trim)
        .unwrap_or(lhs_t)
        .to_string();
    let rhs_t = txt(rhs_n, bytes).trim();
    let domain = if let Some(en) = rhs_t
        .strip_prefix("all")
        .and_then(|s| s.strip_suffix("Values"))
        && schema.enums.contains_key(en)
    {
        TvExpr::EnumAll(en.to_string())
    } else {
        lift_go_expr(rhs_n, bytes, schema, locals, None)
    };
    let for_body = for_st.child_by_field_name("body")?;
    let if_st = block_stmts(for_body)
        .into_iter()
        .find(|s| s.kind() == "if_statement")?;
    let cond = if_st.child_by_field_name("condition")?;
    let mut q_locals = locals.clone();
    q_locals.insert(var.clone());
    let pred = if is_forall {
        let cu = unwrap_go_parens(cond);
        if cu.kind() == "unary_expression"
            && txt(cu, bytes).trim_start().starts_with('!')
            && let Some(op) = cu.child_by_field_name("operand")
        {
            lift_go_expr(op, bytes, schema, &q_locals, Some(&TypeExpr::Bool))
        } else {
            TvExpr::Not(Box::new(lift_go_expr(
                cond,
                bytes,
                schema,
                &q_locals,
                Some(&TypeExpr::Bool),
            )))
        }
    } else {
        lift_go_expr(cond, bytes, schema, &q_locals, Some(&TypeExpr::Bool))
    };
    Some(TvExpr::Quantifier {
        is_forall,
        var,
        domain: Box::new(domain),
        body: Box::new(pred),
    })
}
