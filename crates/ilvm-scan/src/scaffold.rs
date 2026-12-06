use crate::model::TypeStateMatrix;

/// Generate a clean starter `.ilvm` specification directly from an AST-discovered
/// implicit state-machine matrix so humans/AI never start from a blank file.
pub fn scaffold_ilvm_from_matrix(matrix: &TypeStateMatrix) -> String {
    let mod_name = to_snake_case(&matrix.type_name);
    let mut out = String::new();
    out.push_str(&format!(
        "// Auto-scaffolded by `ilvm fsm-scan --scaffold` from {}:{} ({})\n",
        matrix.file, matrix.line, matrix.type_name
    ));
    out.push_str("// Review state fields, tighten invariants, and wire mutating effects.\n");
    out.push_str(&format!("module {mod_name} version 1\n\n"));

    out.push_str("type Phase = enum { Init, Active, Draining, Closed, NeedsReconcile }\n\n");
    out.push_str(&format!("state {} {{\n", matrix.type_name));
    out.push_str("  phase: Phase = Init,\n");
    out.push_str("  monotonic fence: u64 = 1,\n");
    for f in &matrix.state_fields {
        let ilvm_name = sanitize_ident(&f.name);
        match f.kind.as_str() {
            "bool" | "atomic_bool" => {
                out.push_str(&format!("  {ilvm_name}: bool = false,\n"));
            }
            "option" | "timer" | "handle" | "once_lock" => {
                out.push_str(&format!("  has_{ilvm_name}: bool = false,\n"));
            }
            "collection" => {
                out.push_str(&format!("  {ilvm_name}_active: bool = false,\n"));
            }
            _ => {}
        }
    }
    out.push_str("}\n\n");

    out.push_str("effects {\n");
    out.push_str("  // Replace placeholder effects with concrete Port operations\n");
    out.push_str("  mutating apply_step(fence: u64) -> ();\n");
    out.push_str("  mutating cleanup_resources(fence: u64) -> ();\n");
    out.push_str("}\n\n");

    out.push_str("invariant INV_S1 \"Closed state must hold zero active handles or timers\" {\n");
    let cleanup_checks: Vec<String> = matrix
        .state_fields
        .iter()
        .filter(|f| matches!(f.kind.as_str(), "option" | "timer" | "handle" | "collection"))
        .map(|f| {
            let n = sanitize_ident(&f.name);
            if f.kind == "collection" {
                format!("!{n}_active")
            } else {
                format!("!has_{n}")
            }
        })
        .collect();
    if cleanup_checks.is_empty() {
        out.push_str("  phase != Closed || fence >= 1\n");
    } else {
        out.push_str(&format!("  phase == Closed => {}\n", cleanup_checks.join(" && ")));
    }
    out.push_str("}\n\n");

    // Generate starter flows from discovered non-constructor methods
    let mut emitted_flows = 0usize;
    for meth in &matrix.methods {
        if meth.is_constructor || (meth.populates.is_empty() && meth.clears.is_empty()) {
            continue;
        }
        let flow_name = sanitize_ident(&meth.method_name);
        if flow_name.is_empty() {
            continue;
        }
        if meth.is_teardown {
            out.push_str(&format!(
                "flow {flow_name}() requires phase != Closed {{\n  phase = Draining;\n  @cleanup_{flow_name}\n  perform cleanup_resources(fence) on {{\n    Rejected | Ambiguous => {{ phase = NeedsReconcile; return Err(\"cleanup_failed\"); }}\n  }};\n"
            ));
            for f in &matrix.state_fields {
                if matches!(f.kind.as_str(), "option" | "timer" | "handle" | "collection") {
                    let n = sanitize_ident(&f.name);
                    if f.kind == "collection" {
                        out.push_str(&format!("  {n}_active = false;\n"));
                    } else {
                        out.push_str(&format!("  has_{n} = false;\n"));
                    }
                }
            }
            out.push_str("  phase = Closed;\n}\n\n");
        } else {
            out.push_str(&format!(
                "flow {flow_name}() requires phase != Closed {{\n  @step_{flow_name}\n  perform apply_step(fence) on {{\n    Rejected  => {{ return Err(\"rejected\"); }}\n    Ambiguous => {{ phase = NeedsReconcile; return Err(\"ambiguous\"); }}\n  }};\n  phase = Active;\n}}\n\n"
            ));
        }
        emitted_flows += 1;
        if emitted_flows >= 6 {
            break;
        }
    }

    if emitted_flows == 0 {
        out.push_str(
            "flow activate() requires phase == Init {\n  @activate\n  perform apply_step(fence) on {\n    Rejected  => { return Err(\"rejected\"); }\n    Ambiguous => { phase = NeedsReconcile; return Err(\"ambiguous\"); }\n  };\n  phase = Active;\n}\n",
        );
    }

    out
}

fn to_snake_case(s: &str) -> String {
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if ch.is_ascii_uppercase() {
            if i > 0 {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        }
    }
    if out.is_empty() {
        "scaffolded_fsm".to_string()
    } else {
        out
    }
}

fn sanitize_ident(s: &str) -> String {
    let trimmed = s.trim_start_matches('_');
    let mut out = String::new();
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("f_{out}")
    } else {
        out
    }
}
