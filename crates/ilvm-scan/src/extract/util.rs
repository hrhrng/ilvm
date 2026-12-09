use std::collections::{BTreeMap, BTreeSet};

use crate::model::AstStateField;
use super::{AbsCond, ExtractedField, ExtractedFieldDomain, MAX_EXT_PARAMS_PER_FLOW};

// ---------------------------------------------------------------------------
// Identifier / keyword sanitization (guarantees 100% valid `.ilvm` syntax)
// ---------------------------------------------------------------------------

pub(super) fn is_ilvm_keyword(s: &str) -> bool {
    matches!(
        s,
        "module"
            | "version"
            | "type"
            | "enum"
            | "state"
            | "monotonic"
            | "ghost"
            | "effects"
            | "readonly"
            | "mutating"
            | "apply"
            | "invariant"
            | "flow"
            | "requires"
            | "let"
            | "perform"
            | "on"
            | "if"
            | "else"
            | "return"
            | "ok"
            | "Ok"
            | "err"
            | "Err"
            | "migrate"
            | "true"
            | "false"
            | "None"
            | "Some"
            | "Rejected"
            | "Ambiguous"
            | "bool"
            | "u64"
            | "string"
            | "set"
            | "option"
            | "torn_down"
            | "dropped"
            | "io_step"
    )
}

pub(crate) fn sanitize_lower_ident(raw: &str, prefix: &str) -> String {
    let trimmed = raw.trim_start_matches(['_', '#']);
    let mut out = String::new();
    for ch in trimmed.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        out = format!("{prefix}_{out}");
    }
    if is_ilvm_keyword(&out) {
        out = format!("{prefix}_{out}");
    }
    out
}

pub(super) fn sanitize_pascal_ident(raw: &str, prefix: &str) -> String {
    let mut out = String::new();
    let mut upper_next = true;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            if upper_next {
                out.push(ch.to_ascii_uppercase());
                upper_next = false;
            } else {
                out.push(ch);
            }
        } else {
            upper_next = true;
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| !c.is_ascii_uppercase()) {
        out = format!("{prefix}{out}");
    }
    if is_ilvm_keyword(&out) {
        out = format!("{prefix}{out}");
    }
    out
}

pub(crate) fn to_snake_module(raw: &str) -> String {
    let mut out = String::new();
    for (i, ch) in raw.chars().enumerate() {
        if ch.is_ascii_uppercase() {
            if i > 0 && !out.ends_with('_') {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        }
    }
    sanitize_lower_ident(&out, "m")
}

pub(super) fn build_extracted_fields(
    state_fields: &[AstStateField],
    enums: &BTreeMap<String, Vec<String>>,
    extra_enum_fields: &[(String, String)],
) -> Vec<ExtractedField> {
    let mut out = Vec::new();
    let mut used_names = BTreeSet::new();

    // Include workspace-discovered explicit enum fields on the type first
    for (src_name, enum_name) in extra_enum_fields {
        if let Some(variants) = enums.get(enum_name)
            && !variants.is_empty()
        {
            let mut ilvm_name = sanitize_lower_ident(src_name, "f");
            while !used_names.insert(ilvm_name.clone()) {
                ilvm_name.push('_');
            }
            out.push(ExtractedField {
                source_name: src_name.clone(),
                ilvm_name,
                domain: ExtractedFieldDomain::Enum {
                    enum_name: enum_name.clone(),
                    variants: variants.clone(),
                },
                init_expr: variants[0].clone(),
                is_resource: false,
                is_atomic_bool: false,
                guarded_by: None,
            });
        }
    }

    // Include all mutated resource fields (Option/timer/handle/collection — a populated-but-never-cleared
    // resource is literally a teardown leak target!), and active boolean state flags.
    let any_active = state_fields.iter().any(|f| f.is_active_state_var());
    for sf in state_fields {
        if !sf.is_mutated() {
            continue;
        }
        let is_resource_kind = matches!(
            sf.kind.as_str(),
            "option" | "timer" | "handle" | "once_lock" | "collection"
        );
        if any_active && !is_resource_kind && !sf.is_active_state_var() {
            continue;
        }
        if out.iter().any(|e| e.source_name == sf.name) {
            continue;
        }
        let base = sanitize_lower_ident(&sf.name, "f");
        let (domain, raw_ilvm, is_resource) = match sf.kind.as_str() {
            "bool" | "atomic_bool" => (ExtractedFieldDomain::Bool, base, false),
            "option" | "timer" | "handle" | "once_lock" => (
                ExtractedFieldDomain::Presence,
                format!("has_{base}"),
                true,
            ),
            "collection" => (
                ExtractedFieldDomain::Occupancy,
                format!("{base}_nonempty"),
                true,
            ),
            _ => continue,
        };
        let mut ilvm_name = if is_ilvm_keyword(&raw_ilvm) {
            format!("f_{raw_ilvm}")
        } else {
            raw_ilvm
        };
        while !used_names.insert(ilvm_name.clone()) {
            ilvm_name.push('_');
        }
        out.push(ExtractedField {
            source_name: sf.name.clone(),
            ilvm_name,
            domain,
            init_expr: "false".to_string(),
            is_resource,
            is_atomic_bool: sf.kind == "atomic_bool",
            guarded_by: None,
        });
    }
    out
}

/// Bind an unknown external condition expression to a reusable `cond_k: bool` flow parameter
/// (same-expression predicate binding inside a method eliminates mutually exclusive spurious paths).
pub(super) struct ExtCondBinder {
    pub(super) expr_to_param: BTreeMap<String, String>,
    pub(super) params: Vec<(String, String)>,
}

impl ExtCondBinder {
    pub(super) fn new() -> Self {
        Self {
            expr_to_param: BTreeMap::new(),
            params: Vec::new(),
        }
    }

    pub(super) fn bind(&mut self, normalized_expr: String) -> Option<AbsCond> {
        let key = normalized_expr.trim().to_string();
        if key.is_empty() {
            return None;
        }
        if let Some(existing) = self.expr_to_param.get(&key) {
            return Some(AbsCond::ExternalParam {
                param_name: existing.clone(),
                source_hint: key,
            });
        }
        if self.params.len() >= MAX_EXT_PARAMS_PER_FLOW {
            // Reuse last bound symbol conservatively rather than blowing up parameter combinations
            let (pname, _) = self.params.last()?.clone();
            return Some(AbsCond::ExternalParam {
                param_name: pname,
                source_hint: key,
            });
        }
        let idx = self.params.len() + 1;
        let pname = format!("cond_{idx}");
        self.expr_to_param.insert(key.clone(), pname.clone());
        self.params.push((pname.clone(), key.clone()));
        Some(AbsCond::ExternalParam {
            param_name: pname,
            source_hint: key,
        })
    }
}

