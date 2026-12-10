use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::{BinOp, Expr, QuantifierDomain, QuantifierKind, Stmt, TypeExpr, UnaryOp};
use crate::ir::{IrAction, IrModule, to_pascal_case};

pub fn go_package_name(ir: &IrModule) -> String {
    let mut out = String::new();
    for ch in ir.name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("ilvm_{out}_v{}", ir.version)
    } else {
        format!("{out}_v{}", ir.version)
    }
}

fn go_uses_secret(ir: &IrModule) -> bool {
    fn has_sec(ty: &TypeExpr) -> bool {
        match ty {
            TypeExpr::Secret(_) => true,
            TypeExpr::Set(i) | TypeExpr::Option(i) => has_sec(i),
            TypeExpr::Map(k, v) => has_sec(k) || has_sec(v),
            _ => false,
        }
    }
    ir.fields.iter().any(|f| has_sec(&f.ty))
        || ir
            .structs
            .values()
            .any(|fs| fs.iter().any(|p| has_sec(&p.ty)))
        || ir
            .functions
            .values()
            .any(|fd| fd.params.iter().any(|p| has_sec(&p.ty)) || has_sec(&fd.ret))
        || ir
            .effects
            .values()
            .any(|e| e.params.iter().any(|p| has_sec(&p.ty)) || has_sec(&e.ret))
        || ir
            .flows
            .iter()
            .any(|fl| fl.params.iter().any(|p| has_sec(&p.ty)))
}

fn go_interrupt_names(ir: &IrModule) -> Vec<String> {
    let mut names = BTreeSet::new();
    for (_, cp) in ir.all_checkpoints() {
        for intr in &cp.interrupts {
            names.insert(intr.name.clone());
        }
    }
    names.into_iter().collect()
}

fn go_exported(name: &str) -> String {
    let p = to_pascal_case(name);
    if p.is_empty() {
        "Field".to_string()
    } else {
        p
    }
}

fn go_local(name: &str) -> String {
    match name {
        "break" | "case" | "chan" | "const" | "continue" | "default" | "defer" | "else"
        | "fallthrough" | "for" | "func" | "go" | "goto" | "if" | "import" | "interface"
        | "map" | "package" | "range" | "return" | "select" | "struct" | "switch" | "type"
        | "var" | "nil" | "true" | "false" | "iota" | "len" | "cap" | "make" | "new"
        | "copy" | "close" | "delete" | "append" | "clear" | "error" | "string" | "bool"
        | "uint64" | "int" | "state" | "input" | "effects" | "finished" | "activeFrame"
        | "frame" => format!("v_{name}"),
        _ => name.to_string(),
    }
}

fn go_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Bool => "bool".to_string(),
        TypeExpr::U64 => "uint64".to_string(),
        TypeExpr::String => "string".to_string(),
        TypeExpr::Unit => "struct{}".to_string(),
        TypeExpr::Set(inner) => format!("[]{}", go_type(inner)),
        TypeExpr::Map(k, v) => format!("map[{}]{}", go_type(k), go_type(v)),
        TypeExpr::Option(inner) => format!("*{}", go_type(inner)),
        TypeExpr::Secret(inner) => format!("Secret[{}]", go_type(inner)),
        TypeExpr::Named(name) => name.clone(),
    }
}

fn go_enum_const(enum_name: &str, variant: &str) -> String {
    format!("{enum_name}{variant}")
}

fn find_enum_for_variant<'a>(ir: &'a IrModule, variant: &str) -> Option<&'a str> {
    for (ename, vs) in &ir.enums {
        if vs.iter().any(|v| v == variant) {
            return Some(ename.as_str());
        }
    }
    None
}

fn infer_expr_type(
    expr: &Expr,
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &BTreeMap<String, TypeExpr>,
) -> TypeExpr {
    match expr {
        Expr::Bool(_) => TypeExpr::Bool,
        Expr::U64(_) => TypeExpr::U64,
        Expr::Str(_) => TypeExpr::String,
        Expr::Unit => TypeExpr::Unit,
        Expr::None => TypeExpr::Option(Box::new(TypeExpr::String)),
        Expr::Some(inner) => TypeExpr::Option(Box::new(infer_expr_type(
            inner,
            ir,
            state_fields,
            locals,
        ))),
        Expr::Secret(inner) => TypeExpr::Secret(Box::new(infer_expr_type(
            inner,
            ir,
            state_fields,
            locals,
        ))),
        Expr::Opaque(opt) => TypeExpr::Named(opt.clone().unwrap_or_else(|| "any".to_string())),
        Expr::SetLit(elems) => {
            if let Some(first) = elems.first() {
                TypeExpr::Set(Box::new(infer_expr_type(first, ir, state_fields, locals)))
            } else {
                TypeExpr::Set(Box::new(TypeExpr::String))
            }
        }
        Expr::MapLit(entries) => {
            if let Some((k, v)) = entries.first() {
                TypeExpr::Map(
                    Box::new(infer_expr_type(k, ir, state_fields, locals)),
                    Box::new(infer_expr_type(v, ir, state_fields, locals)),
                )
            } else {
                TypeExpr::Map(Box::new(TypeExpr::String), Box::new(TypeExpr::String))
            }
        }
        Expr::StructLit { struct_name, .. } => TypeExpr::Named(struct_name.clone()),
        Expr::FieldAccess { receiver, field } => {
            if let TypeExpr::Named(sname) = infer_expr_type(receiver, ir, state_fields, locals)
                && let Some(sfields) = ir.structs.get(&sname)
                && let Some(f) = sfields.iter().find(|p| p.name == *field)
            {
                return f.ty.clone();
            }
            TypeExpr::U64
        }
        Expr::FnCall { name, .. } => ir
            .functions
            .get(name)
            .map(|f| f.ret.clone())
            .unwrap_or(TypeExpr::Bool),
        Expr::IfExpr { then_expr, .. } => infer_expr_type(then_expr, ir, state_fields, locals),
        Expr::Quantifier { .. } => TypeExpr::Bool,
        Expr::Ident(name) => {
            if let Some(t) = locals.get(name) {
                t.clone()
            } else if let Some(t) = state_fields.get(name) {
                t.clone()
            } else if let Some(en) = find_enum_for_variant(ir, name) {
                TypeExpr::Named(en.to_string())
            } else {
                TypeExpr::U64
            }
        }
        Expr::EnumVariant { enum_name, .. } => TypeExpr::Named(enum_name.clone()),
        Expr::Unary { .. } => TypeExpr::Bool,
        Expr::Binary { op, .. } => match op {
            BinOp::Add | BinOp::Sub => TypeExpr::U64,
            _ => TypeExpr::Bool,
        },
        Expr::MethodCall {
            receiver, method, ..
        } => match method.as_str() {
            "len" => TypeExpr::U64,
            "contains" | "contains_key" => TypeExpr::Bool,
            "get" => match infer_expr_type(receiver, ir, state_fields, locals) {
                TypeExpr::Map(_, v) => TypeExpr::Option(v),
                _ => TypeExpr::Option(Box::new(TypeExpr::String)),
            },
            _ => TypeExpr::Bool,
        },
    }
}

pub fn emit_go(ir: &IrModule) -> String {
    let pkg = go_package_name(ir);
    let has_q = ir.all_checkpoints().iter().any(|(_, cp)| cp.quorum.is_some());
    let uses_secret = go_uses_secret(ir);
    let interrupts = go_interrupt_names(ir);

    let state_fields: BTreeMap<String, TypeExpr> = ir
        .fields
        .iter()
        .map(|f| (f.name.clone(), f.ty.clone()))
        .collect();
    let empty_state_fields: BTreeMap<String, TypeExpr> = BTreeMap::new();
    let empty_locals: BTreeMap<String, TypeExpr> = BTreeMap::new();

    let mut out = String::new();
    let _ = writeln!(
        out,
        "// Code generated by ILVM (Intent-Level Virtual Machine) — module `{}` v{}. DO NOT EDIT.",
        ir.name, ir.version
    );
    let _ = writeln!(
        out,
        "// Pure, zero-dependency, versioned FSM core for Go services."
    );
    let _ = writeln!(out, "package {pkg}");
    let _ = writeln!(out);
    let _ = writeln!(out, "import (");
    let _ = writeln!(out, "\t\"errors\"");
    if has_q {
        let _ = writeln!(out, "\t\"math/bits\"");
    }
    let _ = writeln!(out, ")");
    let _ = writeln!(out);
    let _ = writeln!(out, "const ModuleVersion uint64 = {}", ir.version);
    let _ = writeln!(out);

    // Pure generic helpers (avoiding unused-import issues while supporting all FlowIR ops)
    let _ = writeln!(out, "func ilvmSub(a, b uint64) uint64 {{");
    let _ = writeln!(out, "\tif a > b {{");
    let _ = writeln!(out, "\t\treturn a - b");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn 0");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmSome[T any](v T) *T {{ return &v }}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmSetContains[T comparable](s []T, x T) bool {{");
    let _ = writeln!(out, "\tfor _, item := range s {{");
    let _ = writeln!(out, "\t\tif item == x {{");
    let _ = writeln!(out, "\t\t\treturn true");
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn false");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmSetInsert[T comparable](s []T, x T) []T {{");
    let _ = writeln!(out, "\tif ilvmSetContains(s, x) {{");
    let _ = writeln!(out, "\t\treturn s");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn append(s, x)");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmSetRemove[T comparable](s []T, x T) []T {{");
    let _ = writeln!(out, "\tout := make([]T, 0, len(s))");
    let _ = writeln!(out, "\tfor _, item := range s {{");
    let _ = writeln!(out, "\t\tif item != x {{");
    let _ = writeln!(out, "\t\t\tout = append(out, item)");
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn out");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmSetClone[T any](s []T) []T {{");
    let _ = writeln!(out, "\tif s == nil {{");
    let _ = writeln!(out, "\t\treturn []T{{}}");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tout := make([]T, len(s))");
    let _ = writeln!(out, "\tcopy(out, s)");
    let _ = writeln!(out, "\treturn out");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmMapContainsKey[K comparable, V any](m map[K]V, k K) bool {{");
    let _ = writeln!(out, "\t_, ok := m[k]");
    let _ = writeln!(out, "\treturn ok");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmMapGet[K comparable, V any](m map[K]V, k K) *V {{");
    let _ = writeln!(out, "\tif v, ok := m[k]; ok {{");
    let _ = writeln!(out, "\t\treturn &v");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn nil");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmMapClone[K comparable, V any](m map[K]V) map[K]V {{");
    let _ = writeln!(out, "\tout := make(map[K]V, len(m))");
    let _ = writeln!(out, "\tfor k, v := range m {{");
    let _ = writeln!(out, "\t\tout[k] = v");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn out");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmPtrClone[T any](p *T) *T {{");
    let _ = writeln!(out, "\tif p == nil {{");
    let _ = writeln!(out, "\t\treturn nil");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tv := *p");
    let _ = writeln!(out, "\treturn &v");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func ilvmPtrEq[T comparable](a, b *T) bool {{");
    let _ = writeln!(out, "\tif a == nil || b == nil {{");
    let _ = writeln!(out, "\t\treturn a == b");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn *a == *b");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "var _ = ilvmSub");
    let _ = writeln!(out, "var _ = ilvmSome[int]");
    let _ = writeln!(out, "var _ = ilvmSetInsert[int]");
    let _ = writeln!(out, "var _ = ilvmSetRemove[int]");
    let _ = writeln!(out, "var _ = ilvmSetClone[int]");
    let _ = writeln!(out, "var _ = ilvmMapContainsKey[string, int]");
    let _ = writeln!(out, "var _ = ilvmMapGet[string, int]");
    let _ = writeln!(out, "var _ = ilvmMapClone[string, int]");
    let _ = writeln!(out, "var _ = ilvmPtrClone[int]");
    let _ = writeln!(out, "var _ = ilvmPtrEq[int]");
    let _ = writeln!(out);

    if uses_secret {
        let _ = writeln!(out, "// Secret wraps sensitive data and redacts formatting/JSON output.");
        let _ = writeln!(out, "type Secret[T any] struct {{");
        let _ = writeln!(out, "\tvalue T");
        let _ = writeln!(out, "}}");
        let _ = writeln!(out);
        let _ = writeln!(out, "func NewSecret[T any](v T) Secret[T] {{ return Secret[T]{{value: v}} }}");
        let _ = writeln!(out, "func (s Secret[T]) Expose() T {{ return s.value }}");
        let _ = writeln!(out, "func (s Secret[T]) String() string {{ return \"<REDACTED>\" }}");
        let _ = writeln!(out, "func (s Secret[T]) GoString() string {{ return \"<REDACTED>\" }}");
        let _ = writeln!(
            out,
            "func (s Secret[T]) MarshalJSON() ([]byte, error) {{ return []byte(\"\\\"<REDACTED>\\\"\"), nil }}"
        );
        let _ = writeln!(
            out,
            "func (s *Secret[T]) UnmarshalJSON(data []byte) error {{ var zero T; s.value = zero; return nil }}"
        );
        let _ = writeln!(out);
    }

    // Data-independent opaque payload aliases
    for oname in &ir.opaques {
        let _ = writeln!(out, "// {oname} is a data-independent host payload carrier (erased in BFS).");
        let _ = writeln!(out, "type {oname} = any");
    }
    if !ir.opaques.is_empty() {
        let _ = writeln!(out);
    }

    // Enums
    for (ename, variants) in &ir.enums {
        let _ = writeln!(out, "type {ename} string");
        let _ = writeln!(out);
        let _ = writeln!(out, "const (");
        for v in variants {
            let _ = writeln!(out, "\t{} {ename} = \"{v}\"", go_enum_const(ename, v));
        }
        let _ = writeln!(out, ")");
        let _ = writeln!(out);
        let all_items: Vec<String> = variants
            .iter()
            .map(|v| go_enum_const(ename, v))
            .collect();
        let _ = writeln!(
            out,
            "var all{ename}Values = []{ename}{{{}}}",
            all_items.join(", ")
        );
        let _ = writeln!(out, "var _ = all{ename}Values");
        let _ = writeln!(out);
    }

    // Structs
    for (sname, sfields) in &ir.structs {
        let _ = writeln!(out, "type {sname} struct {{");
        for f in sfields {
            let _ = writeln!(
                out,
                "\t{} {} `json:\"{}\"`",
                go_exported(&f.name),
                go_type(&f.ty),
                f.name
            );
        }
        let _ = writeln!(out, "}}");
        let _ = writeln!(out);
    }

    // Pure functions
    for fd in ir.functions.values() {
        let params: Vec<String> = fd
            .params
            .iter()
            .map(|p| format!("{} {}", go_local(&p.name), go_type(&p.ty)))
            .collect();
        let mut fn_locals = BTreeMap::new();
        for p in &fd.params {
            fn_locals.insert(p.name.clone(), p.ty.clone());
        }
        let body = emit_go_expr(&fd.body, Some(&fd.ret), ir, &empty_state_fields, &fn_locals, "");
        let _ = writeln!(
            out,
            "func {}({}) {} {{",
            go_exported(&fd.name),
            params.join(", "),
            go_type(&fd.ret)
        );
        for p in &fd.params {
            let _ = writeln!(out, "\t_ = {}", go_local(&p.name));
        }
        let _ = writeln!(out, "\treturn {body}");
        let _ = writeln!(out, "}}");
        let _ = writeln!(out);
    }

    // State struct + InitialState + Clone
    let _ = writeln!(out, "type {} struct {{", ir.state_name);
    for f in &ir.fields {
        let _ = writeln!(
            out,
            "\t{} {} `json:\"{}\"`",
            go_exported(&f.name),
            go_type(&f.ty),
            f.name
        );
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "func InitialState() {} {{", ir.state_name);
    let _ = writeln!(out, "\treturn {}{{", ir.state_name);
    for f in &ir.fields {
        let init = emit_go_expr(&f.init, Some(&f.ty), ir, &state_fields, &empty_locals, "");
        let _ = writeln!(out, "\t\t{}: {init},", go_exported(&f.name));
    }
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "func (s {}) Clone() {} {{", ir.state_name, ir.state_name);
    let _ = writeln!(out, "\treturn {}{{", ir.state_name);
    for f in &ir.fields {
        let gf = go_exported(&f.name);
        let cloned = match &f.ty {
            TypeExpr::Set(_) => format!("ilvmSetClone(s.{gf})"),
            TypeExpr::Map(_, _) => format!("ilvmMapClone(s.{gf})"),
            TypeExpr::Option(_) => format!("ilvmPtrClone(s.{gf})"),
            _ => format!("s.{gf}"),
        };
        let _ = writeln!(out, "\t\t{gf}: {cloned},");
    }
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // Invariants
    let _ = writeln!(out, "type InvariantViolation struct {{");
    let _ = writeln!(out, "\tID          string `json:\"id\"`");
    let _ = writeln!(out, "\tDescription string `json:\"description\"`");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "func CheckInvariants(state {}) *InvariantViolation {{",
        ir.state_name
    );
    let _ = writeln!(out, "\t_ = state");
    for inv in &ir.invariants {
        let cond = emit_go_expr(&inv.expr, Some(&TypeExpr::Bool), ir, &state_fields, &empty_locals, "state.");
        let _ = writeln!(out, "\tif !({cond}) {{");
        let _ = writeln!(
            out,
            "\t\treturn &InvariantViolation{{ID: {:?}, Description: {:?}}}",
            inv.id, inv.description
        );
        let _ = writeln!(out, "\t}}");
    }
    let _ = writeln!(out, "\treturn nil");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // Effect & EffectKind
    let _ = writeln!(out, "type EffectKind string");
    let _ = writeln!(out);
    let _ = writeln!(out, "const (");
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        let _ = writeln!(out, "\tEffect{vname} EffectKind = \"{vname}\"");
    }
    let _ = writeln!(out, ")");
    let _ = writeln!(out);
    let _ = writeln!(out, "type Effect struct {{");
    let _ = writeln!(out, "\tKind EffectKind `json:\"kind\"`");
    // Collect unique parameter names+types across effects (disambiguated per effect to avoid type clashes)
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        for p in &eff.params {
            let _ = writeln!(
                out,
                "\t{vname}{} {} `json:\"{}_{},omitempty\"`",
                go_exported(&p.name),
                go_type(&p.ty),
                eff.name,
                p.name
            );
        }
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // EffectOutcome & EffectOutcomeKind
    let _ = writeln!(out, "type EffectOutcomeKind string");
    let _ = writeln!(out);
    let _ = writeln!(out, "const (");
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        let _ = writeln!(out, "\tOutcome{vname}Ok EffectOutcomeKind = \"{vname}Ok\"");
        if eff.rejects.is_some() {
            let _ = writeln!(
                out,
                "\tOutcome{vname}Rejected EffectOutcomeKind = \"{vname}Rejected\""
            );
        }
    }
    let _ = writeln!(out, "\tOutcomeRejected EffectOutcomeKind = \"Rejected\"");
    let _ = writeln!(out, "\tOutcomeAmbiguous EffectOutcomeKind = \"Ambiguous\"");
    let _ = writeln!(out, ")");
    let _ = writeln!(out);
    let _ = writeln!(out, "type EffectOutcome struct {{");
    let _ = writeln!(out, "\tKind EffectOutcomeKind `json:\"kind\"`");
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        if eff.ret != TypeExpr::Unit {
            let _ = writeln!(
                out,
                "\t{vname}Value {} `json:\"{}_value,omitempty\"`",
                go_type(&eff.ret),
                eff.name
            );
        }
        if let Some(ref rej_ty) = eff.rejects {
            let _ = writeln!(
                out,
                "\t{vname}RejectCode {} `json:\"{}_reject_code,omitempty\"`",
                go_type(rej_ty),
                eff.name
            );
        }
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // CheckpointFrame
    let _ = writeln!(out, "type CheckpointFrame struct {{");
    let _ = writeln!(out, "\tStep string `json:\"step\"`");
    if has_q {
        let _ = writeln!(out, "\tQuorumOkMask  uint64 `json:\"quorum_ok_mask,omitempty\"`");
        let _ = writeln!(out, "\tQuorumRejMask uint64 `json:\"quorum_rej_mask,omitempty\"`");
        let _ = writeln!(out, "\tQuorumAmbMask uint64 `json:\"quorum_amb_mask,omitempty\"`");
    }
    for (_, cp) in ir.all_checkpoints() {
        let cp_p = to_pascal_case(&cp.label);
        for (lname, lty) in &cp.live_locals {
            let _ = writeln!(
                out,
                "\t{cp_p}{} {} `json:\"{}_{},omitempty\"`",
                go_exported(lname),
                go_type(lty),
                cp.label,
                lname
            );
        }
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "func (f *CheckpointFrame) Clone() *CheckpointFrame {{");
    let _ = writeln!(out, "\tif f == nil {{");
    let _ = writeln!(out, "\t\treturn nil");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tc := *f");
    let _ = writeln!(out, "\treturn &c");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    if has_q {
        let _ = writeln!(out, "func IsQuorumFrame(f *CheckpointFrame) bool {{");
        let _ = writeln!(out, "\tif f == nil {{");
        let _ = writeln!(out, "\t\treturn false");
        let _ = writeln!(out, "\t}}");
        let _ = writeln!(out, "\tswitch f.Step {{");
        for (_, cp) in ir.all_checkpoints() {
            if cp.quorum.is_some() {
                let tag = format!("v{}_{}", ir.version, cp.label);
                let _ = writeln!(out, "\tcase \"{tag}\":");
                let _ = writeln!(out, "\t\treturn true");
            }
        }
        let _ = writeln!(out, "\tdefault:");
        let _ = writeln!(out, "\t\treturn false");
        let _ = writeln!(out, "\t}}");
        let _ = writeln!(out, "}}");
        let _ = writeln!(out);
    }

    // Input & InputKind
    let _ = writeln!(out, "type InputKind string");
    let _ = writeln!(out);
    let _ = writeln!(out, "const (");
    for flow in &ir.flows {
        let vname = format!("Start{}", to_pascal_case(&flow.name));
        let _ = writeln!(out, "\tInput{vname} InputKind = \"{vname}\"");
    }
    let _ = writeln!(out, "\tInputResume InputKind = \"Resume\"");
    if has_q {
        let _ = writeln!(out, "\tInputResumeBranch InputKind = \"ResumeBranch\"");
    }
    for sig in &interrupts {
        let ivar = format!("Interrupt{}", to_pascal_case(sig));
        let _ = writeln!(out, "\tInput{ivar} InputKind = \"{ivar}\"");
    }
    let _ = writeln!(out, ")");
    let _ = writeln!(out);

    let _ = writeln!(out, "type Input struct {{");
    let _ = writeln!(out, "\tKind InputKind `json:\"kind\"`");
    for flow in &ir.flows {
        let vname = format!("Start{}", to_pascal_case(&flow.name));
        for p in &flow.params {
            let _ = writeln!(
                out,
                "\t{vname}{} {} `json:\"{}_{},omitempty\"`",
                go_exported(&p.name),
                go_type(&p.ty),
                flow.name,
                p.name
            );
        }
    }
    let _ = writeln!(out, "\tOutcome EffectOutcome `json:\"outcome,omitempty\"`");
    if has_q {
        let _ = writeln!(out, "\tBranch uint8 `json:\"branch,omitempty\"`");
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // FinishedResult, StepResult, OnViolation, ViolationEvent, Machine
    let _ = writeln!(out, "type FinishedResult struct {{");
    let _ = writeln!(out, "\tOK    bool   `json:\"ok\"`");
    let _ = writeln!(out, "\tError string `json:\"error,omitempty\"`");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "type StepResult struct {{");
    let _ = writeln!(out, "\tEffects  []Effect        `json:\"effects\"`");
    let _ = writeln!(out, "\tFinished *FinishedResult `json:\"finished,omitempty\"`");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "type OnViolation int");
    let _ = writeln!(out);
    let _ = writeln!(out, "const (");
    let _ = writeln!(out, "\tOnViolationLog OnViolation = iota");
    let _ = writeln!(out, "\tOnViolationFailFast");
    let _ = writeln!(out, ")");
    let _ = writeln!(out);

    let _ = writeln!(out, "type ViolationEvent struct {{");
    let _ = writeln!(out, "\tViolation InvariantViolation");
    let _ = writeln!(out, "\tState     {}", ir.state_name);
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "type Machine struct {{");
    let _ = writeln!(out, "\tState       {}               `json:\"state\"`", ir.state_name);
    let _ = writeln!(out, "\tActiveFrame *CheckpointFrame `json:\"active_frame,omitempty\"`");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "func NewMachine() *Machine {{");
    let _ = writeln!(out, "\treturn &Machine{{State: InitialState(), ActiveFrame: nil}}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "func (m *Machine) Clone() *Machine {{");
    let _ = writeln!(out, "\treturn &Machine{{State: m.State.Clone(), ActiveFrame: m.ActiveFrame.Clone()}}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "func (m *Machine) CheckInvariants() *InvariantViolation {{");
    let _ = writeln!(out, "\treturn CheckInvariants(m.State)");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // Step function (transactional on error: mutates candidate clone, commits on success)
    let _ = writeln!(out, "func (m *Machine) Step(input Input) (StepResult, error) {{");
    let _ = writeln!(out, "\tstate := m.State.Clone()");
    let _ = writeln!(out, "\tactiveFrame := m.ActiveFrame.Clone()");
    let _ = writeln!(out, "\tvar effects []Effect");
    let _ = writeln!(out, "\tvar finished *FinishedResult");
    let _ = writeln!(out, "\tswitch input.Kind {{");

    for flow in &ir.flows {
        let vname = format!("Start{}", to_pascal_case(&flow.name));
        let mut locals = BTreeMap::new();
        let _ = writeln!(out, "\tcase Input{vname}:");
        let _ = writeln!(out, "\t\tif activeFrame != nil {{");
        let _ = writeln!(out, "\t\t\treturn StepResult{{}}, errors.New(\"flow already in progress\")");
        let _ = writeln!(out, "\t\t}}");
        for p in &flow.params {
            locals.insert(p.name.clone(), p.ty.clone());
            let loc = go_local(&p.name);
            let _ = writeln!(out, "\t\t{loc} := input.{vname}{}", go_exported(&p.name));
            let _ = writeln!(out, "\t\t_ = {loc}");
        }
        if let Some(req) = &flow.requires {
            let cond = emit_go_expr(req, Some(&TypeExpr::Bool), ir, &state_fields, &locals, "state.");
            let _ = writeln!(out, "\t\tif !({cond}) {{");
            let _ = writeln!(
                out,
                "\t\t\treturn StepResult{{}}, errors.New(\"precondition not satisfied\")"
            );
            let _ = writeln!(out, "\t\t}}");
        }
        emit_go_actions(&mut out, &flow.start, ir, &state_fields, &mut locals, 2);
    }

    // Resume
    let _ = writeln!(out, "\tcase InputResume:");
    let _ = writeln!(out, "\t\tif activeFrame == nil {{");
    let _ = writeln!(out, "\t\t\treturn StepResult{{}}, errors.New(\"no active checkpoint\")");
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(out, "\t\tframe := activeFrame");
    let _ = writeln!(out, "\t\tactiveFrame = nil");
    let _ = writeln!(out, "\t\tswitch frame.Step {{");
    for (_, cp) in ir.all_checkpoints() {
        if cp.quorum.is_some() {
            continue;
        }
        let tag = format!("v{}_{}", ir.version, cp.label);
        let cp_p = to_pascal_case(&cp.label);
        let locals: BTreeMap<String, TypeExpr> = cp.live_locals.iter().cloned().collect();
        let _ = writeln!(out, "\t\tcase \"{tag}\":");
        for (n, _) in &cp.live_locals {
            let loc = go_local(n);
            let _ = writeln!(out, "\t\t\t{loc} := frame.{cp_p}{}", go_exported(n));
            let _ = writeln!(out, "\t\t\t_ = {loc}");
        }
        let eff = &ir.effects[&cp.effect];
        let eff_pascal = to_pascal_case(&eff.name);
        let _ = writeln!(out, "\t\t\tswitch input.Outcome.Kind {{");
        let _ = writeln!(out, "\t\t\tcase Outcome{eff_pascal}Ok:");
        let mut ok_l = locals.clone();
        if let Some((bname, bty)) = &cp.bind {
            ok_l.insert(bname.clone(), bty.clone());
            let loc = go_local(bname);
            let _ = writeln!(out, "\t\t\t\t{loc} := input.Outcome.{eff_pascal}Value");
            let _ = writeln!(out, "\t\t\t\t_ = {loc}");
        }
        emit_go_actions(&mut out, &cp.on_ok, ir, &state_fields, &mut ok_l, 4);

        if let Some((err_var, err_ty)) = &cp.rejected_bind {
            let _ = writeln!(out, "\t\t\tcase Outcome{eff_pascal}Rejected:");
            let mut rej_l = locals.clone();
            rej_l.insert(err_var.clone(), err_ty.clone());
            let loc = go_local(err_var);
            let _ = writeln!(out, "\t\t\t\t{loc} := input.Outcome.{eff_pascal}RejectCode");
            let _ = writeln!(out, "\t\t\t\t_ = {loc}");
            emit_go_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l, 4);

            let _ = writeln!(out, "\t\t\tcase OutcomeRejected:");
            let mut rej_l2 = locals.clone();
            rej_l2.insert(err_var.clone(), err_ty.clone());
            let default_code = match err_ty {
                TypeExpr::Named(en) => ir
                    .enums
                    .get(en)
                    .and_then(|vs| vs.first())
                    .map(|v| go_enum_const(en, v))
                    .unwrap_or_else(|| "\"\"".to_string()),
                _ => "\"\"".to_string(),
            };
            let _ = writeln!(out, "\t\t\t\t{loc} := {default_code}");
            let _ = writeln!(out, "\t\t\t\t_ = {loc}");
            emit_go_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l2, 4);
        } else {
            if eff.rejects.is_some() {
                let _ = writeln!(out, "\t\t\tcase Outcome{eff_pascal}Rejected, OutcomeRejected:");
            } else {
                let _ = writeln!(out, "\t\t\tcase OutcomeRejected:");
            }
            let mut rej_l = locals.clone();
            emit_go_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l, 4);
        }

        let _ = writeln!(out, "\t\t\tcase OutcomeAmbiguous:");
        let mut amb_l = locals.clone();
        emit_go_actions(&mut out, &cp.on_ambiguous, ir, &state_fields, &mut amb_l, 4);

        let _ = writeln!(out, "\t\t\tdefault:");
        let _ = writeln!(
            out,
            "\t\t\t\treturn StepResult{{}}, errors.New(\"mismatched effect outcome\")"
        );
        let _ = writeln!(out, "\t\t\t}}");
    }
    let _ = writeln!(out, "\t\tdefault:");
    let _ = writeln!(
        out,
        "\t\t\treturn StepResult{{}}, errors.New(\"mismatched checkpoint frame\")"
    );
    let _ = writeln!(out, "\t\t}}");

    // ResumeBranch (for quorum checkpoints)
    if has_q {
        let _ = writeln!(out, "\tcase InputResumeBranch:");
        let _ = writeln!(out, "\t\tif activeFrame == nil {{");
        let _ = writeln!(
            out,
            "\t\t\treturn StepResult{{}}, errors.New(\"no active quorum checkpoint\")"
        );
        let _ = writeln!(out, "\t\t}}");
        let _ = writeln!(out, "\t\tframe := activeFrame");
        let _ = writeln!(out, "\t\tactiveFrame = nil");
        let _ = writeln!(out, "\t\tswitch frame.Step {{");
        for (_, cp) in ir.all_checkpoints() {
            let Some(qspec) = &cp.quorum else { continue };
            let tag = format!("v{}_{}", ir.version, cp.label);
            let cp_p = to_pascal_case(&cp.label);
            let locals: BTreeMap<String, TypeExpr> = cp.live_locals.iter().cloned().collect();
            let total = qspec.branches.len();
            let required = qspec.required;
            let _ = writeln!(out, "\t\tcase \"{tag}\":");
            for (n, _) in &cp.live_locals {
                let loc = go_local(n);
                let _ = writeln!(out, "\t\t\t{loc} := frame.{cp_p}{}", go_exported(n));
                let _ = writeln!(out, "\t\t\t_ = {loc}");
            }
            let _ = writeln!(out, "\t\t\tif int(input.Branch) >= {total} {{");
            let _ = writeln!(
                out,
                "\t\t\t\treturn StepResult{{}}, errors.New(\"quorum branch index out of bounds\")"
            );
            let _ = writeln!(out, "\t\t\t}}");
            let _ = writeln!(out, "\t\t\tbit := uint64(1) << input.Branch");
            let _ = writeln!(
                out,
                "\t\t\tif (frame.QuorumOkMask|frame.QuorumRejMask|frame.QuorumAmbMask)&bit != 0 {{"
            );
            let _ = writeln!(
                out,
                "\t\t\t\treturn StepResult{{}}, errors.New(\"duplicate quorum branch outcome\")"
            );
            let _ = writeln!(out, "\t\t\t}}");
            let _ = writeln!(out, "\t\t\tokMask := frame.QuorumOkMask");
            let _ = writeln!(out, "\t\t\trejMask := frame.QuorumRejMask");
            let _ = writeln!(out, "\t\t\tambMask := frame.QuorumAmbMask");
            let _ = writeln!(out, "\t\t\tswitch input.Outcome.Kind {{");
            let _ = writeln!(out, "\t\t\tcase OutcomeRejected:");
            let _ = writeln!(out, "\t\t\t\trejMask |= bit");
            let _ = writeln!(out, "\t\t\tcase OutcomeAmbiguous:");
            let _ = writeln!(out, "\t\t\t\tambMask |= bit");
            let _ = writeln!(out, "\t\t\tdefault:");
            let _ = writeln!(out, "\t\t\t\tokMask |= bit");
            let _ = writeln!(out, "\t\t\t}}");
            let _ = writeln!(out, "\t\t\tokCnt := bits.OnesCount64(okMask)");
            let _ = writeln!(
                out,
                "\t\t\tdoneCnt := bits.OnesCount64(okMask | rejMask | ambMask)"
            );
            let _ = writeln!(out, "\t\t\tpendCnt := {total} - doneCnt");
            let _ = writeln!(out, "\t\t\tif pendCnt < 0 {{ pendCnt = 0 }}");
            let _ = writeln!(out, "\t\t\tif okCnt >= {required} {{");
            let mut ok_l = locals.clone();
            emit_go_actions(&mut out, &cp.on_ok, ir, &state_fields, &mut ok_l, 4);
            let _ = writeln!(out, "\t\t\t}} else if okCnt+pendCnt < {required} {{");
            let _ = writeln!(out, "\t\t\t\tif ambMask != 0 {{");
            let mut amb_l = locals.clone();
            emit_go_actions(&mut out, &cp.on_ambiguous, ir, &state_fields, &mut amb_l, 5);
            let _ = writeln!(out, "\t\t\t\t}} else {{");
            let mut rej_l = locals.clone();
            emit_go_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l, 5);
            let _ = writeln!(out, "\t\t\t\t}}");
            let _ = writeln!(out, "\t\t\t}} else {{");
            let _ = writeln!(out, "\t\t\t\trestored := frame.Clone()");
            let _ = writeln!(out, "\t\t\t\trestored.QuorumOkMask = okMask");
            let _ = writeln!(out, "\t\t\t\trestored.QuorumRejMask = rejMask");
            let _ = writeln!(out, "\t\t\t\trestored.QuorumAmbMask = ambMask");
            let _ = writeln!(out, "\t\t\t\tactiveFrame = restored");
            let _ = writeln!(out, "\t\t\t}}");
        }
        let _ = writeln!(out, "\t\tdefault:");
        let _ = writeln!(
            out,
            "\t\t\treturn StepResult{{}}, errors.New(\"mismatched quorum checkpoint\")"
        );
        let _ = writeln!(out, "\t\t}}");
    }

    // Interrupts
    for sig in &interrupts {
        let ivar = format!("Interrupt{}", to_pascal_case(sig));
        let _ = writeln!(out, "\tcase Input{ivar}:");
        let _ = writeln!(out, "\t\tif activeFrame == nil {{");
        let _ = writeln!(
            out,
            "\t\t\treturn StepResult{{}}, errors.New(\"no active checkpoint for interrupt\")"
        );
        let _ = writeln!(out, "\t\t}}");
        let _ = writeln!(out, "\t\tframe := activeFrame");
        let _ = writeln!(out, "\t\tactiveFrame = nil");
        let _ = writeln!(out, "\t\tswitch frame.Step {{");
        for (_, cp) in ir.all_checkpoints() {
            if let Some(intr) = cp.interrupts.iter().find(|x| &x.name == sig) {
                let tag = format!("v{}_{}", ir.version, cp.label);
                let cp_p = to_pascal_case(&cp.label);
                let mut ilocals: BTreeMap<String, TypeExpr> =
                    cp.live_locals.iter().cloned().collect();
                let _ = writeln!(out, "\t\tcase \"{tag}\":");
                for (n, _) in &cp.live_locals {
                    let loc = go_local(n);
                    let _ = writeln!(out, "\t\t\t{loc} := frame.{cp_p}{}", go_exported(n));
                    let _ = writeln!(out, "\t\t\t_ = {loc}");
                }
                emit_go_actions(&mut out, &intr.actions, ir, &state_fields, &mut ilocals, 3);
            }
        }
        let _ = writeln!(out, "\t\tdefault:");
        let _ = writeln!(
            out,
            "\t\t\treturn StepResult{{}}, errors.New(\"interrupt not enabled at current checkpoint\")"
        );
        let _ = writeln!(out, "\t\t}}");
    }

    let _ = writeln!(out, "\tdefault:");
    let _ = writeln!(out, "\t\treturn StepResult{{}}, errors.New(\"unknown input kind\")");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tm.State = state");
    let _ = writeln!(out, "\tm.ActiveFrame = activeFrame");
    let _ = writeln!(out, "\treturn StepResult{{Effects: effects, Finished: finished}}, nil");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // Online RV Monitor: Observe
    let _ = writeln!(
        out,
        "// Observe runs Step and enforces all declared safety invariants at runtime (Linux rv style)."
    );
    let _ = writeln!(
        out,
        "func (m *Machine) Observe(input Input, policy OnViolation, onViolation func(ViolationEvent)) (StepResult, error) {{"
    );
    let _ = writeln!(out, "\tres, err := m.Step(input)");
    let _ = writeln!(out, "\tif err != nil {{");
    let _ = writeln!(out, "\t\treturn res, err");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tif v := m.CheckInvariants(); v != nil {{");
    let _ = writeln!(out, "\t\tif onViolation != nil {{");
    let _ = writeln!(out, "\t\t\tonViolation(ViolationEvent{{Violation: *v, State: m.State.Clone()}})");
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(out, "\t\tif policy == OnViolationFailFast {{");
    let _ = writeln!(out, "\t\t\treturn res, errors.New(\"invariant violation: \" + v.ID)");
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn res, nil");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    // Thin Port interface + InMemoryPort + DriveWithPort
    let port_name = format!("{}Port", ir.state_name);
    let _ = writeln!(out, "type {port_name} interface {{");
    let _ = writeln!(out, "\tExecute(eff Effect, state *{}) EffectOutcome", ir.state_name);
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(out, "type InMemoryPort struct {{");
    let _ = writeln!(out, "\tExecutedCount int");
    let _ = writeln!(out, "\tScripted      []EffectOutcome");
    let _ = writeln!(out, "\tcursor        int");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "func NewInMemoryPort(scripted ...EffectOutcome) *InMemoryPort {{");
    let _ = writeln!(out, "\treturn &InMemoryPort{{Scripted: scripted}}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "func (p *InMemoryPort) Execute(eff Effect, state *{}) EffectOutcome {{",
        ir.state_name
    );
    let _ = writeln!(out, "\tp.ExecutedCount++");
    let _ = writeln!(out, "\tvar outcome EffectOutcome");
    let _ = writeln!(out, "\thasScripted := false");
    let _ = writeln!(out, "\tif p.cursor < len(p.Scripted) {{");
    let _ = writeln!(out, "\t\toutcome = p.Scripted[p.cursor]");
    let _ = writeln!(out, "\t\tp.cursor++");
    let _ = writeln!(out, "\t\thasScripted = true");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tswitch eff.Kind {{");
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        let _ = writeln!(out, "\tcase Effect{vname}:");
        let _ = writeln!(out, "\t\tif !hasScripted {{");
        let _ = writeln!(out, "\t\t\toutcome = EffectOutcome{{Kind: Outcome{vname}Ok}}");
        let _ = writeln!(out, "\t\t}}");
        if !eff.apply.is_empty() {
            let _ = writeln!(out, "\t\tif outcome.Kind == Outcome{vname}Ok && state != nil {{");
            let mut apply_locals = BTreeMap::new();
            for param in &eff.params {
                apply_locals.insert(param.name.clone(), param.ty.clone());
                let loc = go_local(&param.name);
                let _ = writeln!(
                    out,
                    "\t\t\t{loc} := eff.{vname}{}",
                    go_exported(&param.name)
                );
                let _ = writeln!(out, "\t\t\t_ = {loc}");
            }
            emit_go_apply_stmts(&mut out, &eff.apply, ir, &state_fields, &apply_locals, 3);
            let _ = writeln!(out, "\t\t}}");
        }
    }
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn outcome");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "func DriveWithPort(m *Machine, initial Input, port {port_name}, maxSteps int) (*FinishedResult, error) {{"
    );
    let _ = writeln!(out, "\tres, err := m.Step(initial)");
    let _ = writeln!(out, "\tif err != nil {{");
    let _ = writeln!(out, "\t\treturn nil, err");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\tfor step := 0; step < maxSteps; step++ {{");
    let _ = writeln!(out, "\t\tif res.Finished != nil || len(res.Effects) == 0 || m.ActiveFrame == nil {{");
    let _ = writeln!(out, "\t\t\treturn res.Finished, nil");
    let _ = writeln!(out, "\t\t}}");
    if has_q {
        let _ = writeln!(out, "\t\tif IsQuorumFrame(m.ActiveFrame) {{");
        let _ = writeln!(out, "\t\t\tbatch := res.Effects");
        let _ = writeln!(out, "\t\t\tfor idx, eff := range batch {{");
        let _ = writeln!(out, "\t\t\t\tif m.ActiveFrame == nil || !IsQuorumFrame(m.ActiveFrame) {{");
        let _ = writeln!(out, "\t\t\t\t\tbreak");
        let _ = writeln!(out, "\t\t\t\t}}");
        let _ = writeln!(out, "\t\t\t\toutcome := port.Execute(eff, &m.State)");
        let _ = writeln!(
            out,
            "\t\t\t\tres, err = m.Step(Input{{Kind: InputResumeBranch, Branch: uint8(idx), Outcome: outcome}})"
        );
        let _ = writeln!(out, "\t\t\t\tif err != nil {{");
        let _ = writeln!(out, "\t\t\t\t\treturn nil, err");
        let _ = writeln!(out, "\t\t\t\t}}");
        let _ = writeln!(out, "\t\t\t\tif res.Finished != nil {{");
        let _ = writeln!(out, "\t\t\t\t\treturn res.Finished, nil");
        let _ = writeln!(out, "\t\t\t\t}}");
        let _ = writeln!(out, "\t\t\t}}");
        let _ = writeln!(out, "\t\t\tcontinue");
        let _ = writeln!(out, "\t\t}}");
    }
    let _ = writeln!(out, "\t\toutcome := port.Execute(res.Effects[0], &m.State)");
    let _ = writeln!(
        out,
        "\t\tres, err = m.Step(Input{{Kind: InputResume, Outcome: outcome}})"
    );
    let _ = writeln!(out, "\t\tif err != nil {{");
    let _ = writeln!(out, "\t\t\treturn nil, err");
    let _ = writeln!(out, "\t\t}}");
    let _ = writeln!(out, "\t}}");
    let _ = writeln!(out, "\treturn res.Finished, nil");
    let _ = writeln!(out, "}}");

    out
}

fn emit_go_apply_stmts(
    out: &mut String,
    stmts: &[Stmt],
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &BTreeMap<String, TypeExpr>,
    indent: usize,
) {
    let pad = "\t".repeat(indent);
    for stmt in stmts {
        match stmt {
            Stmt::Assign { field, expr, .. } => {
                let target_ty = state_fields.get(field);
                let code = emit_go_expr(expr, target_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{} = {code}", go_exported(field));
            }
            Stmt::SetInsert { field, expr, .. } => {
                let elem_ty = match state_fields.get(field) {
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let code = emit_go_expr(expr, elem_ty, ir, state_fields, locals, "state.");
                let gf = go_exported(field);
                let _ = writeln!(out, "{pad}state.{gf} = ilvmSetInsert(state.{gf}, {code})");
            }
            Stmt::MapInsert {
                field, key, value, ..
            } => {
                let (k_ty, v_ty) = match state_fields.get(field) {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let kcode = emit_go_expr(key, k_ty, ir, state_fields, locals, "state.");
                let vcode = emit_go_expr(value, v_ty, ir, state_fields, locals, "state.");
                let gf = go_exported(field);
                let _ = writeln!(out, "{pad}state.{gf}[{kcode}] = {vcode}");
            }
            Stmt::SetRemove { field, expr, .. } => {
                let gf = go_exported(field);
                if let Some(TypeExpr::Map(k, _)) = state_fields.get(field) {
                    let kcode = emit_go_expr(expr, Some(k.as_ref()), ir, state_fields, locals, "state.");
                    let _ = writeln!(out, "{pad}delete(state.{gf}, {kcode})");
                } else {
                    let elem_ty = match state_fields.get(field) {
                        Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                        _ => None,
                    };
                    let code = emit_go_expr(expr, elem_ty, ir, state_fields, locals, "state.");
                    let _ = writeln!(out, "{pad}state.{gf} = ilvmSetRemove(state.{gf}, {code})");
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let c = emit_go_expr(cond, Some(&TypeExpr::Bool), ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}if {c} {{");
                emit_go_apply_stmts(out, then_body, ir, state_fields, locals, indent + 1);
                if else_body.is_empty() {
                    let _ = writeln!(out, "{pad}}}");
                } else {
                    let _ = writeln!(out, "{pad}}} else {{");
                    emit_go_apply_stmts(out, else_body, ir, state_fields, locals, indent + 1);
                    let _ = writeln!(out, "{pad}}}");
                }
            }
            _ => {}
        }
    }
}

fn emit_go_actions(
    out: &mut String,
    actions: &[IrAction],
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &mut BTreeMap<String, TypeExpr>,
    indent: usize,
) {
    let pad = "\t".repeat(indent);
    for action in actions {
        match action {
            IrAction::Let { name, expr } => {
                let ty = infer_expr_type(expr, ir, state_fields, locals);
                let code = emit_go_expr(expr, Some(&ty), ir, state_fields, locals, "state.");
                let loc = go_local(name);
                let _ = writeln!(out, "{pad}{loc} := {code}");
                let _ = writeln!(out, "{pad}_ = {loc}");
                locals.insert(name.clone(), ty);
            }
            IrAction::Assign { field, expr } => {
                let target_ty = state_fields.get(field);
                let code = emit_go_expr(expr, target_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{} = {code}", go_exported(field));
            }
            IrAction::SetInsert { field, expr } => {
                let elem_ty = match state_fields.get(field) {
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let code = emit_go_expr(expr, elem_ty, ir, state_fields, locals, "state.");
                let gf = go_exported(field);
                let _ = writeln!(out, "{pad}state.{gf} = ilvmSetInsert(state.{gf}, {code})");
            }
            IrAction::MapInsert { field, key, value } => {
                let (k_ty, v_ty) = match state_fields.get(field) {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let kcode = emit_go_expr(key, k_ty, ir, state_fields, locals, "state.");
                let vcode = emit_go_expr(value, v_ty, ir, state_fields, locals, "state.");
                let gf = go_exported(field);
                let _ = writeln!(out, "{pad}state.{gf}[{kcode}] = {vcode}");
            }
            IrAction::SetRemove { field, expr } => {
                let gf = go_exported(field);
                if let Some(TypeExpr::Map(k, _)) = state_fields.get(field) {
                    let kcode = emit_go_expr(expr, Some(k.as_ref()), ir, state_fields, locals, "state.");
                    let _ = writeln!(out, "{pad}delete(state.{gf}, {kcode})");
                } else {
                    let elem_ty = match state_fields.get(field) {
                        Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                        _ => None,
                    };
                    let code = emit_go_expr(expr, elem_ty, ir, state_fields, locals, "state.");
                    let _ = writeln!(out, "{pad}state.{gf} = ilvmSetRemove(state.{gf}, {code})");
                }
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                let c = emit_go_expr(cond, Some(&TypeExpr::Bool), ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}if {c} {{");
                let mut tl = locals.clone();
                emit_go_actions(out, then_actions, ir, state_fields, &mut tl, indent + 1);
                if else_actions.is_empty() {
                    let _ = writeln!(out, "{pad}}}");
                } else {
                    let _ = writeln!(out, "{pad}}} else {{");
                    let mut el = locals.clone();
                    emit_go_actions(out, else_actions, ir, state_fields, &mut el, indent + 1);
                    let _ = writeln!(out, "{pad}}}");
                }
            }
            IrAction::ParkAt {
                checkpoint,
                captured_locals,
                effect,
                args,
            } => {
                let eff = &ir.effects[effect];
                let vname = to_pascal_case(&eff.name);
                let mut eff_fields = vec![format!("Kind: Effect{vname}")];
                for (p, a) in eff.params.iter().zip(args.iter()) {
                    eff_fields.push(format!(
                        "{vname}{}: {}",
                        go_exported(&p.name),
                        emit_go_expr(a, Some(&p.ty), ir, state_fields, locals, "state.")
                    ));
                }
                let _ = writeln!(
                    out,
                    "{pad}effects = append(effects, Effect{{{}}})",
                    eff_fields.join(", ")
                );
                let tag = format!("v{}_{}", ir.version, checkpoint);
                let cp_p = to_pascal_case(checkpoint);
                let mut ffields = vec![format!("Step: \"{tag}\"")];
                for n in captured_locals {
                    ffields.push(format!("{cp_p}{}: {}", go_exported(n), go_local(n)));
                }
                let _ = writeln!(
                    out,
                    "{pad}activeFrame = &CheckpointFrame{{{}}}",
                    ffields.join(", ")
                );
            }
            IrAction::ParkQuorum {
                checkpoint,
                captured_locals,
                branches,
                ..
            } => {
                for b in branches {
                    let eff = &ir.effects[&b.effect];
                    let vname = to_pascal_case(&eff.name);
                    let mut eff_fields = vec![format!("Kind: Effect{vname}")];
                    for (p, a) in eff.params.iter().zip(b.args.iter()) {
                        eff_fields.push(format!(
                            "{vname}{}: {}",
                            go_exported(&p.name),
                            emit_go_expr(a, Some(&p.ty), ir, state_fields, locals, "state.")
                        ));
                    }
                    let _ = writeln!(
                        out,
                        "{pad}effects = append(effects, Effect{{{}}})",
                        eff_fields.join(", ")
                    );
                }
                let tag = format!("v{}_{}", ir.version, checkpoint);
                let cp_p = to_pascal_case(checkpoint);
                let mut ffields = vec![
                    format!("Step: \"{tag}\""),
                    "QuorumOkMask: 0".to_string(),
                    "QuorumRejMask: 0".to_string(),
                    "QuorumAmbMask: 0".to_string(),
                ];
                for n in captured_locals {
                    ffields.push(format!("{cp_p}{}: {}", go_exported(n), go_local(n)));
                }
                let _ = writeln!(
                    out,
                    "{pad}activeFrame = &CheckpointFrame{{{}}}",
                    ffields.join(", ")
                );
            }
            IrAction::ReturnOk(_) => {
                let _ = writeln!(out, "{pad}finished = &FinishedResult{{OK: true}}");
            }
            IrAction::ReturnErr(msg) => {
                let _ = writeln!(
                    out,
                    "{pad}finished = &FinishedResult{{OK: false, Error: {msg:?}}}"
                );
            }
        }
    }
}

fn emit_go_expr(
    expr: &Expr,
    expected_ty: Option<&TypeExpr>,
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &BTreeMap<String, TypeExpr>,
    state_prefix: &str,
) -> String {
    match expr {
        Expr::Bool(b) => b.to_string(),
        Expr::U64(n) => format!("uint64({n})"),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Unit => "struct{}{}".to_string(),
        Expr::None => "nil".to_string(),
        Expr::Some(inner) => {
            let inner_expected = match expected_ty {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            format!(
                "ilvmSome({})",
                emit_go_expr(inner, inner_expected, ir, state_fields, locals, state_prefix)
            )
        }
        Expr::Secret(inner) => {
            let inner_expected = match expected_ty {
                Some(TypeExpr::Secret(t)) => Some(t.as_ref()),
                _ => None,
            };
            format!(
                "NewSecret({})",
                emit_go_expr(inner, inner_expected, ir, state_fields, locals, state_prefix)
            )
        }
        Expr::Opaque(opt) => match opt {
            Some(n) => format!("{n}(struct{{}}{{}})"),
            None => "struct{}{}".to_string(),
        },
        Expr::SetLit(elems) => {
            if let Some(TypeExpr::Map(k, v)) = expected_ty
                && elems.is_empty()
            {
                return format!("make(map[{}]{})", go_type(k), go_type(v));
            }
            let elem_ty = match expected_ty {
                Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                _ => None,
            };
            let go_elem_ty = elem_ty
                .map(go_type)
                .or_else(|| {
                    elems
                        .first()
                        .map(|e| go_type(&infer_expr_type(e, ir, state_fields, locals)))
                })
                .unwrap_or_else(|| "string".to_string());
            let items: Vec<String> = elems
                .iter()
                .map(|e| emit_go_expr(e, elem_ty, ir, state_fields, locals, state_prefix))
                .collect();
            format!("[]{go_elem_ty}{{{}}}", items.join(", "))
        }
        Expr::MapLit(entries) => {
            let (k_ty, v_ty) = match expected_ty {
                Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                _ => (None, None),
            };
            let go_k = k_ty
                .map(go_type)
                .or_else(|| {
                    entries
                        .first()
                        .map(|(k, _)| go_type(&infer_expr_type(k, ir, state_fields, locals)))
                })
                .unwrap_or_else(|| "string".to_string());
            let go_v = v_ty
                .map(go_type)
                .or_else(|| {
                    entries
                        .first()
                        .map(|(_, v)| go_type(&infer_expr_type(v, ir, state_fields, locals)))
                })
                .unwrap_or_else(|| "string".to_string());
            if entries.is_empty() {
                format!("make(map[{go_k}]{go_v})")
            } else {
                let items: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| {
                        format!(
                            "{}: {}",
                            emit_go_expr(k, k_ty, ir, state_fields, locals, state_prefix),
                            emit_go_expr(v, v_ty, ir, state_fields, locals, state_prefix)
                        )
                    })
                    .collect();
                format!("map[{go_k}]{go_v}{{{}}}", items.join(", "))
            }
        }
        Expr::StructLit {
            struct_name: name,
            fields,
        } => {
            let sfields = ir.structs.get(name);
            let items: Vec<String> = fields
                .iter()
                .map(|(k, v)| {
                    let fty = sfields
                        .and_then(|fs| fs.iter().find(|p| p.name == *k))
                        .map(|p| &p.ty);
                    format!(
                        "{}: {}",
                        go_exported(k),
                        emit_go_expr(v, fty, ir, state_fields, locals, state_prefix)
                    )
                })
                .collect();
            format!("{name}{{{}}}", items.join(", "))
        }
        Expr::FieldAccess { receiver, field } => {
            format!(
                "{}.{}",
                emit_go_expr(receiver, None, ir, state_fields, locals, state_prefix),
                go_exported(field)
            )
        }
        Expr::FnCall { name, args } => {
            let fdecl = ir.functions.get(name);
            let items: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(idx, a)| {
                    let pty = fdecl.and_then(|fd| fd.params.get(idx)).map(|p| &p.ty);
                    emit_go_expr(a, pty, ir, state_fields, locals, state_prefix)
                })
                .collect();
            format!("{}({})", go_exported(name), items.join(", "))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let ret_ty = expected_ty
                .cloned()
                .unwrap_or_else(|| infer_expr_type(then_expr, ir, state_fields, locals));
            let c = emit_go_expr(cond, Some(&TypeExpr::Bool), ir, state_fields, locals, state_prefix);
            let t = emit_go_expr(then_expr, Some(&ret_ty), ir, state_fields, locals, state_prefix);
            let e = emit_go_expr(else_expr, Some(&ret_ty), ir, state_fields, locals, state_prefix);
            format!(
                "func() {} {{ if {c} {{ return {t} }}; return {e} }}()",
                go_type(&ret_ty)
            )
        }
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => {
            let mut q_locals = locals.clone();
            let vloc = go_local(var);
            let (iter_head, b) = match domain {
                QuantifierDomain::EnumType(ename) => {
                    q_locals.insert(var.clone(), TypeExpr::Named(ename.clone()));
                    let b = emit_go_expr(body, Some(&TypeExpr::Bool), ir, state_fields, &q_locals, state_prefix);
                    (format!("for _, {vloc} := range all{ename}Values"), b)
                }
                QuantifierDomain::Expr(dom_expr) => {
                    let dom_ty = infer_expr_type(dom_expr, ir, state_fields, locals);
                    let dom_code = emit_go_expr(dom_expr, Some(&dom_ty), ir, state_fields, locals, state_prefix);
                    match dom_ty {
                        TypeExpr::Map(k, _) => {
                            q_locals.insert(var.clone(), *k);
                            let b = emit_go_expr(body, Some(&TypeExpr::Bool), ir, state_fields, &q_locals, state_prefix);
                            (format!("for {vloc} := range {dom_code}"), b)
                        }
                        TypeExpr::Set(elem) => {
                            q_locals.insert(var.clone(), *elem);
                            let b = emit_go_expr(body, Some(&TypeExpr::Bool), ir, state_fields, &q_locals, state_prefix);
                            (format!("for _, {vloc} := range {dom_code}"), b)
                        }
                        _ => {
                            q_locals.insert(var.clone(), TypeExpr::String);
                            let b = emit_go_expr(body, Some(&TypeExpr::Bool), ir, state_fields, &q_locals, state_prefix);
                            (format!("for _, {vloc} := range {dom_code}"), b)
                        }
                    }
                }
            };
            match kind {
                QuantifierKind::ForAll => {
                    format!("func() bool {{ {iter_head} {{ if !({b}) {{ return false }} }}; return true }}()")
                }
                QuantifierKind::Exists => {
                    format!("func() bool {{ {iter_head} {{ if {b} {{ return true }} }}; return false }}()")
                }
            }
        }
        Expr::Ident(name) => {
            if locals.contains_key(name) {
                go_local(name)
            } else if state_fields.contains_key(name) {
                format!("{state_prefix}{}", go_exported(name))
            } else if let Some(TypeExpr::Named(en)) = expected_ty
                && ir.enums.get(en).is_some_and(|vs| vs.iter().any(|v| v == name))
            {
                go_enum_const(en, name)
            } else if let Some(en) = find_enum_for_variant(ir, name) {
                go_enum_const(en, name)
            } else {
                go_local(name)
            }
        }
        Expr::EnumVariant { enum_name, variant } => go_enum_const(enum_name, variant),
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => format!(
            "!({})",
            emit_go_expr(expr, Some(&TypeExpr::Bool), ir, state_fields, locals, state_prefix)
        ),
        Expr::Binary { op, left, right } => {
            let l_ty = infer_expr_type(left, ir, state_fields, locals);
            let r_ty = infer_expr_type(right, ir, state_fields, locals);
            let l_exp = if matches!(op, BinOp::Eq | BinOp::Ne) {
                Some(&r_ty)
            } else {
                None
            };
            let l = emit_go_expr(left, l_exp, ir, state_fields, locals, state_prefix);
            let r = emit_go_expr(right, Some(&l_ty), ir, state_fields, locals, state_prefix);
            match op {
                BinOp::Implies => format!("(!({l}) || ({r}))"),
                BinOp::And => format!("({l} && {r})"),
                BinOp::Or => format!("({l} || {r})"),
                BinOp::Eq => {
                    if matches!(l_ty, TypeExpr::Option(_)) || matches!(r_ty, TypeExpr::Option(_)) {
                        if matches!(right.as_ref(), Expr::None) {
                            format!("({l} == nil)")
                        } else if matches!(left.as_ref(), Expr::None) {
                            format!("({r} == nil)")
                        } else {
                            format!("ilvmPtrEq({l}, {r})")
                        }
                    } else {
                        format!("({l} == {r})")
                    }
                }
                BinOp::Ne => {
                    if matches!(l_ty, TypeExpr::Option(_)) || matches!(r_ty, TypeExpr::Option(_)) {
                        if matches!(right.as_ref(), Expr::None) {
                            format!("({l} != nil)")
                        } else if matches!(left.as_ref(), Expr::None) {
                            format!("({r} != nil)")
                        } else {
                            format!("!ilvmPtrEq({l}, {r})")
                        }
                    } else {
                        format!("({l} != {r})")
                    }
                }
                BinOp::Lt => format!("({l} < {r})"),
                BinOp::Le => format!("({l} <= {r})"),
                BinOp::Gt => format!("({l} > {r})"),
                BinOp::Ge => format!("({l} >= {r})"),
                BinOp::Add => format!("({l} + {r})"),
                BinOp::Sub => format!("ilvmSub({l}, {r})"),
            }
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let r_ty = infer_expr_type(receiver, ir, state_fields, locals);
            let r = emit_go_expr(receiver, Some(&r_ty), ir, state_fields, locals, state_prefix);
            match method.as_str() {
                "len" => format!("uint64(len({r}))"),
                "contains" => {
                    let elem_ty = match &r_ty {
                        TypeExpr::Set(t) => Some(t.as_ref()),
                        _ => None,
                    };
                    let a = emit_go_expr(&args[0], elem_ty, ir, state_fields, locals, state_prefix);
                    format!("ilvmSetContains({r}, {a})")
                }
                "contains_key" => {
                    let k_ty = match &r_ty {
                        TypeExpr::Map(k, _) => Some(k.as_ref()),
                        _ => None,
                    };
                    let a = emit_go_expr(&args[0], k_ty, ir, state_fields, locals, state_prefix);
                    format!("ilvmMapContainsKey({r}, {a})")
                }
                "get" => {
                    let k_ty = match &r_ty {
                        TypeExpr::Map(k, _) => Some(k.as_ref()),
                        _ => None,
                    };
                    let a = emit_go_expr(&args[0], k_ty, ir, state_fields, locals, state_prefix);
                    format!("ilvmMapGet({r}, {a})")
                }
                other => format!("{r}.{}()", go_exported(other)),
            }
        }
    }
}
