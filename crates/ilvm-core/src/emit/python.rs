//! Pure, zero-I/O, zero-dependency Python 3 Code Generator (`--emit python`, Issue `#19`).
//!
//! Emits clean, type-annotated, stdlib-only Python 3.9+ modules (`dataclasses`, `Enum`,
//! `Protocol`, `typing`) that are drop-in semantically equivalent to ILVM's Rust, TypeScript,
//! Go, and Java backends:
//! - Enums (`str, Enum`), frozen dataclasses for `struct`/`opaque`, `Secret[T]` with `<REDACTED>`
//!   `__str__`/`__repr__` non-interference, pure `fn` helpers, `forall`/`exists` quantifiers;
//! - Versioned `CheckpointFrame`s, `quorum(k of n)` bitmask aggregation, `on <sig> while @cp`
//!   interrupts, `try_step` / `step`, online RV `observe()` (`OnViolation.LOG | FAIL_FAST`),
//!   thin `Port` (`Protocol`) + `InMemoryPort` + `drive_with_port`, and executable `migrate_from_vN`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::{BinOp, Expr, QuantifierDomain, QuantifierKind, Stmt, TypeExpr, UnaryOp};
use crate::ir::{IrAction, IrModule, to_pascal_case};

pub fn py_ident(name: &str) -> String {
    if is_py_keyword(name) {
        format!("{name}_")
    } else {
        name.to_string()
    }
}

fn is_py_keyword(s: &str) -> bool {
    matches!(
        s,
        "False"
            | "None"
            | "True"
            | "and"
            | "as"
            | "assert"
            | "async"
            | "await"
            | "break"
            | "class"
            | "continue"
            | "def"
            | "del"
            | "elif"
            | "else"
            | "except"
            | "finally"
            | "for"
            | "from"
            | "global"
            | "if"
            | "import"
            | "in"
            | "is"
            | "lambda"
            | "nonlocal"
            | "not"
            | "or"
            | "pass"
            | "raise"
            | "return"
            | "try"
            | "while"
            | "with"
            | "yield"
    )
}

pub fn py_str_lit(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}

fn py_uses_secret(ir: &IrModule) -> bool {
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

fn py_interrupt_names(ir: &IrModule) -> Vec<String> {
    let mut names = BTreeSet::new();
    for (_, cp) in ir.all_checkpoints() {
        for intr in &cp.interrupts {
            names.insert(intr.name.clone());
        }
    }
    names.into_iter().collect()
}

fn format_union(items: &[String]) -> String {
    match items.len() {
        0 => "NoReturn".to_string(),
        1 => items[0].clone(),
        _ => format!("Union[{}]", items.join(", ")),
    }
}

fn py_field_needs_factory(ty: &TypeExpr, ir: &IrModule) -> bool {
    match ty {
        TypeExpr::Bool | TypeExpr::U64 | TypeExpr::String | TypeExpr::Unit | TypeExpr::Option(_) => {
            false
        }
        TypeExpr::Named(en) => !ir.enums.contains_key(en),
        TypeExpr::Set(_) | TypeExpr::Map(_, _) | TypeExpr::Secret(_) => true,
    }
}

fn py_dataclass_default(ty: &TypeExpr, ir: &IrModule) -> String {
    match ty {
        TypeExpr::Bool => "False".to_string(),
        TypeExpr::U64 => "0".to_string(),
        TypeExpr::String => "\"\"".to_string(),
        TypeExpr::Unit | TypeExpr::Option(_) => "None".to_string(),
        TypeExpr::Named(en) if ir.enums.contains_key(en) => {
            let v0 = ir.enums[en]
                .first()
                .map(|s| py_ident(s))
                .unwrap_or_default();
            format!("{en}.{v0}")
        }
        _ => format!("field(default_factory=lambda: {})", default_py_val(ty, ir)),
    }
}

fn infer_py_simple_type<'a>(
    expr: &Expr,
    ir: &'a IrModule,
    state_fields: &'a BTreeMap<String, TypeExpr>,
    locals: &'a BTreeMap<String, TypeExpr>,
) -> Option<&'a TypeExpr> {
    match expr {
        Expr::Ident(n) => locals.get(n).or_else(|| state_fields.get(n)),
        Expr::FieldAccess { receiver, field } => {
            if let Some(TypeExpr::Named(sn)) =
                infer_py_simple_type(receiver, ir, state_fields, locals)
                && let Some(sfields) = ir.structs.get(sn)
            {
                return sfields.iter().find(|f| f.name == *field).map(|f| &f.ty);
            }
            None
        }
        Expr::FnCall { name, .. } => ir.functions.get(name).map(|fd| &fd.ret),
        _ => None,
    }
}

pub fn emit_python(ir: &IrModule) -> String {
    let mut out = String::new();
    let port_name = format!("{}Port", ir.state_name);
    let has_q = ir.all_checkpoints().iter().any(|(_, cp)| cp.quorum.is_some());
    let interrupts = py_interrupt_names(ir);
    let uses_secret = py_uses_secret(ir);
    let uses_dataclass_field = ir
        .all_checkpoints()
        .iter()
        .any(|(_, cp)| cp.live_locals.iter().any(|(_, t)| py_field_needs_factory(t, ir)));

    let _ = writeln!(
        out,
        "# @generated by ILVM (Intent-Level Virtual Machine) — module `{}` v{}",
        ir.name, ir.version
    );
    let _ = writeln!(
        out,
        "# Pure, zero-dependency, versioned FSM core for Python 3 (stdlib only)."
    );
    let _ = writeln!(
        out,
        "# Includes: try_step, step, observe (RV monitor), Port/InMemoryPort, drive_with_port."
    );
    let _ = writeln!(out, "from __future__ import annotations");
    let _ = writeln!(out);
    if uses_dataclass_field {
        let _ = writeln!(out, "from dataclasses import dataclass, field");
    } else {
        let _ = writeln!(out, "from dataclasses import dataclass");
    }
    let _ = writeln!(out, "from enum import Enum");
    let _ = writeln!(
        out,
        "from typing import Any, Callable, Dict, Generic, List, Literal, NoReturn, Optional, Protocol, Set, Tuple, TypeVar, Union"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "MODULE_VERSION: int = {}", ir.version);
    let _ = writeln!(out, "_T = TypeVar(\"_T\")");
    let _ = writeln!(out);

    // Opaque host payload wrappers (data-independent in BFS, typed at runtime)
    for oname in &ir.opaques {
        let _ = writeln!(out, "@dataclass(frozen=True)");
        let _ = writeln!(out, "class {oname}:");
        let _ = writeln!(out, "    tag: str = {}", py_str_lit(oname));
        let _ = writeln!(out, "    payload: Any = None");
        let _ = writeln!(out);
    }

    // Secret<T> redacted wrapper
    if uses_secret {
        let _ = writeln!(
            out,
            "# Redacted secret wrapper: str() and repr() always emit '<REDACTED>'."
        );
        let _ = writeln!(out, "@dataclass(frozen=True)");
        let _ = writeln!(out, "class Secret(Generic[_T]):");
        let _ = writeln!(out, "    _value: _T");
        let _ = writeln!(out);
        let _ = writeln!(out, "    def expose_for_authorized_effect(self) -> _T:");
        let _ = writeln!(out, "        return self._value");
        let _ = writeln!(out);
        let _ = writeln!(out, "    def __repr__(self) -> str:");
        let _ = writeln!(out, "        return \"<REDACTED>\"");
        let _ = writeln!(out);
        let _ = writeln!(out, "    def __str__(self) -> str:");
        let _ = writeln!(out, "        return \"<REDACTED>\"");
        let _ = writeln!(out);
        let _ = writeln!(out, "def secret(value: _T) -> Secret[_T]:");
        let _ = writeln!(out, "    return Secret(value)");
        let _ = writeln!(out);
    }

    // Enums
    for (ename, variants) in &ir.enums {
        let _ = writeln!(out, "class {ename}(str, Enum):");
        for v in variants {
            let pyv = py_ident(v);
            let _ = writeln!(out, "    {pyv} = {}", py_str_lit(v));
        }
        let _ = writeln!(out);
        let _ = writeln!(out, "    def __str__(self) -> str:");
        let _ = writeln!(out, "        return str(self.value)");
        let _ = writeln!(out);
    }

    // Structs
    for (sname, sfields) in &ir.structs {
        let _ = writeln!(out, "@dataclass(frozen=True)");
        let _ = writeln!(out, "class {sname}:");
        if sfields.is_empty() {
            let _ = writeln!(out, "    pass");
        } else {
            for f in sfields {
                let _ = writeln!(out, "    {}: {}", py_ident(&f.name), py_type(&f.ty));
            }
        }
        let _ = writeln!(out);
    }

    // Pure functions
    let empty_state_fields: BTreeMap<String, TypeExpr> = BTreeMap::new();
    for fd in ir.functions.values() {
        let params: Vec<String> = fd
            .params
            .iter()
            .map(|p| format!("{}: {}", py_ident(&p.name), py_type(&p.ty)))
            .collect();
        let mut fn_locals = BTreeMap::new();
        for p in &fd.params {
            fn_locals.insert(p.name.clone(), p.ty.clone());
        }
        let body = emit_py_expr_typed(&fd.body, Some(&fd.ret), ir, &empty_state_fields, &fn_locals, "");
        let _ = writeln!(
            out,
            "def {}({}) -> {}:",
            py_ident(&fd.name),
            params.join(", "),
            py_type(&fd.ret)
        );
        let _ = writeln!(out, "    return {body}");
        let _ = writeln!(out);
    }

    // State dataclass + clone()
    let _ = writeln!(out, "@dataclass");
    let _ = writeln!(out, "class {}:", ir.state_name);
    if ir.fields.is_empty() {
        let _ = writeln!(out, "    pass");
    } else {
        for f in &ir.fields {
            let _ = writeln!(out, "    {}: {}", py_ident(&f.name), py_type(&f.ty));
        }
    }
    let _ = writeln!(out);
    let _ = writeln!(out, "    def clone(self) -> {}:", ir.state_name);
    let _ = writeln!(out, "        return {}(", ir.state_name);
    for f in &ir.fields {
        let fname = py_ident(&f.name);
        if matches!(f.ty, TypeExpr::Set(_) | TypeExpr::Map(_, _)) {
            let _ = writeln!(out, "            {fname}=self.{fname}.copy(),");
        } else {
            let _ = writeln!(out, "            {fname}=self.{fname},");
        }
    }
    let _ = writeln!(out, "        )");
    let _ = writeln!(out);

    let state_fields: BTreeMap<String, TypeExpr> = ir
        .fields
        .iter()
        .map(|f| (f.name.clone(), f.ty.clone()))
        .collect();
    let empty_locals = BTreeMap::new();

    // initial_state()
    let _ = writeln!(out, "def initial_state() -> {}:", ir.state_name);
    let _ = writeln!(out, "    return {}(", ir.state_name);
    for f in &ir.fields {
        let fname = py_ident(&f.name);
        let init = if matches!(&f.init, Expr::SetLit(v) if v.is_empty())
            && matches!(f.ty, TypeExpr::Map(_, _))
        {
            "{}".to_string()
        } else {
            emit_py_expr_typed(&f.init, Some(&f.ty), ir, &state_fields, &empty_locals, "")
        };
        let _ = writeln!(out, "        {fname}={init},");
    }
    let _ = writeln!(out, "    )");
    let _ = writeln!(out);

    // Invariants
    let _ = writeln!(out, "@dataclass(frozen=True)");
    let _ = writeln!(out, "class InvariantViolation:");
    let _ = writeln!(out, "    id: str");
    let _ = writeln!(out, "    description: str");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "def check_invariants(state: {}) -> Optional[InvariantViolation]:",
        ir.state_name
    );
    for inv in &ir.invariants {
        let cond = emit_py_expr(&inv.expr, ir, &state_fields, &empty_locals, "state.");
        let _ = writeln!(out, "    if not ({cond}):");
        let _ = writeln!(
            out,
            "        return InvariantViolation(id={}, description={})",
            py_str_lit(&inv.id),
            py_str_lit(&inv.description)
        );
    }
    let _ = writeln!(out, "    return None");
    let _ = writeln!(out);

    // Effect discriminated dataclasses
    let mut eff_variants = Vec::new();
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        let cls = format!("Eff{vname}");
        eff_variants.push(cls.clone());
        let _ = writeln!(out, "@dataclass(frozen=True)");
        let _ = writeln!(out, "class {cls}:");
        for p in &eff.params {
            let _ = writeln!(out, "    {}: {}", py_ident(&p.name), py_type(&p.ty));
        }
        let _ = writeln!(
            out,
            "    kind: Literal[{}] = {}",
            py_str_lit(&vname),
            py_str_lit(&vname)
        );
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "Effect = {}", format_union(&eff_variants));
    let _ = writeln!(out);

    // EffectOutcome discriminated dataclasses
    let mut outcome_variants = Vec::new();
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        let ok_tag = format!("{vname}Ok");
        let ok_cls = format!("Outcome{ok_tag}");
        outcome_variants.push(ok_cls.clone());
        let _ = writeln!(out, "@dataclass(frozen=True)");
        let _ = writeln!(out, "class {ok_cls}:");
        if eff.ret != TypeExpr::Unit {
            let _ = writeln!(out, "    value: {}", py_type(&eff.ret));
        }
        let _ = writeln!(
            out,
            "    kind: Literal[{}] = {}",
            py_str_lit(&ok_tag),
            py_str_lit(&ok_tag)
        );
        let _ = writeln!(out);

        if let Some(ref rej_ty) = eff.rejects {
            let rej_tag = format!("{vname}Rejected");
            let rej_cls = format!("Outcome{rej_tag}");
            outcome_variants.push(rej_cls.clone());
            let _ = writeln!(out, "@dataclass(frozen=True)");
            let _ = writeln!(out, "class {rej_cls}:");
            let _ = writeln!(out, "    code: {}", py_type(rej_ty));
            let _ = writeln!(
                out,
                "    kind: Literal[{}] = {}",
                py_str_lit(&rej_tag),
                py_str_lit(&rej_tag)
            );
            let _ = writeln!(out);
        }
    }
    outcome_variants.push("OutcomeRejected".to_string());
    let _ = writeln!(out, "@dataclass(frozen=True)");
    let _ = writeln!(out, "class OutcomeRejected:");
    let _ = writeln!(out, "    kind: Literal[\"Rejected\"] = \"Rejected\"");
    let _ = writeln!(out);
    outcome_variants.push("OutcomeAmbiguous".to_string());
    let _ = writeln!(out, "@dataclass(frozen=True)");
    let _ = writeln!(out, "class OutcomeAmbiguous:");
    let _ = writeln!(out, "    kind: Literal[\"Ambiguous\"] = \"Ambiguous\"");
    let _ = writeln!(out);
    let _ = writeln!(out, "EffectOutcome = {}", format_union(&outcome_variants));
    let _ = writeln!(out);

    // Versioned CheckpointFrame dataclasses
    let all_cps = ir.all_checkpoints();
    let mut frame_variants = Vec::new();
    for (_, cp) in &all_cps {
        let tag = format!("v{}_{}", ir.version, cp.label);
        let cls = format!("FrameV{}{}", ir.version, to_pascal_case(&cp.label));
        frame_variants.push(cls.clone());
        let _ = writeln!(out, "@dataclass(frozen=True)");
        let _ = writeln!(out, "class {cls}:");
        if cp.quorum.is_some() {
            let _ = writeln!(out, "    quorum_ok_mask: int = 0");
            let _ = writeln!(out, "    quorum_rej_mask: int = 0");
            let _ = writeln!(out, "    quorum_amb_mask: int = 0");
        }
        for (n, t) in &cp.live_locals {
            let _ = writeln!(
                out,
                "    {}: {} = {}",
                py_ident(n),
                py_type(t),
                py_dataclass_default(t, ir)
            );
        }
        let _ = writeln!(
            out,
            "    step: Literal[{}] = {}",
            py_str_lit(&tag),
            py_str_lit(&tag)
        );
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "CheckpointFrame = {}", format_union(&frame_variants));
    let _ = writeln!(out);

    // Machine snapshot & initial_machine()
    let _ = writeln!(out, "@dataclass");
    let _ = writeln!(out, "class Machine:");
    let _ = writeln!(out, "    state: {}", ir.state_name);
    let _ = writeln!(out, "    active_frame: Optional[CheckpointFrame] = None");
    let _ = writeln!(out);
    let _ = writeln!(out, "    def clone(self) -> Machine:");
    let _ = writeln!(
        out,
        "        return Machine(state=self.state.clone(), active_frame=self.active_frame)"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "    def current_checkpoint(self) -> Optional[str]:");
    let _ = writeln!(
        out,
        "        return None if self.active_frame is None else self.active_frame.step"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "def initial_machine() -> Machine:");
    let _ = writeln!(out, "    return Machine(state=initial_state(), active_frame=None)");
    let _ = writeln!(out);

    // Input discriminated dataclasses
    let mut input_variants = Vec::new();
    for flow in &ir.flows {
        let vname = format!("Start{}", to_pascal_case(&flow.name));
        let cls = format!("Input{vname}");
        input_variants.push(cls.clone());
        let _ = writeln!(out, "@dataclass(frozen=True)");
        let _ = writeln!(out, "class {cls}:");
        for p in &flow.params {
            let _ = writeln!(out, "    {}: {}", py_ident(&p.name), py_type(&p.ty));
        }
        let _ = writeln!(
            out,
            "    kind: Literal[{}] = {}",
            py_str_lit(&vname),
            py_str_lit(&vname)
        );
        let _ = writeln!(out);
    }
    input_variants.push("InputResume".to_string());
    let _ = writeln!(out, "@dataclass(frozen=True)");
    let _ = writeln!(out, "class InputResume:");
    let _ = writeln!(out, "    outcome: EffectOutcome");
    let _ = writeln!(out, "    kind: Literal[\"Resume\"] = \"Resume\"");
    let _ = writeln!(out);
    if has_q {
        input_variants.push("InputResumeBranch".to_string());
        let _ = writeln!(out, "@dataclass(frozen=True)");
        let _ = writeln!(out, "class InputResumeBranch:");
        let _ = writeln!(out, "    branch: int");
        let _ = writeln!(out, "    outcome: EffectOutcome");
        let _ = writeln!(out, "    kind: Literal[\"ResumeBranch\"] = \"ResumeBranch\"");
        let _ = writeln!(out);
    }
    for sig in &interrupts {
        let ivar = format!("Interrupt{}", to_pascal_case(sig));
        let cls = format!("Input{ivar}");
        input_variants.push(cls.clone());
        let _ = writeln!(out, "@dataclass(frozen=True)");
        let _ = writeln!(out, "class {cls}:");
        let _ = writeln!(
            out,
            "    kind: Literal[{}] = {}",
            py_str_lit(&ivar),
            py_str_lit(&ivar)
        );
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "Input = {}", format_union(&input_variants));
    let _ = writeln!(out);

    // Result types
    let _ = writeln!(out, "@dataclass(frozen=True)");
    let _ = writeln!(out, "class FinishedResult:");
    let _ = writeln!(out, "    ok: bool");
    let _ = writeln!(out, "    error: Optional[str] = None");
    let _ = writeln!(out);
    let _ = writeln!(out, "@dataclass(frozen=True)");
    let _ = writeln!(out, "class StepResult:");
    let _ = writeln!(out, "    machine: Machine");
    let _ = writeln!(out, "    effects: List[Effect]");
    let _ = writeln!(out, "    finished: Optional[FinishedResult] = None");
    let _ = writeln!(out, "    ok: Literal[True] = True");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "StepErrorCode = Literal[\n    \"FLOW_IN_PROGRESS\",\n    \"PRECONDITION_FAILED\",\n    \"NO_ACTIVE_CHECKPOINT\",\n    \"MISMATCHED_OUTCOME\",\n    \"INTERRUPT_NOT_ENABLED\",\n]"
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "@dataclass(frozen=True)");
    let _ = writeln!(out, "class StepError:");
    let _ = writeln!(out, "    code: StepErrorCode");
    let _ = writeln!(out, "    message: str");
    let _ = writeln!(out, "    ok: Literal[False] = False");
    let _ = writeln!(out);
    let _ = writeln!(out, "TryStepResult = Union[StepResult, StepError]");
    let _ = writeln!(out);

    if has_q {
        let _ = writeln!(out, "def _popcnt(x: int) -> int:");
        let _ = writeln!(out, "    return bin(x & 0xFFFFFFFFFFFFFFFF).count(\"1\")");
        let _ = writeln!(out);
        let _ = writeln!(out, "def is_quorum_frame(frame: Optional[CheckpointFrame]) -> bool:");
        let _ = writeln!(
            out,
            "    return frame is not None and hasattr(frame, \"quorum_ok_mask\")"
        );
        let _ = writeln!(out);
    }

    // try_step()
    let _ = writeln!(
        out,
        "def try_step(_ilvm_machine: Machine, _ilvm_input: Input) -> TryStepResult:"
    );
    let _ = writeln!(out, "    _ilvm_state = _ilvm_machine.state.clone()");
    let _ = writeln!(
        out,
        "    _ilvm_active_frame: Optional[CheckpointFrame] = _ilvm_machine.active_frame"
    );
    let _ = writeln!(out, "    _ilvm_effects: List[Effect] = []");
    let _ = writeln!(
        out,
        "    _ilvm_finished: Optional[FinishedResult] = None"
    );

    let mut first_branch = true;
    for flow in &ir.flows {
        let vname = format!("Start{}", to_pascal_case(&flow.name));
        let cls = format!("Input{vname}");
        let kw = if first_branch { "if" } else { "elif" };
        first_branch = false;
        let mut locals = BTreeMap::new();
        let _ = writeln!(out, "    {kw} isinstance(_ilvm_input, {cls}):");
        let _ = writeln!(
            out,
            "        if _ilvm_active_frame is not None:\n            return StepError(code=\"FLOW_IN_PROGRESS\", message=\"flow already in progress\")"
        );
        for p in &flow.params {
            locals.insert(p.name.clone(), p.ty.clone());
            let pname = py_ident(&p.name);
            let _ = writeln!(out, "        {pname} = _ilvm_input.{pname}");
        }
        if let Some(req) = &flow.requires {
            let cond = emit_py_expr(req, ir, &state_fields, &locals, "_ilvm_state.");
            let _ = writeln!(
                out,
                "        if not ({cond}):\n            return StepError(code=\"PRECONDITION_FAILED\", message=\"precondition not satisfied\")"
            );
        }
        emit_py_actions(
            &mut out,
            &flow.start,
            ir,
            &state_fields,
            &mut locals,
            8,
        );
    }

    // Resume branch
    let resume_kw = if first_branch { "if" } else { "elif" };
    let _ = writeln!(out, "    {resume_kw} isinstance(_ilvm_input, InputResume):");
    let _ = writeln!(
        out,
        "        if _ilvm_active_frame is None:\n            return StepError(code=\"NO_ACTIVE_CHECKPOINT\", message=\"no active checkpoint\")"
    );
    let _ = writeln!(out, "        _ilvm_frame = _ilvm_active_frame");
    let _ = writeln!(out, "        _ilvm_active_frame = None");
    let _ = writeln!(out, "        _ilvm_outcome = _ilvm_input.outcome");
    let mut first_cp = true;
    for (_, cp) in &all_cps {
        if cp.quorum.is_some() {
            continue;
        }
        let cp_kw = if first_cp { "if" } else { "elif" };
        first_cp = false;
        let cls = format!("FrameV{}{}", ir.version, to_pascal_case(&cp.label));
        let locals: BTreeMap<String, TypeExpr> = cp.live_locals.iter().cloned().collect();
        let _ = writeln!(out, "        {cp_kw} isinstance(_ilvm_frame, {cls}):");
        for (n, _) in &cp.live_locals {
            let pn = py_ident(n);
            let _ = writeln!(out, "            {pn} = _ilvm_frame.{pn}");
        }
        let eff = &ir.effects[&cp.effect];
        let eff_pascal = to_pascal_case(&eff.name);
        let ok_cls = format!("Outcome{eff_pascal}Ok");
        let _ = writeln!(out, "            if isinstance(_ilvm_outcome, {ok_cls}):");
        let mut ok_l = locals.clone();
        if let Some((bname, bty)) = &cp.bind {
            ok_l.insert(bname.clone(), bty.clone());
            let pb = py_ident(bname);
            let _ = writeln!(out, "                {pb} = _ilvm_outcome.value");
        }
        emit_py_actions(&mut out, &cp.on_ok, ir, &state_fields, &mut ok_l, 16);

        if let Some((err_var, err_ty)) = &cp.rejected_bind {
            let rej_cls = format!("Outcome{eff_pascal}Rejected");
            let pev = py_ident(err_var);
            let _ = writeln!(out, "            elif isinstance(_ilvm_outcome, {rej_cls}):");
            let mut rej_l = locals.clone();
            rej_l.insert(err_var.clone(), err_ty.clone());
            let _ = writeln!(out, "                {pev} = _ilvm_outcome.code");
            emit_py_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l, 16);

            let _ = writeln!(out, "            elif isinstance(_ilvm_outcome, OutcomeRejected):");
            let mut rej_l2 = locals.clone();
            rej_l2.insert(err_var.clone(), err_ty.clone());
            let default_code = default_py_val(err_ty, ir);
            let _ = writeln!(out, "                {pev} = {default_code}");
            emit_py_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l2, 16);
        } else {
            let rej_cond = if eff.rejects.is_some() {
                format!(
                    "isinstance(_ilvm_outcome, (Outcome{eff_pascal}Rejected, OutcomeRejected))"
                )
            } else {
                "isinstance(_ilvm_outcome, OutcomeRejected)".to_string()
            };
            let _ = writeln!(out, "            elif {rej_cond}:");
            let mut rej_l = locals.clone();
            emit_py_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l, 16);
        }
        let _ = writeln!(out, "            elif isinstance(_ilvm_outcome, OutcomeAmbiguous):");
        let mut amb_l = locals.clone();
        emit_py_actions(
            &mut out,
            &cp.on_ambiguous,
            ir,
            &state_fields,
            &mut amb_l,
            16,
        );
        let _ = writeln!(
            out,
            "            else:\n                return StepError(code=\"MISMATCHED_OUTCOME\", message=\"mismatched effect outcome\")"
        );
    }
    if first_cp {
        let _ = writeln!(
            out,
            "        return StepError(code=\"MISMATCHED_OUTCOME\", message=\"mismatched checkpoint\")"
        );
    } else {
        let _ = writeln!(
            out,
            "        else:\n            return StepError(code=\"MISMATCHED_OUTCOME\", message=\"mismatched checkpoint\")"
        );
    }

    // ResumeBranch (for quorum)
    if has_q {
        let _ = writeln!(out, "    elif isinstance(_ilvm_input, InputResumeBranch):");
        let _ = writeln!(
            out,
            "        if _ilvm_active_frame is None:\n            return StepError(code=\"NO_ACTIVE_CHECKPOINT\", message=\"no active quorum checkpoint\")"
        );
        let _ = writeln!(out, "        _ilvm_frame = _ilvm_active_frame");
        let _ = writeln!(out, "        _ilvm_active_frame = None");
        let _ = writeln!(out, "        _ilvm_outcome = _ilvm_input.outcome");
        let mut first_q = true;
        for (_, cp) in &all_cps {
            let Some(qspec) = &cp.quorum else { continue };
            let q_kw = if first_q { "if" } else { "elif" };
            first_q = false;
            let cls = format!("FrameV{}{}", ir.version, to_pascal_case(&cp.label));
            let locals: BTreeMap<String, TypeExpr> = cp.live_locals.iter().cloned().collect();
            let total = qspec.branches.len();
            let required = qspec.required;
            let _ = writeln!(out, "        {q_kw} isinstance(_ilvm_frame, {cls}):");
            for (n, _) in &cp.live_locals {
                let pn = py_ident(n);
                let _ = writeln!(out, "            {pn} = _ilvm_frame.{pn}");
            }
            let _ = writeln!(
                out,
                "            if not isinstance(_ilvm_input.branch, int) or _ilvm_input.branch < 0 or _ilvm_input.branch >= {total}:\n                return StepError(code=\"MISMATCHED_OUTCOME\", message=\"quorum branch index out of bounds\")"
            );
            let _ = writeln!(out, "            _q_ok = _ilvm_frame.quorum_ok_mask");
            let _ = writeln!(out, "            _q_rej = _ilvm_frame.quorum_rej_mask");
            let _ = writeln!(out, "            _q_amb = _ilvm_frame.quorum_amb_mask");
            let _ = writeln!(out, "            _bit = 1 << _ilvm_input.branch");
            let _ = writeln!(
                out,
                "            if ((_q_ok | _q_rej | _q_amb) & _bit) != 0:\n                return StepError(code=\"MISMATCHED_OUTCOME\", message=\"duplicate quorum branch outcome\")"
            );
            let _ = writeln!(
                out,
                "            if _ilvm_outcome.kind == \"Rejected\" or _ilvm_outcome.kind.endswith(\"Rejected\"):\n                _q_rej |= _bit"
            );
            let _ = writeln!(
                out,
                "            elif _ilvm_outcome.kind == \"Ambiguous\":\n                _q_amb |= _bit"
            );
            let _ = writeln!(out, "            else:\n                _q_ok |= _bit");
            let _ = writeln!(out, "            _ok_cnt = _popcnt(_q_ok)");
            let _ = writeln!(
                out,
                "            _done_cnt = _popcnt(_q_ok | _q_rej | _q_amb)"
            );
            let _ = writeln!(out, "            _pend_cnt = max(0, {total} - _done_cnt)");
            let _ = writeln!(out, "            if _ok_cnt >= {required}:");
            let mut ok_l = locals.clone();
            emit_py_actions(&mut out, &cp.on_ok, ir, &state_fields, &mut ok_l, 16);
            let _ = writeln!(out, "            elif _ok_cnt + _pend_cnt < {required}:");
            let _ = writeln!(out, "                if _q_amb != 0:");
            let mut amb_l = locals.clone();
            emit_py_actions(
                &mut out,
                &cp.on_ambiguous,
                ir,
                &state_fields,
                &mut amb_l,
                20,
            );
            let _ = writeln!(out, "                else:");
            let mut rej_l = locals.clone();
            emit_py_actions(
                &mut out,
                &cp.on_rejected,
                ir,
                &state_fields,
                &mut rej_l,
                20,
            );
            let _ = writeln!(out, "            else:");
            let mut restore = vec![
                "quorum_ok_mask=_q_ok".to_string(),
                "quorum_rej_mask=_q_rej".to_string(),
                "quorum_amb_mask=_q_amb".to_string(),
            ];
            for (n, _) in &cp.live_locals {
                let pn = py_ident(n);
                restore.push(format!("{pn}={pn}"));
            }
            let _ = writeln!(
                out,
                "                _ilvm_active_frame = {cls}({})",
                restore.join(", ")
            );
        }
        let _ = writeln!(
            out,
            "        else:\n            return StepError(code=\"MISMATCHED_OUTCOME\", message=\"mismatched quorum checkpoint\")"
        );
    }

    // Interrupt handlers (`on <sig> while @cp`)
    for sig in &interrupts {
        let ivar = format!("Interrupt{}", to_pascal_case(sig));
        let cls = format!("Input{ivar}");
        let _ = writeln!(out, "    elif isinstance(_ilvm_input, {cls}):");
        let _ = writeln!(
            out,
            "        if _ilvm_active_frame is None:\n            return StepError(code=\"NO_ACTIVE_CHECKPOINT\", message=\"no active checkpoint for interrupt\")"
        );
        let _ = writeln!(out, "        _ilvm_frame = _ilvm_active_frame");
        let _ = writeln!(out, "        _ilvm_active_frame = None");
        let mut first_icp = true;
        for (_, cp) in &all_cps {
            if let Some(intr) = cp.interrupts.iter().find(|x| &x.name == sig) {
                let ikw = if first_icp { "if" } else { "elif" };
                first_icp = false;
                let fcls = format!("FrameV{}{}", ir.version, to_pascal_case(&cp.label));
                let mut ilocals: BTreeMap<String, TypeExpr> =
                    cp.live_locals.iter().cloned().collect();
                let _ = writeln!(out, "        {ikw} isinstance(_ilvm_frame, {fcls}):");
                for (n, _) in &cp.live_locals {
                    let pn = py_ident(n);
                    let _ = writeln!(out, "            {pn} = _ilvm_frame.{pn}");
                }
                emit_py_actions(&mut out, &intr.actions, ir, &state_fields, &mut ilocals, 12);
            }
        }
        if first_icp {
            let _ = writeln!(
                out,
                "        return StepError(code=\"INTERRUPT_NOT_ENABLED\", message=\"interrupt not enabled at current checkpoint\")"
            );
        } else {
            let _ = writeln!(
                out,
                "        else:\n            return StepError(code=\"INTERRUPT_NOT_ENABLED\", message=\"interrupt not enabled at current checkpoint\")"
            );
        }
    }

    let _ = writeln!(
        out,
        "    return StepResult(machine=Machine(state=_ilvm_state, active_frame=_ilvm_active_frame), effects=_ilvm_effects, finished=_ilvm_finished)"
    );
    let _ = writeln!(out);

    // step() convenience wrapper (raises RuntimeError on StepError)
    let _ = writeln!(out, "def step(machine: Machine, inp: Input) -> StepResult:");
    let _ = writeln!(out, "    res = try_step(machine, inp)");
    let _ = writeln!(out, "    if isinstance(res, StepError):");
    let _ = writeln!(out, "        raise RuntimeError(f\"{{res.code}}: {{res.message}}\")");
    let _ = writeln!(out, "    return res");
    let _ = writeln!(out);

    // Online RV Monitor (`observe`)
    let mono_fields: Vec<&str> = ir
        .fields
        .iter()
        .filter(|f| f.monotonic)
        .map(|f| f.name.as_str())
        .collect();
    let _ = writeln!(out, "class OnViolation(str, Enum):");
    let _ = writeln!(out, "    LOG = \"Log\"");
    let _ = writeln!(out, "    FAIL_FAST = \"FailFast\"");
    let _ = writeln!(out);
    let _ = writeln!(out, "@dataclass(frozen=True)");
    let _ = writeln!(out, "class ViolationEvent:");
    let _ = writeln!(out, "    kind: Literal[\"INVARIANT\", \"MONOTONIC\"]");
    let _ = writeln!(out, "    id: str");
    let _ = writeln!(out, "    description: str");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "def observe(\n    machine: Machine,\n    inp: Input,\n    policy: OnViolation = OnViolation.FAIL_FAST,\n    on_violation: Optional[Callable[[ViolationEvent], None]] = None,\n) -> TryStepResult:"
    );
    let _ = writeln!(out, "    res = try_step(machine, inp)");
    let _ = writeln!(out, "    if isinstance(res, StepError):");
    let _ = writeln!(out, "        return res");
    for mf in &mono_fields {
        let pmf = py_ident(mf);
        let _ = writeln!(out, "    if res.machine.state.{pmf} < machine.state.{pmf}:");
        let _ = writeln!(
            out,
            "        ev = ViolationEvent(kind=\"MONOTONIC\", id=\"MONOTONIC_{mf}\", description=\"CALM monotonic regression on {mf}\")"
        );
        let _ = writeln!(out, "        if on_violation is not None:\n            on_violation(ev)");
        let _ = writeln!(
            out,
            "        if policy == OnViolation.FAIL_FAST:\n            raise AssertionError(f\"{{ev.id}}: {{ev.description}}\")"
        );
    }
    let _ = writeln!(out, "    inv = check_invariants(res.machine.state)");
    let _ = writeln!(out, "    if inv is not None:");
    let _ = writeln!(
        out,
        "        ev = ViolationEvent(kind=\"INVARIANT\", id=inv.id, description=inv.description)"
    );
    let _ = writeln!(out, "        if on_violation is not None:\n            on_violation(ev)");
    let _ = writeln!(
        out,
        "        if policy == OnViolation.FAIL_FAST:\n            raise AssertionError(f\"{{ev.id}}: {{ev.description}}\")"
    );
    let _ = writeln!(out, "    return res");
    let _ = writeln!(out);

    // Thin Port Protocol & InMemoryPort
    let _ = writeln!(
        out,
        "# Thin Port Protocol isolating impure host I/O (HTTP, SQL, RPC) from the verified pure core."
    );
    let _ = writeln!(out, "class {port_name}(Protocol):");
    let _ = writeln!(
        out,
        "    def execute(self, effect: Effect, state: {}) -> EffectOutcome: ...",
        ir.state_name
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "class InMemoryPort:");
    let _ = writeln!(
        out,
        "    def __init__(self, scripted: Optional[List[EffectOutcome]] = None) -> None:"
    );
    let _ = writeln!(
        out,
        "        self._scripted: List[EffectOutcome] = list(scripted) if scripted is not None else []"
    );
    let _ = writeln!(out, "        self._cursor: int = 0");
    let _ = writeln!(out, "        self.executed: List[Effect] = []");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "    def execute(self, effect: Effect, state: {}) -> EffectOutcome:",
        ir.state_name
    );
    let _ = writeln!(out, "        self.executed.append(effect)");
    let _ = writeln!(
        out,
        "        outcome: Optional[EffectOutcome] = self._scripted[self._cursor] if self._cursor < len(self._scripted) else None"
    );
    let _ = writeln!(
        out,
        "        if outcome is not None:\n            self._cursor += 1"
    );
    if ir.effects.is_empty() {
        let _ = writeln!(
            out,
            "        return outcome if outcome is not None else OutcomeRejected()"
        );
    } else {
        let mut first_eff = true;
        for eff in ir.effects.values() {
            let ekw = if first_eff { "if" } else { "elif" };
            first_eff = false;
            let vname = to_pascal_case(&eff.name);
            let ecls = format!("Eff{vname}");
            let ok_cls = format!("Outcome{vname}Ok");
            let default_ok = if eff.ret == TypeExpr::Unit {
                format!("{ok_cls}()")
            } else {
                format!("{ok_cls}(value={})", default_py_val(&eff.ret, ir))
            };
            let _ = writeln!(out, "        {ekw} isinstance(effect, {ecls}):");
            let _ = writeln!(
                out,
                "            if outcome is None:\n                outcome = {default_ok}"
            );
            if !eff.apply.is_empty() {
                let _ = writeln!(out, "            if isinstance(outcome, {ok_cls}):");
                let mut apply_locals = BTreeMap::new();
                for p in &eff.params {
                    apply_locals.insert(p.name.clone(), p.ty.clone());
                    let pn = py_ident(&p.name);
                    let _ = writeln!(out, "                {pn} = effect.{pn}");
                }
                emit_py_apply_stmts(
                    &mut out,
                    &eff.apply,
                    ir,
                    &state_fields,
                    &apply_locals,
                    16,
                );
            }
            let _ = writeln!(out, "            return outcome");
        }
        let _ = writeln!(
            out,
            "        return outcome if outcome is not None else OutcomeRejected()"
        );
    }
    let _ = writeln!(out);

    // Synchronous drive_with_port
    let _ = writeln!(
        out,
        "def drive_with_port(\n    initial: Machine,\n    inp: Input,\n    port: {port_name},\n    max_steps: int = 32,\n    policy: OnViolation = OnViolation.FAIL_FAST,\n) -> Tuple[Machine, Optional[FinishedResult]]:"
    );
    let _ = writeln!(out, "    res = observe(initial, inp, policy)");
    let _ = writeln!(out, "    if isinstance(res, StepError):");
    let _ = writeln!(out, "        raise RuntimeError(f\"{{res.code}}: {{res.message}}\")");
    let _ = writeln!(out, "    cur = res.machine");
    let _ = writeln!(out, "    effects = res.effects");
    let _ = writeln!(out, "    finished = res.finished");
    let _ = writeln!(
        out,
        "    for _ in range(max_steps):\n        if not effects or cur.active_frame is None:\n            break"
    );
    if has_q {
        let _ = writeln!(out, "        if is_quorum_frame(cur.active_frame):");
        let _ = writeln!(out, "            batch = list(effects)");
        let _ = writeln!(out, "            effects = []");
        let _ = writeln!(out, "            for b, eff in enumerate(batch):");
        let _ = writeln!(out, "                if cur.active_frame is None:\n                    break");
        let _ = writeln!(out, "                outcome = port.execute(eff, cur.state)");
        let _ = writeln!(
            out,
            "                nxt = observe(cur, InputResumeBranch(branch=b, outcome=outcome), policy)"
        );
        let _ = writeln!(out, "                if isinstance(nxt, StepError):");
        let _ = writeln!(
            out,
            "                    raise RuntimeError(f\"{{nxt.code}}: {{nxt.message}}\")"
        );
        let _ = writeln!(out, "                cur = nxt.machine");
        let _ = writeln!(out, "                effects = nxt.effects");
        let _ = writeln!(out, "                finished = nxt.finished");
        let _ = writeln!(out, "            continue");
    }
    let _ = writeln!(out, "        outcome = port.execute(effects[0], cur.state)");
    let _ = writeln!(
        out,
        "        nxt = observe(cur, InputResume(outcome=outcome), policy)"
    );
    let _ = writeln!(out, "        if isinstance(nxt, StepError):");
    let _ = writeln!(out, "            raise RuntimeError(f\"{{nxt.code}}: {{nxt.message}}\")");
    let _ = writeln!(out, "        cur = nxt.machine");
    let _ = writeln!(out, "        effects = nxt.effects");
    let _ = writeln!(out, "        finished = nxt.finished");
    let _ = writeln!(out, "    return cur, finished");

    // Executable version migration lenses (`migrate v<from> -> v<to>`)
    for mig in &ir.migrations {
        if mig.to_version == ir.version {
            let _ = writeln!(out);
            let _ = writeln!(
                out,
                "# Executable verified migration lens: v{} -> v{} (validated by `ilvm diff`).",
                mig.from_version, mig.to_version
            );
            let _ = writeln!(
                out,
                "def migrate_from_v{}(prev_state: Dict[str, Any], prev_step: Optional[str] = None) -> Machine:",
                mig.from_version
            );
            let _ = writeln!(out, "    st = initial_state()");
            for f in &ir.fields {
                let pf = py_ident(&f.name);
                let _ = writeln!(
                    out,
                    "    if {} in prev_state:\n        st.{pf} = prev_state[{}]",
                    py_str_lit(&f.name),
                    py_str_lit(&f.name)
                );
            }
            let _ = writeln!(out, "    frame: Optional[CheckpointFrame] = None");
            let _ = writeln!(out, "    if prev_step is not None:");
            let _ = writeln!(
                out,
                "        old_prefix = \"v{}_\"",
                mig.from_version
            );
            let _ = writeln!(
                out,
                "        label = prev_step[len(old_prefix):] if prev_step.startswith(old_prefix) else prev_step"
            );
            let _ = writeln!(out, "        mapping: Dict[str, str] = {{");
            for rule in &mig.rules {
                let _ = writeln!(
                    out,
                    "            {}: {},",
                    py_str_lit(&rule.from_label),
                    py_str_lit(&rule.to_label)
                );
            }
            let _ = writeln!(out, "        }}");
            let _ = writeln!(
                out,
                "        if label not in mapping:\n            raise ValueError(f\"migrate_from_v{}: unmapped checkpoint {{prev_step}}\")",
                mig.from_version
            );
            let _ = writeln!(out, "        mapped = mapping[label]");
            let mut first_m = true;
            for (_, cp) in &all_cps {
                let mkw = if first_m { "if" } else { "elif" };
                first_m = false;
                let cls = format!("FrameV{}{}", ir.version, to_pascal_case(&cp.label));
                let _ = writeln!(
                    out,
                    "        {mkw} mapped == {}:\n            frame = {cls}()",
                    py_str_lit(&cp.label)
                );
            }
            let _ = writeln!(out, "    inv = check_invariants(st)");
            let _ = writeln!(
                out,
                "    if inv is not None:\n        raise AssertionError(f\"migrate_from_v{} invariant violation [{{inv.id}}]: {{inv.description}}\")",
                mig.from_version
            );
            let _ = writeln!(out, "    return Machine(state=st, active_frame=frame)");
        }
    }

    out
}

fn emit_py_apply_stmts(
    out: &mut String,
    stmts: &[Stmt],
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &BTreeMap<String, TypeExpr>,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    let mut emitted_any = false;
    for stmt in stmts {
        match stmt {
            Stmt::Assign { field, expr, .. } => {
                emitted_any = true;
                let pf = py_ident(field);
                let code = if matches!(expr, Expr::SetLit(v) if v.is_empty())
                    && matches!(state_fields.get(field), Some(TypeExpr::Map(_, _)))
                {
                    "{}".to_string()
                } else {
                    emit_py_expr_typed(expr, state_fields.get(field), ir, state_fields, locals, "state.")
                };
                let _ = writeln!(out, "{pad}state.{pf} = {code}");
            }
            Stmt::SetInsert { field, expr, .. } => {
                emitted_any = true;
                let pf = py_ident(field);
                let elem_ty = match state_fields.get(field) {
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let code = emit_py_expr_typed(expr, elem_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{pf}.add({code})");
            }
            Stmt::MapInsert {
                field, key, value, ..
            } => {
                emitted_any = true;
                let pf = py_ident(field);
                let (k_ty, v_ty) = match state_fields.get(field) {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let kcode = emit_py_expr_typed(key, k_ty, ir, state_fields, locals, "state.");
                let vcode = emit_py_expr_typed(value, v_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{pf}[{kcode}] = {vcode}");
            }
            Stmt::SetRemove { field, expr, .. } => {
                emitted_any = true;
                let pf = py_ident(field);
                let elem_ty = match state_fields.get(field) {
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    Some(TypeExpr::Map(k, _)) => Some(k.as_ref()),
                    _ => None,
                };
                let code = emit_py_expr_typed(expr, elem_ty, ir, state_fields, locals, "state.");
                if matches!(state_fields.get(field), Some(TypeExpr::Map(_, _))) {
                    let _ = writeln!(out, "{pad}state.{pf}.pop({code}, None)");
                } else {
                    let _ = writeln!(out, "{pad}state.{pf}.discard({code})");
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                emitted_any = true;
                let c = emit_py_expr(cond, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}if {c}:");
                emit_py_apply_stmts(out, then_body, ir, state_fields, locals, indent + 4);
                if !else_body.is_empty() {
                    let _ = writeln!(out, "{pad}else:");
                    emit_py_apply_stmts(out, else_body, ir, state_fields, locals, indent + 4);
                }
            }
            _ => {}
        }
    }
    if !emitted_any {
        let _ = writeln!(out, "{pad}pass");
    }
}

pub fn default_py_val(ty: &TypeExpr, ir: &IrModule) -> String {
    match ty {
        TypeExpr::Bool => "True".to_string(),
        TypeExpr::U64 => "1".to_string(),
        TypeExpr::String => "\"ok\"".to_string(),
        TypeExpr::Unit => "None".to_string(),
        TypeExpr::Option(_) => "None".to_string(),
        TypeExpr::Secret(inner) => format!("secret({})", default_py_val(inner, ir)),
        TypeExpr::Set(_) => "set()".to_string(),
        TypeExpr::Map(_, _) => "{}".to_string(),
        TypeExpr::Named(en) => {
            if let Some(vs) = ir.enums.get(en) {
                let v0 = vs.first().map(|s| py_ident(s)).unwrap_or_default();
                format!("{en}.{v0}")
            } else if let Some(sfields) = ir.structs.get(en) {
                let fs: Vec<String> = sfields
                    .iter()
                    .map(|f| format!("{}={}", py_ident(&f.name), default_py_val(&f.ty, ir)))
                    .collect();
                format!("{en}({})", fs.join(", "))
            } else if ir.opaques.contains(en) {
                format!("{en}()")
            } else {
                "\"\"".to_string()
            }
        }
    }
}

fn emit_py_actions(
    out: &mut String,
    actions: &[IrAction],
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &mut BTreeMap<String, TypeExpr>,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    if actions.is_empty() {
        let _ = writeln!(out, "{pad}pass");
        return;
    }
    for action in actions {
        match action {
            IrAction::Let { name, expr } => {
                let code = emit_py_expr(expr, ir, state_fields, locals, "_ilvm_state.");
                let _ = writeln!(out, "{pad}{} = {code}", py_ident(name));
                locals.insert(name.clone(), TypeExpr::U64);
            }
            IrAction::Assign { field, expr } => {
                let pf = py_ident(field);
                let code = if matches!(expr, Expr::SetLit(v) if v.is_empty())
                    && matches!(state_fields.get(field), Some(TypeExpr::Map(_, _)))
                {
                    "{}".to_string()
                } else {
                    emit_py_expr_typed(expr, state_fields.get(field), ir, state_fields, locals, "_ilvm_state.")
                };
                let _ = writeln!(out, "{pad}_ilvm_state.{pf} = {code}");
            }
            IrAction::SetInsert { field, expr } => {
                let pf = py_ident(field);
                let elem_ty = match state_fields.get(field) {
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let code = emit_py_expr_typed(expr, elem_ty, ir, state_fields, locals, "_ilvm_state.");
                let _ = writeln!(out, "{pad}_ilvm_state.{pf}.add({code})");
            }
            IrAction::MapInsert { field, key, value } => {
                let pf = py_ident(field);
                let (k_ty, v_ty) = match state_fields.get(field) {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let kcode = emit_py_expr_typed(key, k_ty, ir, state_fields, locals, "_ilvm_state.");
                let vcode = emit_py_expr_typed(value, v_ty, ir, state_fields, locals, "_ilvm_state.");
                let _ = writeln!(out, "{pad}_ilvm_state.{pf}[{kcode}] = {vcode}");
            }
            IrAction::SetRemove { field, expr } => {
                let pf = py_ident(field);
                let elem_ty = match state_fields.get(field) {
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    Some(TypeExpr::Map(k, _)) => Some(k.as_ref()),
                    _ => None,
                };
                let code = emit_py_expr_typed(expr, elem_ty, ir, state_fields, locals, "_ilvm_state.");
                if matches!(state_fields.get(field), Some(TypeExpr::Map(_, _))) {
                    let _ = writeln!(out, "{pad}_ilvm_state.{pf}.pop({code}, None)");
                } else {
                    let _ = writeln!(out, "{pad}_ilvm_state.{pf}.discard({code})");
                }
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                let c = emit_py_expr(cond, ir, state_fields, locals, "_ilvm_state.");
                let _ = writeln!(out, "{pad}if {c}:");
                let mut tl = locals.clone();
                emit_py_actions(out, then_actions, ir, state_fields, &mut tl, indent + 4);
                if !else_actions.is_empty() {
                    let _ = writeln!(out, "{pad}else:");
                    let mut el = locals.clone();
                    emit_py_actions(out, else_actions, ir, state_fields, &mut el, indent + 4);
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
                let ecls = format!("Eff{vname}");
                if eff.params.is_empty() {
                    let _ = writeln!(out, "{pad}_ilvm_effects.append({ecls}())");
                } else {
                    let fields = eff
                        .params
                        .iter()
                        .zip(args.iter())
                        .map(|(p, a)| {
                            format!(
                                "{}={}",
                                py_ident(&p.name),
                                emit_py_expr_typed(a, Some(&p.ty), ir, state_fields, locals, "_ilvm_state.")
                            )
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    let _ = writeln!(out, "{pad}_ilvm_effects.append({ecls}({fields}))");
                }
                let fcls = format!("FrameV{}{}", ir.version, to_pascal_case(checkpoint));
                if captured_locals.is_empty() {
                    let _ = writeln!(out, "{pad}_ilvm_active_frame = {fcls}()");
                } else {
                    let cap_args: Vec<String> = captured_locals
                        .iter()
                        .map(|n| {
                            let pn = py_ident(n);
                            format!("{pn}={pn}")
                        })
                        .collect();
                    let _ = writeln!(
                        out,
                        "{pad}_ilvm_active_frame = {fcls}({})",
                        cap_args.join(", ")
                    );
                }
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
                    let ecls = format!("Eff{vname}");
                    if eff.params.is_empty() {
                        let _ = writeln!(out, "{pad}_ilvm_effects.append({ecls}())");
                    } else {
                        let fields = eff
                            .params
                            .iter()
                            .zip(b.args.iter())
                            .map(|(p, a)| {
                                format!(
                                    "{}={}",
                                    py_ident(&p.name),
                                    emit_py_expr_typed(a, Some(&p.ty), ir, state_fields, locals, "_ilvm_state.")
                                )
                            })
                            .collect::<Vec<_>>()
                            .join(", ");
                        let _ = writeln!(out, "{pad}_ilvm_effects.append({ecls}({fields}))");
                    }
                }
                let fcls = format!("FrameV{}{}", ir.version, to_pascal_case(checkpoint));
                let mut flds = vec![
                    "quorum_ok_mask=0".to_string(),
                    "quorum_rej_mask=0".to_string(),
                    "quorum_amb_mask=0".to_string(),
                ];
                for n in captured_locals {
                    let pn = py_ident(n);
                    flds.push(format!("{pn}={pn}"));
                }
                let _ = writeln!(
                    out,
                    "{pad}_ilvm_active_frame = {fcls}({})",
                    flds.join(", ")
                );
            }
            IrAction::ReturnOk(_) => {
                let _ = writeln!(out, "{pad}_ilvm_finished = FinishedResult(ok=True)");
            }
            IrAction::ReturnErr(msg) => {
                let _ = writeln!(
                    out,
                    "{pad}_ilvm_finished = FinishedResult(ok=False, error={})",
                    py_str_lit(msg)
                );
            }
        }
    }
}

pub fn py_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Bool => "bool".to_string(),
        TypeExpr::U64 => "int".to_string(),
        TypeExpr::String => "str".to_string(),
        TypeExpr::Unit => "None".to_string(),
        TypeExpr::Set(inner) => format!("Set[{}]", py_type(inner)),
        TypeExpr::Map(k, v) => format!("Dict[{}, {}]", py_type(k), py_type(v)),
        TypeExpr::Option(inner) => format!("Optional[{}]", py_type(inner)),
        TypeExpr::Secret(inner) => format!("Secret[{}]", py_type(inner)),
        TypeExpr::Named(name) => name.clone(),
    }
}

fn emit_py_expr(
    expr: &Expr,
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &BTreeMap<String, TypeExpr>,
    state_prefix: &str,
) -> String {
    emit_py_expr_typed(expr, None, ir, state_fields, locals, state_prefix)
}

fn emit_py_expr_typed(
    expr: &Expr,
    expected_ty: Option<&TypeExpr>,
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &BTreeMap<String, TypeExpr>,
    state_prefix: &str,
) -> String {
    match expr {
        Expr::Bool(true) => "True".to_string(),
        Expr::Bool(false) => "False".to_string(),
        Expr::U64(n) => n.to_string(),
        Expr::Str(s) => py_str_lit(s),
        Expr::Unit | Expr::None => "None".to_string(),
        Expr::Some(inner) => {
            let inner_ty = match expected_ty {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            emit_py_expr_typed(inner, inner_ty, ir, state_fields, locals, state_prefix)
        }
        Expr::Secret(inner) => {
            let inner_ty = match expected_ty {
                Some(TypeExpr::Secret(t)) => Some(t.as_ref()),
                _ => None,
            };
            format!(
                "secret({})",
                emit_py_expr_typed(inner, inner_ty, ir, state_fields, locals, state_prefix)
            )
        }
        Expr::Opaque(opt_name) => match opt_name {
            Some(n) if ir.opaques.contains(n) => format!("{n}()"),
            _ => "None".to_string(),
        },
        Expr::SetLit(elems) => {
            if elems.is_empty() {
                "set()".to_string()
            } else {
                let elem_ty = match expected_ty {
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let items: Vec<String> = elems
                    .iter()
                    .map(|e| emit_py_expr_typed(e, elem_ty, ir, state_fields, locals, state_prefix))
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
        }
        Expr::MapLit(entries) => {
            let (k_ty, v_ty) = match expected_ty {
                Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                _ => (None, None),
            };
            let items: Vec<String> = entries
                .iter()
                .map(|(k, v)| {
                    format!(
                        "{}: {}",
                        emit_py_expr_typed(k, k_ty, ir, state_fields, locals, state_prefix),
                        emit_py_expr_typed(v, v_ty, ir, state_fields, locals, state_prefix)
                    )
                })
                .collect();
            format!("{{{}}}", items.join(", "))
        }
        Expr::StructLit {
            struct_name,
            fields,
        } => {
            let sfields = ir.structs.get(struct_name);
            let items: Vec<String> = fields
                .iter()
                .map(|(k, v)| {
                    let f_ty = sfields.and_then(|fs| fs.iter().find(|f| f.name == *k).map(|f| &f.ty));
                    format!(
                        "{}={}",
                        py_ident(k),
                        emit_py_expr_typed(v, f_ty, ir, state_fields, locals, state_prefix)
                    )
                })
                .collect();
            format!("{struct_name}({})", items.join(", "))
        }
        Expr::FieldAccess { receiver, field } => {
            format!(
                "({}).{}",
                emit_py_expr(receiver, ir, state_fields, locals, state_prefix),
                py_ident(field)
            )
        }
        Expr::FnCall { name, args } => {
            let fn_params = ir.functions.get(name).map(|fd| &fd.params);
            let items: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(idx, a)| {
                    let p_ty = fn_params.and_then(|ps| ps.get(idx)).map(|p| &p.ty);
                    emit_py_expr_typed(a, p_ty, ir, state_fields, locals, state_prefix)
                })
                .collect();
            format!("{}({})", py_ident(name), items.join(", "))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let c = emit_py_expr(cond, ir, state_fields, locals, state_prefix);
            let t = emit_py_expr_typed(then_expr, expected_ty, ir, state_fields, locals, state_prefix);
            let e = emit_py_expr_typed(else_expr, expected_ty, ir, state_fields, locals, state_prefix);
            format!("(({t}) if ({c}) else ({e}))")
        }
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => {
            let qfn = match kind {
                QuantifierKind::ForAll => "all",
                QuantifierKind::Exists => "any",
            };
            let pv = py_ident(var);
            let mut q_locals = locals.clone();
            match domain {
                QuantifierDomain::EnumType(ename) => {
                    q_locals.insert(var.clone(), TypeExpr::Named(ename.clone()));
                    let b = emit_py_expr(body, ir, state_fields, &q_locals, state_prefix);
                    format!("{qfn}(({b}) for {pv} in list({ename}))")
                }
                QuantifierDomain::Expr(dom_expr) => {
                    let dom_code = emit_py_expr(dom_expr, ir, state_fields, locals, state_prefix);
                    let elem_ty = match infer_py_simple_type(dom_expr, ir, state_fields, locals) {
                        Some(TypeExpr::Set(inner)) => (**inner).clone(),
                        Some(TypeExpr::Map(k, _)) => (**k).clone(),
                        _ => TypeExpr::String,
                    };
                    q_locals.insert(var.clone(), elem_ty);
                    let b = emit_py_expr(body, ir, state_fields, &q_locals, state_prefix);
                    format!("{qfn}(({b}) for {pv} in ({dom_code}))")
                }
            }
        }
        Expr::Ident(name) => {
            if locals.contains_key(name) {
                py_ident(name)
            } else if state_fields.contains_key(name) {
                format!("{state_prefix}{}", py_ident(name))
            } else {
                if let Some(TypeExpr::Named(en)) = expected_ty
                    && ir.enums.get(en).is_some_and(|vs| vs.iter().any(|v| v == name))
                {
                    return format!("{en}.{}", py_ident(name));
                }
                let owners: Vec<&String> = ir
                    .enums
                    .iter()
                    .filter(|(_, vs)| vs.iter().any(|v| v == name))
                    .map(|(en, _)| en)
                    .collect();
                if owners.len() == 1 {
                    format!("{}.{}", owners[0], py_ident(name))
                } else if !owners.is_empty() {
                    // Fallback when enum context is unavailable
                    py_str_lit(name)
                } else {
                    py_ident(name)
                }
            }
        }
        Expr::EnumVariant { enum_name, variant } => {
            format!("{enum_name}.{}", py_ident(variant))
        }
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => format!(
            "(not ({}))",
            emit_py_expr(expr, ir, state_fields, locals, state_prefix)
        ),
        Expr::Binary { op, left, right } => {
            let (l_exp, r_exp) = if matches!(op, BinOp::Eq | BinOp::Ne) {
                let lt = infer_py_simple_type(left, ir, state_fields, locals);
                let rt = infer_py_simple_type(right, ir, state_fields, locals);
                (rt, lt)
            } else {
                (None, None)
            };
            let l = emit_py_expr_typed(left, l_exp, ir, state_fields, locals, state_prefix);
            let r = emit_py_expr_typed(right, r_exp, ir, state_fields, locals, state_prefix);
            match op {
                BinOp::Implies => format!("((not ({l})) or ({r}))"),
                BinOp::And => format!("(({l}) and ({r}))"),
                BinOp::Or => format!("(({l}) or ({r}))"),
                BinOp::Eq => format!("(({l}) == ({r}))"),
                BinOp::Ne => format!("(({l}) != ({r}))"),
                BinOp::Lt => format!("(({l}) < ({r}))"),
                BinOp::Le => format!("(({l}) <= ({r}))"),
                BinOp::Gt => format!("(({l}) > ({r}))"),
                BinOp::Ge => format!("(({l}) >= ({r}))"),
                BinOp::Add => format!("(({l}) + ({r}))"),
                BinOp::Sub => format!("max(0, ({l}) - ({r}))"),
            }
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        } => {
            let r = emit_py_expr(receiver, ir, state_fields, locals, state_prefix);
            let elem_ty = match infer_py_simple_type(receiver, ir, state_fields, locals) {
                Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                Some(TypeExpr::Map(k, _)) => Some(k.as_ref()),
                _ => None,
            };
            match method.as_str() {
                "len" => format!("len({r})"),
                "contains" | "contains_key" => {
                    let a = emit_py_expr_typed(&args[0], elem_ty, ir, state_fields, locals, state_prefix);
                    format!("(({a}) in ({r}))")
                }
                "get" => {
                    let a = emit_py_expr_typed(&args[0], elem_ty, ir, state_fields, locals, state_prefix);
                    format!("({r}).get({a})")
                }
                "is_some" => format!("(({r}) is not None)"),
                "is_none" => format!("(({r}) is None)"),
                other => format!("({r}).{other}()"),
            }
        }
    }
}
