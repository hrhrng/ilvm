//! Flat-slot compiled BFS fast path for scalar / bitmask-set `.ilvm` state machines.
//!
//! Strictly pure, zero I/O, zero external dependencies, `#![forbid(unsafe_code)]`.
//! Compiles eligible checkpoint-free `IrModule`s into integer-indexed `u64` state slots,
//! partially evaluates concrete `(flow, arg_tuple)` transitions with constant folding,
//! and explores states inside a contiguous `Vec<u64>` arena with an open-addressing hash table.
//!
//! Guarantees 100% observational equivalence with the general `MachineState` BFS
//! (exact discovery order, state count, edge count, monotonicity, invariants, truncation,
//! `u64_bound_clipped`, and counterexample traces). Falls back seamlessly when any
//! unsupported type or construct is present.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ast::{
    BinOp, Diagnostic, Expr, QuantifierDomain, QuantifierKind, TypeExpr, UnaryOp,
};
use crate::checker::{
    CheckConfig, CheckReport, Counterexample, MachineState, TraceStep, Value,
};
use crate::ir::{IrAction, IrModule};

const OPT_NONE: u64 = u64::MAX;
const MAX_INLINE_DEPTH: usize = 16;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SlotType {
    Bool,
    U64,
    Enum(usize),
    SetBool,
    SetEnum(usize),
    OptBool,
    OptEnum(usize),
    /// Unconstrained `None` literal before unification with an `OptBool` / `OptEnum`.
    AnyNone,
}

impl SlotType {
    fn to_type_expr(self, enums: &[EnumMeta]) -> Option<TypeExpr> {
        match self {
            Self::Bool => Some(TypeExpr::Bool),
            Self::U64 => Some(TypeExpr::U64),
            Self::Enum(id) => Some(TypeExpr::Named(enums[id].name.clone())),
            Self::SetBool => Some(TypeExpr::Set(Box::new(TypeExpr::Bool))),
            Self::SetEnum(id) => Some(TypeExpr::Set(Box::new(TypeExpr::Named(
                enums[id].name.clone(),
            )))),
            Self::OptBool => Some(TypeExpr::Option(Box::new(TypeExpr::Bool))),
            Self::OptEnum(id) => Some(TypeExpr::Option(Box::new(TypeExpr::Named(
                enums[id].name.clone(),
            )))),
            Self::AnyNone => None,
        }
    }
}

#[derive(Debug, Clone)]
struct EnumMeta {
    name: String,
    variants: Vec<String>,
}

#[derive(Debug, Clone)]
enum FastExpr {
    Const(u64),
    Field(usize),
    Local(usize),
    Not(Box<FastExpr>),
    Bin {
        op: BinOp,
        left: Box<FastExpr>,
        right: Box<FastExpr>,
    },
    If {
        cond: Box<FastExpr>,
        then_expr: Box<FastExpr>,
        else_expr: Box<FastExpr>,
    },
    PopCount(Box<FastExpr>),
    BitContains {
        set: Box<FastExpr>,
        elem: Box<FastExpr>,
    },
    BitContainsConst {
        set: Box<FastExpr>,
        mask: u64,
    },
    BitOr(Vec<FastExpr>),
    BitShiftOne(Box<FastExpr>),
    QuantEnum {
        kind: QuantifierKind,
        local_slot: usize,
        count: u64,
        body: Box<FastExpr>,
    },
    QuantSet {
        kind: QuantifierKind,
        local_slot: usize,
        domain: Box<FastExpr>,
        body: Box<FastExpr>,
    },
}

#[derive(Debug, Clone)]
enum FastAction {
    Let {
        slot: usize,
        expr: FastExpr,
    },
    Assign {
        field: usize,
        expr: FastExpr,
    },
    SetInsert {
        field: usize,
        expr: FastExpr,
    },
    SetInsertConst {
        field: usize,
        mask: u64,
    },
    SetRemove {
        field: usize,
        expr: FastExpr,
    },
    SetRemoveConst {
        field: usize,
        mask: u64,
    },
    If {
        cond: FastExpr,
        then_actions: Vec<FastAction>,
        else_actions: Vec<FastAction>,
    },
    Return,
}

#[derive(Debug, Clone)]
enum TransitionKind {
    Lease {
        field: usize,
        from_val: u64,
        to_val: u64,
        event: String,
    },
    Flow {
        requires: Option<FastExpr>,
        actions: Vec<FastAction>,
        event: String,
    },
}

struct CompiledInvariant {
    id: String,
    description: String,
    expr: FastExpr,
}

struct FastProgram {
    enums: Vec<EnumMeta>,
    field_names: Vec<String>,
    field_types: Vec<SlotType>,
    u64_slots: Vec<usize>,
    monotonic_u64_slots: Vec<(usize, String)>,
    init_state: Vec<u64>,
    transitions: Vec<TransitionKind>,
    invariants: Vec<CompiledInvariant>,
    max_locals: usize,
}

struct CompileCtx<'a> {
    ir: &'a IrModule,
    enums: Vec<EnumMeta>,
    enum_index: BTreeMap<String, usize>,
    field_index: BTreeMap<String, usize>,
    field_types: Vec<SlotType>,
    max_locals: usize,
}

#[derive(Debug, Clone)]
enum LocalBinding {
    Const(u64, SlotType),
    Slot(usize, SlotType),
}

impl<'a> CompileCtx<'a> {
    fn new(ir: &'a IrModule) -> Option<Self> {
        let mut enums = Vec::with_capacity(ir.enums.len());
        let mut enum_index = BTreeMap::new();
        for (name, variants) in &ir.enums {
            if variants.len() > 64 {
                return None;
            }
            let id = enums.len();
            enum_index.insert(name.clone(), id);
            enums.push(EnumMeta {
                name: name.clone(),
                variants: variants.clone(),
            });
        }

        let mut field_index = BTreeMap::new();
        let mut field_types = Vec::with_capacity(ir.fields.len());
        for (idx, sf) in ir.fields.iter().enumerate() {
            let st = map_type_expr(&sf.ty, &enum_index)?;
            field_index.insert(sf.name.clone(), idx);
            field_types.push(st);
        }

        Some(Self {
            ir,
            enums,
            enum_index,
            field_index,
            field_types,
            max_locals: 0,
        })
    }

    fn alloc_local(&mut self, next_local: &mut usize) -> usize {
        let slot = *next_local;
        *next_local += 1;
        if *next_local > self.max_locals {
            self.max_locals = *next_local;
        }
        slot
    }

    fn compile_expr(
        &mut self,
        expr: &Expr,
        env: &BTreeMap<String, LocalBinding>,
        allow_fields: bool,
        expected: Option<&TypeExpr>,
        next_local: &mut usize,
        inline_depth: usize,
    ) -> Option<(FastExpr, SlotType)> {
        let (raw, ty) = match expr {
            Expr::Bool(b) => (FastExpr::Const(u64::from(*b)), SlotType::Bool),
            Expr::U64(n) => (FastExpr::Const(*n), SlotType::U64),
            Expr::None => {
                let ty = match expected {
                    Some(t) => match map_type_expr(t, &self.enum_index)? {
                        st @ (SlotType::OptBool | SlotType::OptEnum(_)) => st,
                        _ => return None,
                    },
                    None => SlotType::AnyNone,
                };
                (FastExpr::Const(OPT_NONE), ty)
            }
            Expr::Some(inner) => {
                let exp_inner = match expected {
                    Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let (e, inner_ty) = self.compile_expr(
                    inner,
                    env,
                    allow_fields,
                    exp_inner,
                    next_local,
                    inline_depth,
                )?;
                let opt_ty = match inner_ty {
                    SlotType::Bool => SlotType::OptBool,
                    SlotType::Enum(id) => SlotType::OptEnum(id),
                    _ => return None,
                };
                (e, opt_ty)
            }
            Expr::SetLit(elems) => {
                let expected_set = expected.and_then(|t| map_type_expr(t, &self.enum_index));
                let (set_ty, elem_exp) = match expected_set {
                    Some(SlotType::SetBool) => (Some(SlotType::SetBool), Some(TypeExpr::Bool)),
                    Some(SlotType::SetEnum(id)) => (
                        Some(SlotType::SetEnum(id)),
                        Some(TypeExpr::Named(self.enums[id].name.clone())),
                    ),
                    Some(_) => return None,
                    None => (None, None),
                };
                if elems.is_empty() {
                    let st = set_ty?;
                    (FastExpr::Const(0), st)
                } else {
                    let mut parts = Vec::with_capacity(elems.len());
                    let mut inferred_elem_ty = None;
                    for el in elems {
                        let (ce, ct) = self.compile_expr(
                            el,
                            env,
                            allow_fields,
                            elem_exp.as_ref(),
                            next_local,
                            inline_depth,
                        )?;
                        match ct {
                            SlotType::Bool | SlotType::Enum(_) => {}
                            _ => return None,
                        }
                        if let Some(prev) = inferred_elem_ty {
                            if prev != ct {
                                return None;
                            }
                        } else {
                            inferred_elem_ty = Some(ct);
                        }
                        match ce {
                            FastExpr::Const(v) if v < 64 => parts.push(FastExpr::Const(1u64 << v)),
                            other => parts.push(FastExpr::BitShiftOne(Box::new(other))),
                        }
                    }
                    let final_set_ty = match (set_ty, inferred_elem_ty?) {
                        (Some(st), _) => st,
                        (None, SlotType::Bool) => SlotType::SetBool,
                        (None, SlotType::Enum(id)) => SlotType::SetEnum(id),
                        _ => return None,
                    };
                    (fold_bit_or(parts), final_set_ty)
                }
            }
            Expr::Ident(name) => {
                if let Some(binding) = env.get(name) {
                    match *binding {
                        LocalBinding::Const(v, ty) => (FastExpr::Const(v), ty),
                        LocalBinding::Slot(s, ty) => (FastExpr::Local(s), ty),
                    }
                } else if allow_fields
                    && let Some(&fidx) = self.field_index.get(name)
                {
                    (FastExpr::Field(fidx), self.field_types[fidx])
                } else if let Some(TypeExpr::Named(ename)) = expected
                    && let Some(&eid) = self.enum_index.get(ename)
                    && let Some(vidx) = self.enums[eid].variants.iter().position(|v| v == name)
                {
                    (FastExpr::Const(vidx as u64), SlotType::Enum(eid))
                } else {
                    let mut found: Option<(usize, usize)> = None;
                    for (eid, em) in self.enums.iter().enumerate() {
                        if let Some(vidx) = em.variants.iter().position(|v| v == name) {
                            if found.is_some() {
                                return None;
                            }
                            found = Some((eid, vidx));
                        }
                    }
                    let (eid, vidx) = found?;
                    (FastExpr::Const(vidx as u64), SlotType::Enum(eid))
                }
            }
            Expr::EnumVariant { enum_name, variant } => {
                let &eid = self.enum_index.get(enum_name)?;
                let vidx = self.enums[eid].variants.iter().position(|v| v == variant)?;
                (FastExpr::Const(vidx as u64), SlotType::Enum(eid))
            }
            Expr::FnCall { name, args } => {
                if inline_depth >= MAX_INLINE_DEPTH {
                    return None;
                }
                let fdecl = self.ir.functions.get(name)?;
                if fdecl.params.len() != args.len() {
                    return None;
                }
                // Pure functions in ILVM only see their own arguments (empty fields).
                // Inline directly if all args are simple (Const/Field/Local) or bind to local slots.
                // To avoid re-evaluating complex argument expressions multiple times, bind non-trivial
                // expressions? Pure expressions have no side effects, and for typical small pure fns
                // direct substitution enables aggressive constant folding (e.g., load_m(OneM) -> 1!).
                let mut fn_env = BTreeMap::new();
                for (p, a) in fdecl.params.iter().zip(args.iter()) {
                    let (ae, aty) = self.compile_expr(
                        a,
                        env,
                        allow_fields,
                        Some(&p.ty),
                        next_local,
                        inline_depth + 1,
                    )?;
                    match ae {
                        FastExpr::Const(v) => {
                            fn_env.insert(p.name.clone(), LocalBinding::Const(v, aty));
                        }
                        FastExpr::Local(s) => {
                            fn_env.insert(p.name.clone(), LocalBinding::Slot(s, aty));
                        }
                        _ => {
                            // Pure expression: inline via subst map by falling back if too complex
                            // Wait: handle arbitrary pure arg expressions via an inline helper!
                            return self.compile_inline_fn_with_expr_args(
                                fdecl,
                                args,
                                env,
                                allow_fields,
                                next_local,
                                inline_depth,
                            );
                        }
                    }
                }
                return self.compile_expr(
                    &fdecl.body,
                    &fn_env,
                    false,
                    Some(&fdecl.ret),
                    next_local,
                    inline_depth + 1,
                );
            }
            Expr::IfExpr {
                cond,
                then_expr,
                else_expr,
            } => {
                let (ce, cty) = self.compile_expr(
                    cond,
                    env,
                    allow_fields,
                    Some(&TypeExpr::Bool),
                    next_local,
                    inline_depth,
                )?;
                if cty != SlotType::Bool {
                    return None;
                }
                if let FastExpr::Const(v) = ce {
                    return if v != 0 {
                        self.compile_expr(
                            then_expr,
                            env,
                            allow_fields,
                            expected,
                            next_local,
                            inline_depth,
                        )
                    } else {
                        self.compile_expr(
                            else_expr,
                            env,
                            allow_fields,
                            expected,
                            next_local,
                            inline_depth,
                        )
                    };
                }
                let (te, tty) = self.compile_expr(
                    then_expr,
                    env,
                    allow_fields,
                    expected,
                    next_local,
                    inline_depth,
                )?;
                let (ee, ety) = self.compile_expr(
                    else_expr,
                    env,
                    allow_fields,
                    expected,
                    next_local,
                    inline_depth,
                )?;
                let unified = unify_slot_types(tty, ety)?;
                (
                    FastExpr::If {
                        cond: Box::new(ce),
                        then_expr: Box::new(te),
                        else_expr: Box::new(ee),
                    },
                    unified,
                )
            }
            Expr::Quantifier {
                kind,
                var,
                domain,
                body,
            } => match domain {
                QuantifierDomain::EnumType(ename) => {
                    let &eid = self.enum_index.get(ename)?;
                    let count = self.enums[eid].variants.len() as u64;
                    let q_slot = self.alloc_local(next_local);
                    let mut q_env = env.clone();
                    q_env.insert(var.clone(), LocalBinding::Slot(q_slot, SlotType::Enum(eid)));
                    let (be, bty) = self.compile_expr(
                        body,
                        &q_env,
                        allow_fields,
                        Some(&TypeExpr::Bool),
                        next_local,
                        inline_depth,
                    )?;
                    if bty != SlotType::Bool {
                        return None;
                    }
                    (
                        FastExpr::QuantEnum {
                            kind: *kind,
                            local_slot: q_slot,
                            count,
                            body: Box::new(be),
                        },
                        SlotType::Bool,
                    )
                }
                QuantifierDomain::Expr(dom_expr) => {
                    let (de, dty) =
                        self.compile_expr(dom_expr, env, allow_fields, None, next_local, inline_depth)?;
                    let elem_ty = match dty {
                        SlotType::SetBool => SlotType::Bool,
                        SlotType::SetEnum(eid) => SlotType::Enum(eid),
                        _ => return None,
                    };
                    let q_slot = self.alloc_local(next_local);
                    let mut q_env = env.clone();
                    q_env.insert(var.clone(), LocalBinding::Slot(q_slot, elem_ty));
                    let (be, bty) = self.compile_expr(
                        body,
                        &q_env,
                        allow_fields,
                        Some(&TypeExpr::Bool),
                        next_local,
                        inline_depth,
                    )?;
                    if bty != SlotType::Bool {
                        return None;
                    }
                    (
                        FastExpr::QuantSet {
                            kind: *kind,
                            local_slot: q_slot,
                            domain: Box::new(de),
                            body: Box::new(be),
                        },
                        SlotType::Bool,
                    )
                }
            },
            Expr::Unary {
                op: UnaryOp::Not,
                expr,
            } => {
                let (e, ty) = self.compile_expr(
                    expr,
                    env,
                    allow_fields,
                    Some(&TypeExpr::Bool),
                    next_local,
                    inline_depth,
                )?;
                if ty != SlotType::Bool {
                    return None;
                }
                match e {
                    FastExpr::Const(v) => (FastExpr::Const(u64::from(v == 0)), SlotType::Bool),
                    FastExpr::Not(inner) => (*inner, SlotType::Bool),
                    other => (FastExpr::Not(Box::new(other)), SlotType::Bool),
                }
            }
            Expr::Binary { op, left, right } => match op {
                BinOp::And | BinOp::Or | BinOp::Implies => {
                    let (le, lty) = self.compile_expr(
                        left,
                        env,
                        allow_fields,
                        Some(&TypeExpr::Bool),
                        next_local,
                        inline_depth,
                    )?;
                    if lty != SlotType::Bool {
                        return None;
                    }
                    // Short-circuit constant folding BEFORE compiling right!
                    match (op, &le) {
                        (BinOp::And, FastExpr::Const(0)) => {
                            return Some((FastExpr::Const(0), SlotType::Bool));
                        }
                        (BinOp::And, FastExpr::Const(_)) => {
                            return self.compile_expr(
                                right,
                                env,
                                allow_fields,
                                Some(&TypeExpr::Bool),
                                next_local,
                                inline_depth,
                            );
                        }
                        (BinOp::Or, FastExpr::Const(v)) if *v != 0 => {
                            return Some((FastExpr::Const(1), SlotType::Bool));
                        }
                        (BinOp::Or, FastExpr::Const(0)) => {
                            return self.compile_expr(
                                right,
                                env,
                                allow_fields,
                                Some(&TypeExpr::Bool),
                                next_local,
                                inline_depth,
                            );
                        }
                        (BinOp::Implies, FastExpr::Const(0)) => {
                            return Some((FastExpr::Const(1), SlotType::Bool));
                        }
                        (BinOp::Implies, FastExpr::Const(_)) => {
                            return self.compile_expr(
                                right,
                                env,
                                allow_fields,
                                Some(&TypeExpr::Bool),
                                next_local,
                                inline_depth,
                            );
                        }
                        _ => {}
                    }
                    let (re, rty) = self.compile_expr(
                        right,
                        env,
                        allow_fields,
                        Some(&TypeExpr::Bool),
                        next_local,
                        inline_depth,
                    )?;
                    if rty != SlotType::Bool {
                        return None;
                    }
                    let folded = match (op, &re) {
                        (BinOp::And, FastExpr::Const(0)) => FastExpr::Const(0),
                        (BinOp::And, FastExpr::Const(_)) => le,
                        (BinOp::Or, FastExpr::Const(0)) => le,
                        (BinOp::Or, FastExpr::Const(_)) => FastExpr::Const(1),
                        (BinOp::Implies, FastExpr::Const(v)) if *v != 0 => FastExpr::Const(1),
                        (BinOp::Implies, FastExpr::Const(0)) => FastExpr::Not(Box::new(le)),
                        _ => FastExpr::Bin {
                            op: *op,
                            left: Box::new(le),
                            right: Box::new(re),
                        },
                    };
                    (folded, SlotType::Bool)
                }
                BinOp::Eq | BinOp::Ne => {
                    let (le, lty) = self.compile_expr(
                        left,
                        env,
                        allow_fields,
                        None,
                        next_local,
                        inline_depth,
                    )?;
                    let l_exp = lty.to_type_expr(&self.enums);
                    let (re, rty) = self.compile_expr(
                        right,
                        env,
                        allow_fields,
                        l_exp.as_ref(),
                        next_local,
                        inline_depth,
                    )?;
                    let _ = unify_slot_types(lty, rty)?;
                    match (&le, &re) {
                        (FastExpr::Const(a), FastExpr::Const(b)) => {
                            let res = if *op == BinOp::Eq { a == b } else { a != b };
                            (FastExpr::Const(u64::from(res)), SlotType::Bool)
                        }
                        _ => (
                            FastExpr::Bin {
                                op: *op,
                                left: Box::new(le),
                                right: Box::new(re),
                            },
                            SlotType::Bool,
                        ),
                    }
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Add | BinOp::Sub => {
                    let (le, lty) = self.compile_expr(
                        left,
                        env,
                        allow_fields,
                        Some(&TypeExpr::U64),
                        next_local,
                        inline_depth,
                    )?;
                    let (re, rty) = self.compile_expr(
                        right,
                        env,
                        allow_fields,
                        Some(&TypeExpr::U64),
                        next_local,
                        inline_depth,
                    )?;
                    if lty != SlotType::U64 || rty != SlotType::U64 {
                        return None;
                    }
                    let out_ty = if matches!(op, BinOp::Add | BinOp::Sub) {
                        SlotType::U64
                    } else {
                        SlotType::Bool
                    };
                    match (&le, &re) {
                        (FastExpr::Const(a), FastExpr::Const(b)) => {
                            let v = match op {
                                BinOp::Lt => u64::from(a < b),
                                BinOp::Le => u64::from(a <= b),
                                BinOp::Gt => u64::from(a > b),
                                BinOp::Ge => u64::from(a >= b),
                                BinOp::Add => a.saturating_add(*b),
                                BinOp::Sub => a.saturating_sub(*b),
                                _ => unreachable!(),
                            };
                            (FastExpr::Const(v), out_ty)
                        }
                        _ => (
                            FastExpr::Bin {
                                op: *op,
                                left: Box::new(le),
                                right: Box::new(re),
                            },
                            out_ty,
                        ),
                    }
                }
            },
            Expr::MethodCall {
                receiver,
                method,
                args,
            } => {
                let (re, rty) =
                    self.compile_expr(receiver, env, allow_fields, None, next_local, inline_depth)?;
                match (rty, method.as_str()) {
                    (SlotType::SetBool | SlotType::SetEnum(_), "len") if args.is_empty() => {
                        match re {
                            FastExpr::Const(m) => {
                                (FastExpr::Const(u64::from(m.count_ones())), SlotType::U64)
                            }
                            other => (FastExpr::PopCount(Box::new(other)), SlotType::U64),
                        }
                    }
                    (SlotType::SetBool, "contains") if args.len() == 1 => {
                        let (ae, aty) = self.compile_expr(
                            &args[0],
                            env,
                            allow_fields,
                            Some(&TypeExpr::Bool),
                            next_local,
                            inline_depth,
                        )?;
                        if aty != SlotType::Bool {
                            return None;
                        }
                        (fold_bit_contains(re, ae), SlotType::Bool)
                    }
                    (SlotType::SetEnum(eid), "contains") if args.len() == 1 => {
                        let exp = TypeExpr::Named(self.enums[eid].name.clone());
                        let (ae, aty) = self.compile_expr(
                            &args[0],
                            env,
                            allow_fields,
                            Some(&exp),
                            next_local,
                            inline_depth,
                        )?;
                        if aty != SlotType::Enum(eid) {
                            return None;
                        }
                        (fold_bit_contains(re, ae), SlotType::Bool)
                    }
                    _ => return None,
                }
            }
            Expr::Str(_)
            | Expr::Unit
            | Expr::Secret(_)
            | Expr::Opaque(_)
            | Expr::MapLit(_)
            | Expr::StructLit { .. }
            | Expr::FieldAccess { .. } => return None,
        };
        Some((raw, ty))
    }

    fn compile_inline_fn_with_expr_args(
        &mut self,
        fdecl: &crate::ast::FnDecl,
        args: &[Expr],
        caller_env: &BTreeMap<String, LocalBinding>,
        allow_fields: bool,
        next_local: &mut usize,
        inline_depth: usize,
    ) -> Option<(FastExpr, SlotType)> {
        let mut compiled_args = Vec::with_capacity(args.len());
        for (p, a) in fdecl.params.iter().zip(args.iter()) {
            let (ae, aty) = self.compile_expr(
                a,
                caller_env,
                allow_fields,
                Some(&p.ty),
                next_local,
                inline_depth + 1,
            )?;
            compiled_args.push((p.name.clone(), ae, aty));
        }
        let mut subst_env = BTreeMap::new();
        let mut expr_substs: Vec<(usize, FastExpr)> = Vec::new();
        for (pname, ae, aty) in compiled_args {
            match ae {
                FastExpr::Const(v) => {
                    subst_env.insert(pname, LocalBinding::Const(v, aty));
                }
                FastExpr::Local(s) => {
                    subst_env.insert(pname, LocalBinding::Slot(s, aty));
                }
                FastExpr::Field(f) => {
                    // Pure function can directly read caller's immutable state field via a special
                    // substitution pass below (state does not mutate during pure expr evaluation).
                    let tmp = self.alloc_local(next_local);
                    subst_env.insert(pname, LocalBinding::Slot(tmp, aty));
                    expr_substs.push((tmp, FastExpr::Field(f)));
                }
                other => {
                    let tmp = self.alloc_local(next_local);
                    subst_env.insert(pname, LocalBinding::Slot(tmp, aty));
                    expr_substs.push((tmp, other));
                }
            }
        }
        let (body_expr, body_ty) = self.compile_expr(
            &fdecl.body,
            &subst_env,
            false,
            Some(&fdecl.ret),
            next_local,
            inline_depth + 1,
        )?;
        let substituted = substitute_locals(body_expr, &expr_substs);
        Some((substituted, body_ty))
    }

    fn compile_actions(
        &mut self,
        actions: &[IrAction],
        env: &mut BTreeMap<String, LocalBinding>,
        next_local: &mut usize,
    ) -> Option<Vec<FastAction>> {
        let mut out = Vec::new();
        for act in actions {
            match act {
                IrAction::Let { name, expr } => {
                    let (ce, cty) = self.compile_expr(expr, env, true, None, next_local, 0)?;
                    match ce {
                        FastExpr::Const(v) => {
                            env.insert(name.clone(), LocalBinding::Const(v, cty));
                        }
                        other => {
                            let slot = match env.get(name) {
                                Some(LocalBinding::Slot(s, _)) => *s,
                                _ => self.alloc_local(next_local),
                            };
                            env.insert(name.clone(), LocalBinding::Slot(slot, cty));
                            out.push(FastAction::Let { slot, expr: other });
                        }
                    }
                }
                IrAction::Assign { field, expr } => {
                    let &fidx = self.field_index.get(field)?;
                    let expected = &self.ir.fields[fidx].ty;
                    let (ce, cty) =
                        self.compile_expr(expr, env, true, Some(expected), next_local, 0)?;
                    let _ = unify_slot_types(self.field_types[fidx], cty)?;
                    out.push(FastAction::Assign {
                        field: fidx,
                        expr: ce,
                    });
                }
                IrAction::SetInsert { field, expr } => {
                    let &fidx = self.field_index.get(field)?;
                    let elem_ty = match &self.ir.fields[fidx].ty {
                        TypeExpr::Set(inner) => inner.as_ref(),
                        _ => return None,
                    };
                    let (ce, _) =
                        self.compile_expr(expr, env, true, Some(elem_ty), next_local, 0)?;
                    match ce {
                        FastExpr::Const(v) if v < 64 => out.push(FastAction::SetInsertConst {
                            field: fidx,
                            mask: 1u64 << v,
                        }),
                        other => out.push(FastAction::SetInsert {
                            field: fidx,
                            expr: other,
                        }),
                    }
                }
                IrAction::SetRemove { field, expr } => {
                    let &fidx = self.field_index.get(field)?;
                    let elem_ty = match &self.ir.fields[fidx].ty {
                        TypeExpr::Set(inner) => inner.as_ref(),
                        _ => return None,
                    };
                    let (ce, _) =
                        self.compile_expr(expr, env, true, Some(elem_ty), next_local, 0)?;
                    match ce {
                        FastExpr::Const(v) if v < 64 => out.push(FastAction::SetRemoveConst {
                            field: fidx,
                            mask: !(1u64 << v),
                        }),
                        other => out.push(FastAction::SetRemove {
                            field: fidx,
                            expr: other,
                        }),
                    }
                }
                IrAction::If {
                    cond,
                    then_actions,
                    else_actions,
                } => {
                    let (ce, cty) = self.compile_expr(
                        cond,
                        env,
                        true,
                        Some(&TypeExpr::Bool),
                        next_local,
                        0,
                    )?;
                    if cty != SlotType::Bool {
                        return None;
                    }
                    match ce {
                        FastExpr::Const(v) if v != 0 => {
                            let mut sub = self.compile_actions(then_actions, env, next_local)?;
                            out.append(&mut sub);
                        }
                        FastExpr::Const(0) => {
                            let mut sub = self.compile_actions(else_actions, env, next_local)?;
                            out.append(&mut sub);
                        }
                        other => {
                            let mut then_env = env.clone();
                            let mut else_env = env.clone();
                            let ta = self.compile_actions(then_actions, &mut then_env, next_local)?;
                            let ea = self.compile_actions(else_actions, &mut else_env, next_local)?;
                            out.push(FastAction::If {
                                cond: other,
                                then_actions: ta,
                                else_actions: ea,
                            });
                        }
                    }
                }
                IrAction::ReturnOk(Some(expr)) => {
                    // Validate expression compiles (return value is ignored in sequential BFS)
                    let _ = self.compile_expr(expr, env, true, None, next_local, 0)?;
                    out.push(FastAction::Return);
                    break;
                }
                IrAction::ReturnOk(None) | IrAction::ReturnErr(_) => {
                    out.push(FastAction::Return);
                    break;
                }
                IrAction::MapInsert { .. }
                | IrAction::ParkAt { .. }
                | IrAction::ParkQuorum { .. } => return None,
            }
        }
        Some(out)
    }
}

fn map_type_expr(ty: &TypeExpr, enum_index: &BTreeMap<String, usize>) -> Option<SlotType> {
    match ty {
        TypeExpr::Bool => Some(SlotType::Bool),
        TypeExpr::U64 => Some(SlotType::U64),
        TypeExpr::Named(name) => enum_index.get(name).copied().map(SlotType::Enum),
        TypeExpr::Set(inner) => match inner.as_ref() {
            TypeExpr::Bool => Some(SlotType::SetBool),
            TypeExpr::Named(name) => enum_index.get(name).copied().map(SlotType::SetEnum),
            _ => None,
        },
        TypeExpr::Option(inner) => match inner.as_ref() {
            TypeExpr::Bool => Some(SlotType::OptBool),
            TypeExpr::Named(name) => enum_index.get(name).copied().map(SlotType::OptEnum),
            _ => None,
        },
        TypeExpr::String | TypeExpr::Unit | TypeExpr::Map(_, _) | TypeExpr::Secret(_) => None,
    }
}

fn unify_slot_types(a: SlotType, b: SlotType) -> Option<SlotType> {
    if a == b {
        return Some(a);
    }
    match (a, b) {
        (SlotType::AnyNone, x @ (SlotType::OptBool | SlotType::OptEnum(_)))
        | (x @ (SlotType::OptBool | SlotType::OptEnum(_)), SlotType::AnyNone) => Some(x),
        _ => None,
    }
}

fn fold_bit_or(parts: Vec<FastExpr>) -> FastExpr {
    let mut const_mask = 0u64;
    let mut dynamic = Vec::new();
    for p in parts {
        match p {
            FastExpr::Const(m) => const_mask |= m,
            other => dynamic.push(other),
        }
    }
    if dynamic.is_empty() {
        FastExpr::Const(const_mask)
    } else {
        if const_mask != 0 {
            dynamic.push(FastExpr::Const(const_mask));
        }
        FastExpr::BitOr(dynamic)
    }
}

fn fold_bit_contains(set: FastExpr, elem: FastExpr) -> FastExpr {
    match (set, elem) {
        (FastExpr::Const(s), FastExpr::Const(e)) => {
            FastExpr::Const(u64::from(e < 64 && ((s >> e) & 1) != 0))
        }
        (s, FastExpr::Const(e)) if e < 64 => FastExpr::BitContainsConst {
            set: Box::new(s),
            mask: 1u64 << e,
        },
        (s, e) => FastExpr::BitContains {
            set: Box::new(s),
            elem: Box::new(e),
        },
    }
}

fn substitute_locals(expr: FastExpr, substs: &[(usize, FastExpr)]) -> FastExpr {
    if substs.is_empty() {
        return expr;
    }
    match expr {
        FastExpr::Local(s) => {
            if let Some((_, repl)) = substs.iter().find(|(id, _)| *id == s) {
                repl.clone()
            } else {
                FastExpr::Local(s)
            }
        }
        FastExpr::Const(v) => FastExpr::Const(v),
        FastExpr::Field(f) => FastExpr::Field(f),
        FastExpr::Not(e) => FastExpr::Not(Box::new(substitute_locals(*e, substs))),
        FastExpr::Bin { op, left, right } => FastExpr::Bin {
            op,
            left: Box::new(substitute_locals(*left, substs)),
            right: Box::new(substitute_locals(*right, substs)),
        },
        FastExpr::If {
            cond,
            then_expr,
            else_expr,
        } => FastExpr::If {
            cond: Box::new(substitute_locals(*cond, substs)),
            then_expr: Box::new(substitute_locals(*then_expr, substs)),
            else_expr: Box::new(substitute_locals(*else_expr, substs)),
        },
        FastExpr::PopCount(e) => FastExpr::PopCount(Box::new(substitute_locals(*e, substs))),
        FastExpr::BitContains { set, elem } => FastExpr::BitContains {
            set: Box::new(substitute_locals(*set, substs)),
            elem: Box::new(substitute_locals(*elem, substs)),
        },
        FastExpr::BitContainsConst { set, mask } => FastExpr::BitContainsConst {
            set: Box::new(substitute_locals(*set, substs)),
            mask,
        },
        FastExpr::BitOr(parts) => FastExpr::BitOr(
            parts
                .into_iter()
                .map(|p| substitute_locals(p, substs))
                .collect(),
        ),
        FastExpr::BitShiftOne(e) => FastExpr::BitShiftOne(Box::new(substitute_locals(*e, substs))),
        FastExpr::QuantEnum {
            kind,
            local_slot,
            count,
            body,
        } => FastExpr::QuantEnum {
            kind,
            local_slot,
            count,
            body: Box::new(substitute_locals(*body, substs)),
        },
        FastExpr::QuantSet {
            kind,
            local_slot,
            domain,
            body,
        } => FastExpr::QuantSet {
            kind,
            local_slot,
            domain: Box::new(substitute_locals(*domain, substs)),
            body: Box::new(substitute_locals(*body, substs)),
        },
    }
}

fn encode_value(v: &Value, ty: SlotType, enums: &[EnumMeta]) -> Option<u64> {
    match (v, ty) {
        (Value::Bool(b), SlotType::Bool) => Some(u64::from(*b)),
        (Value::U64(n), SlotType::U64) => Some(*n),
        (Value::Enum { enum_name, variant }, SlotType::Enum(eid)) => {
            if enums[eid].name != *enum_name {
                return None;
            }
            enums[eid]
                .variants
                .iter()
                .position(|x| x == variant)
                .map(|i| i as u64)
        }
        (Value::Set(set), SlotType::SetBool) => {
            let mut mask = 0u64;
            for elem in set {
                match elem {
                    Value::Bool(b) => mask |= 1u64 << u64::from(*b),
                    _ => return None,
                }
            }
            Some(mask)
        }
        (Value::Set(set), SlotType::SetEnum(eid)) => {
            let mut mask = 0u64;
            for elem in set {
                let bit = encode_value(elem, SlotType::Enum(eid), enums)?;
                mask |= 1u64 << bit;
            }
            Some(mask)
        }
        (Value::None, SlotType::OptBool | SlotType::OptEnum(_)) => Some(OPT_NONE),
        (Value::Some(inner), SlotType::OptBool) => encode_value(inner, SlotType::Bool, enums),
        (Value::Some(inner), SlotType::OptEnum(eid)) => {
            encode_value(inner, SlotType::Enum(eid), enums)
        }
        _ => None,
    }
}

fn decode_value(raw: u64, ty: SlotType, enums: &[EnumMeta]) -> Value {
    match ty {
        SlotType::Bool => Value::Bool(raw != 0),
        SlotType::U64 => Value::U64(raw),
        SlotType::Enum(eid) => Value::Enum {
            enum_name: enums[eid].name.clone(),
            variant: enums[eid].variants[raw as usize].clone(),
        },
        SlotType::SetBool => {
            let mut set = BTreeSet::new();
            if (raw & 1) != 0 {
                set.insert(Value::Bool(false));
            }
            if (raw & 2) != 0 {
                set.insert(Value::Bool(true));
            }
            Value::Set(set)
        }
        SlotType::SetEnum(eid) => {
            let mut set = BTreeSet::new();
            let mut m = raw;
            while m != 0 {
                let bit = m.trailing_zeros() as usize;
                m &= m - 1;
                set.insert(Value::Enum {
                    enum_name: enums[eid].name.clone(),
                    variant: enums[eid].variants[bit].clone(),
                });
            }
            Value::Set(set)
        }
        SlotType::OptBool => {
            if raw == OPT_NONE {
                Value::None
            } else {
                Value::Some(Box::new(Value::Bool(raw != 0)))
            }
        }
        SlotType::OptEnum(eid) => {
            if raw == OPT_NONE {
                Value::None
            } else {
                Value::Some(Box::new(Value::Enum {
                    enum_name: enums[eid].name.clone(),
                    variant: enums[eid].variants[raw as usize].clone(),
                }))
            }
        }
        SlotType::AnyNone => Value::None,
    }
}

fn format_param_val(raw: u64, ty: SlotType, enums: &[EnumMeta]) -> String {
    match ty {
        SlotType::Bool => if raw != 0 { "true" } else { "false" }.to_string(),
        SlotType::U64 => raw.to_string(),
        SlotType::Enum(eid) => enums[eid].variants[raw as usize].clone(),
        SlotType::SetBool | SlotType::SetEnum(_) => "{}".to_string(),
        SlotType::OptBool | SlotType::OptEnum(_) | SlotType::AnyNone => "None".to_string(),
    }
}

fn enumerate_fast_params(
    params: &[crate::ast::Param],
    enum_index: &BTreeMap<String, usize>,
    enums: &[EnumMeta],
) -> Option<Vec<Vec<(u64, SlotType)>>> {
    let mut acc: Vec<Vec<(u64, SlotType)>> = vec![Vec::new()];
    for p in params {
        let st = map_type_expr(&p.ty, enum_index)?;
        let domain: Vec<u64> = match st {
            SlotType::Bool => vec![0, 1],
            SlotType::U64 => vec![1, 2],
            SlotType::Enum(eid) => (0..enums[eid].variants.len() as u64).collect(),
            SlotType::SetBool | SlotType::SetEnum(_) => vec![0],
            SlotType::OptBool | SlotType::OptEnum(_) => vec![OPT_NONE],
            SlotType::AnyNone => return None,
        };
        let mut next_acc = Vec::with_capacity(acc.len() * domain.len());
        for prefix in &acc {
            for &v in &domain {
                let mut row = prefix.clone();
                row.push((v, st));
                next_acc.push(row);
            }
        }
        acc = next_acc;
    }
    Some(acc)
}

impl FastProgram {
    fn try_compile(ir: &IrModule, init: &MachineState) -> Option<Self> {
        // Must have no parked frames and no checkpoints in any flow.
        if !init.active_frames.is_empty() || !init.applied_idempotent_ops.is_empty() {
            return None;
        }
        if ir.flows.iter().any(|f| !f.checkpoints.is_empty()) {
            return None;
        }

        let mut ctx = CompileCtx::new(ir)?;

        // Encode initial state into flat u64 slice.
        let mut init_state = Vec::with_capacity(ir.fields.len());
        let mut u64_slots = Vec::new();
        let mut monotonic_u64_slots = Vec::new();
        let mut field_names = Vec::with_capacity(ir.fields.len());
        for (idx, sf) in ir.fields.iter().enumerate() {
            let val = init.fields.get(&sf.name)?;
            let encoded = encode_value(val, ctx.field_types[idx], &ctx.enums)?;
            init_state.push(encoded);
            field_names.push(sf.name.clone());
            if ctx.field_types[idx] == SlotType::U64 {
                u64_slots.push(idx);
                if sf.monotonic {
                    monotonic_u64_slots.push((idx, sf.name.clone()));
                }
            }
        }

        let mut transitions = Vec::new();

        // 0. TrueTime lease transitions (exact ir.fields declaration order).
        for (idx, sf) in ir.fields.iter().enumerate() {
            if sf.lease {
                let SlotType::Enum(eid) = ctx.field_types[idx] else {
                    return None;
                };
                let variants = &ctx.enums[eid].variants;
                let valid = variants.iter().position(|v| v == "Valid").map(|i| i as u64);
                let uncertain = variants
                    .iter()
                    .position(|v| v == "Uncertain")
                    .map(|i| i as u64);
                let expired = variants
                    .iter()
                    .position(|v| v == "Expired")
                    .map(|i| i as u64);
                if let (Some(v), Some(u)) = (valid, uncertain) {
                    transitions.push(TransitionKind::Lease {
                        field: idx,
                        from_val: v,
                        to_val: u,
                        event: format!("@clock {}: Valid -> Uncertain", sf.name),
                    });
                }
                if let (Some(v), Some(e)) = (valid, expired) {
                    transitions.push(TransitionKind::Lease {
                        field: idx,
                        from_val: v,
                        to_val: e,
                        event: format!("@clock {}: Valid -> Expired", sf.name),
                    });
                }
                if let (Some(u), Some(e)) = (uncertain, expired) {
                    transitions.push(TransitionKind::Lease {
                        field: idx,
                        from_val: u,
                        to_val: e,
                        event: format!("@clock {}: Uncertain -> Expired", sf.name),
                    });
                }
            }
        }

        // 1. Pre-specialize every (flow, param_tuple) transition with constant folding.
        for flow in &ir.flows {
            let param_tuples = enumerate_fast_params(&flow.params, &ctx.enum_index, &ctx.enums)?;
            for args in param_tuples {
                let mut env = BTreeMap::new();
                let mut arg_strs = Vec::with_capacity(args.len());
                for (p, &(raw, st)) in flow.params.iter().zip(args.iter()) {
                    env.insert(p.name.clone(), LocalBinding::Const(raw, st));
                    arg_strs.push(format_param_val(raw, st, &ctx.enums));
                }
                let mut next_local = 0usize;
                let requires = if let Some(req) = &flow.requires {
                    let (re, rty) =
                        ctx.compile_expr(req, &env, true, Some(&TypeExpr::Bool), &mut next_local, 0)?;
                    if rty != SlotType::Bool {
                        return None;
                    }
                    match re {
                        FastExpr::Const(0) => continue, // statically disabled
                        FastExpr::Const(_) => None,     // statically true
                        other => Some(other),
                    }
                } else {
                    None
                };
                let actions = ctx.compile_actions(&flow.start, &mut env, &mut next_local)?;
                transitions.push(TransitionKind::Flow {
                    requires,
                    actions,
                    event: format!("call {}({})", flow.name, arg_strs.join(", ")),
                });
            }
        }

        // 2. Compile invariants.
        let mut invariants = Vec::with_capacity(ir.invariants.len());
        let empty_env = BTreeMap::new();
        for inv in &ir.invariants {
            let mut next_local = 0usize;
            let (expr, ty) = ctx.compile_expr(
                &inv.expr,
                &empty_env,
                true,
                Some(&TypeExpr::Bool),
                &mut next_local,
                0,
            )?;
            if ty != SlotType::Bool {
                return None;
            }
            invariants.push(CompiledInvariant {
                id: inv.id.clone(),
                description: inv.description.clone(),
                expr,
            });
        }

        Some(Self {
            enums: ctx.enums,
            field_names,
            field_types: ctx.field_types,
            u64_slots,
            monotonic_u64_slots,
            init_state,
            transitions,
            invariants,
            max_locals: ctx.max_locals,
        })
    }

    fn materialize_state(&self, slots: &[u64]) -> MachineState {
        let mut fields = BTreeMap::new();
        for (idx, &raw) in slots.iter().enumerate() {
            fields.insert(
                self.field_names[idx].clone(),
                decode_value(raw, self.field_types[idx], &self.enums),
            );
        }
        MachineState {
            fields,
            active_frames: Vec::new(),
            applied_idempotent_ops: BTreeSet::new(),
        }
    }

    fn event_label(&self, tid: u32) -> &str {
        match &self.transitions[tid as usize] {
            TransitionKind::Lease { event, .. } | TransitionKind::Flow { event, .. } => event,
        }
    }
}

#[inline]
fn eval_fast_expr(expr: &FastExpr, fields: &[u64], locals: &mut [u64]) -> u64 {
    match expr {
        FastExpr::Const(v) => *v,
        FastExpr::Field(idx) => fields[*idx],
        FastExpr::Local(idx) => locals[*idx],
        FastExpr::Not(inner) => u64::from(eval_fast_expr(inner, fields, locals) == 0),
        FastExpr::Bin { op, left, right } => match op {
            BinOp::And => {
                if eval_fast_expr(left, fields, locals) == 0 {
                    0
                } else {
                    u64::from(eval_fast_expr(right, fields, locals) != 0)
                }
            }
            BinOp::Or => {
                if eval_fast_expr(left, fields, locals) != 0 {
                    1
                } else {
                    u64::from(eval_fast_expr(right, fields, locals) != 0)
                }
            }
            BinOp::Implies => {
                if eval_fast_expr(left, fields, locals) == 0 {
                    1
                } else {
                    u64::from(eval_fast_expr(right, fields, locals) != 0)
                }
            }
            BinOp::Eq => u64::from(
                eval_fast_expr(left, fields, locals) == eval_fast_expr(right, fields, locals),
            ),
            BinOp::Ne => u64::from(
                eval_fast_expr(left, fields, locals) != eval_fast_expr(right, fields, locals),
            ),
            BinOp::Lt => u64::from(
                eval_fast_expr(left, fields, locals) < eval_fast_expr(right, fields, locals),
            ),
            BinOp::Le => u64::from(
                eval_fast_expr(left, fields, locals) <= eval_fast_expr(right, fields, locals),
            ),
            BinOp::Gt => u64::from(
                eval_fast_expr(left, fields, locals) > eval_fast_expr(right, fields, locals),
            ),
            BinOp::Ge => u64::from(
                eval_fast_expr(left, fields, locals) >= eval_fast_expr(right, fields, locals),
            ),
            BinOp::Add => eval_fast_expr(left, fields, locals)
                .saturating_add(eval_fast_expr(right, fields, locals)),
            BinOp::Sub => eval_fast_expr(left, fields, locals)
                .saturating_sub(eval_fast_expr(right, fields, locals)),
        },
        FastExpr::If {
            cond,
            then_expr,
            else_expr,
        } => {
            if eval_fast_expr(cond, fields, locals) != 0 {
                eval_fast_expr(then_expr, fields, locals)
            } else {
                eval_fast_expr(else_expr, fields, locals)
            }
        }
        FastExpr::PopCount(e) => u64::from(eval_fast_expr(e, fields, locals).count_ones()),
        FastExpr::BitContainsConst { set, mask } => {
            u64::from((eval_fast_expr(set, fields, locals) & *mask) != 0)
        }
        FastExpr::BitContains { set, elem } => {
            let s = eval_fast_expr(set, fields, locals);
            let b = eval_fast_expr(elem, fields, locals);
            u64::from(b < 64 && ((s >> b) & 1) != 0)
        }
        FastExpr::BitOr(parts) => {
            let mut m = 0u64;
            for p in parts {
                m |= eval_fast_expr(p, fields, locals);
            }
            m
        }
        FastExpr::BitShiftOne(e) => {
            let b = eval_fast_expr(e, fields, locals);
            if b < 64 { 1u64 << b } else { 0 }
        }
        FastExpr::QuantEnum {
            kind,
            local_slot,
            count,
            body,
        } => match kind {
            QuantifierKind::ForAll => {
                for v in 0..*count {
                    locals[*local_slot] = v;
                    if eval_fast_expr(body, fields, locals) == 0 {
                        return 0;
                    }
                }
                1
            }
            QuantifierKind::Exists => {
                for v in 0..*count {
                    locals[*local_slot] = v;
                    if eval_fast_expr(body, fields, locals) != 0 {
                        return 1;
                    }
                }
                0
            }
        },
        FastExpr::QuantSet {
            kind,
            local_slot,
            domain,
            body,
        } => {
            let mut mask = eval_fast_expr(domain, fields, locals);
            match kind {
                QuantifierKind::ForAll => {
                    while mask != 0 {
                        let bit = u64::from(mask.trailing_zeros());
                        mask &= mask - 1;
                        locals[*local_slot] = bit;
                        if eval_fast_expr(body, fields, locals) == 0 {
                            return 0;
                        }
                    }
                    1
                }
                QuantifierKind::Exists => {
                    while mask != 0 {
                        let bit = u64::from(mask.trailing_zeros());
                        mask &= mask - 1;
                        locals[*local_slot] = bit;
                        if eval_fast_expr(body, fields, locals) != 0 {
                            return 1;
                        }
                    }
                    0
                }
            }
        }
    }
}

#[inline]
fn exec_fast_actions(actions: &[FastAction], fields: &mut [u64], locals: &mut [u64]) -> bool {
    for act in actions {
        match act {
            FastAction::Let { slot, expr } => {
                locals[*slot] = eval_fast_expr(expr, fields, locals);
            }
            FastAction::Assign { field, expr } => {
                fields[*field] = eval_fast_expr(expr, fields, locals);
            }
            FastAction::SetInsertConst { field, mask } => {
                fields[*field] |= *mask;
            }
            FastAction::SetInsert { field, expr } => {
                let b = eval_fast_expr(expr, fields, locals);
                if b < 64 {
                    fields[*field] |= 1u64 << b;
                }
            }
            FastAction::SetRemoveConst { field, mask } => {
                fields[*field] &= *mask;
            }
            FastAction::SetRemove { field, expr } => {
                let b = eval_fast_expr(expr, fields, locals);
                if b < 64 {
                    fields[*field] &= !(1u64 << b);
                }
            }
            FastAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                let branch = if eval_fast_expr(cond, fields, locals) != 0 {
                    then_actions
                } else {
                    else_actions
                };
                if exec_fast_actions(branch, fields, locals) {
                    return true;
                }
            }
            FastAction::Return => return true,
        }
    }
    false
}

#[inline]
fn hash_slots(slots: &[u64]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &w in slots {
        h ^= w;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(0xff51_afd7_ed55_8ccd);
    h ^= h >> 33;
    h
}

const EMPTY_SLOT: u32 = u32::MAX;

struct FastSlotTable {
    entries: Vec<(u64, u32)>,
    len: usize,
}

impl FastSlotTable {
    fn with_capacity(cap: usize) -> Self {
        let size = cap.next_power_of_two().max(64);
        Self {
            entries: vec![(0, EMPTY_SLOT); size],
            len: 0,
        }
    }

    #[inline]
    fn get(&self, arena: &[u64], width: usize, target: &[u64], hash: u64) -> Option<usize> {
        let mask = self.entries.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let (h, sidx) = self.entries[idx];
            if sidx == EMPTY_SLOT {
                return None;
            }
            if h == hash {
                let off = (sidx as usize) * width;
                if &arena[off..off + width] == target {
                    return Some(sidx as usize);
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, hash: u64, state_idx: usize) {
        if (self.len + 1) * 10 >= self.entries.len() * 7 {
            self.grow();
        }
        let mask = self.entries.len() - 1;
        let mut idx = (hash as usize) & mask;
        while self.entries[idx].1 != EMPTY_SLOT {
            idx = (idx + 1) & mask;
        }
        self.entries[idx] = (hash, state_idx as u32);
        self.len += 1;
    }

    fn grow(&mut self) {
        let new_cap = self.entries.len() * 2;
        let mask = new_cap - 1;
        let mut new_entries = vec![(0, EMPTY_SLOT); new_cap];
        for &(h, sidx) in &self.entries {
            if sidx != EMPTY_SLOT {
                let mut idx = (h as usize) & mask;
                while new_entries[idx].1 != EMPTY_SLOT {
                    idx = (idx + 1) & mask;
                }
                new_entries[idx] = (h, sidx);
            }
        }
        self.entries = new_entries;
    }
}

fn reconstruct_fast_trace(
    prog: &FastProgram,
    arena: &[u64],
    parents: &[(u32, u32)],
    mut cur: usize,
) -> Vec<TraceStep> {
    let width = prog.field_names.len();
    let mut rev = Vec::new();
    loop {
        let (prev, tid) = parents[cur];
        let event = if prev == EMPTY_SLOT {
            "Init".to_string()
        } else {
            prog.event_label(tid).to_string()
        };
        let off = cur * width;
        let ms = prog.materialize_state(&arena[off..off + width]);
        rev.push(TraceStep {
            event,
            state_summary: ms.format_summary(),
        });
        if prev == EMPTY_SLOT {
            break;
        }
        cur = prev as usize;
    }
    rev.reverse();
    rev
}

/// Attempt to run the flat-slot compiled BFS fast path.
/// Returns `Ok(Some(report))` when eligible, or `Ok(None)` to fall back to general BFS.
pub(crate) fn try_check_module_fast(
    ir: &IrModule,
    cfg: &CheckConfig,
    init: &MachineState,
) -> Result<Option<CheckReport>, Diagnostic> {
    let Some(prog) = FastProgram::try_compile(ir, cfg_init_ref(init)) else {
        return Ok(None);
    };

    let width = prog.field_names.len();
    let need_liveness = !ir.liveness.is_empty();
    let init_cap = cfg.max_states.clamp(16, 1024);
    let mut table = FastSlotTable::with_capacity(init_cap);
    let mut arena: Vec<u64> = Vec::with_capacity(width * init_cap);
    let mut parents: Vec<(u32, u32)> = Vec::with_capacity(init_cap);
    let mut adj_idx: Vec<Vec<(u32, u32)>> = if need_liveness {
        vec![Vec::new()]
    } else {
        Vec::new()
    };
    let mut queue: VecDeque<usize> = VecDeque::with_capacity(init_cap);

    let init_hash = hash_slots(&prog.init_state);
    arena.extend_from_slice(&prog.init_state);
    parents.push((EMPTY_SLOT, 0));
    table.insert(init_hash, 0);
    queue.push_back(0);

    let mut state_count = 1usize;
    let mut edges_explored = 0usize;
    let mut truncated = false;
    let mut u64_bound_clipped = false;

    let mut cur_buf = vec![0u64; width];
    let mut next_buf = vec![0u64; width];
    let mut locals = vec![0u64; prog.max_locals];

    while let Some(u_idx) = queue.pop_front() {
        if state_count >= cfg.max_states {
            truncated = true;
            break;
        }

        let off = u_idx * width;
        cur_buf.copy_from_slice(&arena[off..off + width]);

        for (tid_usize, trans) in prog.transitions.iter().enumerate() {
            let tid = tid_usize as u32;
            match trans {
                TransitionKind::Lease {
                    field,
                    from_val,
                    to_val,
                    ..
                } => {
                    if cur_buf[*field] != *from_val {
                        continue;
                    }
                    next_buf.copy_from_slice(&cur_buf);
                    next_buf[*field] = *to_val;
                }
                TransitionKind::Flow {
                    requires, actions, ..
                } => {
                    if let Some(req) = requires
                        && eval_fast_expr(req, &cur_buf, &mut locals) == 0
                    {
                        continue;
                    }
                    next_buf.copy_from_slice(&cur_buf);
                    exec_fast_actions(actions, &mut next_buf, &mut locals);
                    if !prog.u64_slots.is_empty()
                        && prog
                            .u64_slots
                            .iter()
                            .any(|&s| next_buf[s] > cfg.max_u64_bound)
                    {
                        u64_bound_clipped = true;
                        continue;
                    }
                }
            }

            edges_explored += 1;

            // Fast self-loop check: cur_buf is already verified (in table), and monotonicity
            // cannot decrease when next_buf == cur_buf.
            if next_buf == cur_buf {
                if need_liveness {
                    adj_idx[u_idx].push((tid, u_idx as u32));
                }
                continue;
            }

            // Check CALM monotonic u64 fields on every transition.
            if !prog.monotonic_u64_slots.is_empty() {
                for (slot, fname) in &prog.monotonic_u64_slots {
                    let a = cur_buf[*slot];
                    let b = next_buf[*slot];
                    if b < a {
                        let mut trace = reconstruct_fast_trace(&prog, &arena, &parents, u_idx);
                        let next_ms = prog.materialize_state(&next_buf);
                        trace.push(TraceStep {
                            event: prog.event_label(tid).to_string(),
                            state_summary: next_ms.format_summary(),
                        });
                        let reachable_states = if cfg.materialize_states {
                            materialize_all(&prog, &arena, state_count)
                        } else {
                            Vec::new()
                        };
                        return Ok(Some(CheckReport {
                            states_explored: state_count,
                            edges_explored,
                            reachable_checkpoints: BTreeSet::new(),
                            reachable_outcomes: BTreeSet::new(),
                            reachable_states,
                            violation: Some(Counterexample {
                                invariant_id: "CALM_MONOTONIC".to_string(),
                                business_description: format!(
                                    "monotonic field '{fname}' decreased from {a} to {b}"
                                ),
                                trace,
                                violating_state: next_ms,
                            }),
                            liveness_violation: None,
                            dst_runs: 0,
                            dst_steps: 0,
                            truncated: false,
                            u64_bound_clipped,
                        }));
                    }
                }
            }

            let h = hash_slots(&next_buf);
            if let Some(existing) = table.get(&arena, width, &next_buf, h) {
                // Already in table => invariants already verified when first inserted.
                if need_liveness {
                    adj_idx[u_idx].push((tid, existing as u32));
                }
                continue;
            }

            // New state: verify all invariants BEFORE checking max_states truncation (matches general BFS).
            for inv in &prog.invariants {
                if eval_fast_expr(&inv.expr, &next_buf, &mut locals) == 0 {
                    let mut trace = reconstruct_fast_trace(&prog, &arena, &parents, u_idx);
                    let next_ms = prog.materialize_state(&next_buf);
                    trace.push(TraceStep {
                        event: prog.event_label(tid).to_string(),
                        state_summary: next_ms.format_summary(),
                    });
                    let reachable_states = if cfg.materialize_states {
                        materialize_all(&prog, &arena, state_count)
                    } else {
                        Vec::new()
                    };
                    return Ok(Some(CheckReport {
                        states_explored: state_count,
                        edges_explored,
                        reachable_checkpoints: BTreeSet::new(),
                        reachable_outcomes: BTreeSet::new(),
                        reachable_states,
                        violation: Some(Counterexample {
                            invariant_id: inv.id.clone(),
                            business_description: inv.description.clone(),
                            trace,
                            violating_state: next_ms,
                        }),
                        liveness_violation: None,
                        dst_runs: 0,
                        dst_steps: 0,
                        truncated: false,
                        u64_bound_clipped,
                    }));
                }
            }

            if state_count < cfg.max_states {
                let new_idx = state_count;
                state_count += 1;
                arena.extend_from_slice(&next_buf);
                parents.push((u_idx as u32, tid));
                table.insert(h, new_idx);
                queue.push_back(new_idx);
                if need_liveness {
                    adj_idx.push(Vec::new());
                    adj_idx[u_idx].push((tid, new_idx as u32));
                }
            } else {
                truncated = true;
            }
        }
    }

    let need_materialize = cfg.materialize_states || (!truncated && need_liveness);
    let reachable_states = if need_materialize {
        materialize_all(&prog, &arena, state_count)
    } else {
        Vec::new()
    };

    let liveness_violation = if !truncated && need_liveness {
        let mut adj: Vec<Vec<(String, usize)>> = Vec::with_capacity(state_count);
        for edges in &adj_idx {
            let mut row = Vec::with_capacity(edges.len());
            for &(tid, v) in edges {
                row.push((prog.event_label(tid).to_string(), v as usize));
            }
            adj.push(row);
        }
        let mut parents_map: BTreeMap<MachineState, (Option<MachineState>, String)> =
            BTreeMap::new();
        for (idx, &(prev, tid)) in parents.iter().enumerate() {
            let (p_opt, ev) = if prev == EMPTY_SLOT {
                (None, "Init".to_string())
            } else {
                (
                    Some(reachable_states[prev as usize].clone()),
                    prog.event_label(tid).to_string(),
                )
            };
            parents_map.insert(reachable_states[idx].clone(), (p_opt, ev));
        }
        crate::liveness::check_liveness_properties(
            ir,
            &reachable_states,
            &adj,
            &parents_map,
            cfg.fairness,
        )?
    } else {
        None
    };

    let mut dst_runs = 0usize;
    let mut dst_steps = 0usize;
    let mut dst_violation = None;
    if liveness_violation.is_none()
        && let Some(seed) = cfg.dst_seed
    {
        let (runs, steps, found) = crate::checker::run_seeded_dst(ir, init, cfg, seed)?;
        dst_runs = runs;
        dst_steps = steps;
        dst_violation = found;
    }

    Ok(Some(CheckReport {
        states_explored: state_count,
        edges_explored,
        reachable_checkpoints: BTreeSet::new(),
        reachable_outcomes: BTreeSet::new(),
        reachable_states: if cfg.materialize_states {
            reachable_states
        } else {
            Vec::new()
        },
        violation: dst_violation,
        liveness_violation,
        dst_runs,
        dst_steps,
        truncated,
        u64_bound_clipped,
    }))
}

#[inline]
fn cfg_init_ref(init: &MachineState) -> &MachineState {
    init
}

fn materialize_all(prog: &FastProgram, arena: &[u64], state_count: usize) -> Vec<MachineState> {
    let width = prog.field_names.len();
    let mut out = Vec::with_capacity(state_count);
    for i in 0..state_count {
        let off = i * width;
        out.push(prog.materialize_state(&arena[off..off + width]));
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::checker::{CheckConfig, check_module};
    use crate::compile_source;

    fn assert_fast_matches_reference(src: &str, max_u64: u64, max_states: usize) {
        let ir = compile_source(src).expect("compile");
        let cfg_legacy = CheckConfig {
            compact_table: false,
            fast_slot_bfs: false,
            materialize_states: true,
            max_u64_bound: max_u64,
            max_states,
            ..CheckConfig::default()
        };
        let cfg_compact_slow = CheckConfig {
            compact_table: true,
            fast_slot_bfs: false,
            materialize_states: true,
            max_u64_bound: max_u64,
            max_states,
            ..CheckConfig::default()
        };
        let cfg_fast = CheckConfig {
            compact_table: true,
            fast_slot_bfs: true,
            materialize_states: true,
            max_u64_bound: max_u64,
            max_states,
            ..CheckConfig::default()
        };

        let r_leg = check_module(&ir, &cfg_legacy).expect("legacy");
        let r_cmp = check_module(&ir, &cfg_compact_slow).expect("compact");
        let r_fast = check_module(&ir, &cfg_fast).expect("fast");

        assert_eq!(r_leg.states_explored, r_fast.states_explored);
        assert_eq!(r_leg.edges_explored, r_fast.edges_explored);
        assert_eq!(r_leg.reachable_checkpoints, r_fast.reachable_checkpoints);
        assert_eq!(r_leg.reachable_outcomes, r_fast.reachable_outcomes);
        assert_eq!(r_leg.reachable_states, r_fast.reachable_states);
        assert_eq!(r_leg.violation, r_fast.violation);
        assert_eq!(r_leg.liveness_violation, r_fast.liveness_violation);
        assert_eq!(r_leg.truncated, r_fast.truncated);
        assert_eq!(r_leg.u64_bound_clipped, r_fast.u64_bound_clipped);
        assert_eq!(r_cmp.states_explored, r_fast.states_explored);
        assert_eq!(r_cmp.edges_explored, r_fast.edges_explored);
    }

    #[test]
    fn fast_bfs_exact_parity_on_sets_enums_quantifiers_and_fns() {
        let src = r#"
module fast_parity version 1
type Node = enum { N1, N2, N3 }
type Phase = enum { Idle, Ready, Done }
state S {
  p1: Phase = Idle,
  p2: Phase = Idle,
  seen: set<Node> = {},
  cnt: u64 = 0,
}
effects { readonly nop() -> (); }
fn both_ready(a: Phase, b: Phase) -> bool { a == Ready && b == Ready }
invariant INV_OK "cnt matches or stays bounded" {
  forall n in seen : cnt > 0
}
flow mark(n: Node) requires !seen.contains(n) {
  seen.insert(n);
  cnt = cnt + 1;
  if n == N1 { p1 = Ready; } else { p2 = Ready; }
  return Ok();
}
flow finish() requires both_ready(p1, p2) {
  p1 = Done;
  p2 = Done;
  return Ok();
}
"#;
        assert_fast_matches_reference(src, 4, 10_000);
        // Also test tight truncation & u64 clipping parity
        assert_fast_matches_reference(src, 2, 10_000);
        assert_fast_matches_reference(src, 4, 5);
    }

    #[test]
    fn fast_bfs_exact_parity_on_violation_and_monotonic() {
        let vio = r#"
module fast_vio version 1
state S {
  x: u64 = 0,
}
effects { readonly nop() -> (); }
invariant INV_LT3 "x < 3" { x < 3 }
flow inc() requires true {
  x = x + 1;
  return Ok();
}
"#;
        assert_fast_matches_reference(vio, 5, 100);

        let mono = r#"
module fast_mono version 1
state S {
  monotonic epoch: u64 = 1,
}
effects { readonly nop() -> (); }
invariant INV_POS "epoch >= 0" { epoch >= 0 }
flow bump() requires epoch < 3 {
  epoch = epoch + 1;
  return Ok();
}
flow regress() requires epoch == 2 {
  epoch = 1;
  return Ok();
}
"#;
        assert_fast_matches_reference(mono, 5, 100);
    }

    #[test]
    fn fast_bfs_exact_parity_on_liveness() {
        let live = r#"
module fast_live version 1
type St = enum { Queued, Running, Done }
state S {
  st: St = Queued,
}
effects { readonly nop() -> (); }
invariant INV_TRUE "always ok" { true }
eventually weak_fair LIVE_DONE "queued leads to done" { st == Queued ~> st == Done }
flow start() requires st == Queued {
  st = Running;
  return Ok();
}
flow finish() requires st == Running {
  st = Done;
  return Ok();
}
"#;
        assert_fast_matches_reference(live, 4, 100);
    }
}
