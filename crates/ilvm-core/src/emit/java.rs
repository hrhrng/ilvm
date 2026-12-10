use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::ast::{BinOp, Expr, QuantifierDomain, QuantifierKind, Stmt, TypeExpr, UnaryOp};
use crate::ir::{IrAction, IrModule, to_pascal_case};

pub fn java_class_name(ir: &IrModule) -> String {
    let base = to_pascal_case(&ir.name);
    let clean = if base.is_empty() || base.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("Ilvm{base}")
    } else {
        base
    };
    format!("{clean}V{}", ir.version)
}

fn java_uses_secret(ir: &IrModule) -> bool {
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

fn java_interrupt_names(ir: &IrModule) -> Vec<String> {
    let mut names = BTreeSet::new();
    for (_, cp) in ir.all_checkpoints() {
        for intr in &cp.interrupts {
            names.insert(intr.name.clone());
        }
    }
    names.into_iter().collect()
}

fn to_camel_case(s: &str) -> String {
    let pascal = to_pascal_case(s);
    let mut chars = pascal.chars();
    match chars.next() {
        Some(first) => first.to_lowercase().to_string() + chars.as_str(),
        None => "v".to_string(),
    }
}

fn java_ident(name: &str) -> String {
    let c = to_camel_case(name);
    match c.as_str() {
        "abstract" | "assert" | "boolean" | "break" | "byte" | "case" | "catch" | "char"
        | "class" | "const" | "continue" | "default" | "do" | "double" | "else" | "enum"
        | "extends" | "final" | "finally" | "float" | "for" | "goto" | "if" | "implements"
        | "import" | "instanceof" | "int" | "interface" | "long" | "native" | "new"
        | "package" | "private" | "protected" | "public" | "return" | "short" | "static"
        | "strictfp" | "super" | "switch" | "synchronized" | "this" | "throw" | "throws"
        | "transient" | "try" | "void" | "volatile" | "while" | "true" | "false" | "null"
        | "var" | "record" | "yield" | "sealed" | "permits" | "state" | "input" | "effects"
        | "finished" | "activeFrame" | "frame" => format!("v_{c}"),
        _ => c,
    }
}

fn java_field_name(name: &str) -> String {
    let c = to_camel_case(name);
    match c.as_str() {
        "abstract" | "assert" | "boolean" | "break" | "byte" | "case" | "catch" | "char"
        | "class" | "const" | "continue" | "default" | "do" | "double" | "else" | "enum"
        | "extends" | "final" | "finally" | "float" | "for" | "goto" | "if" | "implements"
        | "import" | "instanceof" | "int" | "interface" | "long" | "native" | "new"
        | "package" | "private" | "protected" | "public" | "return" | "short" | "static"
        | "strictfp" | "super" | "switch" | "synchronized" | "this" | "throw" | "throws"
        | "transient" | "try" | "void" | "volatile" | "while" | "true" | "false" | "null" => {
            format!("f_{c}")
        }
        _ => c,
    }
}

fn java_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Bool => "boolean".to_string(),
        TypeExpr::U64 => "long".to_string(),
        TypeExpr::String => "String".to_string(),
        TypeExpr::Unit => "Void".to_string(),
        TypeExpr::Set(inner) => format!("LinkedHashSet<{}>", java_boxed_type(inner)),
        TypeExpr::Map(k, v) => format!(
            "LinkedHashMap<{}, {}>",
            java_boxed_type(k),
            java_boxed_type(v)
        ),
        TypeExpr::Option(inner) => format!("Optional<{}>", java_boxed_type(inner)),
        TypeExpr::Secret(inner) => format!("Secret<{}>", java_boxed_type(inner)),
        TypeExpr::Named(name) => name.clone(),
    }
}

fn java_boxed_type(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Bool => "Boolean".to_string(),
        TypeExpr::U64 => "Long".to_string(),
        _ => java_type(ty),
    }
}

fn find_enum_for_variant<'a>(ir: &'a IrModule, variant: &str) -> Option<&'a str> {
    for (ename, vs) in &ir.enums {
        if vs.iter().any(|v| v == variant) {
            return Some(ename.as_str());
        }
    }
    None
}

fn infer_java_expr_type(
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
        Expr::Some(inner) => TypeExpr::Option(Box::new(infer_java_expr_type(
            inner,
            ir,
            state_fields,
            locals,
        ))),
        Expr::Secret(inner) => TypeExpr::Secret(Box::new(infer_java_expr_type(
            inner,
            ir,
            state_fields,
            locals,
        ))),
        Expr::Opaque(opt) => TypeExpr::Named(opt.clone().unwrap_or_else(|| "Object".to_string())),
        Expr::SetLit(elems) => {
            if let Some(first) = elems.first() {
                TypeExpr::Set(Box::new(infer_java_expr_type(
                    first,
                    ir,
                    state_fields,
                    locals,
                )))
            } else {
                TypeExpr::Set(Box::new(TypeExpr::String))
            }
        }
        Expr::MapLit(entries) => {
            if let Some((k, v)) = entries.first() {
                TypeExpr::Map(
                    Box::new(infer_java_expr_type(k, ir, state_fields, locals)),
                    Box::new(infer_java_expr_type(v, ir, state_fields, locals)),
                )
            } else {
                TypeExpr::Map(Box::new(TypeExpr::String), Box::new(TypeExpr::String))
            }
        }
        Expr::StructLit { struct_name, .. } => TypeExpr::Named(struct_name.clone()),
        Expr::FieldAccess { receiver, field } => {
            if let TypeExpr::Named(sname) = infer_java_expr_type(receiver, ir, state_fields, locals)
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
        Expr::IfExpr { then_expr, .. } => {
            infer_java_expr_type(then_expr, ir, state_fields, locals)
        }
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
            "get" => match infer_java_expr_type(receiver, ir, state_fields, locals) {
                TypeExpr::Map(_, v) => TypeExpr::Option(v),
                _ => TypeExpr::Option(Box::new(TypeExpr::String)),
            },
            _ => TypeExpr::Bool,
        },
    }
}

pub fn emit_java(ir: &IrModule) -> String {
    let class_name = java_class_name(ir);
    let has_q = ir.all_checkpoints().iter().any(|(_, cp)| cp.quorum.is_some());
    let uses_secret = java_uses_secret(ir);
    let interrupts = java_interrupt_names(ir);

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
        "// @generated by ILVM (Intent-Level Virtual Machine) — module `{}` v{}",
        ir.name, ir.version
    );
    let _ = writeln!(
        out,
        "// Pure, zero-dependency, versioned FSM core for Java services."
    );
    let _ = writeln!(out, "import java.util.*;");
    let _ = writeln!(out, "import java.util.function.*;");
    let _ = writeln!(out);
    let _ = writeln!(out, "public final class {class_name} {{");
    let _ = writeln!(out, "    public static final long MODULE_VERSION = {}L;", ir.version);
    let _ = writeln!(out, "    private {class_name}() {{}}");
    let _ = writeln!(out);

    // Pure helpers
    let _ = writeln!(out, "    private static long ilvmSub(long a, long b) {{");
    let _ = writeln!(out, "        return a > b ? (a - b) : 0L;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);
    let _ = writeln!(out, "    @SafeVarargs");
    let _ = writeln!(out, "    private static <T> LinkedHashSet<T> ilvmSetOf(T... items) {{");
    let _ = writeln!(out, "        LinkedHashSet<T> s = new LinkedHashSet<>();");
    let _ = writeln!(out, "        for (T item : items) {{ s.add(item); }}");
    let _ = writeln!(out, "        return s;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    if uses_secret {
        let _ = writeln!(out, "    public static final class Secret<T> {{");
        let _ = writeln!(out, "        private final T value;");
        let _ = writeln!(out, "        private Secret(T value) {{ this.value = value; }}");
        let _ = writeln!(out, "        public static <T> Secret<T> of(T value) {{ return new Secret<>(value); }}");
        let _ = writeln!(out, "        public T expose() {{ return this.value; }}");
        let _ = writeln!(out, "        @Override public String toString() {{ return \"<REDACTED>\"; }}");
        let _ = writeln!(out, "        @Override public boolean equals(Object o) {{");
        let _ = writeln!(out, "            if (this == o) return true;");
        let _ = writeln!(out, "            if (!(o instanceof Secret<?>)) return false;");
        let _ = writeln!(out, "            return Objects.equals(this.value, ((Secret<?>) o).value);");
        let _ = writeln!(out, "        }}");
        let _ = writeln!(out, "        @Override public int hashCode() {{ return Objects.hashCode(this.value); }}");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out);
    }

    // Data-independent opaque payload carriers
    for oname in &ir.opaques {
        let _ = writeln!(out, "    public static final class {oname} {{");
        let _ = writeln!(out, "        public final Object value;");
        let _ = writeln!(out, "        public {oname}(Object value) {{ this.value = value; }}");
        let _ = writeln!(out, "        public static {oname} empty() {{ return new {oname}(null); }}");
        let _ = writeln!(out, "        @Override public boolean equals(Object o) {{ return o instanceof {oname}; }}");
        let _ = writeln!(out, "        @Override public int hashCode() {{ return {oname}.class.hashCode(); }}");
        let _ = writeln!(out, "        @Override public String toString() {{ return \"<opaque:{oname}>\"; }}");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out);
    }

    // Enums
    for (ename, variants) in &ir.enums {
        let _ = writeln!(out, "    public enum {ename} {{ {} }}", variants.join(", "));
    }
    if !ir.enums.is_empty() {
        let _ = writeln!(out);
    }

    // Structs
    for (sname, sfields) in &ir.structs {
        let _ = writeln!(out, "    public static final class {sname} {{");
        for f in sfields {
            let _ = writeln!(out, "        public {} {};", java_type(&f.ty), java_field_name(&f.name));
        }
        let ctor_params: Vec<String> = sfields
            .iter()
            .map(|f| format!("{} {}", java_type(&f.ty), java_field_name(&f.name)))
            .collect();
        let _ = writeln!(out, "        public {sname}({}) {{", ctor_params.join(", "));
        for f in sfields {
            let jf = java_field_name(&f.name);
            let _ = writeln!(out, "            this.{jf} = {jf};");
        }
        let _ = writeln!(out, "        }}");
        let copy_args: Vec<String> = sfields
            .iter()
            .map(|f| java_clone_field(&format!("this.{}", java_field_name(&f.name)), &f.ty, ir))
            .collect();
        let _ = writeln!(out, "        public {sname} copy() {{ return new {sname}({}); }}", copy_args.join(", "));
        let eq_terms: Vec<String> = sfields
            .iter()
            .map(|f| {
                let jf = java_field_name(&f.name);
                format!("Objects.equals(this.{jf}, other.{jf})")
            })
            .collect();
        let _ = writeln!(out, "        @Override public boolean equals(Object o) {{");
        let _ = writeln!(out, "            if (this == o) return true;");
        let _ = writeln!(out, "            if (!(o instanceof {sname})) return false;");
        let _ = writeln!(out, "            {sname} other = ({sname}) o;");
        let _ = writeln!(
            out,
            "            return {};",
            if eq_terms.is_empty() {
                "true".to_string()
            } else {
                eq_terms.join(" && ")
            }
        );
        let _ = writeln!(out, "        }}");
        let hash_args: Vec<String> = sfields
            .iter()
            .map(|f| format!("this.{}", java_field_name(&f.name)))
            .collect();
        let _ = writeln!(
            out,
            "        @Override public int hashCode() {{ return Objects.hash({}); }}",
            hash_args.join(", ")
        );
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out);
    }

    // Pure functions
    for fd in ir.functions.values() {
        let params: Vec<String> = fd
            .params
            .iter()
            .map(|p| format!("{} {}", java_type(&p.ty), java_ident(&p.name)))
            .collect();
        let mut fn_locals = BTreeMap::new();
        for p in &fd.params {
            fn_locals.insert(p.name.clone(), p.ty.clone());
        }
        let body = emit_java_expr(&fd.body, Some(&fd.ret), ir, &empty_state_fields, &fn_locals, "");
        let _ = writeln!(
            out,
            "    public static {} {}({}) {{",
            java_type(&fd.ret),
            java_field_name(&fd.name),
            params.join(", ")
        );
        let _ = writeln!(out, "        return {body};");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out);
    }

    // State class
    let _ = writeln!(out, "    public static final class {} {{", ir.state_name);
    for f in &ir.fields {
        let _ = writeln!(out, "        public {} {};", java_type(&f.ty), java_field_name(&f.name));
    }
    let state_ctor_params: Vec<String> = ir
        .fields
        .iter()
        .map(|f| format!("{} {}", java_type(&f.ty), java_field_name(&f.name)))
        .collect();
    let _ = writeln!(
        out,
        "        public {}({}) {{",
        ir.state_name,
        state_ctor_params.join(", ")
    );
    for f in &ir.fields {
        let jf = java_field_name(&f.name);
        let _ = writeln!(out, "            this.{jf} = {jf};");
    }
    let _ = writeln!(out, "        }}");
    let copy_args: Vec<String> = ir
        .fields
        .iter()
        .map(|f| java_clone_field(&format!("this.{}", java_field_name(&f.name)), &f.ty, ir))
        .collect();
    let _ = writeln!(
        out,
        "        public {} copy() {{ return new {}({}); }}",
        ir.state_name,
        ir.state_name,
        copy_args.join(", ")
    );
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let init_args: Vec<String> = ir
        .fields
        .iter()
        .map(|f| emit_java_expr(&f.init, Some(&f.ty), ir, &state_fields, &empty_locals, ""))
        .collect();
    let _ = writeln!(out, "    public static {} initialState() {{", ir.state_name);
    let _ = writeln!(
        out,
        "        return new {}({});",
        ir.state_name,
        init_args.join(", ")
    );
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    // Invariants
    let _ = writeln!(out, "    public static final class InvariantViolation {{");
    let _ = writeln!(out, "        public final String id;");
    let _ = writeln!(out, "        public final String description;");
    let _ = writeln!(out, "        public InvariantViolation(String id, String description) {{");
    let _ = writeln!(out, "            this.id = id;");
    let _ = writeln!(out, "            this.description = description;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        @Override public String toString() {{ return id + \": \" + description; }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "    public static Optional<InvariantViolation> checkInvariants({} state) {{",
        ir.state_name
    );
    for inv in &ir.invariants {
        let cond = emit_java_expr(
            &inv.expr,
            Some(&TypeExpr::Bool),
            ir,
            &state_fields,
            &empty_locals,
            "state.",
        );
        let _ = writeln!(out, "        if (!({cond})) {{");
        let _ = writeln!(
            out,
            "            return Optional.of(new InvariantViolation({:?}, {:?}));",
            inv.id, inv.description
        );
        let _ = writeln!(out, "        }}");
    }
    let _ = writeln!(out, "        return Optional.empty();");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    // Effect & EffectKind
    let eff_kinds: Vec<String> = ir
        .effects
        .values()
        .map(|e| to_pascal_case(&e.name))
        .collect();
    let _ = writeln!(
        out,
        "    public enum EffectKind {{ {} }}",
        if eff_kinds.is_empty() {
            "None".to_string()
        } else {
            eff_kinds.join(", ")
        }
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "    public static final class Effect {{");
    let _ = writeln!(out, "        public final EffectKind kind;");
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        for p in &eff.params {
            let _ = writeln!(
                out,
                "        public {} {}{};",
                java_type(&p.ty),
                to_camel_case(&vname),
                to_pascal_case(&p.name)
            );
        }
    }
    let _ = writeln!(out, "        public Effect(EffectKind kind) {{ this.kind = kind; }}");
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        let params: Vec<String> = eff
            .params
            .iter()
            .map(|p| format!("{} {}", java_type(&p.ty), java_ident(&p.name)))
            .collect();
        let _ = writeln!(
            out,
            "        public static Effect {}({}) {{",
            to_camel_case(&vname),
            params.join(", ")
        );
        let _ = writeln!(out, "            Effect e = new Effect(EffectKind.{vname});");
        for p in &eff.params {
            let _ = writeln!(
                out,
                "            e.{}{} = {};",
                to_camel_case(&vname),
                to_pascal_case(&p.name),
                java_ident(&p.name)
            );
        }
        let _ = writeln!(out, "            return e;");
        let _ = writeln!(out, "        }}");
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    // EffectOutcome & EffectOutcomeKind
    let mut outcome_kinds: Vec<String> = Vec::new();
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        outcome_kinds.push(format!("{vname}Ok"));
        if eff.rejects.is_some() {
            outcome_kinds.push(format!("{vname}Rejected"));
        }
    }
    outcome_kinds.push("Rejected".to_string());
    outcome_kinds.push("Ambiguous".to_string());
    let _ = writeln!(
        out,
        "    public enum EffectOutcomeKind {{ {} }}",
        outcome_kinds.join(", ")
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "    public static final class EffectOutcome {{");
    let _ = writeln!(out, "        public final EffectOutcomeKind kind;");
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        if eff.ret != TypeExpr::Unit {
            let _ = writeln!(
                out,
                "        public {} {}Value;",
                java_type(&eff.ret),
                to_camel_case(&vname)
            );
        }
        if let Some(ref rej_ty) = eff.rejects {
            let _ = writeln!(
                out,
                "        public {} {}RejectCode;",
                java_type(rej_ty),
                to_camel_case(&vname)
            );
        }
    }
    let _ = writeln!(out, "        public EffectOutcome(EffectOutcomeKind kind) {{ this.kind = kind; }}");
    let _ = writeln!(out, "        public static EffectOutcome rejected() {{ return new EffectOutcome(EffectOutcomeKind.Rejected); }}");
    let _ = writeln!(out, "        public static EffectOutcome ambiguous() {{ return new EffectOutcome(EffectOutcomeKind.Ambiguous); }}");
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        let cname = to_camel_case(&vname);
        if eff.ret == TypeExpr::Unit {
            let _ = writeln!(
                out,
                "        public static EffectOutcome {cname}Ok() {{ return new EffectOutcome(EffectOutcomeKind.{vname}Ok); }}"
            );
        } else {
            let _ = writeln!(
                out,
                "        public static EffectOutcome {cname}Ok({} value) {{ EffectOutcome o = new EffectOutcome(EffectOutcomeKind.{vname}Ok); o.{cname}Value = value; return o; }}",
                java_type(&eff.ret)
            );
        }
        if let Some(ref rej_ty) = eff.rejects {
            let _ = writeln!(
                out,
                "        public static EffectOutcome {cname}Rejected({} code) {{ EffectOutcome o = new EffectOutcome(EffectOutcomeKind.{vname}Rejected); o.{cname}RejectCode = code; return o; }}",
                java_type(rej_ty)
            );
        }
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    // CheckpointFrame
    let _ = writeln!(out, "    public static final class CheckpointFrame {{");
    let _ = writeln!(out, "        public final String step;");
    if has_q {
        let _ = writeln!(out, "        public long quorumOkMask;");
        let _ = writeln!(out, "        public long quorumRejMask;");
        let _ = writeln!(out, "        public long quorumAmbMask;");
    }
    for (_, cp) in ir.all_checkpoints() {
        let cp_c = to_camel_case(&cp.label);
        for (lname, lty) in &cp.live_locals {
            let _ = writeln!(
                out,
                "        public {} {}{};",
                java_type(lty),
                cp_c,
                to_pascal_case(lname)
            );
        }
    }
    let _ = writeln!(out, "        public CheckpointFrame(String step) {{ this.step = step; }}");
    let _ = writeln!(out, "        public CheckpointFrame copy() {{");
    let _ = writeln!(out, "            CheckpointFrame c = new CheckpointFrame(this.step);");
    if has_q {
        let _ = writeln!(out, "            c.quorumOkMask = this.quorumOkMask;");
        let _ = writeln!(out, "            c.quorumRejMask = this.quorumRejMask;");
        let _ = writeln!(out, "            c.quorumAmbMask = this.quorumAmbMask;");
    }
    for (_, cp) in ir.all_checkpoints() {
        let cp_c = to_camel_case(&cp.label);
        for (lname, lty) in &cp.live_locals {
            let fname = format!("{cp_c}{}", to_pascal_case(lname));
            let _ = writeln!(
                out,
                "            c.{fname} = {};",
                java_clone_field(&format!("this.{fname}"), lty, ir)
            );
        }
    }
    let _ = writeln!(out, "            return c;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    if has_q {
        let _ = writeln!(out, "    public static boolean isQuorumFrame(CheckpointFrame f) {{");
        let _ = writeln!(out, "        if (f == null) return false;");
        let _ = writeln!(out, "        switch (f.step) {{");
        for (_, cp) in ir.all_checkpoints() {
            if cp.quorum.is_some() {
                let tag = format!("v{}_{}", ir.version, cp.label);
                let _ = writeln!(out, "            case \"{tag}\": return true;");
            }
        }
        let _ = writeln!(out, "            default: return false;");
        let _ = writeln!(out, "        }}");
        let _ = writeln!(out, "    }}");
        let _ = writeln!(out);
    }

    // Input & InputKind
    let mut input_kinds: Vec<String> = Vec::new();
    for flow in &ir.flows {
        input_kinds.push(format!("Start{}", to_pascal_case(&flow.name)));
    }
    input_kinds.push("Resume".to_string());
    if has_q {
        input_kinds.push("ResumeBranch".to_string());
    }
    for sig in &interrupts {
        input_kinds.push(format!("Interrupt{}", to_pascal_case(sig)));
    }
    let _ = writeln!(
        out,
        "    public enum InputKind {{ {} }}",
        input_kinds.join(", ")
    );
    let _ = writeln!(out);

    let _ = writeln!(out, "    public static final class Input {{");
    let _ = writeln!(out, "        public final InputKind kind;");
    for flow in &ir.flows {
        let vname = format!("start{}", to_pascal_case(&flow.name));
        for p in &flow.params {
            let _ = writeln!(
                out,
                "        public {} {}{};",
                java_type(&p.ty),
                vname,
                to_pascal_case(&p.name)
            );
        }
    }
    let _ = writeln!(out, "        public EffectOutcome outcome;");
    if has_q {
        let _ = writeln!(out, "        public int branch;");
    }
    let _ = writeln!(out, "        public Input(InputKind kind) {{ this.kind = kind; }}");
    for flow in &ir.flows {
        let vname = format!("Start{}", to_pascal_case(&flow.name));
        let cname = format!("start{}", to_pascal_case(&flow.name));
        let params: Vec<String> = flow
            .params
            .iter()
            .map(|p| format!("{} {}", java_type(&p.ty), java_ident(&p.name)))
            .collect();
        let _ = writeln!(
            out,
            "        public static Input {cname}({}) {{",
            params.join(", ")
        );
        let _ = writeln!(out, "            Input in = new Input(InputKind.{vname});");
        for p in &flow.params {
            let _ = writeln!(
                out,
                "            in.{cname}{} = {};",
                to_pascal_case(&p.name),
                java_ident(&p.name)
            );
        }
        let _ = writeln!(out, "            return in;");
        let _ = writeln!(out, "        }}");
    }
    let _ = writeln!(
        out,
        "        public static Input resume(EffectOutcome outcome) {{ Input in = new Input(InputKind.Resume); in.outcome = outcome; return in; }}"
    );
    if has_q {
        let _ = writeln!(
            out,
            "        public static Input resumeBranch(int branch, EffectOutcome outcome) {{ Input in = new Input(InputKind.ResumeBranch); in.branch = branch; in.outcome = outcome; return in; }}"
        );
    }
    for sig in &interrupts {
        let ivar = format!("Interrupt{}", to_pascal_case(sig));
        let cname = format!("interrupt{}", to_pascal_case(sig));
        let _ = writeln!(
            out,
            "        public static Input {cname}() {{ return new Input(InputKind.{ivar}); }}"
        );
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    // FinishedResult, StepResult, OnViolation, ViolationEvent, Machine
    let _ = writeln!(out, "    public static final class FinishedResult {{");
    let _ = writeln!(out, "        public final boolean ok;");
    let _ = writeln!(out, "        public final String error;");
    let _ = writeln!(out, "        public FinishedResult(boolean ok, String error) {{ this.ok = ok; this.error = error; }}");
    let _ = writeln!(out, "        public static FinishedResult ok() {{ return new FinishedResult(true, null); }}");
    let _ = writeln!(out, "        public static FinishedResult err(String error) {{ return new FinishedResult(false, error); }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let _ = writeln!(out, "    public static final class StepResult {{");
    let _ = writeln!(out, "        public final List<Effect> effects;");
    let _ = writeln!(out, "        public final Optional<FinishedResult> finished;");
    let _ = writeln!(
        out,
        "        public StepResult(List<Effect> effects, Optional<FinishedResult> finished) {{ this.effects = effects; this.finished = finished; }}"
    );
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let _ = writeln!(out, "    public enum OnViolation {{ LOG, FAIL_FAST }}");
    let _ = writeln!(out);
    let _ = writeln!(out, "    public static final class ViolationEvent {{");
    let _ = writeln!(out, "        public final InvariantViolation violation;");
    let _ = writeln!(out, "        public final {} state;", ir.state_name);
    let _ = writeln!(
        out,
        "        public ViolationEvent(InvariantViolation violation, {} state) {{ this.violation = violation; this.state = state; }}",
        ir.state_name
    );
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let _ = writeln!(out, "    public static final class Machine {{");
    let _ = writeln!(out, "        public {} state;", ir.state_name);
    let _ = writeln!(out, "        public CheckpointFrame activeFrame;");
    let _ = writeln!(
        out,
        "        public Machine() {{ this.state = initialState(); this.activeFrame = null; }}"
    );
    let _ = writeln!(
        out,
        "        private Machine({} state, CheckpointFrame activeFrame) {{ this.state = state; this.activeFrame = activeFrame; }}",
        ir.state_name
    );
    let _ = writeln!(
        out,
        "        public Machine copy() {{ return new Machine(this.state.copy(), this.activeFrame == null ? null : this.activeFrame.copy()); }}"
    );
    let _ = writeln!(
        out,
        "        public Optional<InvariantViolation> checkInvariants() {{ return {class_name}.checkInvariants(this.state); }}"
    );
    let _ = writeln!(out);

    // step()
    let _ = writeln!(out, "        public StepResult step(Input input) {{");
    let _ = writeln!(out, "            {} state = this.state.copy();", ir.state_name);
    let _ = writeln!(
        out,
        "            CheckpointFrame activeFrame = this.activeFrame == null ? null : this.activeFrame.copy();"
    );
    let _ = writeln!(out, "            List<Effect> effects = new ArrayList<>();");
    let _ = writeln!(out, "            FinishedResult finished = null;");
    let _ = writeln!(out, "            switch (input.kind) {{");

    for flow in &ir.flows {
        let vname = format!("Start{}", to_pascal_case(&flow.name));
        let cname = format!("start{}", to_pascal_case(&flow.name));
        let mut locals = BTreeMap::new();
        let _ = writeln!(out, "                case {vname}: {{");
        let _ = writeln!(
            out,
            "                    if (activeFrame != null) throw new IllegalStateException(\"flow already in progress\");"
        );
        for p in &flow.params {
            locals.insert(p.name.clone(), p.ty.clone());
            let _ = writeln!(
                out,
                "                    {} {} = input.{cname}{};",
                java_type(&p.ty),
                java_ident(&p.name),
                to_pascal_case(&p.name)
            );
        }
        if let Some(req) = &flow.requires {
            let cond = emit_java_expr(
                req,
                Some(&TypeExpr::Bool),
                ir,
                &state_fields,
                &locals,
                "state.",
            );
            let _ = writeln!(
                out,
                "                    if (!({cond})) throw new IllegalStateException(\"precondition not satisfied\");"
            );
        }
        emit_java_actions(&mut out, &flow.start, ir, &state_fields, &mut locals, 20);
        let _ = writeln!(out, "                    break;");
        let _ = writeln!(out, "                }}");
    }

    // Resume
    let _ = writeln!(out, "                case Resume: {{");
    let _ = writeln!(
        out,
        "                    if (activeFrame == null) throw new IllegalStateException(\"no active checkpoint\");"
    );
    let _ = writeln!(out, "                    CheckpointFrame frame = activeFrame;");
    let _ = writeln!(out, "                    activeFrame = null;");
    let mut has_non_q_cp = false;
    let _ = writeln!(out, "                    switch (frame.step) {{");
    for (_, cp) in ir.all_checkpoints() {
        if cp.quorum.is_some() {
            continue;
        }
        has_non_q_cp = true;
        let tag = format!("v{}_{}", ir.version, cp.label);
        let cp_c = to_camel_case(&cp.label);
        let locals: BTreeMap<String, TypeExpr> = cp.live_locals.iter().cloned().collect();
        let _ = writeln!(out, "                        case \"{tag}\": {{");
        for (n, t) in &cp.live_locals {
            let _ = writeln!(
                out,
                "                            {} {} = frame.{cp_c}{};",
                java_type(t),
                java_ident(n),
                to_pascal_case(n)
            );
        }
        let eff = &ir.effects[&cp.effect];
        let eff_pascal = to_pascal_case(&eff.name);
        let eff_camel = to_camel_case(&eff_pascal);
        let _ = writeln!(out, "                            switch (input.outcome.kind) {{");
        let _ = writeln!(out, "                                case {eff_pascal}Ok: {{");
        let mut ok_l = locals.clone();
        if let Some((bname, bty)) = &cp.bind {
            ok_l.insert(bname.clone(), bty.clone());
            let _ = writeln!(
                out,
                "                                    {} {} = input.outcome.{eff_camel}Value;",
                java_type(bty),
                java_ident(bname)
            );
        }
        emit_java_actions(&mut out, &cp.on_ok, ir, &state_fields, &mut ok_l, 36);
        let _ = writeln!(out, "                                    break;");
        let _ = writeln!(out, "                                }}");

        if let Some((err_var, err_ty)) = &cp.rejected_bind {
            let _ = writeln!(out, "                                case {eff_pascal}Rejected: {{");
            let mut rej_l = locals.clone();
            rej_l.insert(err_var.clone(), err_ty.clone());
            let _ = writeln!(
                out,
                "                                    {} {} = input.outcome.{eff_camel}RejectCode;",
                java_type(err_ty),
                java_ident(err_var)
            );
            emit_java_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l, 36);
            let _ = writeln!(out, "                                    break;");
            let _ = writeln!(out, "                                }}");
            let _ = writeln!(out, "                                case Rejected: {{");
            let mut rej_l2 = locals.clone();
            rej_l2.insert(err_var.clone(), err_ty.clone());
            let default_code = match err_ty {
                TypeExpr::Named(en) => ir
                    .enums
                    .get(en)
                    .and_then(|vs| vs.first())
                    .map(|v| format!("{en}.{v}"))
                    .unwrap_or_else(|| "null".to_string()),
                _ => "null".to_string(),
            };
            let _ = writeln!(
                out,
                "                                    {} {} = {default_code};",
                java_type(err_ty),
                java_ident(err_var)
            );
            emit_java_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l2, 36);
            let _ = writeln!(out, "                                    break;");
            let _ = writeln!(out, "                                }}");
        } else {
            if eff.rejects.is_some() {
                let _ = writeln!(out, "                                case {eff_pascal}Rejected:");
            }
            let _ = writeln!(out, "                                case Rejected: {{");
            let mut rej_l = locals.clone();
            emit_java_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l, 36);
            let _ = writeln!(out, "                                    break;");
            let _ = writeln!(out, "                                }}");
        }
        let _ = writeln!(out, "                                case Ambiguous: {{");
        let mut amb_l = locals.clone();
        emit_java_actions(&mut out, &cp.on_ambiguous, ir, &state_fields, &mut amb_l, 36);
        let _ = writeln!(out, "                                    break;");
        let _ = writeln!(out, "                                }}");
        let _ = writeln!(
            out,
            "                                default: throw new IllegalStateException(\"mismatched effect outcome\");"
        );
        let _ = writeln!(out, "                            }}");
        let _ = writeln!(out, "                            break;");
        let _ = writeln!(out, "                        }}");
    }
    let _ = writeln!(
        out,
        "                        default: throw new IllegalStateException(\"mismatched checkpoint frame\");"
    );
    let _ = writeln!(out, "                    }}");
    if has_non_q_cp {
        let _ = writeln!(out, "                    break;");
    }
    let _ = writeln!(out, "                }}");

    // ResumeBranch
    if has_q {
        let _ = writeln!(out, "                case ResumeBranch: {{");
        let _ = writeln!(
            out,
            "                    if (activeFrame == null) throw new IllegalStateException(\"no active quorum checkpoint\");"
        );
        let _ = writeln!(out, "                    CheckpointFrame frame = activeFrame;");
        let _ = writeln!(out, "                    activeFrame = null;");
        let _ = writeln!(out, "                    switch (frame.step) {{");
        for (_, cp) in ir.all_checkpoints() {
            let Some(qspec) = &cp.quorum else { continue };
            let tag = format!("v{}_{}", ir.version, cp.label);
            let cp_c = to_camel_case(&cp.label);
            let locals: BTreeMap<String, TypeExpr> = cp.live_locals.iter().cloned().collect();
            let total = qspec.branches.len();
            let required = qspec.required;
            let _ = writeln!(out, "                        case \"{tag}\": {{");
            for (n, t) in &cp.live_locals {
                let _ = writeln!(
                    out,
                    "                            {} {} = frame.{cp_c}{};",
                    java_type(t),
                    java_ident(n),
                    to_pascal_case(n)
                );
            }
            let _ = writeln!(
                out,
                "                            if (input.branch < 0 || input.branch >= {total}) throw new IllegalStateException(\"quorum branch index out of bounds\");"
            );
            let _ = writeln!(out, "                            long bit = 1L << input.branch;");
            let _ = writeln!(
                out,
                "                            if (((frame.quorumOkMask | frame.quorumRejMask | frame.quorumAmbMask) & bit) != 0L) throw new IllegalStateException(\"duplicate quorum branch outcome\");"
            );
            let _ = writeln!(out, "                            long okMask = frame.quorumOkMask;");
            let _ = writeln!(out, "                            long rejMask = frame.quorumRejMask;");
            let _ = writeln!(out, "                            long ambMask = frame.quorumAmbMask;");
            let _ = writeln!(
                out,
                "                            if (input.outcome.kind == EffectOutcomeKind.Rejected) rejMask |= bit;"
            );
            let _ = writeln!(
                out,
                "                            else if (input.outcome.kind == EffectOutcomeKind.Ambiguous) ambMask |= bit;"
            );
            let _ = writeln!(out, "                            else okMask |= bit;");
            let _ = writeln!(out, "                            int okCnt = Long.bitCount(okMask);");
            let _ = writeln!(
                out,
                "                            int doneCnt = Long.bitCount(okMask | rejMask | ambMask);"
            );
            let _ = writeln!(out, "                            int pendCnt = Math.max(0, {total} - doneCnt);");
            let _ = writeln!(out, "                            if (okCnt >= {required}) {{");
            let mut ok_l = locals.clone();
            emit_java_actions(&mut out, &cp.on_ok, ir, &state_fields, &mut ok_l, 32);
            let _ = writeln!(out, "                            }} else if (okCnt + pendCnt < {required}) {{");
            let _ = writeln!(out, "                                if (ambMask != 0L) {{");
            let mut amb_l = locals.clone();
            emit_java_actions(&mut out, &cp.on_ambiguous, ir, &state_fields, &mut amb_l, 36);
            let _ = writeln!(out, "                                }} else {{");
            let mut rej_l = locals.clone();
            emit_java_actions(&mut out, &cp.on_rejected, ir, &state_fields, &mut rej_l, 36);
            let _ = writeln!(out, "                                }}");
            let _ = writeln!(out, "                            }} else {{");
            let _ = writeln!(out, "                                CheckpointFrame restored = frame.copy();");
            let _ = writeln!(out, "                                restored.quorumOkMask = okMask;");
            let _ = writeln!(out, "                                restored.quorumRejMask = rejMask;");
            let _ = writeln!(out, "                                restored.quorumAmbMask = ambMask;");
            let _ = writeln!(out, "                                activeFrame = restored;");
            let _ = writeln!(out, "                            }}");
            let _ = writeln!(out, "                            break;");
            let _ = writeln!(out, "                        }}");
        }
        let _ = writeln!(
            out,
            "                        default: throw new IllegalStateException(\"mismatched quorum checkpoint\");"
        );
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                    break;");
        let _ = writeln!(out, "                }}");
    }

    // Interrupts
    for sig in &interrupts {
        let ivar = format!("Interrupt{}", to_pascal_case(sig));
        let _ = writeln!(out, "                case {ivar}: {{");
        let _ = writeln!(
            out,
            "                    if (activeFrame == null) throw new IllegalStateException(\"no active checkpoint for interrupt\");"
        );
        let _ = writeln!(out, "                    CheckpointFrame frame = activeFrame;");
        let _ = writeln!(out, "                    activeFrame = null;");
        let _ = writeln!(out, "                    switch (frame.step) {{");
        for (_, cp) in ir.all_checkpoints() {
            if let Some(intr) = cp.interrupts.iter().find(|x| &x.name == sig) {
                let tag = format!("v{}_{}", ir.version, cp.label);
                let cp_c = to_camel_case(&cp.label);
                let mut ilocals: BTreeMap<String, TypeExpr> =
                    cp.live_locals.iter().cloned().collect();
                let _ = writeln!(out, "                        case \"{tag}\": {{");
                for (n, t) in &cp.live_locals {
                    let _ = writeln!(
                        out,
                        "                            {} {} = frame.{cp_c}{};",
                        java_type(t),
                        java_ident(n),
                        to_pascal_case(n)
                    );
                }
                emit_java_actions(&mut out, &intr.actions, ir, &state_fields, &mut ilocals, 28);
                let _ = writeln!(out, "                            break;");
                let _ = writeln!(out, "                        }}");
            }
        }
        let _ = writeln!(
            out,
            "                        default: throw new IllegalStateException(\"interrupt not enabled at current checkpoint\");"
        );
        let _ = writeln!(out, "                    }}");
        let _ = writeln!(out, "                    break;");
        let _ = writeln!(out, "                }}");
    }

    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            this.state = state;");
    let _ = writeln!(out, "            this.activeFrame = activeFrame;");
    let _ = writeln!(
        out,
        "            return new StepResult(effects, Optional.ofNullable(finished));"
    );
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out);

    // Online RV Monitor: observe()
    let _ = writeln!(
        out,
        "        public StepResult observe(Input input, OnViolation policy, Consumer<ViolationEvent> onViolation) {{"
    );
    let _ = writeln!(out, "            StepResult res = step(input);");
    let _ = writeln!(out, "            Optional<InvariantViolation> viol = checkInvariants();");
    let _ = writeln!(out, "            if (viol.isPresent()) {{");
    let _ = writeln!(
        out,
        "                if (onViolation != null) onViolation.accept(new ViolationEvent(viol.get(), this.state.copy()));"
    );
    let _ = writeln!(
        out,
        "                if (policy == OnViolation.FAIL_FAST) throw new IllegalStateException(\"invariant violation: \" + viol.get());"
    );
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "            return res;");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    // Port interface + InMemoryPort + driveWithPort
    let port_name = format!("{}Port", ir.state_name);
    let _ = writeln!(out, "    public interface {port_name} {{");
    let _ = writeln!(
        out,
        "        EffectOutcome execute(Effect eff, {} state);",
        ir.state_name
    );
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let _ = writeln!(out, "    public static final class InMemoryPort implements {port_name} {{");
    let _ = writeln!(out, "        public int executedCount = 0;");
    let _ = writeln!(out, "        private final Deque<EffectOutcome> scripted = new ArrayDeque<>();");
    let _ = writeln!(out, "        public InMemoryPort(EffectOutcome... scripted) {{ Collections.addAll(this.scripted, scripted); }}");
    let _ = writeln!(
        out,
        "        @Override public EffectOutcome execute(Effect eff, {} state) {{",
        ir.state_name
    );
    let _ = writeln!(out, "            this.executedCount++;");
    let _ = writeln!(out, "            EffectOutcome outcome = this.scripted.pollFirst();");
    let _ = writeln!(out, "            switch (eff.kind) {{");
    for eff in ir.effects.values() {
        let vname = to_pascal_case(&eff.name);
        let cname = to_camel_case(&vname);
        let _ = writeln!(out, "                case {vname}: {{");
        let _ = writeln!(
            out,
            "                    if (outcome == null) outcome = new EffectOutcome(EffectOutcomeKind.{vname}Ok);"
        );
        if !eff.apply.is_empty() {
            let _ = writeln!(
                out,
                "                    if (outcome.kind == EffectOutcomeKind.{vname}Ok && state != null) {{"
            );
            let mut apply_locals = BTreeMap::new();
            for param in &eff.params {
                apply_locals.insert(param.name.clone(), param.ty.clone());
                let _ = writeln!(
                    out,
                    "                        {} {} = eff.{cname}{};",
                    java_type(&param.ty),
                    java_ident(&param.name),
                    to_pascal_case(&param.name)
                );
            }
            emit_java_apply_stmts(&mut out, &eff.apply, ir, &state_fields, &apply_locals, 24);
            let _ = writeln!(out, "                    }}");
        }
        let _ = writeln!(out, "                    return outcome;");
        let _ = writeln!(out, "                }}");
    }
    let _ = writeln!(
        out,
        "                default: return outcome != null ? outcome : EffectOutcome.rejected();"
    );
    let _ = writeln!(out, "            }}");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "    public static Optional<FinishedResult> driveWithPort(Machine m, Input initial, {port_name} port, int maxSteps) {{"
    );
    let _ = writeln!(out, "        StepResult res = m.step(initial);");
    let _ = writeln!(out, "        for (int s = 0; s < maxSteps; s++) {{");
    let _ = writeln!(
        out,
        "            if (res.finished.isPresent() || res.effects.isEmpty() || m.activeFrame == null) return res.finished;"
    );
    if has_q {
        let _ = writeln!(out, "            if (isQuorumFrame(m.activeFrame)) {{");
        let _ = writeln!(out, "                List<Effect> batch = res.effects;");
        let _ = writeln!(out, "                for (int idx = 0; idx < batch.size(); idx++) {{");
        let _ = writeln!(
            out,
            "                    if (m.activeFrame == null || !isQuorumFrame(m.activeFrame)) break;"
        );
        let _ = writeln!(
            out,
            "                    EffectOutcome outc = port.execute(batch.get(idx), m.state);"
        );
        let _ = writeln!(
            out,
            "                    res = m.step(Input.resumeBranch(idx, outc));"
        );
        let _ = writeln!(out, "                    if (res.finished.isPresent()) return res.finished;");
        let _ = writeln!(out, "                }}");
        let _ = writeln!(out, "                continue;");
        let _ = writeln!(out, "            }}");
    }
    let _ = writeln!(
        out,
        "            EffectOutcome outc = port.execute(res.effects.get(0), m.state);"
    );
    let _ = writeln!(out, "            res = m.step(Input.resume(outc));");
    let _ = writeln!(out, "        }}");
    let _ = writeln!(out, "        return res.finished;");
    let _ = writeln!(out, "    }}");

    let _ = writeln!(out, "}}");
    out
}

fn java_clone_field(expr: &str, ty: &TypeExpr, ir: &IrModule) -> String {
    match ty {
        TypeExpr::Set(_) => format!("new LinkedHashSet<>({expr})"),
        TypeExpr::Map(_, _) => format!("new LinkedHashMap<>({expr})"),
        TypeExpr::Named(n) if ir.structs.contains_key(n) => format!("{expr}.copy()"),
        _ => expr.to_string(),
    }
}

fn emit_java_apply_stmts(
    out: &mut String,
    stmts: &[Stmt],
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &BTreeMap<String, TypeExpr>,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    for stmt in stmts {
        match stmt {
            Stmt::Assign { field, expr, .. } => {
                let target_ty = state_fields.get(field);
                let code = emit_java_expr(expr, target_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{} = {code};", java_field_name(field));
            }
            Stmt::SetInsert { field, expr, .. } => {
                let elem_ty = match state_fields.get(field) {
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let code = emit_java_expr(expr, elem_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{}.add({code});", java_field_name(field));
            }
            Stmt::MapInsert {
                field, key, value, ..
            } => {
                let (k_ty, v_ty) = match state_fields.get(field) {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let kcode = emit_java_expr(key, k_ty, ir, state_fields, locals, "state.");
                let vcode = emit_java_expr(value, v_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(
                    out,
                    "{pad}state.{}.put({kcode}, {vcode});",
                    java_field_name(field)
                );
            }
            Stmt::SetRemove { field, expr, .. } => {
                let arg_ty = match state_fields.get(field) {
                    Some(TypeExpr::Map(k, _)) => Some(k.as_ref()),
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let code = emit_java_expr(expr, arg_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{}.remove({code});", java_field_name(field));
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let c = emit_java_expr(cond, Some(&TypeExpr::Bool), ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}if ({c}) {{");
                emit_java_apply_stmts(out, then_body, ir, state_fields, locals, indent + 4);
                if else_body.is_empty() {
                    let _ = writeln!(out, "{pad}}}");
                } else {
                    let _ = writeln!(out, "{pad}}} else {{");
                    emit_java_apply_stmts(out, else_body, ir, state_fields, locals, indent + 4);
                    let _ = writeln!(out, "{pad}}}");
                }
            }
            _ => {}
        }
    }
}

fn emit_java_actions(
    out: &mut String,
    actions: &[IrAction],
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &mut BTreeMap<String, TypeExpr>,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    for action in actions {
        match action {
            IrAction::Let { name, expr } => {
                let ty = infer_java_expr_type(expr, ir, state_fields, locals);
                let code = emit_java_expr(expr, Some(&ty), ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}{} {} = {code};", java_type(&ty), java_ident(name));
                locals.insert(name.clone(), ty);
            }
            IrAction::Assign { field, expr } => {
                let target_ty = state_fields.get(field);
                let code = emit_java_expr(expr, target_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{} = {code};", java_field_name(field));
            }
            IrAction::SetInsert { field, expr } => {
                let elem_ty = match state_fields.get(field) {
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let code = emit_java_expr(expr, elem_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{}.add({code});", java_field_name(field));
            }
            IrAction::MapInsert { field, key, value } => {
                let (k_ty, v_ty) = match state_fields.get(field) {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let kcode = emit_java_expr(key, k_ty, ir, state_fields, locals, "state.");
                let vcode = emit_java_expr(value, v_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(
                    out,
                    "{pad}state.{}.put({kcode}, {vcode});",
                    java_field_name(field)
                );
            }
            IrAction::SetRemove { field, expr } => {
                let arg_ty = match state_fields.get(field) {
                    Some(TypeExpr::Map(k, _)) => Some(k.as_ref()),
                    Some(TypeExpr::Set(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                let code = emit_java_expr(expr, arg_ty, ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}state.{}.remove({code});", java_field_name(field));
            }
            IrAction::If {
                cond,
                then_actions,
                else_actions,
            } => {
                let c = emit_java_expr(cond, Some(&TypeExpr::Bool), ir, state_fields, locals, "state.");
                let _ = writeln!(out, "{pad}if ({c}) {{");
                let mut tl = locals.clone();
                emit_java_actions(out, then_actions, ir, state_fields, &mut tl, indent + 4);
                if else_actions.is_empty() {
                    let _ = writeln!(out, "{pad}}}");
                } else {
                    let _ = writeln!(out, "{pad}}} else {{");
                    let mut el = locals.clone();
                    emit_java_actions(out, else_actions, ir, state_fields, &mut el, indent + 4);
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
                let cname = to_camel_case(&vname);
                let arg_codes: Vec<String> = eff
                    .params
                    .iter()
                    .zip(args.iter())
                    .map(|(p, a)| emit_java_expr(a, Some(&p.ty), ir, state_fields, locals, "state."))
                    .collect();
                let _ = writeln!(
                    out,
                    "{pad}effects.add(Effect.{cname}({}));",
                    arg_codes.join(", ")
                );
                let tag = format!("v{}_{}", ir.version, checkpoint);
                let cp_c = to_camel_case(checkpoint);
                let _ = writeln!(
                    out,
                    "{pad}CheckpointFrame nextFrame = new CheckpointFrame(\"{tag}\");"
                );
                for n in captured_locals {
                    let _ = writeln!(
                        out,
                        "{pad}nextFrame.{cp_c}{} = {};",
                        to_pascal_case(n),
                        java_ident(n)
                    );
                }
                let _ = writeln!(out, "{pad}activeFrame = nextFrame;");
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
                    let cname = to_camel_case(&vname);
                    let arg_codes: Vec<String> = eff
                        .params
                        .iter()
                        .zip(b.args.iter())
                        .map(|(p, a)| {
                            emit_java_expr(a, Some(&p.ty), ir, state_fields, locals, "state.")
                        })
                        .collect();
                    let _ = writeln!(
                        out,
                        "{pad}effects.add(Effect.{cname}({}));",
                        arg_codes.join(", ")
                    );
                }
                let tag = format!("v{}_{}", ir.version, checkpoint);
                let cp_c = to_camel_case(checkpoint);
                let _ = writeln!(
                    out,
                    "{pad}CheckpointFrame nextFrame = new CheckpointFrame(\"{tag}\");"
                );
                for n in captured_locals {
                    let _ = writeln!(
                        out,
                        "{pad}nextFrame.{cp_c}{} = {};",
                        to_pascal_case(n),
                        java_ident(n)
                    );
                }
                let _ = writeln!(out, "{pad}activeFrame = nextFrame;");
            }
            IrAction::ReturnOk(_) => {
                let _ = writeln!(out, "{pad}finished = FinishedResult.ok();");
            }
            IrAction::ReturnErr(msg) => {
                let _ = writeln!(out, "{pad}finished = FinishedResult.err({msg:?});");
            }
        }
    }
}

fn emit_java_expr(
    expr: &Expr,
    expected_ty: Option<&TypeExpr>,
    ir: &IrModule,
    state_fields: &BTreeMap<String, TypeExpr>,
    locals: &BTreeMap<String, TypeExpr>,
    state_prefix: &str,
) -> String {
    match expr {
        Expr::Bool(b) => b.to_string(),
        Expr::U64(n) => format!("{n}L"),
        Expr::Str(s) => format!("{s:?}"),
        Expr::Unit => "null".to_string(),
        Expr::None => "Optional.empty()".to_string(),
        Expr::Some(inner) => {
            let inner_expected = match expected_ty {
                Some(TypeExpr::Option(t)) => Some(t.as_ref()),
                _ => None,
            };
            format!(
                "Optional.of({})",
                emit_java_expr(inner, inner_expected, ir, state_fields, locals, state_prefix)
            )
        }
        Expr::Secret(inner) => {
            let inner_expected = match expected_ty {
                Some(TypeExpr::Secret(t)) => Some(t.as_ref()),
                _ => None,
            };
            format!(
                "Secret.of({})",
                emit_java_expr(inner, inner_expected, ir, state_fields, locals, state_prefix)
            )
        }
        Expr::Opaque(opt) => {
            let tname = opt
                .as_deref()
                .or(match expected_ty {
                    Some(TypeExpr::Named(n)) => Some(n.as_str()),
                    _ => None,
                })
                .unwrap_or("Object");
            if ir.opaques.contains(tname) {
                format!("{tname}.empty()")
            } else {
                "null".to_string()
            }
        }
        Expr::SetLit(elems) => {
            if let Some(TypeExpr::Map(_, _)) = expected_ty
                && elems.is_empty()
            {
                return "new LinkedHashMap<>()".to_string();
            }
            if elems.is_empty() {
                "new LinkedHashSet<>()".to_string()
            } else {
                let elem_ty = match expected_ty {
                    Some(TypeExpr::Set(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let items: Vec<String> = elems
                    .iter()
                    .map(|e| emit_java_expr(e, elem_ty, ir, state_fields, locals, state_prefix))
                    .collect();
                format!("ilvmSetOf({})", items.join(", "))
            }
        }
        Expr::MapLit(entries) => {
            if entries.is_empty() {
                "new LinkedHashMap<>()".to_string()
            } else {
                let (k_ty, v_ty) = match expected_ty {
                    Some(TypeExpr::Map(k, v)) => (Some(k.as_ref()), Some(v.as_ref())),
                    _ => (None, None),
                };
                let k_box = k_ty
                    .map(java_boxed_type)
                    .unwrap_or_else(|| "Object".to_string());
                let v_box = v_ty
                    .map(java_boxed_type)
                    .unwrap_or_else(|| "Object".to_string());
                let puts: Vec<String> = entries
                    .iter()
                    .map(|(k, v)| {
                        format!(
                            "m.put({}, {});",
                            emit_java_expr(k, k_ty, ir, state_fields, locals, state_prefix),
                            emit_java_expr(v, v_ty, ir, state_fields, locals, state_prefix)
                        )
                    })
                    .collect();
                format!(
                    "((Supplier<LinkedHashMap<{k_box}, {v_box}>>) () -> {{ LinkedHashMap<{k_box}, {v_box}> m = new LinkedHashMap<>(); {} return m; }}).get()",
                    puts.join(" ")
                )
            }
        }
        Expr::StructLit {
            struct_name: name,
            fields,
        } => {
            let ordered_args: Vec<String> = if let Some(sfields) = ir.structs.get(name) {
                sfields
                    .iter()
                    .map(|sf| {
                        fields
                            .iter()
                            .find(|(k, _)| k == &sf.name)
                            .map(|(_, v)| {
                                emit_java_expr(
                                    v,
                                    Some(&sf.ty),
                                    ir,
                                    state_fields,
                                    locals,
                                    state_prefix,
                                )
                            })
                            .unwrap_or_else(|| "null".to_string())
                    })
                    .collect()
            } else {
                fields
                    .iter()
                    .map(|(_, v)| emit_java_expr(v, None, ir, state_fields, locals, state_prefix))
                    .collect()
            };
            format!("new {name}({})", ordered_args.join(", "))
        }
        Expr::FieldAccess { receiver, field } => {
            format!(
                "{}.{}",
                emit_java_expr(receiver, None, ir, state_fields, locals, state_prefix),
                java_field_name(field)
            )
        }
        Expr::FnCall { name, args } => {
            let fdecl = ir.functions.get(name);
            let items: Vec<String> = args
                .iter()
                .enumerate()
                .map(|(idx, a)| {
                    let pty = fdecl.and_then(|fd| fd.params.get(idx)).map(|p| &p.ty);
                    emit_java_expr(a, pty, ir, state_fields, locals, state_prefix)
                })
                .collect();
            format!("{}({})", java_field_name(name), items.join(", "))
        }
        Expr::IfExpr {
            cond,
            then_expr,
            else_expr,
        } => {
            let c = emit_java_expr(cond, Some(&TypeExpr::Bool), ir, state_fields, locals, state_prefix);
            let t = emit_java_expr(then_expr, expected_ty, ir, state_fields, locals, state_prefix);
            let e = emit_java_expr(else_expr, expected_ty, ir, state_fields, locals, state_prefix);
            format!("(({c}) ? ({t}) : ({e}))")
        }
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => {
            let qfn = match kind {
                QuantifierKind::ForAll => "allMatch",
                QuantifierKind::Exists => "anyMatch",
            };
            let vident = java_ident(var);
            let mut q_locals = locals.clone();
            match domain {
                QuantifierDomain::EnumType(ename) => {
                    q_locals.insert(var.clone(), TypeExpr::Named(ename.clone()));
                    let b = emit_java_expr(body, Some(&TypeExpr::Bool), ir, state_fields, &q_locals, state_prefix);
                    format!("Arrays.stream({ename}.values()).{qfn}({vident} -> {b})")
                }
                QuantifierDomain::Expr(dom_expr) => {
                    let dom_ty = infer_java_expr_type(dom_expr, ir, state_fields, locals);
                    let dom_code = emit_java_expr(dom_expr, Some(&dom_ty), ir, state_fields, locals, state_prefix);
                    match dom_ty {
                        TypeExpr::Map(k, _) => {
                            q_locals.insert(var.clone(), *k);
                            let b = emit_java_expr(body, Some(&TypeExpr::Bool), ir, state_fields, &q_locals, state_prefix);
                            format!("({dom_code}).keySet().stream().{qfn}({vident} -> {b})")
                        }
                        TypeExpr::Set(elem) => {
                            q_locals.insert(var.clone(), *elem);
                            let b = emit_java_expr(body, Some(&TypeExpr::Bool), ir, state_fields, &q_locals, state_prefix);
                            format!("({dom_code}).stream().{qfn}({vident} -> {b})")
                        }
                        _ => {
                            q_locals.insert(var.clone(), TypeExpr::String);
                            let b = emit_java_expr(body, Some(&TypeExpr::Bool), ir, state_fields, &q_locals, state_prefix);
                            format!("({dom_code}).stream().{qfn}({vident} -> {b})")
                        }
                    }
                }
            }
        }
        Expr::Ident(name) => {
            if locals.contains_key(name) {
                java_ident(name)
            } else if state_fields.contains_key(name) {
                format!("{state_prefix}{}", java_field_name(name))
            } else if let Some(TypeExpr::Named(en)) = expected_ty
                && ir.enums.get(en).is_some_and(|vs| vs.iter().any(|v| v == name))
            {
                format!("{en}.{name}")
            } else if let Some(en) = find_enum_for_variant(ir, name) {
                format!("{en}.{name}")
            } else {
                java_ident(name)
            }
        }
        Expr::EnumVariant { enum_name, variant } => format!("{enum_name}.{variant}"),
        Expr::Unary {
            op: UnaryOp::Not,
            expr,
        } => format!(
            "!({})",
            emit_java_expr(expr, Some(&TypeExpr::Bool), ir, state_fields, locals, state_prefix)
        ),
        Expr::Binary { op, left, right } => {
            let l_ty = infer_java_expr_type(left, ir, state_fields, locals);
            let r_ty = infer_java_expr_type(right, ir, state_fields, locals);
            let l_exp = if matches!(op, BinOp::Eq | BinOp::Ne) {
                Some(&r_ty)
            } else {
                None
            };
            let l = emit_java_expr(left, l_exp, ir, state_fields, locals, state_prefix);
            let r = emit_java_expr(right, Some(&l_ty), ir, state_fields, locals, state_prefix);
            match op {
                BinOp::Implies => format!("(!({l}) || ({r}))"),
                BinOp::And => format!("({l} && {r})"),
                BinOp::Or => format!("({l} || {r})"),
                BinOp::Eq => format!("Objects.equals({l}, {r})"),
                BinOp::Ne => format!("!Objects.equals({l}, {r})"),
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
            let r_ty = infer_java_expr_type(receiver, ir, state_fields, locals);
            let r = emit_java_expr(receiver, Some(&r_ty), ir, state_fields, locals, state_prefix);
            match method.as_str() {
                "len" => format!("((long) ({r}).size())"),
                "contains" => {
                    let elem_ty = match &r_ty {
                        TypeExpr::Set(t) => Some(t.as_ref()),
                        _ => None,
                    };
                    let a = emit_java_expr(&args[0], elem_ty, ir, state_fields, locals, state_prefix);
                    format!("({r}).contains({a})")
                }
                "contains_key" => {
                    let k_ty = match &r_ty {
                        TypeExpr::Map(k, _) => Some(k.as_ref()),
                        _ => None,
                    };
                    let a = emit_java_expr(&args[0], k_ty, ir, state_fields, locals, state_prefix);
                    format!("({r}).containsKey({a})")
                }
                "get" => {
                    let k_ty = match &r_ty {
                        TypeExpr::Map(k, _) => Some(k.as_ref()),
                        _ => None,
                    };
                    let a = emit_java_expr(&args[0], k_ty, ir, state_fields, locals, state_prefix);
                    format!("Optional.ofNullable(({r}).get({a}))")
                }
                other => format!("({r}).{}()", java_field_name(other)),
            }
        }
    }
}
