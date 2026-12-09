use std::collections::{BTreeMap, BTreeSet};

use rustpython_parser::ast::{self as py, Expr as PyExpr, Ranged, Stmt as PyStmt};
use rustpython_parser::{Mode, parse as py_parse};

use crate::model::{Language, TypeStateMatrix};
use crate::workspace::{normalize_rel_path, py_file_stem, resolve_py_import_file};
use super::annotations::*;
use super::assertions::*;
use super::ir_render::*;
use super::util::*;
use super::{
    AbsCond, AbsStmt, ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm,
    ExtractedInvariant, ExtractedLiveness, ExtractedParam, MAX_CHECKPOINTS_PER_FLOW,
    MAX_FLOWS_PER_TYPE, MAX_INLINED_STMTS,
};

// ---------------------------------------------------------------------------
// Python AST -> Abstract FSM Extractor (`rustpython-parser`)
// ---------------------------------------------------------------------------

pub(super) fn extract_py_fsm(
    all_files: &[(&str, &str)],
    matrix: &TypeStateMatrix,
    v06_enabled: bool,
    sync_fsm_enabled: bool,
) -> Result<ExtractedFsm, String> {
    let target_norm = normalize_rel_path(&matrix.file);
    let (_, src) = all_files
        .iter()
        .copied()
        .find(|(p, _)| normalize_rel_path(p) == target_norm)
        .ok_or_else(|| format!("source file `{}` not found", matrix.file))?;

    let suite = py_parse(src, Mode::Module, &matrix.file)
        .map_err(|e| format!("failed to parse Python `{}`: {e}", matrix.file))?;
    let py::Mod::Module(module) = suite else {
        return Err("expected Python module".to_string());
    };

    let sync_analysis_opt = if sync_fsm_enabled {
        module.body.iter().find_map(|st| {
            if let PyStmt::ClassDef(cls) = st
                && cls.name.as_str() == matrix.type_name
            {
                Some(crate::protocol_fsm::analyze_py_class_protocol(
                    cls,
                    &matrix.file,
                    src,
                ))
            } else {
                None
            }
        })
    } else {
        None
    };
    let has_sync_fsm = sync_analysis_opt
        .as_ref()
        .is_some_and(|a| a.has_any_closable_chan_or_lock_ops());

    let empty_enums = BTreeMap::new();
    let mut fields = build_extracted_fields(&matrix.state_fields, &empty_enums, &[]);
    if fields.is_empty() && !has_sync_fsm {
        return Err(format!(
            "Python class `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    let mut field_map: BTreeMap<String, ExtractedField> = fields
        .iter()
        .map(|f| (f.source_name.clone(), f.clone()))
        .collect();

    let matrix_methods: BTreeMap<&str, &crate::model::MethodFieldSummary> = matrix
        .methods
        .iter()
        .map(|m| (m.method_name.as_str(), m))
        .collect();

    let mut stem_to_idx: BTreeMap<String, usize> = BTreeMap::new();
    for (idx, &(p, _)) in all_files.iter().enumerate() {
        let stem = py_file_stem(p);
        if !stem.is_empty() {
            stem_to_idx.insert(stem, idx);
        }
    }

    // Collect `from ... import ...` mappings for 1-hop superclass cleanup propagation
    let mut py_imports: BTreeMap<String, usize> = BTreeMap::new();
    for st in &module.body {
        if let PyStmt::ImportFrom(imp) = st {
            let level = imp.level.map(|l| l.to_usize()).unwrap_or(0);
            let mod_name = imp.module.as_ref().map(|m| m.as_str());
            if let Some(target_idx) =
                resolve_py_import_file(&target_norm, level, mod_name, &stem_to_idx)
            {
                for alias in &imp.names {
                    let local = alias
                        .asname
                        .as_ref()
                        .unwrap_or(&alias.name)
                        .as_str()
                        .to_string();
                    py_imports.insert(local, target_idx);
                }
            }
        }
    }

    let mut flows = Vec::new();
    let mut has_teardown = false;
    let mut init_overrides = BTreeMap::new();
    let mut used_flow_names = BTreeSet::new();

    for st in &module.body {
        let PyStmt::ClassDef(cls) = st else {
            continue;
        };
        if cls.name.as_str() != matrix.type_name {
            continue;
        }

        // Merge direct `__init__` boolean fields (e.g. `self._closed = False` read via `@property`)
        // so Python has parity with Rust/TS; unused synthetic fields are pruned after lowering.
        let mut synthetic_py_fields: BTreeSet<String> = BTreeSet::new();
        let mut used_py_ilvm: BTreeSet<String> =
            fields.iter().map(|f| f.ilvm_name.clone()).collect();
        for item in &cls.body {
            if let PyStmt::FunctionDef(f) = item
                && matches!(f.name.as_str(), "__init__" | "__post_init__")
            {
                for bs in &f.body {
                    let (target_opt, val_opt) = match bs {
                        PyStmt::Assign(a) if a.targets.len() == 1 => {
                            (py_expr_self_attr(&a.targets[0]), Some(&*a.value))
                        }
                        PyStmt::AnnAssign(a) => {
                            (py_expr_self_attr(&a.target), a.value.as_deref())
                        }
                        _ => (None, None),
                    };
                    if let (Some(fname), Some(PyExpr::Constant(c))) = (target_opt, val_opt)
                        && let py::Constant::Bool(b) = c.value
                        && !field_map.contains_key(&fname)
                    {
                        let mut ilvm_name = sanitize_lower_ident(&fname, "f");
                        let base = ilvm_name.clone();
                        let mut k = 2usize;
                        while !used_py_ilvm.insert(ilvm_name.clone()) {
                            ilvm_name = format!("{base}_{k}");
                            k += 1;
                        }
                        let ef = ExtractedField {
                            source_name: fname.clone(),
                            ilvm_name: ilvm_name.clone(),
                            domain: ExtractedFieldDomain::Bool,
                            init_expr: if b { "true" } else { "false" }.to_string(),
                            is_resource: false,
                            is_atomic_bool: false,
                            guarded_by: None,
                        };
                        synthetic_py_fields.insert(ilvm_name);
                        fields.push(ef.clone());
                        field_map.insert(fname, ef);
                    }
                }
            }
        }

        let super_clears = collect_py_super_clears(cls, &py_imports, all_files, &field_map);
        let mut py_ctor_params: Vec<ExtractedParam> = Vec::new();

        // Collect `@property` single-return getters (e.g. `aiohttp::ClientSession.closed`)
        let mut py_properties: BTreeMap<String, &PyExpr> = BTreeMap::new();
        for item in &cls.body {
            if let PyStmt::FunctionDef(f) = item
                && py_has_property_decorator(&f.decorator_list)
                && let Some(PyStmt::Return(ret)) = f.body.last()
                && let Some(val) = ret.value.as_deref()
            {
                py_properties.insert(f.name.to_string(), val);
            }
        }

        // Scan which single-underscore `_helper` methods are called internally via `self._helper(...)`
        let mut called_internal_helpers: BTreeSet<String> = BTreeSet::new();
        for item in &cls.body {
            let (mname, body) = match item {
                PyStmt::FunctionDef(f) => (f.name.as_str(), &f.body),
                PyStmt::AsyncFunctionDef(f) => (f.name.as_str(), &f.body),
                _ => continue,
            };
            if matches!(mname, "__init__" | "__post_init__") {
                continue;
            }
            collect_py_called_self_methods(body, mname, &mut called_internal_helpers);
        }

        // Pre-lower private `_helper` methods (2 passes for 2-hop chains) for inlining into public callers
        let mut py_helpers: BTreeMap<String, Vec<AbsStmt>> = BTreeMap::new();
        for _pass in 0..2 {
            let snapshot = py_helpers.clone();
            let env = PyLowerEnv {
                src,
                field_map: &field_map,
                super_clears: &super_clears,
                properties: &py_properties,
                helpers: &snapshot,
                v06_enabled,
            };
            for item in &cls.body {
                let (mname, body, is_prop) = match item {
                    PyStmt::FunctionDef(f) => (
                        f.name.to_string(),
                        &f.body,
                        py_has_property_decorator(&f.decorator_list),
                    ),
                    PyStmt::AsyncFunctionDef(f) => (f.name.to_string(), &f.body, false),
                    _ => continue,
                };
                let is_private_helper = mname.starts_with('_') && !mname.starts_with("__");
                let is_teardown_delegate = matrix_methods
                    .get(mname.as_str())
                    .is_some_and(|m| m.is_teardown);
                if is_prop || (!is_private_helper && !is_teardown_delegate) {
                    continue;
                }
                let mut binder = ExtCondBinder::new();
                let mut cp_count = 0usize;
                let mut abs_body = Vec::new();
                let mut ctx = PyTryCtx::default();
                lower_py_stmts(
                    body,
                    &env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp_count,
                    &mut abs_body,
                );
                let abs_body = prune_noop_stmts(abs_body);
                if has_effect_or_assign(&abs_body) {
                    py_helpers.insert(mname, abs_body);
                }
            }
        }

        let py_env = PyLowerEnv {
            src,
            field_map: &field_map,
            super_clears: &super_clears,
            properties: &py_properties,
            helpers: &py_helpers,
            v06_enabled,
        };

        for item in &cls.body {
            let (mname, is_async, args, body, range_start, is_prop) = match item {
                PyStmt::FunctionDef(f) => (
                    f.name.to_string(),
                    false,
                    f.args.as_ref(),
                    &f.body,
                    f.range.start().to_usize(),
                    py_has_property_decorator(&f.decorator_list),
                ),
                PyStmt::AsyncFunctionDef(f) => (
                    f.name.to_string(),
                    true,
                    f.args.as_ref(),
                    &f.body,
                    f.range.start().to_usize(),
                    false,
                ),
                _ => continue,
            };

            if is_prop {
                continue;
            }
            if matches!(mname.as_str(), "__init__" | "__post_init__") {
                if mname == "__init__" {
                    py_ctor_params = extract_py_params(args, src);
                }
                for bs in body {
                    extract_py_ctor_init(bs, &field_map, &mut init_overrides);
                }
                continue;
            }
            // If a private `_helper` is called internally by another method in this class, its
            // state effects are already inlined into its callers — do not expose it as a separate
            // standalone public adversary entrypoint.
            if mname.starts_with('_')
                && !mname.starts_with("__")
                && called_internal_helpers.contains(&mname)
            {
                continue;
            }

            let meta = matrix_methods.get(mname.as_str()).copied();
            let mut binder = ExtCondBinder::new();
            let mut cp_count = 0usize;
            let mut abs_body = Vec::new();
            let mut ctx = PyTryCtx::default();
            lower_py_stmts(
                body,
                &py_env,
                Some(&mname),
                &mut ctx,
                &mut binder,
                &mut cp_count,
                &mut abs_body,
            );
            let abs_body = prune_noop_stmts(abs_body);
            let outer_has_effect = has_effect_or_assign(&abs_body);
            if outer_has_effect {
                let is_teardown = meta
                    .map(|m| m.is_teardown)
                    .unwrap_or_else(|| is_structural_teardown_body(&abs_body, &fields));
                let ext_params = retain_used_ext_params(&abs_body, binder.params);
                let params = extract_py_params(args, src);
                if is_teardown {
                    has_teardown = true;
                }
                let base_flow = if is_teardown {
                    format!("teardown_{}", sanitize_lower_ident(&mname, "m"))
                } else {
                    sanitize_lower_ident(&mname, "m")
                };
                let mut ilvm_name = base_flow;
                let mut suffix = 2usize;
                while !used_flow_names.insert(ilvm_name.clone()) {
                    ilvm_name = format!("{}_{suffix}", sanitize_lower_ident(&mname, "m"));
                    suffix += 1;
                }
                flows.push(ExtractedFlow {
                    source_name: mname.clone(),
                    ilvm_name,
                    line: byte_offset_to_line(src, range_start),
                    is_async,
                    is_teardown,
                    is_drop: false,
                    is_mut_self: true,
                    consumes_self: false,
                    consumes_self_terminally: false,
                    returns_result: false,
                    params,
                    ext_params,
                    body: abs_body,
                });
            }

            // v0.6 Returned Closures & Disposal Callbacks (Issue #5):
            // Lower returned nested `def`/`async def`/`lambda` closures mutating `self.*` into
            // reachable non-teardown flows (`<method>_ret`) so disposer bugs are verified by BFS.
            if v06_enabled {
                let ret_closures = collect_py_returned_closures(body);
                let mut seen_ret_bodies: Vec<Vec<AbsStmt>> = Vec::new();
                for (ret_is_async, ret_line_off, ret_stmts, ret_expr) in ret_closures {
                    let mut rbinder = ExtCondBinder::new();
                    let mut rcp = 0usize;
                    let mut rbody = Vec::new();
                    let mut rctx = PyTryCtx::default();
                    if let Some(expr) = ret_expr {
                        lower_py_expr(
                            expr,
                            &py_env,
                            Some(&mname),
                            &mut rctx,
                            &mut rbinder,
                            &mut rcp,
                            &mut rbody,
                        );
                    } else {
                        lower_py_stmts(
                            ret_stmts,
                            &py_env,
                            Some(&mname),
                            &mut rctx,
                            &mut rbinder,
                            &mut rcp,
                            &mut rbody,
                        );
                    }
                    let rbody = prune_noop_stmts(rbody);
                    if !has_effect_or_assign(&rbody) || seen_ret_bodies.contains(&rbody) {
                        continue;
                    }
                    seen_ret_bodies.push(rbody.clone());
                    let rext = retain_used_ext_params(&rbody, rbinder.params);
                    let base_ret = format!("{}_ret", sanitize_lower_ident(&mname, "m"));
                    let mut rilvm = base_ret.clone();
                    let mut rsuf = 2usize;
                    while !used_flow_names.insert(rilvm.clone()) {
                        rilvm = format!("{base_ret}_{rsuf}");
                        rsuf += 1;
                    }
                    flows.push(ExtractedFlow {
                        source_name: format!("{mname}::<closure>"),
                        ilvm_name: rilvm,
                        line: byte_offset_to_line(src, ret_line_off),
                        is_async: ret_is_async,
                        is_teardown: false,
                        is_drop: false,
                        is_mut_self: true,
                        consumes_self: false,
                        consumes_self_terminally: false,
                        returns_result: false,
                        params: Vec::new(),
                        ext_params: rext,
                        body: rbody,
                    });
                }
            }
        }
        let py_default_ok = py_ctor_params.iter().all(|p| p.has_default);
        for fld in &mut fields {
            if let Some(v) = init_overrides.get(&fld.source_name) {
                fld.init_expr = v.clone();
            }
        }
        let mut user_invariants: Vec<ExtractedInvariant> = Vec::new();
        let mut user_liveness: Vec<ExtractedLiveness> = Vec::new();
        let mut used_inv_ids: BTreeSet<String> = BTreeSet::new();
        let mut seen_inv_exprs: BTreeSet<String> = BTreeSet::new();
        let mut inv_seq = 1usize;
        let mut live_seq = 1usize;
        let cls_start = byte_offset_to_line(src, cls.range.start().to_usize());
        let cls_end = byte_offset_to_line(src, cls.range.end().to_usize()).max(cls_start);
        collect_annotation_invariants(
            src,
            &[(cls_start, cls_end)],
            &fields,
            &empty_enums,
            has_teardown,
            false,
            &mut inv_seq,
            &mut live_seq,
            &mut used_inv_ids,
            &mut seen_inv_exprs,
            &mut user_invariants,
            &mut user_liveness,
        )?;
        let mut assert_seq = 1usize;
        let mut py_asserts: Vec<(AbsCond, usize, bool)> = Vec::new();
        collect_py_class_asserts(cls, src, &field_map, &mut py_asserts);
        for (cond, line, in_inv_method) in py_asserts {
            push_mined_assertion_cond(
                &cond,
                line,
                in_inv_method,
                &fields,
                &mut assert_seq,
                &mut used_inv_ids,
                &mut seen_inv_exprs,
                &mut user_invariants,
            );
        }
        let mut py_ref_fields = BTreeSet::new();
        for fl in &flows {
            collect_referenced_fields_stmts(&fl.body, &mut py_ref_fields);
        }
        for inv in &user_invariants {
            collect_ident_tokens(&inv.expr, &mut py_ref_fields);
        }
        for lv in &user_liveness {
            if let Some(trig) = &lv.trigger {
                collect_ident_tokens(trig, &mut py_ref_fields);
            }
            collect_ident_tokens(&lv.goal, &mut py_ref_fields);
        }
        if !synthetic_py_fields.is_empty() {
            fields.retain(|f| {
                !synthetic_py_fields.contains(&f.ilvm_name) || py_ref_fields.contains(&f.ilvm_name)
            });
        }
        flows.truncate(MAX_FLOWS_PER_TYPE);

        let mut fsm = ExtractedFsm {
            file: matrix.file.clone(),
            line: matrix.line,
            language: Language::Python,
            type_name: matrix.type_name.clone(),
            module_name: to_snake_module(&matrix.type_name),
            enums: empty_enums,
            fields,
            has_teardown,
            ctor_name: Some("__init__".to_string()),
            ctor_params: py_ctor_params,
            is_default_constructible: py_default_ok,
            flows,
            user_invariants,
            user_liveness,
            adopted_fields: BTreeSet::new(),
            overwritten_presence_fields: BTreeSet::new(),
            ilvm_source: String::new(),
        };
        if let Some(ref sa) = sync_analysis_opt {
            crate::sync_fsm::inject_sync_into_extracted_fsm(&mut fsm, sa);
        }
        if fsm.fields.is_empty() {
            return Err(format!(
                "Python class `{}` has no extractable finite state fields",
                matrix.type_name
            ));
        }
        return Ok(fsm);
    }

    for fld in &mut fields {
        if let Some(v) = init_overrides.get(&fld.source_name) {
            fld.init_expr = v.clone();
        }
    }
    flows.truncate(MAX_FLOWS_PER_TYPE);

    let mut fsm = ExtractedFsm {
        file: matrix.file.clone(),
        line: matrix.line,
        language: Language::Python,
        type_name: matrix.type_name.clone(),
        module_name: to_snake_module(&matrix.type_name),
        enums: empty_enums,
        fields,
        has_teardown,
        ctor_name: Some("__init__".to_string()),
        ctor_params: Vec::new(),
        is_default_constructible: true,
        flows,
        user_invariants: Vec::new(),
        user_liveness: Vec::new(),
        adopted_fields: BTreeSet::new(),
        overwritten_presence_fields: BTreeSet::new(),
        ilvm_source: String::new(),
    };
    if let Some(ref sa) = sync_analysis_opt {
        crate::sync_fsm::inject_sync_into_extracted_fsm(&mut fsm, sa);
    }
    if fsm.fields.is_empty() {
        return Err(format!(
            "Python class `{}` has no extractable finite state fields",
            matrix.type_name
        ));
    }
    Ok(fsm)
}

pub(super) fn extract_py_params(args: &py::Arguments, src: &str) -> Vec<ExtractedParam> {
    let mut out = Vec::new();
    let mut skipped_self = false;
    for arg in args.posonlyargs.iter().chain(args.args.iter()) {
        let name = arg.def.arg.as_str();
        if !skipped_self && matches!(name, "self" | "cls") {
            skipped_self = true;
            continue;
        }
        let ty = arg
            .def
            .annotation
            .as_ref()
            .and_then(|ann| {
                let r = ann.range();
                src.get(r.start().to_usize()..r.end().to_usize())
            })
            .map(|s| s.trim().to_string())
            .unwrap_or_else(|| "Any".to_string());
        out.push(ExtractedParam {
            name: name.to_string(),
            ty,
            has_default: arg.default.is_some(),
        });
    }
    for arg in &args.kwonlyargs {
        let ty = arg
            .def
            .annotation
            .as_ref()
            .and_then(|ann| {
                let r = ann.range();
                src.get(r.start().to_usize()..r.end().to_usize())
            })
            .map(|s| s.trim().to_string())
            .unwrap_or_else(|| "Any".to_string());
        out.push(ExtractedParam {
            name: arg.def.arg.to_string(),
            ty,
            has_default: arg.default.is_some(),
        });
    }
    out
}

pub(super) fn collect_py_super_clears(
    cls: &py::StmtClassDef,
    py_imports: &BTreeMap<String, usize>,
    all_files: &[(&str, &str)],
    field_map: &BTreeMap<String, ExtractedField>,
) -> BTreeMap<String, Vec<AbsStmt>> {
    let mut out = BTreeMap::new();
    for base in &cls.bases {
        let PyExpr::Name(n) = base else { continue };
        let bname = n.id.as_str();
        let Some(&idx) = py_imports.get(bname) else {
            continue;
        };
        let Some(&(bpath, bsrc)) = all_files.get(idx) else {
            continue;
        };
        let Ok(py::Mod::Module(m)) = py_parse(bsrc, Mode::Module, bpath) else {
            continue;
        };
        for st in &m.body {
            let PyStmt::ClassDef(bc) = st else { continue };
            if bc.name.as_str() != bname {
                continue;
            }
            for item in &bc.body {
                let (mname, body) = match item {
                    PyStmt::FunctionDef(f) => (f.name.to_string(), &f.body),
                    PyStmt::AsyncFunctionDef(f) => (f.name.to_string(), &f.body),
                    _ => continue,
                };
                let mut binder = ExtCondBinder::new();
                let mut cp = 0usize;
                let mut stmts = Vec::new();
                let mut ctx = PyTryCtx::default();
                let empty_super = BTreeMap::new();
                let empty_props = BTreeMap::new();
                let empty_helpers = BTreeMap::new();
                let sup_env = PyLowerEnv {
                    src: bsrc,
                    field_map,
                    super_clears: &empty_super,
                    properties: &empty_props,
                    helpers: &empty_helpers,
                    v06_enabled: false,
                };
                lower_py_stmts(
                    body,
                    &sup_env,
                    Some(&mname),
                    &mut ctx,
                    &mut binder,
                    &mut cp,
                    &mut stmts,
                );
                let assigns: Vec<AbsStmt> = stmts
                    .into_iter()
                    .filter(|s| matches!(s, AbsStmt::Assign { .. }))
                    .collect();
                if !assigns.is_empty() {
                    out.insert(mname, assigns);
                }
            }
        }
    }
    out
}

#[derive(Default)]
pub(super) struct PyTryCtx {
    /// `(catches_cancelled_error, handler_stmts)`
    pub(super) except_stack: Vec<(bool, Vec<AbsStmt>)>,
    pub(super) finally_stack: Vec<Vec<AbsStmt>>,
}

impl PyTryCtx {
    /// Normal Python `Exception` path: runs matching `except` handler + `finally`.
    fn error_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        if let Some((_, h)) = self.except_stack.last() {
            out.extend(h.clone());
        }
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.push(AbsStmt::ReturnErr("raised".to_string()));
        out
    }

    /// Python 3.8+ `asyncio.CancelledError` (`BaseException`) path:
    /// BYPASSES `except Exception:` handlers that don't catch `BaseException`/`CancelledError`!
    fn cancel_cleanup(&self) -> Vec<AbsStmt> {
        let mut out = Vec::new();
        if let Some((catches_cancel, h)) = self.except_stack.last()
            && *catches_cancel
        {
            out.extend(h.clone());
        }
        for f in self.finally_stack.iter().rev() {
            out.extend(f.clone());
        }
        out.push(AbsStmt::ReturnErr("cancelled_error".to_string()));
        out
    }
}

pub(super) fn extract_py_ctor_init(
    stmt: &PyStmt,
    field_map: &BTreeMap<String, ExtractedField>,
    out: &mut BTreeMap<String, String>,
) {
    match stmt {
        PyStmt::Assign(a) => {
            for t in &a.targets {
                if let Some(fname) = py_expr_self_attr(t)
                    && let Some(fld) = field_map.get(&fname)
                    && let Some(v) = py_rhs_for_field(&a.value, fld)
                {
                    out.insert(fname, v);
                }
            }
        }
        PyStmt::AnnAssign(a) => {
            if let Some(val) = &a.value
                && let Some(fname) = py_expr_self_attr(&a.target)
                && let Some(fld) = field_map.get(&fname)
                && let Some(v) = py_rhs_for_field(val, fld)
            {
                out.insert(fname, v);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) struct PyLowerEnv<'a, 'b> {
    pub(super) src: &'a str,
    pub(super) field_map: &'b BTreeMap<String, ExtractedField>,
    pub(super) super_clears: &'b BTreeMap<String, Vec<AbsStmt>>,
    pub(super) properties: &'b BTreeMap<String, &'a PyExpr>,
    pub(super) helpers: &'b BTreeMap<String, Vec<AbsStmt>>,
    pub(super) v06_enabled: bool,
}

pub(super) fn py_has_property_decorator(decorators: &[PyExpr]) -> bool {
    decorators.iter().any(|d| match d {
        PyExpr::Name(n) => matches!(n.id.as_str(), "property" | "cached_property"),
        PyExpr::Attribute(a) => matches!(a.attr.as_str(), "property" | "cached_property"),
        _ => false,
    })
}

pub(super) fn collect_py_called_self_methods(
    stmts: &[PyStmt],
    current_method: &str,
    out: &mut BTreeSet<String>,
) {
    fn walk_expr(expr: &PyExpr, current_method: &str, out: &mut BTreeSet<String>) {
        match expr {
            PyExpr::Call(call) => {
                if let Some(mname) = py_expr_self_attr(&call.func)
                    && mname != current_method
                {
                    out.insert(mname);
                }
                walk_expr(&call.func, current_method, out);
                for arg in &call.args {
                    walk_expr(arg, current_method, out);
                }
                for kw in &call.keywords {
                    walk_expr(&kw.value, current_method, out);
                }
            }
            PyExpr::Await(aw) => walk_expr(&aw.value, current_method, out),
            PyExpr::Attribute(a) => walk_expr(&a.value, current_method, out),
            PyExpr::UnaryOp(u) => walk_expr(&u.operand, current_method, out),
            PyExpr::BinOp(b) => {
                walk_expr(&b.left, current_method, out);
                walk_expr(&b.right, current_method, out);
            }
            PyExpr::BoolOp(bo) => {
                for v in &bo.values {
                    walk_expr(v, current_method, out);
                }
            }
            PyExpr::IfExp(ie) => {
                walk_expr(&ie.test, current_method, out);
                walk_expr(&ie.body, current_method, out);
                walk_expr(&ie.orelse, current_method, out);
            }
            _ => {}
        }
    }
    for st in stmts {
        match st {
            PyStmt::Expr(e) => walk_expr(&e.value, current_method, out),
            PyStmt::Assign(a) => walk_expr(&a.value, current_method, out),
            PyStmt::AnnAssign(a) => {
                if let Some(v) = &a.value {
                    walk_expr(v, current_method, out);
                }
            }
            PyStmt::Return(r) => {
                if let Some(v) = &r.value {
                    walk_expr(v, current_method, out);
                }
            }
            PyStmt::If(i) => {
                walk_expr(&i.test, current_method, out);
                collect_py_called_self_methods(&i.body, current_method, out);
                collect_py_called_self_methods(&i.orelse, current_method, out);
            }
            PyStmt::Try(t) => {
                collect_py_called_self_methods(&t.body, current_method, out);
                for h in &t.handlers {
                    let py::ExceptHandler::ExceptHandler(eh) = h;
                    collect_py_called_self_methods(&eh.body, current_method, out);
                }
                collect_py_called_self_methods(&t.orelse, current_method, out);
                collect_py_called_self_methods(&t.finalbody, current_method, out);
            }
            PyStmt::With(w) => {
                for it in &w.items {
                    walk_expr(&it.context_expr, current_method, out);
                }
                collect_py_called_self_methods(&w.body, current_method, out);
            }
            PyStmt::AsyncWith(w) => {
                for it in &w.items {
                    walk_expr(&it.context_expr, current_method, out);
                }
                collect_py_called_self_methods(&w.body, current_method, out);
            }
            PyStmt::For(f) => {
                collect_py_called_self_methods(&f.body, current_method, out);
                collect_py_called_self_methods(&f.orelse, current_method, out);
            }
            PyStmt::While(w) => {
                collect_py_called_self_methods(&w.body, current_method, out);
                collect_py_called_self_methods(&w.orelse, current_method, out);
            }
            _ => {}
        }
    }
}

/// Collect returned nested closures (`def f(): ...; return f`, `async def f(): ...; return f`,
/// `return lambda ...: ...`) from a Python method body (without descending into nested defs).
pub(super) fn collect_py_returned_closures<'a>(
    stmts: &'a [PyStmt],
) -> Vec<(bool, usize, &'a [PyStmt], Option<&'a PyExpr>)> {
    let mut local_defs: BTreeMap<&'a str, (bool, usize, &'a [PyStmt])> = BTreeMap::new();
    let mut local_lambdas: BTreeMap<&'a str, (usize, &'a PyExpr)> = BTreeMap::new();
    let mut out = Vec::new();

    fn walk<'a>(
        stmts: &'a [PyStmt],
        local_defs: &mut BTreeMap<&'a str, (bool, usize, &'a [PyStmt])>,
        local_lambdas: &mut BTreeMap<&'a str, (usize, &'a PyExpr)>,
        out: &mut Vec<(bool, usize, &'a [PyStmt], Option<&'a PyExpr>)>,
    ) {
        for s in stmts {
            match s {
                PyStmt::FunctionDef(f) => {
                    local_defs.insert(
                        f.name.as_str(),
                        (false, f.range.start().to_usize(), f.body.as_slice()),
                    );
                }
                PyStmt::AsyncFunctionDef(f) => {
                    local_defs.insert(
                        f.name.as_str(),
                        (true, f.range.start().to_usize(), f.body.as_slice()),
                    );
                }
                PyStmt::Assign(a) => {
                    if let PyExpr::Lambda(lam) = a.value.as_ref()
                        && let Some(PyExpr::Name(n)) = a.targets.first()
                    {
                        local_lambdas
                            .insert(n.id.as_str(), (lam.range.start().to_usize(), &lam.body));
                    }
                }
                PyStmt::Return(r) => {
                    if let Some(val) = &r.value {
                        match val.as_ref() {
                            PyExpr::Lambda(lam) => {
                                out.push((
                                    false,
                                    lam.range.start().to_usize(),
                                    &[],
                                    Some(&lam.body),
                                ));
                            }
                            PyExpr::Name(n) => {
                                if let Some(&(is_async, off, body)) = local_defs.get(n.id.as_str()) {
                                    out.push((is_async, off, body, None));
                                } else if let Some(&(off, body_expr)) =
                                    local_lambdas.get(n.id.as_str())
                                {
                                    out.push((false, off, &[], Some(body_expr)));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                PyStmt::If(pif) => {
                    walk(&pif.body, local_defs, local_lambdas, out);
                    walk(&pif.orelse, local_defs, local_lambdas, out);
                }
                PyStmt::Try(pt) => {
                    walk(&pt.body, local_defs, local_lambdas, out);
                    for h in &pt.handlers {
                        let py::ExceptHandler::ExceptHandler(eh) = h;
                        walk(&eh.body, local_defs, local_lambdas, out);
                    }
                    walk(&pt.orelse, local_defs, local_lambdas, out);
                    walk(&pt.finalbody, local_defs, local_lambdas, out);
                }
                PyStmt::With(w) => walk(&w.body, local_defs, local_lambdas, out),
                PyStmt::AsyncWith(w) => walk(&w.body, local_defs, local_lambdas, out),
                _ => {}
            }
        }
    }

    walk(stmts, &mut local_defs, &mut local_lambdas, &mut out);
    out
}

/// Inline a pre-lowered private helper's abstract statements into a caller, remapping any
/// `ExternalParam` names through the caller's `ExtCondBinder`, enforcing `MAX_CHECKPOINTS_PER_FLOW`
/// and `MAX_INLINED_STMTS` to prevent exponential 2-hop IR blowup, stripping void `ReturnOk`
/// statements, and (when `v06_enabled`) propagating the caller's enclosing `try/except/finally`
/// error & cancellation cleanup handlers across the inlined call frame.
pub(super) fn inline_helper_stmts_with_try_ctx(
    stmts: &[AbsStmt],
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    err_cleanup: &[AbsStmt],
    cancel_cleanup: &[AbsStmt],
    v06_enabled: bool,
    out: &mut Vec<AbsStmt>,
) {
    let mut budget = MAX_INLINED_STMTS;
    inline_helper_stmts_bounded(
        stmts,
        binder,
        cp_count,
        &mut budget,
        err_cleanup,
        cancel_cleanup,
        v06_enabled,
        out,
    );
}

#[allow(clippy::too_many_arguments)]
pub(super) fn inline_helper_stmts_bounded(
    stmts: &[AbsStmt],
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    budget: &mut usize,
    err_cleanup: &[AbsStmt],
    cancel_cleanup: &[AbsStmt],
    v06_enabled: bool,
    out: &mut Vec<AbsStmt>,
) {
    fn remap_cond(cond: &AbsCond, binder: &mut ExtCondBinder) -> Option<AbsCond> {
        match cond {
            AbsCond::ExternalParam { source_hint, .. } => binder.bind(source_hint.clone()),
            AbsCond::Not(inner) => Some(AbsCond::Not(Box::new(remap_cond(inner, binder)?))),
            AbsCond::And(l, r) => Some(AbsCond::And(
                Box::new(remap_cond(l, binder)?),
                Box::new(remap_cond(r, binder)?),
            )),
            AbsCond::Or(l, r) => Some(AbsCond::Or(
                Box::new(remap_cond(l, binder)?),
                Box::new(remap_cond(r, binder)?),
            )),
            other => Some(other.clone()),
        }
    }

    fn remap_arm_stmts(stmts: &[AbsStmt], binder: &mut ExtCondBinder) -> Vec<AbsStmt> {
        let mut out = Vec::with_capacity(stmts.len());
        for s in stmts {
            match s {
                AbsStmt::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    let tb = remap_arm_stmts(then_body, binder);
                    let eb = remap_arm_stmts(else_body, binder);
                    if let Some(rc) = remap_cond(cond, binder) {
                        out.push(AbsStmt::If {
                            cond: rc,
                            then_body: tb,
                            else_body: eb,
                        });
                    } else {
                        out.extend(tb);
                        out.extend(eb);
                    }
                }
                AbsStmt::IoCheckpoint {
                    line,
                    reason,
                    on_error,
                    on_cancel,
                } => {
                    out.push(AbsStmt::IoCheckpoint {
                        line: *line,
                        reason: reason.clone(),
                        on_error: remap_arm_stmts(on_error, binder),
                        on_cancel: remap_arm_stmts(on_cancel, binder),
                    });
                }
                other => out.push(other.clone()),
            }
        }
        out
    }

    fn splice_caller_cleanup(arm: &[AbsStmt], caller_cleanup: &[AbsStmt]) -> Vec<AbsStmt> {
        let caller_prefix: Vec<AbsStmt> = caller_cleanup
            .iter()
            .take_while(|s| !matches!(s, AbsStmt::ReturnOk | AbsStmt::ReturnErr(_)))
            .cloned()
            .collect();
        if caller_prefix.is_empty() {
            return arm.to_vec();
        }
        let mut out = Vec::with_capacity(arm.len() + caller_prefix.len());
        for s in arm {
            match s {
                AbsStmt::ReturnErr(tag) => {
                    out.extend(caller_prefix.clone());
                    out.push(AbsStmt::ReturnErr(tag.clone()));
                }
                AbsStmt::If {
                    cond,
                    then_body,
                    else_body,
                } => {
                    out.push(AbsStmt::If {
                        cond: cond.clone(),
                        then_body: splice_caller_cleanup(then_body, caller_cleanup),
                        else_body: splice_caller_cleanup(else_body, caller_cleanup),
                    });
                }
                other => out.push(other.clone()),
            }
        }
        out
    }

    for st in stmts {
        if *budget == 0 {
            break;
        }
        match st {
            AbsStmt::Assign { .. } => {
                *budget -= 1;
                out.push(st.clone());
            }
            AbsStmt::IoCheckpoint {
                line,
                reason,
                on_error,
                on_cancel,
            } => {
                if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                    *cp_count += 1;
                    *budget -= 1;
                    if v06_enabled {
                        let remapped_err = remap_arm_stmts(on_error, binder);
                        let remapped_cancel = remap_arm_stmts(on_cancel, binder);
                        out.push(AbsStmt::IoCheckpoint {
                            line: *line,
                            reason: reason.clone(),
                            on_error: splice_caller_cleanup(&remapped_err, err_cleanup),
                            on_cancel: splice_caller_cleanup(&remapped_cancel, cancel_cleanup),
                        });
                    } else {
                        out.push(st.clone());
                    }
                }
            }
            AbsStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let mut tb = Vec::new();
                inline_helper_stmts_bounded(
                    then_body,
                    binder,
                    cp_count,
                    budget,
                    err_cleanup,
                    cancel_cleanup,
                    v06_enabled,
                    &mut tb,
                );
                let mut eb = Vec::new();
                inline_helper_stmts_bounded(
                    else_body,
                    binder,
                    cp_count,
                    budget,
                    err_cleanup,
                    cancel_cleanup,
                    v06_enabled,
                    &mut eb,
                );
                if tb.is_empty() && eb.is_empty() {
                    continue;
                }
                if *budget == 0 {
                    break;
                }
                *budget -= 1;
                if let Some(rc) = remap_cond(cond, binder) {
                    out.push(AbsStmt::If {
                        cond: rc,
                        then_body: tb,
                        else_body: eb,
                    });
                } else {
                    out.extend(tb);
                    out.extend(eb);
                }
            }
            AbsStmt::ReturnOk | AbsStmt::ReturnErr(_) => {}
        }
    }
}

pub(super) fn lower_py_stmts(
    stmts: &[PyStmt],
    env: &PyLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut PyTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    for stmt in stmts {
        match stmt {
            PyStmt::Assign(a) => {
                lower_py_expr(&a.value, env, current_method, ctx, binder, cp_count, out);
                for target in &a.targets {
                    if let Some(fname) = py_expr_self_attr(target)
                        && let Some(fld) = env.field_map.get(&fname)
                        && let Some(v) = py_rhs_for_field(&a.value, fld)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: v,
                        });
                    } else if let PyExpr::Subscript(sub) = target
                        && let Some(fname) = py_expr_self_attr(&sub.value)
                        && let Some(fld) = env.field_map.get(&fname)
                        && matches!(fld.domain, ExtractedFieldDomain::Occupancy)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: "true".to_string(),
                        });
                    }
                }
            }
            PyStmt::AnnAssign(a) => {
                if let Some(val) = &a.value {
                    lower_py_expr(val, env, current_method, ctx, binder, cp_count, out);
                    if let Some(fname) = py_expr_self_attr(&a.target)
                        && let Some(fld) = env.field_map.get(&fname)
                        && let Some(v) = py_rhs_for_field(val, fld)
                    {
                        out.push(AbsStmt::Assign {
                            ilvm_field: fld.ilvm_name.clone(),
                            expr: v,
                        });
                    }
                }
            }
            PyStmt::Assert(sa) => {
                // Precondition runtime guard: `assert self._resp is not None` raises
                // AssertionError before executing the rest of the method!
                let mut tmp_binder = ExtCondBinder::new();
                if let Some(cond) = extract_py_cond_with_props(
                    &sa.test,
                    env.src,
                    env.field_map,
                    env.properties,
                    &mut tmp_binder,
                    0,
                ) && !cond_has_external_param(&cond)
                {
                    out.push(AbsStmt::If {
                        cond: AbsCond::Not(Box::new(cond)),
                        then_body: vec![AbsStmt::ReturnErr("assert_failed".to_string())],
                        else_body: Vec::new(),
                    });
                }
            }
            PyStmt::Expr(es) => {
                lower_py_expr(&es.value, env, current_method, ctx, binder, cp_count, out)
            }
            PyStmt::If(ifs) => {
                let mut then_body = Vec::new();
                lower_py_stmts(
                    &ifs.body,
                    env,
                    current_method,
                    ctx,
                    binder,
                    cp_count,
                    &mut then_body,
                );
                let mut else_body = Vec::new();
                lower_py_stmts(
                    &ifs.orelse,
                    env,
                    current_method,
                    ctx,
                    binder,
                    cp_count,
                    &mut else_body,
                );
                if then_body.is_empty() && else_body.is_empty() {
                    continue;
                }
                let cond = extract_py_cond_with_props(
                    &ifs.test,
                    env.src,
                    env.field_map,
                    env.properties,
                    binder,
                    0,
                );
                if let Some(c) = cond {
                    if branch_is_meaningful(&c, &then_body, &else_body) {
                        out.push(AbsStmt::If {
                            cond: c,
                            then_body,
                            else_body,
                        });
                    }
                } else {
                    out.extend(then_body);
                    out.extend(else_body);
                }
            }
            PyStmt::Try(t) => {
                let mut fin_stmts = Vec::new();
                if !t.finalbody.is_empty() {
                    let mut dummy_cp = *cp_count;
                    lower_py_stmts(
                        &t.finalbody,
                        env,
                        current_method,
                        ctx,
                        binder,
                        &mut dummy_cp,
                        &mut fin_stmts,
                    );
                }
                let mut catches_cancel = false;
                let mut except_stmts = Vec::new();
                for h in &t.handlers {
                    let py::ExceptHandler::ExceptHandler(eh) = h;
                    if py_handler_catches_cancelled(eh.type_.as_deref()) {
                        catches_cancel = true;
                    }
                    let mut dummy_cp = *cp_count;
                    lower_py_stmts(
                        &eh.body,
                        env,
                        current_method,
                        ctx,
                        binder,
                        &mut dummy_cp,
                        &mut except_stmts,
                    );
                }
                let pushed_fin = !fin_stmts.is_empty();
                let pushed_exc = !t.handlers.is_empty();
                if pushed_fin {
                    ctx.finally_stack.push(fin_stmts.clone());
                }
                if pushed_exc {
                    ctx.except_stack.push((catches_cancel, except_stmts));
                }
                lower_py_stmts(&t.body, env, current_method, ctx, binder, cp_count, out);
                if pushed_exc {
                    ctx.except_stack.pop();
                }
                if pushed_fin {
                    ctx.finally_stack.pop();
                    out.extend(fin_stmts);
                }
            }
            PyStmt::With(w) => {
                lower_py_stmts(&w.body, env, current_method, ctx, binder, cp_count, out);
            }
            PyStmt::AsyncWith(w) => {
                lower_py_stmts(&w.body, env, current_method, ctx, binder, cp_count, out);
            }
            PyStmt::Raise(_) => {
                let mut err_path = ctx.error_cleanup();
                out.append(&mut err_path);
            }
            PyStmt::Return(ret) => {
                if let Some(val) = &ret.value {
                    lower_py_expr(val, env, current_method, ctx, binder, cp_count, out);
                }
                for f in ctx.finally_stack.iter().rev() {
                    out.extend(f.clone());
                }
                out.push(AbsStmt::ReturnOk);
            }
            _ => {}
        }
    }
}

pub(super) fn lower_py_expr(
    expr: &PyExpr,
    env: &PyLowerEnv<'_, '_>,
    current_method: Option<&str>,
    ctx: &mut PyTryCtx,
    binder: &mut ExtCondBinder,
    cp_count: &mut usize,
    out: &mut Vec<AbsStmt>,
) {
    match expr {
        PyExpr::Await(aw) => {
            lower_py_expr(&aw.value, env, current_method, ctx, binder, cp_count, out);
            if *cp_count < MAX_CHECKPOINTS_PER_FLOW {
                *cp_count += 1;
                out.push(AbsStmt::IoCheckpoint {
                    line: byte_offset_to_line(env.src, aw.range.start().to_usize()),
                    reason: "await".to_string(),
                    on_error: ctx.error_cleanup(),
                    on_cancel: ctx.cancel_cleanup(),
                });
            }
        }
        PyExpr::Call(call) => {
            if let PyExpr::Attribute(attr) = &*call.func {
                let mname = attr.attr.as_str();
                // super().close()
                if let PyExpr::Call(inner_call) = &*attr.value
                    && let PyExpr::Name(n) = &*inner_call.func
                    && n.id.as_str() == "super"
                {
                    if let Some(stmts) = env.super_clears.get(mname) {
                        out.extend(stmts.clone());
                    }
                    return;
                }
                // Intra-class private helper inlining: `self._helper(...)`
                if let PyExpr::Name(n) = &*attr.value
                    && n.id.as_str() == "self"
                    && current_method != Some(mname)
                    && let Some(helper_stmts) = env.helpers.get(mname)
                {
                    let err_cl = ctx.error_cleanup();
                    let cancel_cl = ctx.cancel_cleanup();
                    inline_helper_stmts_with_try_ctx(
                        helper_stmts,
                        binder,
                        cp_count,
                        &err_cl,
                        &cancel_cl,
                        env.v06_enabled,
                        out,
                    );
                    return;
                }
                if let Some(fname) = py_expr_self_attr(&attr.value)
                    && let Some(fld) = env.field_map.get(&fname)
                {
                    match (&fld.domain, mname) {
                        (
                            ExtractedFieldDomain::Occupancy,
                            "add" | "append" | "appendleft" | "extend" | "insert" | "put"
                            | "put_nowait" | "setdefault" | "update",
                        ) => {
                            out.push(AbsStmt::Assign {
                                ilvm_field: fld.ilvm_name.clone(),
                                expr: "true".to_string(),
                            });
                        }
                        (
                            ExtractedFieldDomain::Occupancy | ExtractedFieldDomain::Presence,
                            "clear" | "close" | "aclose" | "cancel" | "terminate" | "kill"
                            | "shutdown" | "dispose",
                        ) => {
                            out.push(AbsStmt::Assign {
                                ilvm_field: fld.ilvm_name.clone(),
                                expr: "false".to_string(),
                            });
                        }
                        _ => {}
                    }
                }
            }
            for arg in &call.args {
                lower_py_expr(arg, env, current_method, ctx, binder, cp_count, out);
            }
        }
        _ => {}
    }
}

pub(super) fn py_handler_catches_cancelled(ty: Option<&PyExpr>) -> bool {
    let Some(t) = ty else {
        return true; // bare `except:` catches BaseException / CancelledError
    };
    match t {
        PyExpr::Name(n) => matches!(n.id.as_str(), "BaseException" | "CancelledError"),
        PyExpr::Attribute(a) => {
            matches!(a.attr.as_str(), "BaseException" | "CancelledError")
                || (a.attr.as_str() == "Cancelled"
                    && matches!(a.value.as_ref(), PyExpr::Name(v) if v.id.as_str() == "trio"))
        }
        PyExpr::Call(c) => match c.func.as_ref() {
            PyExpr::Name(n) => n.id.as_str() == "get_cancelled_exc_class",
            PyExpr::Attribute(a) => a.attr.as_str() == "get_cancelled_exc_class",
            _ => false,
        },
        PyExpr::Tuple(tup) => tup.elts.iter().any(|e| py_handler_catches_cancelled(Some(e))),
        _ => false,
    }
}

pub(super) fn extract_py_cond(
    expr: &PyExpr,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    binder: &mut ExtCondBinder,
) -> Option<AbsCond> {
    let empty_props = BTreeMap::new();
    extract_py_cond_with_props(expr, src, field_map, &empty_props, binder, 0)
}

pub(super) fn extract_py_cond_with_props(
    expr: &PyExpr,
    src: &str,
    field_map: &BTreeMap<String, ExtractedField>,
    properties: &BTreeMap<String, &PyExpr>,
    binder: &mut ExtCondBinder,
    depth: usize,
) -> Option<AbsCond> {
    match expr {
        PyExpr::UnaryOp(u) if matches!(u.op, py::UnaryOp::Not) => {
            let inner =
                extract_py_cond_with_props(&u.operand, src, field_map, properties, binder, depth)?;
            Some(AbsCond::Not(Box::new(inner)))
        }
        PyExpr::BoolOp(bo) => {
            let mut iter = bo.values.iter();
            let mut acc =
                extract_py_cond_with_props(iter.next()?, src, field_map, properties, binder, depth)?;
            for next in iter {
                let rhs =
                    extract_py_cond_with_props(next, src, field_map, properties, binder, depth)?;
                acc = match bo.op {
                    py::BoolOp::And => AbsCond::And(Box::new(acc), Box::new(rhs)),
                    py::BoolOp::Or => AbsCond::Or(Box::new(acc), Box::new(rhs)),
                };
            }
            Some(acc)
        }
        PyExpr::Compare(cmp) if cmp.ops.len() == 1 && cmp.comparators.len() == 1 => {
            if let Some(fname) = py_expr_self_attr(&cmp.left)
                && let Some(fld) = field_map.get(&fname)
                && let Some(val) = py_rhs_for_field(&cmp.comparators[0], fld)
            {
                let b = val == "true";
                match cmp.ops[0] {
                    py::CmpOp::Is | py::CmpOp::Eq => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: b,
                        });
                    }
                    py::CmpOp::IsNot | py::CmpOp::NotEq => {
                        return Some(AbsCond::FieldBool {
                            ilvm_field: fld.ilvm_name.clone(),
                            expected: !b,
                        });
                    }
                    _ => {}
                }
            }
            let r = expr.range();
            let slice = src
                .get(r.start().to_usize()..r.end().to_usize())
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
        _ => {
            if let Some(fname) = py_expr_self_attr(expr) {
                if let Some(fld) = field_map.get(&fname) {
                    return Some(AbsCond::FieldBool {
                        ilvm_field: fld.ilvm_name.clone(),
                        expected: true,
                    });
                }
                if depth < 2
                    && let Some(prop_expr) = properties.get(&fname)
                {
                    return extract_py_cond_with_props(
                        prop_expr,
                        src,
                        field_map,
                        properties,
                        binder,
                        depth + 1,
                    );
                }
            }
            let r = expr.range();
            let slice = src
                .get(r.start().to_usize()..r.end().to_usize())
                .unwrap_or("ext");
            binder.bind(slice.to_string())
        }
    }
}

pub(super) fn py_expr_self_attr(expr: &PyExpr) -> Option<String> {
    if let PyExpr::Attribute(a) = expr
        && let PyExpr::Name(n) = &*a.value
        && n.id.as_str() == "self"
    {
        return Some(a.attr.to_string());
    }
    None
}

pub(super) fn py_rhs_for_field(expr: &PyExpr, fld: &ExtractedField) -> Option<String> {
    match &fld.domain {
        ExtractedFieldDomain::Bool => match expr {
            PyExpr::Constant(c) => match &c.value {
                py::Constant::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
                _ => None,
            },
            _ => None,
        },
        ExtractedFieldDomain::Presence => match expr {
            PyExpr::Constant(c) => match &c.value {
                py::Constant::None => Some("false".to_string()),
                py::Constant::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
                _ => Some("true".to_string()),
            },
            _ => Some("true".to_string()),
        },
        ExtractedFieldDomain::Occupancy => match expr {
            PyExpr::Dict(d) if d.keys.is_empty() => Some("false".to_string()),
            PyExpr::List(l) if l.elts.is_empty() => Some("false".to_string()),
            PyExpr::Set(s) if s.elts.is_empty() => Some("false".to_string()),
            PyExpr::Constant(c) if matches!(c.value, py::Constant::None) => {
                Some("false".to_string())
            }
            PyExpr::Call(c) => {
                if let PyExpr::Name(n) = &*c.func
                    && matches!(n.id.as_str(), "dict" | "set" | "list" | "deque")
                    && c.args.is_empty()
                {
                    return Some("false".to_string());
                }
                None
            }
            _ => None,
        },
        ExtractedFieldDomain::Enum { .. } => None,
    }
}

