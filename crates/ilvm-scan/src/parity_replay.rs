//! Bounded Concrete Dual-Run Translation Validation Sandbox (`--emit parity-replay`, `INV-ILVM-35`).
//!
//! Closes the data-plane abstraction gap for BOTH:
//! 1. **Same-Language Fast Path** (Rust↔Rust, Python↔Python, TS/JS↔TS/JS): emits a single
//!    in-process differential harness loading `left` (old) and `right` (new) side-by-side,
//!    feeding identical seeded concrete inputs and checking projected state + return-value parity.
//! 2. **Cross-Language Unified Path** (e.g., Python/TS ↔ Rust): emits a deterministic shared
//!    `parity_inputs.jsonl` driver, per-language concrete runners writing zero-PII checkpoint
//!    JSONL traces (`trace_left.jsonl`, `trace_right.jsonl`), and a `run_parity.sh` script that
//!    executes both sides and feeds their checkpoint streams directly into `ilvm trace diff`.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::extract::{ExtractedField, ExtractedFieldDomain, ExtractedFlow, ExtractedFsm};
use crate::model::Language;
use crate::repro::EmittedHarness;

#[derive(Debug, Clone)]
pub struct ParityReplayOptions {
    pub left_source_path: String,
    pub right_source_path: String,
    pub field_map: BTreeMap<String, String>,
    pub flow_map: BTreeMap<String, String>,
    pub seed: u64,
    pub trials: usize,
    pub steps_per_trial: usize,
}

impl Default for ParityReplayOptions {
    fn default() -> Self {
        Self {
            left_source_path: String::new(),
            right_source_path: String::new(),
            field_map: BTreeMap::new(),
            flow_map: BTreeMap::new(),
            seed: 0x517c_c1b7_2722_0a95,
            trials: 32,
            steps_per_trial: 8,
        }
    }
}

/// Emit concrete dual-run parity harnesses for `left` (reference/old) vs. `right` (candidate/new).
pub fn emit_parity_replay_harnesses(
    left: &ExtractedFsm,
    right: &ExtractedFsm,
    opts: &ParityReplayOptions,
) -> Vec<EmittedHarness> {
    let shared_flows = align_shared_flows(left, right, &opts.flow_map);
    let shared_fields = align_shared_fields(left, right, &opts.field_map);

    if left.language == right.language {
        match left.language {
            Language::Rust => vec![emit_same_lang_rust_parity(
                left,
                right,
                &shared_flows,
                &shared_fields,
                opts,
            )],
            Language::Python => vec![emit_same_lang_python_parity(
                left,
                right,
                &shared_flows,
                &shared_fields,
                opts,
            )],
            Language::TypeScript => vec![emit_same_lang_js_parity(
                left,
                right,
                &shared_flows,
                &shared_fields,
                opts,
            )],
            _ => emit_cross_lang_parity_bundle(left, right, &shared_flows, &shared_fields, opts),
        }
    } else {
        emit_cross_lang_parity_bundle(left, right, &shared_flows, &shared_fields, opts)
    }
}

struct AlignedFlow<'a> {
    canonical_name: String,
    left: &'a ExtractedFlow,
    right: &'a ExtractedFlow,
}

struct AlignedField<'a> {
    canonical_name: String,
    left: &'a ExtractedField,
    right: &'a ExtractedField,
}

fn align_shared_flows<'a>(
    left: &'a ExtractedFsm,
    right: &'a ExtractedFsm,
    flow_map: &BTreeMap<String, String>,
) -> Vec<AlignedFlow<'a>> {
    let mut out = Vec::new();
    for lf in &left.flows {
        if lf.is_drop || lf.consumes_self_terminally {
            continue;
        }
        let target_right_name = flow_map
            .get(&lf.ilvm_name)
            .or_else(|| flow_map.get(&lf.source_name))
            .map(String::as_str)
            .unwrap_or(&lf.ilvm_name);
        if let Some(rf) = right.flows.iter().find(|rf| {
            !rf.is_drop
                && !rf.consumes_self_terminally
                && (rf.ilvm_name == target_right_name || rf.source_name == target_right_name)
        }) {
            out.push(AlignedFlow {
                canonical_name: lf.ilvm_name.clone(),
                left: lf,
                right: rf,
            });
        }
    }
    out
}

fn align_shared_fields<'a>(
    left: &'a ExtractedFsm,
    right: &'a ExtractedFsm,
    field_map: &BTreeMap<String, String>,
) -> Vec<AlignedField<'a>> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for lf in &left.fields {
        let target_right = field_map
            .get(&lf.ilvm_name)
            .or_else(|| field_map.get(&lf.source_name))
            .map(String::as_str)
            .unwrap_or(&lf.ilvm_name);
        if let Some(rf) = right
            .fields
            .iter()
            .find(|rf| rf.ilvm_name == target_right || rf.source_name == target_right)
            && seen.insert(lf.ilvm_name.clone())
        {
            out.push(AlignedField {
                canonical_name: lf.ilvm_name.clone(),
                left: lf,
                right: rf,
            });
        }
    }
    out
}

fn rust_default_arg_for_type(ty: &str, step_seed: u64) -> String {
    let t = ty.trim();
    if t == "bool" {
        if step_seed.is_multiple_of(2) {
            "true".to_string()
        } else {
            "false".to_string()
        }
    } else if matches!(
        t,
        "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize"
    ) {
        format!("{}", (step_seed % 5) + 1)
    } else if t == "&str" {
        if step_seed.is_multiple_of(2) {
            "\"hello\"".to_string()
        } else {
            "\"hello 😀\"".to_string()
        }
    } else if t == "String" {
        if step_seed.is_multiple_of(2) {
            "\"hello\".to_string()".to_string()
        } else {
            "\"hello 😀\".to_string()".to_string()
        }
    } else if t.starts_with("Option<") {
        "None".to_string()
    } else {
        "Default::default()".to_string()
    }
}

fn rust_project_field_expr(var: &str, f: &ExtractedField) -> String {
    match f.domain {
        ExtractedFieldDomain::Bool => {
            if f.is_atomic_bool {
                format!(
                    "format!(\"{{}}\", {var}.{}.load(std::sync::atomic::Ordering::SeqCst))",
                    f.source_name
                )
            } else {
                format!("format!(\"{{}}\", {var}.{})", f.source_name)
            }
        }
        ExtractedFieldDomain::Presence => {
            format!("format!(\"{{}}\", {var}.{}.is_some())", f.source_name)
        }
        ExtractedFieldDomain::Occupancy => {
            format!("format!(\"{{}}\", !{var}.{}.is_empty())", f.source_name)
        }
        ExtractedFieldDomain::Enum { .. } => {
            format!("format!(\"{{:?}}\", {var}.{})", f.source_name)
        }
    }
}

fn emit_same_lang_rust_parity(
    left: &ExtractedFsm,
    right: &ExtractedFsm,
    flows: &[AlignedFlow<'_>],
    fields: &[AlignedField<'_>],
    opts: &ParityReplayOptions,
) -> EmittedHarness {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "// @generated by ILVM (`--emit parity-replay`, Same-Language Fast Path: Rust <-> Rust)"
    );
    let _ = writeln!(
        s,
        "#![allow(dead_code, unused_imports, unused_variables, unused_mut)]"
    );
    let _ = writeln!(s, "mod __ilvm_left {{");
    let _ = writeln!(s, "    include!({:?});", opts.left_source_path);
    let _ = writeln!(s, "}}");
    let _ = writeln!(s, "mod __ilvm_right {{");
    let _ = writeln!(s, "    include!({:?});", opts.right_source_path);
    let _ = writeln!(s, "}}");
    let _ = writeln!(s);
    let _ = writeln!(s, "fn splitmix64(x: &mut u64) -> u64 {{");
    let _ = writeln!(s, "    *x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);");
    let _ = writeln!(s, "    let mut z = *x;");
    let _ = writeln!(s, "    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);");
    let _ = writeln!(s, "    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);");
    let _ = writeln!(s, "    z ^ (z >> 31)");
    let _ = writeln!(s, "}}");
    let _ = writeln!(s);

    let left_ctor = match &left.ctor_name {
        Some(c) if left.ctor_params.is_empty() => format!("__ilvm_left::{}::{c}()", left.type_name),
        _ if left.is_default_constructible => format!("__ilvm_left::{}::default()", left.type_name),
        Some(c) => {
            let args: Vec<String> = left
                .ctor_params
                .iter()
                .map(|p| rust_default_arg_for_type(&p.ty, 0))
                .collect();
            format!("__ilvm_left::{}::{c}({})", left.type_name, args.join(", "))
        }
        None => format!("__ilvm_left::{}::default()", left.type_name),
    };
    let right_ctor = match &right.ctor_name {
        Some(c) if right.ctor_params.is_empty() => {
            format!("__ilvm_right::{}::{c}()", right.type_name)
        }
        _ if right.is_default_constructible => {
            format!("__ilvm_right::{}::default()", right.type_name)
        }
        Some(c) => {
            let args: Vec<String> = right
                .ctor_params
                .iter()
                .map(|p| rust_default_arg_for_type(&p.ty, 0))
                .collect();
            format!(
                "__ilvm_right::{}::{c}({})",
                right.type_name,
                args.join(", ")
            )
        }
        None => format!("__ilvm_right::{}::default()", right.type_name),
    };

    let _ = writeln!(
        s,
        "fn project_left(sut: &__ilvm_left::{}) -> Vec<(&'static str, String)> {{",
        left.type_name
    );
    let _ = writeln!(s, "    vec![");
    for f in fields {
        let _ = writeln!(
            s,
            "        ({:?}, {}),",
            f.canonical_name,
            rust_project_field_expr("sut", f.left)
        );
    }
    let _ = writeln!(s, "    ]");
    let _ = writeln!(s, "}}");
    let _ = writeln!(s);
    let _ = writeln!(
        s,
        "fn project_right(sut: &__ilvm_right::{}) -> Vec<(&'static str, String)> {{",
        right.type_name
    );
    let _ = writeln!(s, "    vec![");
    for f in fields {
        let _ = writeln!(
            s,
            "        ({:?}, {}),",
            f.canonical_name,
            rust_project_field_expr("sut", f.right)
        );
    }
    let _ = writeln!(s, "    ]");
    let _ = writeln!(s, "}}");
    let _ = writeln!(s);

    let _ = writeln!(s, "fn main() {{");
    let _ = writeln!(s, "    let mut rng: u64 = {};", opts.seed);
    let _ = writeln!(s, "    let num_actions: usize = {};", flows.len().max(1));
    let _ = writeln!(s, "    for trial in 0..{}usize {{", opts.trials);
    let _ = writeln!(s, "        let mut left = {left_ctor};");
    let _ = writeln!(s, "        let mut right = {right_ctor};");
    let _ = writeln!(s, "        let mut trace: Vec<String> = Vec::new();");
    let _ = writeln!(s, "        if project_left(&left) != project_right(&right) {{");
    let _ = writeln!(
        s,
        "            println!(\"ILVM_PARITY_VERDICT: DIVERGED trial={{}} step=init left={{:?}} right={{:?}}\", trial, project_left(&left), project_right(&right));"
    );
    let _ = writeln!(s, "            std::process::exit(1);");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "        for step in 0..{}usize {{", opts.steps_per_trial);
    let _ = writeln!(s, "            let r = splitmix64(&mut rng);");
    let _ = writeln!(s, "            let action = (r as usize) % num_actions;");
    let _ = writeln!(s, "            match action {{");
    for (idx, af) in flows.iter().enumerate() {
        let l_args: Vec<String> = af
            .left
            .params
            .iter()
            .map(|p| rust_default_arg_for_type(&p.ty, idx as u64))
            .collect();
        let r_args: Vec<String> = af
            .right
            .params
            .iter()
            .map(|p| rust_default_arg_for_type(&p.ty, idx as u64))
            .collect();
        let _ = writeln!(s, "                {idx} => {{");
        let _ = writeln!(s, "                    trace.push({:?}.to_string());", af.canonical_name);
        let _ = writeln!(
            s,
            "                    let l_ret = format!(\"{{:?}}\", left.{}({}));",
            af.left.source_name,
            l_args.join(", ")
        );
        let _ = writeln!(
            s,
            "                    let r_ret = format!(\"{{:?}}\", right.{}({}));",
            af.right.source_name,
            r_args.join(", ")
        );
        let _ = writeln!(
            s,
            "                    if l_ret != r_ret || project_left(&left) != project_right(&right) {{"
        );
        let _ = writeln!(
            s,
            "                        println!(\"ILVM_PARITY_VERDICT: DIVERGED trial={{}} step={{}} action={} trace={{:?}} left_ret={{}} right_ret={{}} left_state={{:?}} right_state={{:?}}\", trial, step, trace, l_ret, r_ret, project_left(&left), project_right(&right));",
            af.canonical_name
        );
        let _ = writeln!(s, "                        std::process::exit(1);");
        let _ = writeln!(s, "                    }}");
        let _ = writeln!(s, "                }}");
    }
    let _ = writeln!(s, "                _ => {{}}");
    let _ = writeln!(s, "            }}");
    let _ = writeln!(s, "        }}");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(
        s,
        "    println!(\"ILVM_PARITY_VERDICT: EQUIVALENT trials={} steps_per_trial={}\");",
        opts.trials, opts.steps_per_trial
    );
    let _ = writeln!(s, "}}");

    EmittedHarness {
        file_name: format!("parity_{}_vs_{}.rs", left.module_name, right.module_name),
        content: s,
    }
}

fn emit_same_lang_python_parity(
    left: &ExtractedFsm,
    right: &ExtractedFsm,
    flows: &[AlignedFlow<'_>],
    fields: &[AlignedField<'_>],
    opts: &ParityReplayOptions,
) -> EmittedHarness {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "# @generated by ILVM (`--emit parity-replay`, Same-Language Fast Path: Python <-> Python)"
    );
    let _ = writeln!(s, "import importlib.util, json, sys, inspect");
    let _ = writeln!(s);
    let _ = writeln!(s, "def _load(mod_name, path):");
    let _ = writeln!(
        s,
        "    spec = importlib.util.spec_from_file_location(mod_name, path)"
    );
    let _ = writeln!(s, "    mod = importlib.util.module_from_spec(spec)");
    let _ = writeln!(s, "    spec.loader.exec_module(mod)");
    let _ = writeln!(s, "    return mod");
    let _ = writeln!(s);
    let _ = writeln!(
        s,
        "LEFT_MOD = _load('_ilvm_left', {:?})",
        opts.left_source_path
    );
    let _ = writeln!(
        s,
        "RIGHT_MOD = _load('_ilvm_right', {:?})",
        opts.right_source_path
    );
    let _ = writeln!(s, "LeftCls = getattr(LEFT_MOD, {:?})", left.type_name);
    let _ = writeln!(s, "RightCls = getattr(RIGHT_MOD, {:?})", right.type_name);
    let _ = writeln!(s);
    let _ = writeln!(s, "def _proj(obj, spec):");
    let _ = writeln!(s, "    out = {{}}");
    let _ = writeln!(s, "    for canon, attr, kind in spec:");
    let _ = writeln!(s, "        val = getattr(obj, attr, None)");
    let _ = writeln!(s, "        if kind == 'presence': out[canon] = (val is not None)");
    let _ = writeln!(s, "        elif kind == 'occupancy': out[canon] = bool(val)");
    let _ = writeln!(s, "        elif kind == 'bool': out[canon] = bool(val)");
    let _ = writeln!(s, "        else: out[canon] = str(val)");
    let _ = writeln!(s, "    return out");
    let _ = writeln!(s);
    let _ = write!(s, "LEFT_FIELDS = [");
    for f in fields {
        let kind = match f.left.domain {
            ExtractedFieldDomain::Bool => "bool",
            ExtractedFieldDomain::Presence => "presence",
            ExtractedFieldDomain::Occupancy => "occupancy",
            ExtractedFieldDomain::Enum { .. } => "enum",
        };
        let _ = write!(
            s,
            "({:?}, {:?}, {:?}), ",
            f.canonical_name, f.left.source_name, kind
        );
    }
    let _ = writeln!(s, "]");
    let _ = write!(s, "RIGHT_FIELDS = [");
    for f in fields {
        let kind = match f.right.domain {
            ExtractedFieldDomain::Bool => "bool",
            ExtractedFieldDomain::Presence => "presence",
            ExtractedFieldDomain::Occupancy => "occupancy",
            ExtractedFieldDomain::Enum { .. } => "enum",
        };
        let _ = write!(
            s,
            "({:?}, {:?}, {:?}), ",
            f.canonical_name, f.right.source_name, kind
        );
    }
    let _ = writeln!(s, "]");
    let _ = write!(s, "ACTIONS = [");
    for af in flows {
        let _ = write!(
            s,
            "({:?}, {:?}, {:?}, {}), ",
            af.canonical_name,
            af.left.source_name,
            af.right.source_name,
            af.left.params.len().min(af.right.params.len())
        );
    }
    let _ = writeln!(s, "]");
    let _ = writeln!(s);
    let _ = writeln!(s, "def _synth_args(arity, r):");
    let _ = writeln!(s, "    pool = ['hello', 'hello 😀', 1, 0, True, False]");
    let _ = writeln!(s, "    return [pool[(r + i) % len(pool)] for i in range(arity)]");
    let _ = writeln!(s);
    let _ = writeln!(s, "def _call(obj, method_name, args):");
    let _ = writeln!(s, "    try:");
    let _ = writeln!(s, "        fn = getattr(obj, method_name)");
    let _ = writeln!(s, "        res = fn(*args)");
    let _ = writeln!(s, "        return ('ok', repr(res))");
    let _ = writeln!(s, "    except Exception as exc:");
    let _ = writeln!(s, "        return ('err', type(exc).__name__)");
    let _ = writeln!(s);
    let _ = writeln!(s, "state = {}", opts.seed);
    let _ = writeln!(s, "def _next_u64():");
    let _ = writeln!(s, "    global state");
    let _ = writeln!(s, "    state = (state + 0x9e3779b97f4a7c15) & 0xFFFFFFFFFFFFFFFF");
    let _ = writeln!(s, "    z = state");
    let _ = writeln!(s, "    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & 0xFFFFFFFFFFFFFFFF");
    let _ = writeln!(s, "    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & 0xFFFFFFFFFFFFFFFF");
    let _ = writeln!(s, "    return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF");
    let _ = writeln!(s);
    let _ = writeln!(s, "for trial in range({}):", opts.trials);
    let _ = writeln!(s, "    left_obj = LeftCls()");
    let _ = writeln!(s, "    right_obj = RightCls()");
    let _ = writeln!(s, "    trace = []");
    let _ = writeln!(s, "    if _proj(left_obj, LEFT_FIELDS) != _proj(right_obj, RIGHT_FIELDS):");
    let _ = writeln!(
        s,
        "        print('ILVM_PARITY_VERDICT: DIVERGED', json.dumps({{'trial': trial, 'step': 'init', 'left': _proj(left_obj, LEFT_FIELDS), 'right': _proj(right_obj, RIGHT_FIELDS)}}))"
    );
    let _ = writeln!(s, "        sys.exit(1)");
    let _ = writeln!(s, "    for step in range({}):", opts.steps_per_trial);
    let _ = writeln!(s, "        if not ACTIONS: break");
    let _ = writeln!(s, "        r = _next_u64()");
    let _ = writeln!(s, "        canon, l_m, r_m, arity = ACTIONS[r % len(ACTIONS)]");
    let _ = writeln!(s, "        args = _synth_args(arity, r)");
    let _ = writeln!(s, "        trace.append(canon)");
    let _ = writeln!(s, "        l_ret = _call(left_obj, l_m, args)");
    let _ = writeln!(s, "        r_ret = _call(right_obj, r_m, args)");
    let _ = writeln!(
        s,
        "        l_st, r_st = _proj(left_obj, LEFT_FIELDS), _proj(right_obj, RIGHT_FIELDS)"
    );
    let _ = writeln!(s, "        if l_ret != r_ret or l_st != r_st:");
    let _ = writeln!(
        s,
        "            print('ILVM_PARITY_VERDICT: DIVERGED', json.dumps({{'trial': trial, 'step': step, 'action': canon, 'trace': trace, 'left_ret': l_ret, 'right_ret': r_ret, 'left_state': l_st, 'right_state': r_st}}))"
    );
    let _ = writeln!(s, "            sys.exit(1)");
    let _ = writeln!(
        s,
        "print('ILVM_PARITY_VERDICT: EQUIVALENT trials={} steps_per_trial={}')",
        opts.trials, opts.steps_per_trial
    );

    EmittedHarness {
        file_name: format!("parity_{}_vs_{}.py", left.module_name, right.module_name),
        content: s,
    }
}

fn emit_same_lang_js_parity(
    left: &ExtractedFsm,
    right: &ExtractedFsm,
    flows: &[AlignedFlow<'_>],
    fields: &[AlignedField<'_>],
    opts: &ParityReplayOptions,
) -> EmittedHarness {
    let mut s = String::new();
    let _ = writeln!(
        s,
        "// @generated by ILVM (`--emit parity-replay`, Same-Language Fast Path: TS/JS <-> TS/JS)"
    );
    let _ = writeln!(s, "import {{ pathToFileURL }} from 'node:url';");
    let _ = writeln!(
        s,
        "const leftMod = await import(pathToFileURL({:?}).href);",
        opts.left_source_path
    );
    let _ = writeln!(
        s,
        "const rightMod = await import(pathToFileURL({:?}).href);",
        opts.right_source_path
    );
    let _ = writeln!(
        s,
        "const LeftCls = leftMod[{:?}] ?? leftMod.default;",
        left.type_name
    );
    let _ = writeln!(
        s,
        "const RightCls = rightMod[{:?}] ?? rightMod.default;",
        right.type_name
    );
    let _ = writeln!(s, "function proj(obj, spec) {{");
    let _ = writeln!(s, "  const out = {{}};");
    let _ = writeln!(s, "  for (const [canon, attr, kind] of spec) {{");
    let _ = writeln!(s, "    const v = obj[attr];");
    let _ = writeln!(s, "    if (kind === 'presence') out[canon] = (v !== null && v !== undefined);");
    let _ = writeln!(s, "    else if (kind === 'occupancy') out[canon] = Boolean(v && (v.size ?? v.length ?? Object.keys(v).length) > 0);");
    let _ = writeln!(s, "    else if (kind === 'bool') out[canon] = Boolean(v);");
    let _ = writeln!(s, "    else out[canon] = String(v);");
    let _ = writeln!(s, "  }}");
    let _ = writeln!(s, "  return out;");
    let _ = writeln!(s, "}}");
    let _ = write!(s, "const LEFT_FIELDS = [");
    for f in fields {
        let kind = match f.left.domain {
            ExtractedFieldDomain::Bool => "bool",
            ExtractedFieldDomain::Presence => "presence",
            ExtractedFieldDomain::Occupancy => "occupancy",
            ExtractedFieldDomain::Enum { .. } => "enum",
        };
        let _ = write!(
            s,
            "[{:?}, {:?}, {:?}], ",
            f.canonical_name, f.left.source_name, kind
        );
    }
    let _ = writeln!(s, "];");
    let _ = write!(s, "const RIGHT_FIELDS = [");
    for f in fields {
        let kind = match f.right.domain {
            ExtractedFieldDomain::Bool => "bool",
            ExtractedFieldDomain::Presence => "presence",
            ExtractedFieldDomain::Occupancy => "occupancy",
            ExtractedFieldDomain::Enum { .. } => "enum",
        };
        let _ = write!(
            s,
            "[{:?}, {:?}, {:?}], ",
            f.canonical_name, f.right.source_name, kind
        );
    }
    let _ = writeln!(s, "];");
    let _ = write!(s, "const ACTIONS = [");
    for af in flows {
        let _ = write!(
            s,
            "[{:?}, {:?}, {:?}], ",
            af.canonical_name, af.left.source_name, af.right.source_name
        );
    }
    let _ = writeln!(s, "];");
    let _ = writeln!(s, "let seed = {}n;", opts.seed);
    let _ = writeln!(s, "function nextU64() {{");
    let _ = writeln!(s, "  seed = (seed + 0x9e3779b97f4a7c15n) & 0xffffffffffffffffn;");
    let _ = writeln!(s, "  let z = seed;");
    let _ = writeln!(s, "  z = ((z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n) & 0xffffffffffffffffn;");
    let _ = writeln!(s, "  z = ((z ^ (z >> 27n)) * 0x94d049bb133111ebn) & 0xffffffffffffffffn;");
    let _ = writeln!(s, "  return Number((z ^ (z >> 31n)) & 0xffffffffn);");
    let _ = writeln!(s, "}}");
    let _ = writeln!(s, "for (let trial = 0; trial < {}; trial++) {{", opts.trials);
    let _ = writeln!(s, "  const l = new LeftCls(); const r = new RightCls();");
    let _ = writeln!(s, "  for (let step = 0; step < {}; step++) {{", opts.steps_per_trial);
    let _ = writeln!(s, "    if (ACTIONS.length === 0) break;");
    let _ = writeln!(s, "    const [canon, lm, rm] = ACTIONS[nextU64() % ACTIONS.length];");
    let _ = writeln!(s, "    let lr, rr;");
    let _ = writeln!(s, "    try {{ lr = ['ok', JSON.stringify(l[lm]())]; }} catch (e) {{ lr = ['err', e?.name ?? 'Error']; }}");
    let _ = writeln!(s, "    try {{ rr = ['ok', JSON.stringify(r[rm]())]; }} catch (e) {{ rr = ['err', e?.name ?? 'Error']; }}");
    let _ = writeln!(s, "    const ls = JSON.stringify(proj(l, LEFT_FIELDS));");
    let _ = writeln!(s, "    const rs = JSON.stringify(proj(r, RIGHT_FIELDS));");
    let _ = writeln!(s, "    if (JSON.stringify(lr) !== JSON.stringify(rr) || ls !== rs) {{");
    let _ = writeln!(s, "      console.log('ILVM_PARITY_VERDICT: DIVERGED', JSON.stringify({{ trial, step, action: canon, lr, rr, ls, rs }}));");
    let _ = writeln!(s, "      process.exit(1);");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "  }}");
    let _ = writeln!(s, "}}");
    let _ = writeln!(
        s,
        "console.log('ILVM_PARITY_VERDICT: EQUIVALENT trials={} steps_per_trial={}');",
        opts.trials, opts.steps_per_trial
    );

    EmittedHarness {
        file_name: format!("parity_{}_vs_{}.mjs", left.module_name, right.module_name),
        content: s,
    }
}

fn emit_cross_lang_parity_bundle(
    left: &ExtractedFsm,
    right: &ExtractedFsm,
    flows: &[AlignedFlow<'_>],
    fields: &[AlignedField<'_>],
    opts: &ParityReplayOptions,
) -> Vec<EmittedHarness> {
    let mut files = Vec::new();

    // 1. Deterministic shared JSONL input workload (`parity_inputs.jsonl`)
    let mut inputs = String::new();
    let mut rng = opts.seed;
    for trial in 0..opts.trials {
        let mut seq = Vec::new();
        for _ in 0..opts.steps_per_trial {
            if flows.is_empty() {
                break;
            }
            rng = rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = rng;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            let r = z ^ (z >> 31);
            let idx = (r as usize) % flows.len();
            seq.push(format!("\"{}\"", flows[idx].canonical_name));
        }
        let _ = writeln!(
            inputs,
            "{{\"request_id\":\"req_{trial}\",\"features\":[\"parity_replay\"],\"actions\":[{}]}}",
            seq.join(",")
        );
    }
    files.push(EmittedHarness {
        file_name: "parity_inputs.jsonl".to_string(),
        content: inputs,
    });

    // 2. Left & Right concrete checkpoint trace runners (producing zero-PII JSONL for `ilvm trace diff`)
    let left_runner = emit_cross_side_runner(
        "left",
        left,
        &opts.left_source_path,
        flows,
        fields,
        true,
    );
    let right_runner = emit_cross_side_runner(
        "right",
        right,
        &opts.right_source_path,
        flows,
        fields,
        false,
    );

    let left_cmd = runner_exec_cmd(left.language, &left_runner.file_name, "trace_left.jsonl");
    let right_cmd = runner_exec_cmd(right.language, &right_runner.file_name, "trace_right.jsonl");

    files.push(left_runner);
    files.push(right_runner);

    // 3. One-command driver script piping both runners directly into `ilvm trace diff`
    let mut script = String::new();
    let _ = writeln!(script, "#!/usr/bin/env bash");
    let _ = writeln!(script, "set -euo pipefail");
    let _ = writeln!(script, "DIR=\"$(cd \"$(dirname \"$0\")\" && pwd)\"");
    let _ = writeln!(script, "cd \"$DIR\"");
    let _ = writeln!(script, "ILVM_BIN=\"${{ILVM_BIN:-ilvm}}\"");
    let _ = writeln!(script, "{left_cmd}");
    let _ = writeln!(script, "{right_cmd}");
    let _ = writeln!(
        script,
        "\"$ILVM_BIN\" trace diff trace_left.jsonl trace_right.jsonl"
    );
    files.push(EmittedHarness {
        file_name: "run_parity.sh".to_string(),
        content: script,
    });

    files
}

fn runner_exec_cmd(lang: Language, file: &str, out_jsonl: &str) -> String {
    match lang {
        Language::Python => format!("python3 {file} parity_inputs.jsonl {out_jsonl}"),
        Language::TypeScript => format!("node {file} parity_inputs.jsonl {out_jsonl}"),
        Language::Rust => {
            let bin = file.trim_end_matches(".rs");
            format!("rustc --edition 2021 {file} -o ./{bin} && ./{bin} parity_inputs.jsonl {out_jsonl}")
        }
        Language::Go => format!("go run {file} parity_inputs.jsonl {out_jsonl}"),
        Language::Java => format!("java {file} parity_inputs.jsonl {out_jsonl}"),
    }
}

fn emit_cross_side_runner(
    side: &str,
    fsm: &ExtractedFsm,
    source_path: &str,
    flows: &[AlignedFlow<'_>],
    fields: &[AlignedField<'_>],
    is_left: bool,
) -> EmittedHarness {
    match fsm.language {
        Language::Python => {
            let mut s = String::new();
            let _ = writeln!(s, "# @generated by ILVM cross-language parity runner ({side})");
            let _ = writeln!(s, "import importlib.util, json, sys, hashlib");
            let _ = writeln!(
                s,
                "spec = importlib.util.spec_from_file_location('_sut_{side}', {:?})",
                source_path
            );
            let _ = writeln!(s, "mod = importlib.util.module_from_spec(spec)");
            let _ = writeln!(s, "spec.loader.exec_module(mod)");
            let _ = writeln!(s, "Cls = getattr(mod, {:?})", fsm.type_name);
            let _ = write!(s, "FLOW_MAP = {{");
            for af in flows {
                let m = if is_left {
                    &af.left.source_name
                } else {
                    &af.right.source_name
                };
                let _ = write!(s, "{:?}: {:?}, ", af.canonical_name, m);
            }
            let _ = writeln!(s, "}}");
            let _ = write!(s, "FIELDS = [");
            for f in fields {
                let ef = if is_left { f.left } else { f.right };
                let kind = match ef.domain {
                    ExtractedFieldDomain::Bool => "bool",
                    ExtractedFieldDomain::Presence => "presence",
                    ExtractedFieldDomain::Occupancy => "occupancy",
                    ExtractedFieldDomain::Enum { .. } => "enum",
                };
                let _ = write!(s, "({:?}, {:?}, {:?}), ", f.canonical_name, ef.source_name, kind);
            }
            let _ = writeln!(s, "]");
            let _ = writeln!(s, "def proj(obj):");
            let _ = writeln!(s, "    out = {{}}");
            let _ = writeln!(s, "    for canon, attr, kind in FIELDS:");
            let _ = writeln!(s, "        val = getattr(obj, attr, None)");
            let _ = writeln!(s, "        if kind == 'presence': out[canon] = (val is not None)");
            let _ = writeln!(s, "        elif kind == 'occupancy': out[canon] = bool(val)");
            let _ = writeln!(s, "        elif kind == 'bool': out[canon] = bool(val)");
            let _ = writeln!(s, "        else: out[canon] = str(val)");
            let _ = writeln!(s, "    return out");
            let _ = writeln!(s, "with open(sys.argv[1]) as fin, open(sys.argv[2], 'w') as fout:");
            let _ = writeln!(s, "    for line in fin:");
            let _ = writeln!(s, "        if not line.strip(): continue");
            let _ = writeln!(s, "        req = json.loads(line)");
            let _ = writeln!(s, "        obj = Cls()");
            let _ = writeln!(s, "        for idx, act in enumerate(req['actions']):");
            let _ = writeln!(s, "            m = FLOW_MAP.get(act)");
            let _ = writeln!(s, "            if not m: continue");
            let _ = writeln!(s, "            try:");
            let _ = writeln!(s, "                res = getattr(obj, m)()");
            let _ = writeln!(s, "                outcome, raw = 'ok', json.dumps(res, sort_keys=True, default=str)");
            let _ = writeln!(s, "            except Exception as e:");
            let _ = writeln!(s, "                outcome, raw = 'err', type(e).__name__");
            let _ = writeln!(s, "            h = hashlib.sha256(raw.encode('utf-8')).hexdigest()[:16]");
            let _ = writeln!(s, "            rec = {{'request_id': req['request_id'], 'kind': 'checkpoint', 'checkpoint': f'step_{{idx}}:{{act}}', 'outcome': outcome, 'features': req.get('features', []), 'digest': {{'piece': 'return', 'len': len(raw.encode('utf-8')), 'hash': h, 'shape': 'json'}}, 'state': proj(obj)}}");
            let _ = writeln!(s, "            fout.write(json.dumps(rec) + '\\n')");
            EmittedHarness {
                file_name: format!("runner_{side}.py"),
                content: s,
            }
        }
        Language::TypeScript => {
            let mut s = String::new();
            let _ = writeln!(s, "// @generated by ILVM cross-language parity runner ({side})");
            let _ = writeln!(s, "import fs from 'node:fs';");
            let _ = writeln!(s, "import crypto from 'node:crypto';");
            let _ = writeln!(s, "import {{ pathToFileURL }} from 'node:url';");
            let _ = writeln!(
                s,
                "const mod = await import(pathToFileURL({:?}).href);",
                source_path
            );
            let _ = writeln!(s, "const Cls = mod[{:?}] ?? mod.default;", fsm.type_name);
            let _ = write!(s, "const FLOW_MAP = {{");
            for af in flows {
                let m = if is_left {
                    &af.left.source_name
                } else {
                    &af.right.source_name
                };
                let _ = write!(s, "{:?}: {:?}, ", af.canonical_name, m);
            }
            let _ = writeln!(s, "}};");
            let _ = write!(s, "const FIELDS = [");
            for f in fields {
                let ef = if is_left { f.left } else { f.right };
                let kind = match ef.domain {
                    ExtractedFieldDomain::Bool => "bool",
                    ExtractedFieldDomain::Presence => "presence",
                    ExtractedFieldDomain::Occupancy => "occupancy",
                    ExtractedFieldDomain::Enum { .. } => "enum",
                };
                let _ = write!(s, "[{:?}, {:?}, {:?}], ", f.canonical_name, ef.source_name, kind);
            }
            let _ = writeln!(s, "];");
            let _ = writeln!(s, "function proj(obj) {{");
            let _ = writeln!(s, "  const out = {{}};");
            let _ = writeln!(s, "  for (const [canon, attr, kind] of FIELDS) {{");
            let _ = writeln!(s, "    const v = obj[attr];");
            let _ = writeln!(s, "    if (kind === 'presence') out[canon] = (v !== null && v !== undefined);");
            let _ = writeln!(s, "    else if (kind === 'occupancy') out[canon] = Boolean(v && (v.size ?? v.length ?? Object.keys(v).length) > 0);");
            let _ = writeln!(s, "    else if (kind === 'bool') out[canon] = Boolean(v);");
            let _ = writeln!(s, "    else out[canon] = String(v);");
            let _ = writeln!(s, "  }}");
            let _ = writeln!(s, "  return out;");
            let _ = writeln!(s, "}}");
            let _ = writeln!(s, "const lines = fs.readFileSync(process.argv[2], 'utf8').split(/\\r?\\n/).filter(Boolean);");
            let _ = writeln!(s, "const out = [];");
            let _ = writeln!(s, "for (const line of lines) {{");
            let _ = writeln!(s, "  const req = JSON.parse(line);");
            let _ = writeln!(s, "  const obj = new Cls();");
            let _ = writeln!(s, "  req.actions.forEach((act, idx) => {{");
            let _ = writeln!(s, "    const m = FLOW_MAP[act]; if (!m) return;");
            let _ = writeln!(s, "    let outcome = 'ok', raw = 'null';");
            let _ = writeln!(s, "    try {{ const res = obj[m](); raw = JSON.stringify(res ?? null); }} catch (e) {{ outcome = 'err'; raw = e?.name ?? 'Error'; }}");
            let _ = writeln!(s, "    const h = crypto.createHash('sha256').update(raw, 'utf8').digest('hex').slice(0, 16);");
            let _ = writeln!(s, "    out.push(JSON.stringify({{ request_id: req.request_id, kind: 'checkpoint', checkpoint: `step_${{idx}}:${{act}}`, outcome, features: req.features ?? [], digest: {{ piece: 'return', len: Buffer.byteLength(raw, 'utf8'), hash: h, shape: 'json' }}, state: proj(obj) }}));");
            let _ = writeln!(s, "  }});");
            let _ = writeln!(s, "}}");
            let _ = writeln!(s, "fs.writeFileSync(process.argv[3], out.join('\\n') + '\\n');");
            EmittedHarness {
                file_name: format!("runner_{side}.mjs"),
                content: s,
            }
        }
        Language::Rust => {
            let mut s = String::new();
            let _ = writeln!(s, "// @generated by ILVM cross-language parity runner ({side})");
            let _ = writeln!(
                s,
                "#![allow(dead_code, unused_imports, unused_variables, unused_mut)]"
            );
            let _ = writeln!(s, "mod __sut {{");
            let _ = writeln!(s, "    include!({:?});", source_path);
            let _ = writeln!(s, "}}");
            let _ = writeln!(s, "fn main() {{");
            let _ = writeln!(s, "    let args: Vec<String> = std::env::args().collect();");
            let _ = writeln!(s, "    let input = std::fs::read_to_string(&args[1]).unwrap();");
            let _ = writeln!(s, "    let mut out = String::new();");
            let _ = writeln!(s, "    for (req_idx, line) in input.lines().enumerate() {{");
            let _ = writeln!(s, "        if line.trim().is_empty() {{ continue; }}");
            let ctor = match &fsm.ctor_name {
                Some(c) if fsm.ctor_params.is_empty() => format!("__sut::{}::{c}()", fsm.type_name),
                _ => format!("__sut::{}::default()", fsm.type_name),
            };
            let _ = writeln!(s, "        let mut obj = {ctor};");
            let _ = writeln!(s, "        let req_id = format!(\"req_{{req_idx}}\");");
            let _ = writeln!(s, "        let mut step_idx = 0usize;");
            let _ = writeln!(s, "        if let Some(a_start) = line.find(\"\\\"actions\\\":[\") {{");
            let _ = writeln!(s, "            let rest = &line[a_start + 11..];");
            let _ = writeln!(s, "            let inner = rest.split(']').next().unwrap_or(\"\");");
            let _ = writeln!(s, "            for tok in inner.split(',') {{");
            let _ = writeln!(s, "                let act = tok.trim().trim_matches('\"');");
            let _ = writeln!(s, "                if act.is_empty() {{ continue; }}");
            let _ = writeln!(s, "                match act {{");
            for af in flows {
                let ef = if is_left { af.left } else { af.right };
                let _ = writeln!(s, "                    {:?} => {{ let _ = obj.{}(); }}", af.canonical_name, ef.source_name);
            }
            let _ = writeln!(s, "                    _ => {{ continue; }}");
            let _ = writeln!(s, "                }}");
            let mut st_parts = Vec::new();
            for f in fields {
                let ef = if is_left { f.left } else { f.right };
                st_parts.push(format!(
                    "format!(\"\\\"{}\\\":{{}}\", {})",
                    f.canonical_name,
                    rust_project_field_expr("obj", ef)
                ));
            }
            let _ = writeln!(
                s,
                "                let st_fields: Vec<String> = vec![{}];",
                st_parts.join(", ")
            );
            let _ = writeln!(
                s,
                "                out.push_str(&format!(\"{{\\\"request_id\\\":\\\"{{}}\\\",\\\"kind\\\":\\\"checkpoint\\\",\\\"checkpoint\\\":\\\"step_{{}}:{{}}\\\",\\\"outcome\\\":\\\"ok\\\",\\\"features\\\":[\\\"parity_replay\\\"],\\\"state\\\":{{{{{{}}}}}}}}\\n\", req_id, step_idx, act, st_fields.join(\",\")));"
            );
            let _ = writeln!(s, "                step_idx += 1;");
            let _ = writeln!(s, "            }}");
            let _ = writeln!(s, "        }}");
            let _ = writeln!(s, "    }}");
            let _ = writeln!(s, "    std::fs::write(&args[2], out).unwrap();");
            let _ = writeln!(s, "}}");
            EmittedHarness {
                file_name: format!("runner_{side}.rs"),
                content: s,
            }
        }
        other => EmittedHarness {
            file_name: format!("runner_{side}_{:?}.txt", other).to_ascii_lowercase(),
            content: format!(
                "// Parity runner stub for {:?} type `{}` ({source_path})\n",
                other, fsm.type_name
            ),
        },
    }
}
