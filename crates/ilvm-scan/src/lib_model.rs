//! Declarative Pluggable Library Effect Models (Models-as-Data Plugins).
//!
//! Enables `ilvm-scan` to model opaque external Reactive & third-party state/resource
//! libraries (Project Reactor, RxJS, Effect.js, third-party locks, company RPC/SDKs)
//! WITHOUT hardcoding library heuristics in the scanner and WITHOUT permitting
//! unsound suppression/exemption hacks (`INV-ILVM-47`).
//!
//! Schema design guarantees:
//! - **Pure data, zero executable code**: strict zero-dependency TOML-subset parser.
//! - **No `suppress` / `ignore` / `exempt` directives**: attempting to declare any
//!   suppression directive fails closed with a parse error.
//! - **100% alpha-invariant on user identifiers**: models bind ONLY to external library
//!   type names and external API method names, gated by real file imports when `imports`
//!   is non-empty.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use crate::model::Language;

const BUILTIN_REACTOR_TOML: &str = include_str!("../../../models/reactor.toml");
const BUILTIN_RXJAVA_TOML: &str = include_str!("../../../models/rxjava.toml");
const BUILTIN_NETTY_TOML: &str = include_str!("../../../models/netty.toml");
const BUILTIN_RXJS_TOML: &str = include_str!("../../../models/rxjs.toml");
const BUILTIN_EFFECT_TOML: &str = include_str!("../../../models/effect.toml");
const BUILTIN_NODE_CLIENTS_TOML: &str = include_str!("../../../models/node-clients.toml");
const BUILTIN_PY_LOCKS_TOML: &str = include_str!("../../../models/py-locks.toml");
const BUILTIN_PY_ASYNC_CLIENTS_TOML: &str = include_str!("../../../models/py-async-clients.toml");
const BUILTIN_RUST_TOKIO_ECO_TOML: &str = include_str!("../../../models/rust-tokio-eco.toml");
const BUILTIN_GO_CLOUD_ECO_TOML: &str = include_str!("../../../models/go-cloud-eco.toml");

const FORBIDDEN_DIRECTIVES: &[&str] = &[
    "suppress",
    "suppress_findings",
    "ignore",
    "ignore_fields",
    "ignore_types",
    "exempt",
    "exempt_fields",
    "exempt_types",
    "allow_leak",
    "skip",
    "whitelist",
    "allowlist",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ModelLanguage {
    Any,
    Rust,
    TypeScript,
    Python,
    Go,
    Java,
}

impl ModelLanguage {
    pub fn matches(self, lang: Language) -> bool {
        match self {
            Self::Any => true,
            Self::Rust => lang == Language::Rust,
            Self::TypeScript => lang == Language::TypeScript,
            Self::Python => lang == Language::Python,
            Self::Go => lang == Language::Go,
            Self::Java => lang == Language::Java,
        }
    }

    fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_ascii_lowercase().as_str() {
            "any" | "*" => Ok(Self::Any),
            "rust" | "rs" => Ok(Self::Rust),
            "ts" | "typescript" | "js" | "javascript" => Ok(Self::TypeScript),
            "py" | "python" => Ok(Self::Python),
            "go" | "golang" => Ok(Self::Go),
            "java" => Ok(Self::Java),
            other => Err(format!(
                "invalid library language `{other}` (expected java|ts|python|rust|go|any)"
            )),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResourceTypeModel {
    /// External library type name (e.g. `Disposable`, `Disposable.Swap`, `Subscription`, `Fiber`).
    pub type_name: String,
    /// Methods that acquire/populate a handle or add an item to it (e.g. `subscribe`, `add`, `acquire`).
    pub acquire_calls: BTreeSet<String>,
    /// Instance methods that release/close/dispose the handle (e.g. `dispose`, `unsubscribe`, `release`).
    pub release_calls: BTreeSet<String>,
    /// Module/static calls that release a handle passed as argument 0 (e.g. `Fiber.interrupt`, `Scope.close`).
    pub static_release_calls: BTreeSet<String>,
    /// Reactive operator/guard calls that attach cancellation/teardown hooks (e.g. `doFinally`, `takeUntil`).
    pub cancel_guards: BTreeSet<String>,
    /// Terminal/blocking calls (e.g. `block`, `join`).
    pub terminal_calls: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateSinkModel {
    /// External state-sink type name (e.g. `Sinks.Many`, `Subject`, `Queue`).
    pub type_name: String,
    /// Methods that emit/mutate state into the sink (e.g. `tryEmitNext`, `next`, `offer`).
    pub mutate_calls: BTreeSet<String>,
    /// Instance methods that complete/terminate/close the sink (e.g. `tryEmitComplete`, `complete`, `shutdown`).
    pub terminal_calls: BTreeSet<String>,
    /// Module/static calls that terminate/shutdown a sink passed as argument 0 (e.g. `Queue.shutdown`).
    pub static_release_calls: BTreeSet<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LibraryModel {
    pub name: String,
    pub language: ModelLanguage,
    /// Import prefixes that activate this model for a source file. Empty means active for all files of `language`.
    pub imports: Vec<String>,
    pub resource_types: Vec<ResourceTypeModel>,
    pub state_sinks: Vec<StateSinkModel>,
}

/// Collection of loaded declarative library effect models.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LibraryModelRegistry {
    models: Vec<LibraryModel>,
}

/// Pre-indexed view of models active for a single source file (zero allocation on empty registry).
#[derive(Debug, Clone, Default)]
pub struct ActiveFileModels {
    /// Lowercased canonical type names -> `"handle"`.
    type_names: BTreeSet<String>,
    /// Instance methods that acquire or mutate a modeled resource/sink.
    populate_methods: BTreeSet<String>,
    /// Instance methods that release or terminate a modeled resource/sink.
    release_methods: BTreeSet<String>,
    /// Module/static `(receiver, method)` pairs (e.g. `("Fiber", "interrupt")`) that release arg 0.
    static_release_calls: BTreeSet<(String, String)>,
    /// Reactive cancellation/finally guard operators.
    cancel_guards: BTreeSet<String>,
    /// Per-type specific release methods (lowercased type -> method names).
    per_type_releases: BTreeMap<String, BTreeSet<String>>,
}

impl ActiveFileModels {
    pub fn is_empty(&self) -> bool {
        self.type_names.is_empty()
            && self.populate_methods.is_empty()
            && self.release_methods.is_empty()
            && self.static_release_calls.is_empty()
    }

    /// Returns `Some("handle")` if `ty` matches a declared `[[resource_type]]` or `[[state_sink]]`.
    pub fn classify_type(&self, ty: &str) -> Option<&'static str> {
        if self.type_names.is_empty() {
            return None;
        }
        for cand in extract_type_candidates(ty) {
            if self.type_names.contains(&cand) {
                return Some("handle");
            }
        }
        None
    }

    /// Returns `true` if `method` is a declared `acquire_calls` or `mutate_calls` method.
    pub fn is_populate_method(&self, method: &str) -> bool {
        self.populate_methods.contains(method)
    }

    /// Returns `true` if `method` is a declared `release_calls` or `terminal_calls` method.
    pub fn is_release_method(&self, method: &str) -> bool {
        self.release_methods.contains(method)
    }

    /// Returns `true` if `method` is a declared release method for a specific type `ty`.
    pub fn is_release_method_for_type(&self, ty: &str, method: &str) -> bool {
        if self.per_type_releases.is_empty() {
            return false;
        }
        for cand in extract_type_candidates(ty) {
            if self
                .per_type_releases
                .get(&cand)
                .is_some_and(|set| set.contains(method))
            {
                return true;
            }
        }
        false
    }

    /// Returns `true` if `receiver.method(field, ...)` is a declared `static_release_calls` release.
    pub fn is_static_release_call(&self, receiver: &str, method: &str) -> bool {
        self.static_release_calls
            .contains(&(receiver.to_string(), method.to_string()))
    }

    /// Returns `true` if `method` is a declared `cancel_guards` reactive operator.
    pub fn is_cancel_guard(&self, method: &str) -> bool {
        self.cancel_guards.contains(method)
    }
}

impl LibraryModelRegistry {
    pub fn empty() -> Self {
        Self { models: Vec::new() }
    }

    pub fn is_empty(&self) -> bool {
        self.models.is_empty()
    }

    pub fn len(&self) -> usize {
        self.models.len()
    }

    pub fn model_names(&self) -> Vec<&str> {
        self.models.iter().map(|m| m.name.as_str()).collect()
    }

    pub fn push(&mut self, model: LibraryModel) {
        if let Some(existing) = self
            .models
            .iter_mut()
            .find(|m| m.name == model.name && m.language == model.language)
        {
            *existing = model;
        } else {
            self.models.push(model);
        }
    }

    pub fn extend(&mut self, other: LibraryModelRegistry) {
        for m in other.models {
            self.push(m);
        }
    }

    /// Deterministic fingerprint used by CLI scan caching (`cache_options_fingerprint`).
    pub fn fingerprint(&self) -> String {
        if self.models.is_empty() {
            return "none".to_string();
        }
        let mut h: u64 = 0xcbf29ce484222325;
        let mix = |h: &mut u64, bytes: &[u8]| {
            for &b in bytes {
                *h ^= u64::from(b);
                *h = h.wrapping_mul(0x100000001b3);
            }
        };
        let mut sorted: Vec<&LibraryModel> = self.models.iter().collect();
        sorted.sort_by(|a, b| a.name.cmp(&b.name).then(a.language.cmp(&b.language)));
        for m in &sorted {
            mix(&mut h, m.name.as_bytes());
            mix(&mut h, &[0xff]);
            for imp in &m.imports {
                mix(&mut h, imp.as_bytes());
                mix(&mut h, &[0xfe]);
            }
            for rt in &m.resource_types {
                mix(&mut h, rt.type_name.as_bytes());
                for c in &rt.acquire_calls {
                    mix(&mut h, c.as_bytes());
                }
                for c in &rt.release_calls {
                    mix(&mut h, c.as_bytes());
                }
                for c in &rt.static_release_calls {
                    mix(&mut h, c.as_bytes());
                }
            }
            for ss in &m.state_sinks {
                mix(&mut h, ss.type_name.as_bytes());
                for c in &ss.mutate_calls {
                    mix(&mut h, c.as_bytes());
                }
                for c in &ss.terminal_calls {
                    mix(&mut h, c.as_bytes());
                }
                for c in &ss.static_release_calls {
                    mix(&mut h, c.as_bytes());
                }
            }
        }
        let names: Vec<&str> = sorted.iter().map(|m| m.name.as_str()).collect();
        format!("{}@{h:016x}", names.join("+"))
    }

    /// Built-in official plugin packs shipped with ILVM (10 packs spanning all 5 languages).
    pub fn from_builtin(name: &str) -> Result<Self, String> {
        let mut reg = Self::empty();
        match name.trim().to_ascii_lowercase().as_str() {
            "reactor" => reg.push(parse_model_toml(BUILTIN_REACTOR_TOML)?),
            "rxjava" => reg.push(parse_model_toml(BUILTIN_RXJAVA_TOML)?),
            "netty" => reg.push(parse_model_toml(BUILTIN_NETTY_TOML)?),
            "rxjs" => reg.push(parse_model_toml(BUILTIN_RXJS_TOML)?),
            "effect" | "effectjs" | "effect-ts" => reg.push(parse_model_toml(BUILTIN_EFFECT_TOML)?),
            "node-clients" | "node" => reg.push(parse_model_toml(BUILTIN_NODE_CLIENTS_TOML)?),
            "py-locks" | "pylocks" | "python-locks" => {
                reg.push(parse_model_toml(BUILTIN_PY_LOCKS_TOML)?)
            }
            "py-async-clients" | "py-async" => {
                reg.push(parse_model_toml(BUILTIN_PY_ASYNC_CLIENTS_TOML)?)
            }
            "rust-tokio-eco" | "tokio-eco" | "tokio" => {
                reg.push(parse_model_toml(BUILTIN_RUST_TOKIO_ECO_TOML)?)
            }
            "go-cloud-eco" | "go-cloud" => {
                reg.push(parse_model_toml(BUILTIN_GO_CLOUD_ECO_TOML)?)
            }
            "builtin" | "all" => {
                for src in [
                    BUILTIN_REACTOR_TOML,
                    BUILTIN_RXJAVA_TOML,
                    BUILTIN_NETTY_TOML,
                    BUILTIN_RXJS_TOML,
                    BUILTIN_EFFECT_TOML,
                    BUILTIN_NODE_CLIENTS_TOML,
                    BUILTIN_PY_LOCKS_TOML,
                    BUILTIN_PY_ASYNC_CLIENTS_TOML,
                    BUILTIN_RUST_TOKIO_ECO_TOML,
                    BUILTIN_GO_CLOUD_ECO_TOML,
                ] {
                    reg.push(parse_model_toml(src)?);
                }
            }
            other => {
                return Err(format!(
                    "unknown built-in library model `{other}` (available: reactor, rxjava, netty, rxjs, effect, node-clients, py-locks, py-async-clients, rust-tokio-eco, go-cloud-eco, builtin; or pass a .toml file/directory path)"
                ));
            }
        }
        Ok(reg)
    }

    /// Load one or more comma-separated presets, `.toml` files, or directories containing `*.toml`.
    pub fn load_from_spec(spec: &str) -> Result<Self, String> {
        let mut reg = Self::empty();
        for raw in spec.split(',') {
            let item = raw.trim();
            if item.is_empty() {
                continue;
            }
            let p = Path::new(item);
            if p.is_file() {
                let src = fs::read_to_string(p)
                    .map_err(|e| format!("failed to read library model `{}`: {e}", p.display()))?;
                let model = parse_model_toml(&src)
                    .map_err(|e| format!("invalid library model `{}`: {e}", p.display()))?;
                reg.push(model);
            } else if p.is_dir() {
                reg.extend(Self::load_dir(p)?);
            } else if item.ends_with(".toml") || item.contains('/') || item.contains('\\') {
                return Err(format!("library model path not found: `{item}`"));
            } else {
                reg.extend(Self::from_builtin(item)?);
            }
        }
        Ok(reg)
    }

    /// Load all `*.toml` models in a directory (sorted deterministically).
    pub fn load_dir(dir: &Path) -> Result<Self, String> {
        let mut paths = Vec::new();
        let entries = fs::read_dir(dir)
            .map_err(|e| format!("failed to read model directory `{}`: {e}", dir.display()))?;
        for entry in entries.flatten() {
            let p = entry.path();
            if p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("toml") {
                paths.push(p);
            }
        }
        paths.sort();
        let mut reg = Self::empty();
        for p in paths {
            let src = fs::read_to_string(&p)
                .map_err(|e| format!("failed to read library model `{}`: {e}", p.display()))?;
            let model = parse_model_toml(&src)
                .map_err(|e| format!("invalid library model `{}`: {e}", p.display()))?;
            reg.push(model);
        }
        Ok(reg)
    }

    /// Auto-discover repository-local plugins under `<target>/.ilvm/models/*.toml`
    /// (walking up to 3 parent directories if `<target>` is a subdirectory like `src/`).
    pub fn discover_in_target(target: &Path) -> Result<Self, String> {
        let start = if target.is_file() {
            target.parent().unwrap_or(target)
        } else {
            target
        };
        let mut cur = Some(start);
        for _ in 0..=3 {
            let Some(dir) = cur else { break };
            let candidate = dir.join(".ilvm").join("models");
            if candidate.is_dir() {
                return Self::load_dir(&candidate);
            }
            // Stop ascending at git repo root.
            if dir.join(".git").exists() {
                break;
            }
            cur = dir.parent();
        }
        Ok(Self::empty())
    }

    /// Resolve active models for a single `(language, source_text)` file using import gating.
    pub fn active_for_file(&self, lang: Language, src: &str) -> ActiveFileModels {
        if self.models.is_empty() {
            return ActiveFileModels::default();
        }
        let mut active = ActiveFileModels::default();
        for model in &self.models {
            if !model.language.matches(lang) {
                continue;
            }
            if !model.imports.is_empty() && !source_matches_any_import(lang, src, &model.imports) {
                continue;
            }
            for rt in &model.resource_types {
                register_type_name(&mut active.type_names, &rt.type_name);
                active
                    .populate_methods
                    .extend(rt.acquire_calls.iter().cloned());
                active
                    .release_methods
                    .extend(rt.release_calls.iter().cloned());
                active
                    .release_methods
                    .extend(rt.terminal_calls.iter().cloned());
                active
                    .cancel_guards
                    .extend(rt.cancel_guards.iter().cloned());
                for sc in &rt.static_release_calls {
                    if let Some((recv, meth)) = sc.split_once('.') {
                        active
                            .static_release_calls
                            .insert((recv.trim().to_string(), meth.trim().to_string()));
                    }
                }
                let mut rels = rt.release_calls.clone();
                rels.extend(rt.terminal_calls.iter().cloned());
                register_per_type_releases(&mut active.per_type_releases, &rt.type_name, &rels);
            }
            for ss in &model.state_sinks {
                register_type_name(&mut active.type_names, &ss.type_name);
                active
                    .populate_methods
                    .extend(ss.mutate_calls.iter().cloned());
                active
                    .release_methods
                    .extend(ss.terminal_calls.iter().cloned());
                for sc in &ss.static_release_calls {
                    if let Some((recv, meth)) = sc.split_once('.') {
                        active
                            .static_release_calls
                            .insert((recv.trim().to_string(), meth.trim().to_string()));
                    }
                }
                register_per_type_releases(
                    &mut active.per_type_releases,
                    &ss.type_name,
                    &ss.terminal_calls,
                );
            }
        }
        active
    }
}

fn register_type_name(out: &mut BTreeSet<String>, type_name: &str) {
    let trimmed = type_name.trim();
    if trimmed.is_empty() {
        return;
    }
    out.insert(trimmed.to_ascii_lowercase());
    if let Some((_, tail)) = trimmed.rsplit_once('.')
        && !tail.is_empty()
    {
        out.insert(tail.to_ascii_lowercase());
    }
    if let Some((_, tail)) = trimmed.rsplit_once("::")
        && !tail.is_empty()
    {
        out.insert(tail.to_ascii_lowercase());
    }
}

fn register_per_type_releases(
    out: &mut BTreeMap<String, BTreeSet<String>>,
    type_name: &str,
    rels: &BTreeSet<String>,
) {
    let mut keys = BTreeSet::new();
    register_type_name(&mut keys, type_name);
    for k in keys {
        out.entry(k).or_default().extend(rels.iter().cloned());
    }
}

/// Extract normalized candidate type identifiers from a language type annotation
/// (strips generics `<...>`, optional/pointer wrappers `| null`, `Option<...>`, `*T`, `[]`).
fn extract_type_candidates(ty: &str) -> Vec<String> {
    let mut out = Vec::new();
    let cleaned = ty.trim();
    if cleaned.is_empty() {
        return out;
    }
    // Split unions (`A | null`, `A | undefined`, `Optional[A]`) and generic args (`Option<A>`, `Sinks.Many<T>`)
    for piece in cleaned.split(['|', '&', ',', '[', ']', '(', ')']) {
        let p = piece.trim().trim_start_matches('*').trim_start_matches('&').trim();
        if p.is_empty() {
            continue;
        }
        // Strip trailing generics `<...>`
        let head = p.split('<').next().unwrap_or(p).trim();
        if !head.is_empty() {
            let low = head.to_ascii_lowercase();
            out.push(low.clone());
            if let Some((_, tail)) = low.rsplit_once('.')
                && !tail.is_empty()
            {
                out.push(tail.to_string());
            }
            if let Some((_, tail)) = low.rsplit_once("::")
                && !tail.is_empty()
            {
                out.push(tail.to_string());
            }
        }
        // Also inspect inner generic type arguments (e.g. `Option<Disposable>`, `Arc<Mutex<Lock>>`, `AtomicReference<Disposable>`)
        if let Some(open) = p.find('<')
            && let Some(close) = p.rfind('>')
            && close > open + 1
        {
            let inner = &p[open + 1..close];
            for sub in extract_type_candidates(inner) {
                out.push(sub);
            }
        }
    }
    out
}

/// Fast, zero-false-trigger import check gating library model activation to files
/// that genuinely import one of the declared library package prefixes.
fn source_matches_any_import(lang: Language, src: &str, imports: &[String]) -> bool {
    for line in src.lines() {
        let t = line.trim();
        let is_import_line = match lang {
            Language::Java => t.starts_with("import "),
            Language::TypeScript => {
                t.starts_with("import ")
                    || t.starts_with("import{")
                    || t.starts_with("export ")
                    || t.contains("require(")
            }
            Language::Python => t.starts_with("import ") || t.starts_with("from "),
            Language::Rust => t.starts_with("use ") || t.starts_with("extern crate "),
            Language::Go => {
                t.starts_with("import ")
                    || (t.starts_with('"') && t.ends_with('"'))
                    || t.contains("\"") && !t.starts_with("//") && !t.contains(":=")
            }
        };
        if !is_import_line {
            continue;
        }
        for imp in imports {
            if t.contains(imp.as_str()) {
                return true;
            }
        }
    }
    false
}

/// Strict zero-dependency parser for ILVM declarative Library Effect Models (`.toml`).
///
/// Rejects unknown sections/keys fail-closed and explicitly forbids any suppression/exemption
/// directive (`suppress`, `ignore`, `exempt`, `allow_leak`, `skip`, `whitelist`).
pub fn parse_model_toml(source: &str) -> Result<LibraryModel, String> {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    enum Section {
        None,
        Library,
        ResourceType,
        StateSink,
    }

    let mut section = Section::None;
    let mut name: Option<String> = None;
    let mut language: Option<ModelLanguage> = None;
    let mut imports: Vec<String> = Vec::new();
    let mut resource_types: Vec<ResourceTypeModel> = Vec::new();
    let mut state_sinks: Vec<StateSinkModel> = Vec::new();

    for (idx, raw_line) in source.lines().enumerate() {
        let line_no = idx + 1;
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with("[[") && line.ends_with("]]") {
            let sec = line[2..line.len() - 2].trim();
            match sec {
                "resource_type" => {
                    section = Section::ResourceType;
                    resource_types.push(ResourceTypeModel {
                        type_name: String::new(),
                        acquire_calls: BTreeSet::new(),
                        release_calls: BTreeSet::new(),
                        static_release_calls: BTreeSet::new(),
                        cancel_guards: BTreeSet::new(),
                        terminal_calls: BTreeSet::new(),
                    });
                }
                "state_sink" => {
                    section = Section::StateSink;
                    state_sinks.push(StateSinkModel {
                        type_name: String::new(),
                        mutate_calls: BTreeSet::new(),
                        terminal_calls: BTreeSet::new(),
                        static_release_calls: BTreeSet::new(),
                    });
                }
                other if is_forbidden_directive(other) => {
                    return Err(format!(
                        "line {line_no}: forbidden section `[[{other}]]`: library models may only declare transition effects (acquire/release/mutate/terminal/cancel_guard), never suppression or exemption rules"
                    ));
                }
                other => {
                    return Err(format!("line {line_no}: unknown section `[[{other}]]`"));
                }
            }
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            let sec = line[1..line.len() - 1].trim();
            match sec {
                "library" => section = Section::Library,
                other if is_forbidden_directive(other) => {
                    return Err(format!(
                        "line {line_no}: forbidden section `[{other}]`: library models may only declare transition effects, never suppression or exemption rules"
                    ));
                }
                other => {
                    return Err(format!("line {line_no}: unknown section `[{other}]`"));
                }
            }
            continue;
        }

        let Some((raw_key, raw_val)) = line.split_once('=') else {
            return Err(format!("line {line_no}: expected `key = value`, got `{line}`"));
        };
        let key = raw_key.trim();
        let val = raw_val.trim();

        if is_forbidden_directive(key) {
            return Err(format!(
                "line {line_no}: forbidden directive `{key}`: library models may only declare transition effects (acquire/release/mutate/terminal/cancel_guard), never suppression or exemption rules"
            ));
        }

        match section {
            Section::None => {
                return Err(format!(
                    "line {line_no}: key `{key}` appeared before `[library]` header"
                ));
            }
            Section::Library => match key {
                "name" => name = Some(parse_toml_string(val, line_no)?),
                "language" => language = Some(ModelLanguage::parse(&parse_toml_string(val, line_no)?)?),
                "imports" => imports = parse_toml_string_array(val, line_no)?,
                other => {
                    return Err(format!(
                        "line {line_no}: unknown key `{other}` in `[library]`"
                    ));
                }
            },
            Section::ResourceType => {
                let cur = resource_types
                    .last_mut()
                    .ok_or_else(|| format!("line {line_no}: internal section state error"))?;
                match key {
                    "type" => cur.type_name = parse_toml_string(val, line_no)?,
                    "acquire_calls" => cur.acquire_calls.extend(parse_toml_string_array(val, line_no)?),
                    "release_calls" => cur.release_calls.extend(parse_toml_string_array(val, line_no)?),
                    "static_release_calls" => cur
                        .static_release_calls
                        .extend(parse_toml_string_array(val, line_no)?),
                    "cancel_guards" => cur.cancel_guards.extend(parse_toml_string_array(val, line_no)?),
                    "terminal_calls" => cur
                        .terminal_calls
                        .extend(parse_toml_string_array(val, line_no)?),
                    other => {
                        return Err(format!(
                            "line {line_no}: unknown key `{other}` in `[[resource_type]]`"
                        ));
                    }
                }
            }
            Section::StateSink => {
                let cur = state_sinks
                    .last_mut()
                    .ok_or_else(|| format!("line {line_no}: internal section state error"))?;
                match key {
                    "type" => cur.type_name = parse_toml_string(val, line_no)?,
                    "mutate_calls" => cur.mutate_calls.extend(parse_toml_string_array(val, line_no)?),
                    "terminal_calls" => cur
                        .terminal_calls
                        .extend(parse_toml_string_array(val, line_no)?),
                    "static_release_calls" => cur
                        .static_release_calls
                        .extend(parse_toml_string_array(val, line_no)?),
                    other => {
                        return Err(format!(
                            "line {line_no}: unknown key `{other}` in `[[state_sink]]`"
                        ));
                    }
                }
            }
        }
    }

    let name = name.ok_or_else(|| "missing required `[library] name = \"...\"`".to_string())?;
    let language = language.unwrap_or(ModelLanguage::Any);
    for rt in &resource_types {
        if rt.type_name.trim().is_empty() {
            return Err("every `[[resource_type]]` entry requires a non-empty `type`".to_string());
        }
    }
    for ss in &state_sinks {
        if ss.type_name.trim().is_empty() {
            return Err("every `[[state_sink]]` entry requires a non-empty `type`".to_string());
        }
    }
    if resource_types.is_empty() && state_sinks.is_empty() {
        return Err(format!(
            "library model `{name}` must declare at least one `[[resource_type]]` or `[[state_sink]]`"
        ));
    }

    Ok(LibraryModel {
        name,
        language,
        imports,
        resource_types,
        state_sinks,
    })
}

fn is_forbidden_directive(key: &str) -> bool {
    let low = key.trim().to_ascii_lowercase();
    FORBIDDEN_DIRECTIVES.iter().any(|&f| low == f || low.starts_with("suppress") || low.starts_with("exempt") || low.starts_with("ignore"))
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_str = false;
    let mut quote = '"';
    let mut escaped = false;
    for (i, ch) in line.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if ch == '\\' && quote == '"' {
                escaped = true;
            } else if ch == quote {
                in_str = false;
            }
        } else if ch == '"' || ch == '\'' {
            in_str = true;
            quote = ch;
        } else if ch == '#' {
            return &line[..i];
        }
    }
    line
}

fn parse_toml_string(val: &str, line_no: usize) -> Result<String, String> {
    let t = val.trim();
    if t.len() >= 2 && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\''))) {
        Ok(t[1..t.len() - 1].to_string())
    } else {
        Err(format!("line {line_no}: expected quoted string, got `{val}`"))
    }
}

fn parse_toml_string_array(val: &str, line_no: usize) -> Result<Vec<String>, String> {
    let t = val.trim();
    if !(t.starts_with('[') && t.ends_with(']')) {
        return Err(format!("line {line_no}: expected string array `[...]`, got `{val}`"));
    }
    let inner = t[1..t.len() - 1].trim();
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut items = Vec::new();
    let mut cur = String::new();
    let mut in_str = false;
    let mut quote = '"';
    let mut escaped = false;
    for ch in inner.chars() {
        if in_str {
            if escaped {
                cur.push(ch);
                escaped = false;
            } else if ch == '\\' && quote == '"' {
                escaped = true;
            } else if ch == quote {
                in_str = false;
                cur.push(ch);
            } else {
                cur.push(ch);
            }
        } else if ch == '"' || ch == '\'' {
            in_str = true;
            quote = ch;
            cur.push(ch);
        } else if ch == ',' {
            let piece = cur.trim();
            if !piece.is_empty() {
                items.push(parse_toml_string(piece, line_no)?);
            }
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    if in_str {
        return Err(format!("line {line_no}: unterminated string in array"));
    }
    let tail = cur.trim();
    if !tail.is_empty() {
        items.push(parse_toml_string(tail, line_no)?);
    }
    Ok(items)
}
