use std::collections::{BTreeMap, BTreeSet, VecDeque};

use oxc_allocator::Allocator;
use oxc_ast::ast::{Declaration, ExportDefaultDeclarationKind, Statement};
use oxc_parser::Parser;
use oxc_span::SourceType;
use rustpython_parser::ast::Stmt as PyStmt;
use rustpython_parser::{Mode, parse as py_parse};
use syn::{Item, Type};

use crate::detect_language;
use crate::go_parser::parse_go_file;
use crate::java_parser::parse_java_file;
use crate::model::Language;

/// Reusable per-method clear summary stored in the lightweight workspace index
/// so cross-file `super.close()`, inherited helpers, and Rust wrapper delegations
/// can propagate cleanup facts without running a host compiler.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct MethodClearSummary {
    pub clears: BTreeSet<String>,
    pub whole_clears: BTreeSet<String>,
    pub bulk_clears: BTreeSet<String>,
}

/// Normalize path separators to `/` and strip leading `./`.
pub fn normalize_rel_path(path: &str) -> String {
    let mut s = path.replace('\\', "/");
    while let Some(rest) = s.strip_prefix("./") {
        s = rest.to_string();
    }
    s
}

/// Return the parent directory of a normalized relative path (`""` if top-level).
pub fn parent_dir(path: &str) -> String {
    let norm = normalize_rel_path(path);
    match norm.rfind('/') {
        Some(idx) => norm[..idx].to_string(),
        None => String::new(),
    }
}

/// Strip a `.rs` suffix from a normalized path.
fn rust_file_stem(path: &str) -> String {
    let norm = normalize_rel_path(path);
    norm.strip_suffix(".rs").unwrap_or(&norm).to_string()
}

/// Pure structural Rust module-family proximity check (zero I/O, zero compiler):
/// two `.rs` files belong to the same module family when they share a parent directory
/// (`src/client/mod.rs` & `src/client/conn.rs`) or one is the parent module file of the
/// other's directory (`src/client.rs` & `src/client/conn.rs`).
pub(crate) fn rust_same_module_family(a: &str, b: &str) -> bool {
    let dir_a = parent_dir(a);
    let dir_b = parent_dir(b);
    if dir_a == dir_b {
        return true;
    }
    let stem_a = rust_file_stem(a);
    let stem_b = rust_file_stem(b);
    stem_a == dir_b || stem_b == dir_a
}

/// Peel standard Rust smart-pointer / synchronization wrappers around an inner user struct:
/// e.g. `Arc<Mutex<ConnInner>>` -> `Some("ConnInner")`, `Arc<tokio::sync::RwLock<Shared<T>>>` -> `Some("Shared")`,
/// `Box<Inner>` -> `Some("Inner")`, or a direct non-std struct field `Inner` -> `Some("Inner")`.
pub(crate) fn peel_rust_wrapper_inner_type(ty: &str) -> Option<String> {
    let mut cur = ty.trim();
    loop {
        if let Some(rest) = cur.strip_prefix('&') {
            cur = rest.trim_start_matches("mut").trim();
            continue;
        }
        let (outer_raw, inner_args) = match cur.find('<') {
            Some(idx) if cur.ends_with('>') => (&cur[..idx], Some(&cur[idx + 1..cur.len() - 1])),
            _ => (cur, None),
        };
        let outer_base = outer_raw.rsplit("::").next().unwrap_or(outer_raw).trim();
        if matches!(
            outer_base,
            "Arc"
                | "Rc"
                | "Box"
                | "Mutex"
                | "RwLock"
                | "RefCell"
                | "Cell"
                | "Pin"
                | "Weak"
                | "Option"
        ) {
            let args = inner_args?;
            // Take the first top-level generic argument (ignoring lifetimes like `'a, Inner`)
            cur = first_non_lifetime_generic_arg(args)?;
            continue;
        }
        if outer_base.is_empty()
            || !outer_base
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_uppercase())
            || is_std_non_struct_wrapper_leaf(outer_base)
        {
            return None;
        }
        return Some(outer_base.to_string());
    }
}

fn first_non_lifetime_generic_arg(args: &str) -> Option<&str> {
    let mut depth = 0usize;
    let mut start = 0usize;
    for (idx, ch) in args.char_indices() {
        match ch {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                let part = args[start..idx].trim();
                if !part.is_empty() && !part.starts_with('\'') {
                    return Some(part);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let last = args[start..].trim();
    if !last.is_empty() && !last.starts_with('\'') {
        Some(last)
    } else {
        None
    }
}

fn is_std_non_struct_wrapper_leaf(base: &str) -> bool {
    matches!(
        base,
        "String"
            | "Vec"
            | "VecDeque"
            | "HashMap"
            | "BTreeMap"
            | "HashSet"
            | "BTreeSet"
            | "DashMap"
            | "IndexMap"
            | "LinkedList"
            | "BinaryHeap"
            | "Option"
            | "Result"
            | "JoinHandle"
            | "AbortHandle"
            | "AbortOnDropHandle"
            | "Sender"
            | "Receiver"
            | "UnboundedSender"
            | "UnboundedReceiver"
            | "Notify"
            | "Condvar"
            | "Semaphore"
            | "Barrier"
            | "CancellationToken"
            | "AtomicBool"
            | "AtomicU8"
            | "AtomicU16"
            | "AtomicU32"
            | "AtomicU64"
            | "AtomicUsize"
            | "AtomicI8"
            | "AtomicI16"
            | "AtomicI32"
            | "AtomicI64"
            | "AtomicIsize"
            | "OnceLock"
            | "OnceCell"
            | "PathBuf"
            | "Path"
            | "Duration"
            | "Instant"
            | "SocketAddr"
            | "TcpStream"
            | "File"
            | "Child"
            | "OwnedFd"
            | "RawFd"
            | "Other"
            | "PhantomData"
    )
}

/// Strip TypeScript / JavaScript file extension to produce a canonical import stem.
pub(crate) fn ts_file_stem(path: &str) -> String {
    let norm = normalize_rel_path(path);
    for ext in [".tsx", ".mts", ".cts", ".ts", ".mjs", ".cjs", ".jsx", ".js"] {
        if let Some(stem) = norm.strip_suffix(ext) {
            return stem.to_string();
        }
    }
    norm
}

/// Resolve a relative TypeScript/JS import specifier (`./base.js`, `../common/transport`)
/// against `from_file` into a normalized workspace stem (`src/common/transport`).
pub(crate) fn resolve_ts_relative_import(from_file: &str, specifier: &str) -> Option<String> {
    if !specifier.starts_with("./") && !specifier.starts_with("../") && specifier != "." {
        return None;
    }
    let base_dir = parent_dir(from_file);
    let mut parts: Vec<&str> = if base_dir.is_empty() {
        Vec::new()
    } else {
        base_dir.split('/').filter(|p| !p.is_empty()).collect()
    };
    let clean_spec = ts_file_stem(specifier);
    for seg in clean_spec.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    if parts.is_empty() {
        None
    } else {
        Some(parts.join("/"))
    }
}

/// Match a resolved TS import stem against a map of `stem -> file_idx`
/// (supports both direct `foo/bar` and directory index `foo/bar/index`).
pub(crate) fn lookup_ts_stem(
    stem_to_file: &BTreeMap<String, usize>,
    resolved_stem: &str,
) -> Option<usize> {
    if let Some(&idx) = stem_to_file.get(resolved_stem) {
        return Some(idx);
    }
    let index_stem = format!("{resolved_stem}/index");
    stem_to_file.get(&index_stem).copied()
}

/// Strip `.py` suffix from a Python path to produce a canonical `/` stem.
pub(crate) fn py_file_stem(path: &str) -> String {
    let norm = normalize_rel_path(path);
    norm.strip_suffix(".py").unwrap_or(&norm).to_string()
}

/// Resolve a Python `from ... import ...` module reference (`level` leading dots + optional dotted `module`)
/// against `from_file` and the workspace's `stem -> file_idx` table.
pub(crate) fn resolve_py_import_file(
    from_file: &str,
    level: usize,
    module: Option<&str>,
    stem_to_file: &BTreeMap<String, usize>,
) -> Option<usize> {
    if level > 0 {
        let base_dir = parent_dir(from_file);
        let mut parts: Vec<&str> = if base_dir.is_empty() {
            Vec::new()
        } else {
            base_dir.split('/').filter(|p| !p.is_empty()).collect()
        };
        // level == 1 means current package dir; level == 2 pops 1 parent dir, etc.
        for _ in 1..level {
            parts.pop();
        }
        if let Some(m) = module {
            for seg in m.split('.').filter(|s| !s.is_empty()) {
                parts.push(seg);
            }
        }
        let stem = parts.join("/");
        if let Some(&idx) = stem_to_file.get(&stem) {
            return Some(idx);
        }
        let init_stem = if stem.is_empty() {
            "__init__".to_string()
        } else {
            format!("{stem}/__init__")
        };
        return stem_to_file.get(&init_stem).copied();
    }

    // Absolute dotted import: e.g. `from pkg.core.base import Base` -> match suffix `pkg/core/base`
    let mod_str = module?;
    if mod_str.is_empty() {
        return None;
    }
    let rel_mod = mod_str.replace('.', "/");
    if let Some(&idx) = stem_to_file.get(&rel_mod) {
        return Some(idx);
    }
    let init_mod = format!("{rel_mod}/__init__");
    if let Some(&idx) = stem_to_file.get(&init_mod) {
        return Some(idx);
    }
    let suffix = format!("/{rel_mod}");
    let init_suffix = format!("/{rel_mod}/__init__");
    let matches: Vec<usize> = stem_to_file
        .iter()
        .filter(|(k, _)| k.ends_with(&suffix) || k.ends_with(&init_suffix))
        .map(|(_, &idx)| idx)
        .collect();
    if matches.len() == 1 {
        Some(matches[0])
    } else {
        None
    }
}

/// Normalize Go package key (`(parent_dir, package_name)`) for zero-build multi-file
/// receiver & embedded struct resolution across `.go` files in the same package.
pub(crate) fn go_package_key(file: &str, package_name: &str) -> (String, String) {
    (parent_dir(file), package_name.to_string())
}

/// Strip pointer/package qualifiers from a Go type expression (`*pkg.Conn` -> `Conn`).
pub(crate) fn go_base_type_name(ty: &str) -> String {
    let mut cur = ty.trim();
    while let Some(rest) = cur.strip_prefix('*') {
        cur = rest.trim();
    }
    if let Some(idx) = cur.find('[') {
        cur = &cur[..idx];
    }
    cur.rsplit('.').next().unwrap_or(cur).trim().to_string()
}

/// Normalize a Java simple class name by removing generic parameters and package prefix
/// (`com.example.BaseConn<T>` -> `BaseConn`).
pub(crate) fn java_simple_type_name(ty: &str) -> String {
    let trimmed = ty.trim();
    let without_gen = match trimmed.find('<') {
        Some(idx) => &trimmed[..idx],
        None => trimmed,
    };
    let without_arr = without_gen.trim_end_matches("[]").trim();
    without_arr
        .rsplit('.')
        .next()
        .unwrap_or(without_arr)
        .trim()
        .to_string()
}

// ---------------------------------------------------------------------------
// Incremental Multi-File Workspace Index & Dependency Slicer (Issue #9)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Default)]
struct FileMeta {
    lang: Option<Language>,
    package: String,
    declared_types: BTreeSet<String>,
    referenced_types: BTreeSet<String>,
    ts_rel_imports: Vec<String>,
    py_imports: Vec<(usize, Option<String>)>,
    java_imports: Vec<(String, bool)>,
}

/// Incremental, zero-I/O, deterministic 5-language workspace index used by `ilvm lsp`
/// to resolve cross-file types, split `impl`s / receiver methods, superclasses, and
/// trait/interface contracts while scoping per-save analysis to the affected dependency slice.
#[derive(Debug, Clone, Default)]
pub struct WorkspaceFileIndex {
    sources: BTreeMap<String, String>,
    metas: BTreeMap<String, FileMeta>,
    ts_stems: BTreeMap<String, String>,
    py_stems: BTreeMap<String, String>,
    type_to_files: BTreeMap<(Language, String), BTreeSet<String>>,
    java_fqcn_to_file: BTreeMap<String, String>,
}

impl WorkspaceFileIndex {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.sources.len()
    }

    pub fn is_empty(&self) -> bool {
        self.sources.is_empty()
    }

    pub fn get(&self, rel_path: &str) -> Option<&str> {
        let norm = normalize_rel_path(rel_path);
        self.sources.get(&norm).map(String::as_str)
    }

    pub fn all_files(&self) -> Vec<(&str, &str)> {
        self.sources
            .iter()
            .map(|(k, v)| (k.as_str(), v.as_str()))
            .collect()
    }

    pub fn all_paths(&self) -> Vec<String> {
        self.sources.keys().cloned().collect()
    }

    /// Incrementally insert or update a single file's text and lightweight AST symbol metadata.
    pub fn upsert_file(&mut self, rel_path: &str, text: String) {
        let norm = normalize_rel_path(rel_path);
        self.remove_meta_indices(&norm);
        let meta = extract_file_meta(&norm, &text);
        self.insert_meta_indices(&norm, &meta);
        self.sources.insert(norm.clone(), text);
        self.metas.insert(norm, meta);
    }

    /// Remove a file from the workspace index.
    pub fn remove_file(&mut self, rel_path: &str) {
        let norm = normalize_rel_path(rel_path);
        self.remove_meta_indices(&norm);
        self.sources.remove(&norm);
        self.metas.remove(&norm);
    }

    fn remove_meta_indices(&mut self, norm: &str) {
        let Some(old) = self.metas.get(norm) else {
            return;
        };
        if let Some(lang) = old.lang {
            for ty in &old.declared_types {
                if let Some(set) = self.type_to_files.get_mut(&(lang, ty.clone())) {
                    set.remove(norm);
                    if set.is_empty() {
                        self.type_to_files.remove(&(lang, ty.clone()));
                    }
                }
            }
            if lang == Language::TypeScript {
                self.ts_stems.remove(&ts_file_stem(norm));
            } else if lang == Language::Python {
                self.py_stems.remove(&py_file_stem(norm));
            } else if lang == Language::Java {
                for ty in &old.declared_types {
                    let fqcn = if old.package.is_empty() {
                        ty.clone()
                    } else {
                        format!("{}.{}", old.package, ty)
                    };
                    self.java_fqcn_to_file.remove(&fqcn);
                }
            }
        }
    }

    fn insert_meta_indices(&mut self, norm: &str, meta: &FileMeta) {
        let Some(lang) = meta.lang else {
            return;
        };
        for ty in &meta.declared_types {
            self.type_to_files
                .entry((lang, ty.clone()))
                .or_default()
                .insert(norm.to_string());
        }
        if lang == Language::TypeScript {
            self.ts_stems.insert(ts_file_stem(norm), norm.to_string());
        } else if lang == Language::Python {
            self.py_stems.insert(py_file_stem(norm), norm.to_string());
        } else if lang == Language::Java {
            for ty in &meta.declared_types {
                let fqcn = if meta.package.is_empty() {
                    ty.clone()
                } else {
                    format!("{}.{}", meta.package, ty)
                };
                self.java_fqcn_to_file.insert(fqcn, norm.to_string());
            }
        }
    }

    /// Return the language-scoped dependency slice `(rel_path, source_text)` needed to analyze
    /// `rel_path` accurately across split-file impls, superclasses, embedded structs, wrappers,
    /// and multi-object delegations — without re-scanning unrelated files in large repositories.
    pub fn related_files_for(&self, rel_path: &str) -> Vec<(&str, &str)> {
        let norm = normalize_rel_path(rel_path);
        let Some(target_meta) = self.metas.get(&norm) else {
            return Vec::new();
        };
        let Some(lang) = target_meta.lang else {
            return self
                .sources
                .get_key_value(&norm)
                .map(|(k, v)| vec![(k.as_str(), v.as_str())])
                .unwrap_or_default();
        };

        let mut selected: BTreeSet<String> = BTreeSet::new();
        let mut queue: VecDeque<(String, usize)> = VecDeque::new();
        selected.insert(norm.clone());
        queue.push_back((norm.clone(), 0));

        // Priority 1: 1-hop direct split-file impls / superclasses / explicit relative imports
        // (ensures split-file structs+impls and base<->sub classes are ALWAYS included first).
        const MAX_SLICE_FILES: usize = 24;
        for nb in self.direct_related_neighbors(&norm, lang) {
            if selected.len() >= MAX_SLICE_FILES {
                break;
            }
            if selected.insert(nb.clone()) {
                queue.push_back((nb, 1));
            }
        }
        for dep in self.direct_reverse_dependents(&norm, lang) {
            if selected.len() >= MAX_SLICE_FILES {
                break;
            }
            if selected.insert(dep.clone()) {
                queue.push_back((dep, 1));
            }
        }

        // Priority 2: 2-hop transitive imports/base-classes within bounded budget
        while let Some((cur, depth)) = queue.pop_front() {
            if depth >= 2 || selected.len() >= MAX_SLICE_FILES {
                continue;
            }
            for nb in self.direct_related_neighbors(&cur, lang) {
                if selected.len() >= MAX_SLICE_FILES {
                    break;
                }
                if selected.insert(nb.clone()) {
                    queue.push_back((nb, depth + 1));
                }
            }
        }

        selected
            .into_iter()
            .filter_map(|p| self.sources.get_key_value(&p).map(|(k, v)| (k.as_str(), v.as_str())))
            .collect()
    }

    /// Return other workspace files that depend on `rel_path` (e.g. subclasses, split-file
    /// receiver/impl peers, importers) so the LSP can re-publish diagnostics for open dependents
    /// when a base class or shared type is edited.
    pub fn dependent_paths(&self, rel_path: &str) -> Vec<String> {
        let norm = normalize_rel_path(rel_path);
        let Some(lang) = self.metas.get(&norm).and_then(|m| m.lang) else {
            return Vec::new();
        };
        let mut out = self.direct_reverse_dependents(&norm, lang);
        out.remove(&norm);
        out.into_iter().collect()
    }

    fn direct_related_neighbors(&self, cur: &str, lang: Language) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let Some(meta) = self.metas.get(cur) else {
            return out;
        };
        let cur_dir = parent_dir(cur);

        match lang {
            Language::Rust => {
                // Only pull same-module-family or workspace peers that share a declared/referenced type
                for (other, om) in &self.metas {
                    if om.lang != Some(Language::Rust) || other == cur {
                        continue;
                    }
                    if rust_same_module_family(cur, other) && metas_share_type(meta, om) {
                        out.insert(other.clone());
                    }
                }
                for ty in &meta.referenced_types {
                    if let Some(files) = self.type_to_files.get(&(Language::Rust, ty.clone())) {
                        for f in files {
                            if f != cur {
                                out.insert(f.clone());
                            }
                        }
                    }
                }
            }
            Language::TypeScript => {
                let stem_index: BTreeMap<String, usize> = self
                    .ts_stems
                    .keys()
                    .enumerate()
                    .map(|(i, s)| (s.clone(), i))
                    .collect();
                let stem_paths: Vec<&String> = self.ts_stems.values().collect();
                for spec in &meta.ts_rel_imports {
                    if let Some(resolved) = resolve_ts_relative_import(cur, spec)
                        && let Some(idx) = lookup_ts_stem(&stem_index, &resolved)
                        && let Some(path) = stem_paths.get(idx)
                    {
                        out.insert((*path).clone());
                    }
                }
                for ty in &meta.referenced_types {
                    if let Some(files) = self.type_to_files.get(&(Language::TypeScript, ty.clone()))
                    {
                        out.extend(files.iter().cloned());
                    }
                }
            }
            Language::Python => {
                let stem_index: BTreeMap<String, usize> = self
                    .py_stems
                    .keys()
                    .enumerate()
                    .map(|(i, s)| (s.clone(), i))
                    .collect();
                let stem_paths: Vec<&String> = self.py_stems.values().collect();
                for (level, module) in &meta.py_imports {
                    if let Some(idx) =
                        resolve_py_import_file(cur, *level, module.as_deref(), &stem_index)
                        && let Some(path) = stem_paths.get(idx)
                    {
                        out.insert((*path).clone());
                    }
                }
                for ty in &meta.referenced_types {
                    if let Some(files) = self.type_to_files.get(&(Language::Python, ty.clone())) {
                        out.extend(files.iter().cloned());
                    }
                }
            }
            Language::Go => {
                for (other, om) in &self.metas {
                    if om.lang != Some(Language::Go) || other == cur {
                        continue;
                    }
                    if parent_dir(other) == cur_dir
                        && om.package == meta.package
                        && metas_share_type(meta, om)
                    {
                        out.insert(other.clone());
                    }
                }
                for ty in &meta.referenced_types {
                    if let Some(files) = self.type_to_files.get(&(Language::Go, ty.clone())) {
                        out.extend(files.iter().cloned());
                    }
                }
            }
            Language::Java => {
                for (other, om) in &self.metas {
                    if om.lang != Some(Language::Java) || other == cur {
                        continue;
                    }
                    let same_pkg = (!meta.package.is_empty() && om.package == meta.package)
                        || parent_dir(other) == cur_dir;
                    if same_pkg && metas_share_type(meta, om) {
                        out.insert(other.clone());
                    }
                }
                for (imp_path, is_wild) in &meta.java_imports {
                    if *is_wild {
                        let pkg = imp_path.trim_end_matches(".*");
                        for (other, om) in &self.metas {
                            if om.lang == Some(Language::Java)
                                && om.package == pkg
                                && metas_share_type(meta, om)
                            {
                                out.insert(other.clone());
                            }
                        }
                    } else if let Some(path) = self.java_fqcn_to_file.get(imp_path) {
                        out.insert(path.clone());
                    }
                }
                for ty in &meta.referenced_types {
                    if let Some(files) = self.type_to_files.get(&(Language::Java, ty.clone())) {
                        out.extend(files.iter().cloned());
                    }
                }
            }
        }

        out
    }

    fn direct_reverse_dependents(&self, target: &str, lang: Language) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let Some(target_meta) = self.metas.get(target) else {
            return out;
        };

        for (other, om) in &self.metas {
            if om.lang != Some(lang) || other == target {
                continue;
            }
            if target_meta
                .declared_types
                .iter()
                .any(|ty| om.referenced_types.contains(ty))
            {
                out.insert(other.clone());
                continue;
            }
            if lang == Language::TypeScript {
                let target_stem = ts_file_stem(target);
                let target_idx_stem = target_stem.strip_suffix("/index").unwrap_or(&target_stem);
                if om.ts_rel_imports.iter().any(|spec| {
                    resolve_ts_relative_import(other, spec)
                        .is_some_and(|r| r == target_stem || r == target_idx_stem)
                }) {
                    out.insert(other.clone());
                }
            } else if lang == Language::Python {
                let stem_index: BTreeMap<String, usize> =
                    [(py_file_stem(target), 0usize)].into_iter().collect();
                if om.py_imports.iter().any(|(lvl, m)| {
                    resolve_py_import_file(other, *lvl, m.as_deref(), &stem_index).is_some()
                }) {
                    out.insert(other.clone());
                }
            }
        }
        out
    }
}

fn metas_share_type(a: &FileMeta, b: &FileMeta) -> bool {
    a.declared_types
        .iter()
        .any(|ty| b.referenced_types.contains(ty))
        || b.declared_types
            .iter()
            .any(|ty| a.referenced_types.contains(ty))
}

fn extract_file_meta(rel_path: &str, src: &str) -> FileMeta {
    let lang = detect_language(rel_path);
    let mut meta = FileMeta {
        lang,
        ..FileMeta::default()
    };
    let Some(lang) = lang else {
        return meta;
    };

    match lang {
        Language::Rust => {
            if let Ok(parsed) = syn::parse_file(src) {
                for item in &parsed.items {
                    match item {
                        Item::Struct(st) => {
                            meta.declared_types.insert(st.ident.to_string());
                            for f in &st.fields {
                                collect_rust_type_refs(&f.ty, &mut meta.referenced_types);
                            }
                        }
                        Item::Enum(en) => {
                            meta.declared_types.insert(en.ident.to_string());
                        }
                        Item::Trait(tr) => {
                            meta.declared_types.insert(tr.ident.to_string());
                        }
                        Item::Impl(imp) => {
                            if let Type::Path(tp) = imp.self_ty.as_ref()
                                && let Some(seg) = tp.path.segments.last()
                            {
                                meta.referenced_types.insert(seg.ident.to_string());
                            }
                            if let Some((_, trait_path, _)) = &imp.trait_
                                && let Some(seg) = trait_path.segments.last()
                            {
                                meta.referenced_types.insert(seg.ident.to_string());
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        Language::TypeScript => {
            let alloc = Allocator::default();
            let st = SourceType::from_path(rel_path).unwrap_or_else(|_| SourceType::ts());
            let parsed = Parser::new(&alloc, src, st).parse();
            for stmt in &parsed.program.body {
                match stmt {
                    Statement::ImportDeclaration(imp) => {
                        if let Some(spec) = imp.source.value.as_str() {
                            meta.ts_rel_imports.push(spec.to_string());
                        }
                    }
                    Statement::ClassDeclaration(c) => {
                        record_ts_class_meta(c, &mut meta);
                    }
                    Statement::ExportDeclaration(exp) => match &exp.declaration {
                        Declaration::ClassDeclaration(c) => record_ts_class_meta(c, &mut meta),
                        Declaration::TSInterfaceDeclaration(iface) => {
                            meta.declared_types.insert(iface.id.name.as_str().to_string());
                        }
                        _ => {}
                    },
                    Statement::ExportDefaultDeclaration(exp) => {
                        if let ExportDefaultDeclarationKind::ClassDeclaration(c) = &exp.declaration {
                            record_ts_class_meta(c, &mut meta);
                        }
                    }
                    Statement::TSInterfaceDeclaration(iface) => {
                        meta.declared_types.insert(iface.id.name.as_str().to_string());
                    }
                    _ => {}
                }
            }
        }
        Language::Python => {
            if let Ok(py::Mod::Module(m)) = py_parse(src, Mode::Module, rel_path) {
                for stmt in &m.body {
                    match stmt {
                        PyStmt::ImportFrom(imp) => {
                            let lvl = imp.level.map(|n| n.to_usize()).unwrap_or(0);
                            meta.py_imports
                                .push((lvl, imp.module.as_ref().map(|id| id.to_string())));
                            for alias in &imp.names {
                                let nm = alias.name.as_str();
                                if nm != "*" {
                                    meta.referenced_types.insert(nm.to_string());
                                }
                            }
                        }
                        PyStmt::Import(imp) => {
                            for alias in &imp.names {
                                meta.py_imports
                                    .push((0, Some(alias.name.as_str().to_string())));
                            }
                        }
                        PyStmt::ClassDef(cls) => {
                            meta.declared_types.insert(cls.name.to_string());
                            for base in &cls.bases {
                                if let rustpython_parser::ast::Expr::Name(n) = base {
                                    meta.referenced_types.insert(n.id.to_string());
                                } else if let rustpython_parser::ast::Expr::Attribute(a) = base {
                                    meta.referenced_types.insert(a.attr.to_string());
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        Language::Go => {
            if let Ok(gf) = parse_go_file(src) {
                meta.package = gf.package;
                for st in &gf.structs {
                    meta.declared_types.insert(st.name.clone());
                    for f in &st.fields {
                        let base = go_base_type_name(&f.ty);
                        if !base.is_empty() {
                            meta.referenced_types.insert(base);
                        }
                    }
                }
                for func in &gf.funcs {
                    if let Some(ref recv) = func.receiver {
                        meta.referenced_types.insert(recv.type_name.clone());
                    }
                }
            }
        }
        Language::Java => {
            if let Ok(jf) = parse_java_file(src) {
                meta.package = jf.package;
                for imp in &jf.imports {
                    if !imp.is_static {
                        meta.java_imports.push((imp.path.clone(), imp.is_wildcard));
                    }
                }
                for cls in &jf.classes {
                    meta.declared_types.insert(cls.name.clone());
                    if let Some(ref sup) = cls.superclass {
                        meta.referenced_types.insert(java_simple_type_name(sup));
                    }
                    for iface in &cls.interfaces {
                        meta.referenced_types.insert(java_simple_type_name(iface));
                    }
                    for f in &cls.fields {
                        let ty = java_simple_type_name(&f.ty);
                        if !ty.is_empty() {
                            meta.referenced_types.insert(ty);
                        }
                    }
                }
            }
        }
    }

    meta
}

use rustpython_parser::ast as py;

fn collect_rust_type_refs(ty: &Type, out: &mut BTreeSet<String>) {
    match ty {
        Type::Path(tp) => {
            if let Some(seg) = tp.path.segments.last() {
                let ident = seg.ident.to_string();
                if ident.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                    && !is_std_non_struct_wrapper_leaf(&ident)
                    && !matches!(
                        ident.as_str(),
                        "Arc" | "Rc" | "Box" | "Mutex" | "RwLock" | "RefCell" | "Cell" | "Pin" | "Weak"
                    )
                {
                    out.insert(ident);
                }
                if let syn::PathArguments::AngleBracketed(ab) = &seg.arguments {
                    for arg in &ab.args {
                        if let syn::GenericArgument::Type(inner) = arg {
                            collect_rust_type_refs(inner, out);
                        }
                    }
                }
            }
        }
        Type::Reference(r) => collect_rust_type_refs(&r.elem, out),
        Type::Slice(s) => collect_rust_type_refs(&s.elem, out),
        Type::Array(a) => collect_rust_type_refs(&a.elem, out),
        Type::Paren(p) => collect_rust_type_refs(&p.elem, out),
        Type::Tuple(t) => {
            for elem in &t.elems {
                collect_rust_type_refs(elem, out);
            }
        }
        _ => {}
    }
}

fn record_ts_class_meta(c: &oxc_ast::ast::Class<'_>, meta: &mut FileMeta) {
    if let Some(id) = &c.id {
        meta.declared_types.insert(id.name.as_str().to_string());
    }
    if let Some(h) = &c.heritage {
        if let oxc_ast::ast::Expression::Identifier(id) = &h.expression {
            meta.referenced_types.insert(id.name.as_str().to_string());
        } else if let oxc_ast::ast::Expression::StaticMemberExpression(sm) = &h.expression {
            meta.referenced_types
                .insert(sm.property.name.as_str().to_string());
        }
    }
    for imp in &c.implements {
        match &imp.expression {
            oxc_ast::ast::TSTypeName::IdentifierReference(id) => {
                meta.referenced_types.insert(id.name.as_str().to_string());
            }
            oxc_ast::ast::TSTypeName::QualifiedName(q) => {
                meta.referenced_types
                    .insert(q.right.name.as_str().to_string());
            }
            oxc_ast::ast::TSTypeName::ThisExpression(_) => {}
        }
    }
}
