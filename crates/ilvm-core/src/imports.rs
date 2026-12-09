//! Pure Zero-I/O Multi-File `.ilvm` Import Resolver (Issue `#16`).
//!
//! Preserves `ilvm-core`'s strict zero-I/O, deterministic `#![forbid(unsafe_code)]` purity
//! boundary via an injected `SourceResolver` trait (and pure in-memory `MapResolver`).
//!
//! Features:
//! - Deterministic topological import resolution supporting arbitrary nested & diamond imports;
//! - Shared library modules (imported `.ilvm` files may omit `state { ... }` and export only
//!   reusable `type`, `struct`, `opaque`, `fn`, and `effects` declarations);
//! - Exact cycle detection (`E_IMPORT_CYCLE`) with primary & secondary spans + full cycle path;
//! - Cross-import collision detection (`E_IMPORT_CONFLICT`) and local shadowing detection
//!   (`E_IMPORT_SHADOW`) with secondary spans pointing to the conflicting origin file and line.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{
    Diagnostic, EffectDecl, FnDecl, Module, OpaqueDecl, Span, StructDecl, TypeDecl,
};
use crate::parser::parse_module_with_options;

/// Pure dependency-injected file resolver for multi-file `.ilvm` imports.
/// `ilvm-cli` provides a thin filesystem adapter; tests & WASM/formal pipelines use `MapResolver`.
pub trait SourceResolver {
    /// Resolve `import_path` referenced from `from_path`.
    /// Returns `(canonical_resolved_path, source_contents)` on success, or an error string.
    fn resolve(&self, from_path: &str, import_path: &str) -> Result<(String, String), String>;
}

/// Deterministic POSIX-style virtual path join & normalization (pure string logic, zero OS I/O).
pub fn normalize_virtual_path(from_path: &str, import_path: &str) -> String {
    let raw = import_path.replace('\\', "/");
    let combined = if raw.starts_with('/') {
        raw
    } else {
        let from_norm = from_path.replace('\\', "/");
        match from_norm.rfind('/') {
            Some(pos) => format!("{}/{}", &from_norm[..pos], raw),
            None => raw,
        }
    };
    let mut parts: Vec<&str> = Vec::new();
    for seg in combined.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                if let Some(&last) = parts.last() {
                    if last != ".." {
                        parts.pop();
                    } else {
                        parts.push("..");
                    }
                } else {
                    parts.push("..");
                }
            }
            other => parts.push(other),
        }
    }
    if combined.starts_with('/') {
        format!("/{}", parts.join("/"))
    } else {
        parts.join("/")
    }
}

/// Pure in-memory `SourceResolver` backed by a deterministic `BTreeMap<path, source>`.
#[derive(Debug, Clone, Default)]
pub struct MapResolver {
    pub files: BTreeMap<String, String>,
}

impl MapResolver {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn insert(&mut self, path: impl Into<String>, src: impl Into<String>) {
        let norm = normalize_virtual_path("", &path.into());
        self.files.insert(norm, src.into());
    }
}

impl SourceResolver for MapResolver {
    fn resolve(&self, from_path: &str, import_path: &str) -> Result<(String, String), String> {
        let resolved = normalize_virtual_path(from_path, import_path);
        if let Some(src) = self.files.get(&resolved) {
            return Ok((resolved, src.clone()));
        }
        // Fallback: direct lookup by raw normalized import_path (for workspace-root imports)
        let direct = normalize_virtual_path("", import_path);
        if let Some(src) = self.files.get(&direct) {
            return Ok((direct, src.clone()));
        }
        Err(format!(
            "imported file '{import_path}' (resolved to '{resolved}') not found"
        ))
    }
}

#[derive(Debug, Clone)]
pub struct ResolvedModule {
    pub module: Module,
    /// Deterministic topological order of all loaded imported file paths (excluding entry).
    pub loaded_files: Vec<String>,
    /// Source map (`canonical_path -> source_text`) for multi-file rich span rendering.
    pub file_sources: BTreeMap<String, String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SymbolKind {
    TypeOrStructOrOpaque,
    Function,
    Effect,
}

impl SymbolKind {
    fn label(self) -> &'static str {
        match self {
            Self::TypeOrStructOrOpaque => "type",
            Self::Function => "fn",
            Self::Effect => "effect",
        }
    }
}

struct MergedImports {
    types: Vec<TypeDecl>,
    structs: Vec<StructDecl>,
    opaques: Vec<OpaqueDecl>,
    functions: Vec<FnDecl>,
    effects: Vec<EffectDecl>,
    origins: BTreeMap<(SymbolKind, String), (String, Span)>,
    loaded_files: Vec<String>,
    file_sources: BTreeMap<String, String>,
    visited: BTreeSet<String>,
}

/// Parse `entry_src` (at `entry_path`), recursively resolve all transitive `import "..."` files
/// via `resolver`, check cycles / cross-import conflicts / local shadowing, and merge shared
/// `type`, `struct`, `opaque`, `fn`, and `effects` declarations into a single validated AST.
pub fn resolve_and_merge_module(
    entry_path: &str,
    entry_src: &str,
    resolver: &dyn SourceResolver,
) -> Result<ResolvedModule, Vec<Diagnostic>> {
    let entry_canon = normalize_virtual_path("", entry_path);
    let mut entry_mod = parse_module_with_options(entry_src, true)
        .map_err(|d| vec![d.with_file(entry_canon.clone())])?;

    let mut file_sources = BTreeMap::new();
    file_sources.insert(entry_canon.clone(), entry_src.to_string());

    if entry_mod.imports.is_empty() {
        return Ok(ResolvedModule {
            module: entry_mod,
            loaded_files: Vec::new(),
            file_sources,
        });
    }

    let mut merged = MergedImports {
        types: Vec::new(),
        structs: Vec::new(),
        opaques: Vec::new(),
        functions: Vec::new(),
        effects: Vec::new(),
        origins: BTreeMap::new(),
        loaded_files: Vec::new(),
        file_sources,
        visited: BTreeSet::new(),
    };

    let mut stack: Vec<(String, Span)> = vec![(entry_canon.clone(), Span { line: 1, col: 1 })];
    let mut errors: Vec<Diagnostic> = Vec::new();

    for imp in &entry_mod.imports {
        load_import_recursive(
            &entry_canon,
            &imp.path,
            imp.span,
            resolver,
            &mut stack,
            &mut merged,
            &mut errors,
        );
    }

    // Check local module declarations against imported symbols (shadowing check `E_IMPORT_SHADOW`).
    for td in &entry_mod.types {
        check_local_shadow(
            &entry_canon,
            SymbolKind::TypeOrStructOrOpaque,
            &td.name,
            td.span,
            &merged.origins,
            &mut errors,
        );
    }
    for sd in &entry_mod.structs {
        check_local_shadow(
            &entry_canon,
            SymbolKind::TypeOrStructOrOpaque,
            &sd.name,
            sd.span,
            &merged.origins,
            &mut errors,
        );
    }
    for od in &entry_mod.opaques {
        check_local_shadow(
            &entry_canon,
            SymbolKind::TypeOrStructOrOpaque,
            &od.name,
            od.span,
            &merged.origins,
            &mut errors,
        );
    }
    for fd in &entry_mod.functions {
        check_local_shadow(
            &entry_canon,
            SymbolKind::Function,
            &fd.name,
            fd.span,
            &merged.origins,
            &mut errors,
        );
    }
    for ed in &entry_mod.effects {
        check_local_shadow(
            &entry_canon,
            SymbolKind::Effect,
            &ed.name,
            ed.span,
            &merged.origins,
            &mut errors,
        );
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    // Prepend imported declarations so they are visible across entry module `state`, `fn`,
    // `effects`, `invariant`, `eventually`, and `flow` blocks.
    merged.types.append(&mut entry_mod.types);
    entry_mod.types = merged.types;

    merged.structs.append(&mut entry_mod.structs);
    entry_mod.structs = merged.structs;

    merged.opaques.append(&mut entry_mod.opaques);
    entry_mod.opaques = merged.opaques;

    merged.functions.append(&mut entry_mod.functions);
    entry_mod.functions = merged.functions;

    merged.effects.append(&mut entry_mod.effects);
    entry_mod.effects = merged.effects;

    Ok(ResolvedModule {
        module: entry_mod,
        loaded_files: merged.loaded_files,
        file_sources: merged.file_sources,
    })
}

fn load_import_recursive(
    from_path: &str,
    import_path: &str,
    import_span: Span,
    resolver: &dyn SourceResolver,
    stack: &mut Vec<(String, Span)>,
    merged: &mut MergedImports,
    errors: &mut Vec<Diagnostic>,
) {
    let (resolved_path, src) = match resolver.resolve(from_path, import_path) {
        Ok(pair) => pair,
        Err(msg) => {
            errors.push(
                Diagnostic::new(Some(import_span), "E_IMPORT_NOT_FOUND", msg)
                    .with_file(from_path.to_string())
                    .with_len(import_path.len() + 2)
                    .with_hint(format!(
                        "check that `{import_path}` exists relative to `{from_path}`"
                    )),
            );
            return;
        }
    };

    // Cycle check against active DFS stack
    if let Some(pos) = stack.iter().position(|(p, _)| p == &resolved_path) {
        let mut chain: Vec<String> = stack[pos..].iter().map(|(p, _)| p.clone()).collect();
        chain.push(resolved_path.clone());
        let mut diag = Diagnostic::new(
            Some(import_span),
            "E_IMPORT_CYCLE",
            format!("cyclic `.ilvm` import detected: {}", chain.join(" -> ")),
        )
        .with_file(from_path.to_string())
        .with_len(import_path.len() + 2)
        .with_hint(
            "extract shared `type`/`fn`/`effects` definitions into a third leaf `.ilvm` file to break the cycle",
        );
        if let Some((orig_file, orig_span)) = stack.get(pos)
            && orig_file != from_path
        {
            diag = diag.with_secondary(
                Some(orig_file.clone()),
                *orig_span,
                "cycle starts here",
            );
        }
        errors.push(diag);
        return;
    }

    // Diamond dedup: already fully merged once
    if merged.visited.contains(&resolved_path) {
        return;
    }

    merged.file_sources.insert(resolved_path.clone(), src.clone());
    let imported_mod = match parse_module_with_options(&src, false) {
        Ok(m) => m,
        Err(d) => {
            errors.push(d.with_file(resolved_path));
            return;
        }
    };

    stack.push((resolved_path.clone(), import_span));
    for sub in &imported_mod.imports {
        load_import_recursive(
            &resolved_path,
            &sub.path,
            sub.span,
            resolver,
            stack,
            merged,
            errors,
        );
    }
    stack.pop();

    merged.visited.insert(resolved_path.clone());
    merged.loaded_files.push(resolved_path.clone());

    for td in imported_mod.types {
        if register_imported_symbol(
            &resolved_path,
            SymbolKind::TypeOrStructOrOpaque,
            &td.name,
            td.span,
            &mut merged.origins,
            errors,
        ) {
            merged.types.push(td);
        }
    }
    for sd in imported_mod.structs {
        if register_imported_symbol(
            &resolved_path,
            SymbolKind::TypeOrStructOrOpaque,
            &sd.name,
            sd.span,
            &mut merged.origins,
            errors,
        ) {
            merged.structs.push(sd);
        }
    }
    for od in imported_mod.opaques {
        if register_imported_symbol(
            &resolved_path,
            SymbolKind::TypeOrStructOrOpaque,
            &od.name,
            od.span,
            &mut merged.origins,
            errors,
        ) {
            merged.opaques.push(od);
        }
    }
    for fd in imported_mod.functions {
        if register_imported_symbol(
            &resolved_path,
            SymbolKind::Function,
            &fd.name,
            fd.span,
            &mut merged.origins,
            errors,
        ) {
            merged.functions.push(fd);
        }
    }
    for ed in imported_mod.effects {
        if register_imported_symbol(
            &resolved_path,
            SymbolKind::Effect,
            &ed.name,
            ed.span,
            &mut merged.origins,
            errors,
        ) {
            merged.effects.push(ed);
        }
    }
}

fn register_imported_symbol(
    file: &str,
    kind: SymbolKind,
    name: &str,
    span: Span,
    origins: &mut BTreeMap<(SymbolKind, String), (String, Span)>,
    errors: &mut Vec<Diagnostic>,
) -> bool {
    let key = (kind, name.to_string());
    if let Some((prev_file, prev_span)) = origins.get(&key) {
        errors.push(
            Diagnostic::new(
                Some(span),
                "E_IMPORT_CONFLICT",
                format!(
                    "conflicting imported {} `{name}` defined in `{file}` and `{prev_file}`",
                    kind.label()
                ),
            )
            .with_file(file.to_string())
            .with_len(name.len())
            .with_secondary(
                Some(prev_file.clone()),
                *prev_span,
                format!("first imported definition of `{name}` here"),
            )
            .with_hint(format!(
                "rename `{name}` in one of the imported modules or share a single canonical definition"
            )),
        );
        return false;
    }
    origins.insert(key, (file.to_string(), span));
    true
}

fn check_local_shadow(
    entry_file: &str,
    kind: SymbolKind,
    name: &str,
    span: Span,
    origins: &BTreeMap<(SymbolKind, String), (String, Span)>,
    errors: &mut Vec<Diagnostic>,
) {
    let key = (kind, name.to_string());
    if let Some((imp_file, imp_span)) = origins.get(&key) {
        errors.push(
            Diagnostic::new(
                Some(span),
                "E_IMPORT_SHADOW",
                format!(
                    "local {} `{name}` shadows imported definition from `{imp_file}`",
                    kind.label()
                ),
            )
            .with_file(entry_file.to_string())
            .with_len(name.len())
            .with_secondary(
                Some(imp_file.clone()),
                *imp_span,
                format!("imported `{name}` declared here"),
            )
            .with_hint(format!(
                "remove the duplicate local definition of `{name}` or choose a distinct name"
            )),
        );
    }
}
