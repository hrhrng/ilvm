use std::collections::{BTreeMap, BTreeSet};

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
pub(crate) fn normalize_rel_path(path: &str) -> String {
    let mut s = path.replace('\\', "/");
    while let Some(rest) = s.strip_prefix("./") {
        s = rest.to_string();
    }
    s
}

/// Return the parent directory of a normalized relative path (`""` if top-level).
pub(crate) fn parent_dir(path: &str) -> String {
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
