use std::collections::BTreeMap;

/// A single forbidden impure construct discovered inside a pure Sans-I/O core file.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PurityViolation {
    pub file: String,
    pub line: usize,
    pub rule: String,
    pub token: String,
}

/// An explicit state-machine enum discovered in production code.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExplicitFsmEnum {
    pub file: String,
    pub line: usize,
    pub name: String,
    pub variant_count: usize,
    pub in_core: bool,
}

/// A production struct that carries multiple boolean/lifecycle flags outside the pure core
/// (the classic "implicit state machine disguised as booleans" smell).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ImplicitFsmSuspect {
    pub file: String,
    pub line: usize,
    pub struct_name: String,
    pub flag_fields: Vec<String>,
    pub in_core: bool,
}

/// Aggregated scan report across a set of Rust source files (pure / zero-I/O).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FsmScanReport {
    pub files_scanned: usize,
    pub core_files_scanned: usize,
    pub explicit_enums: Vec<ExplicitFsmEnum>,
    pub implicit_suspects: Vec<ImplicitFsmSuspect>,
    pub purity_violations: Vec<PurityViolation>,
    pub enums_by_group: BTreeMap<String, usize>,
}

impl FsmScanReport {
    pub fn core_enum_count(&self) -> usize {
        self.explicit_enums.iter().filter(|e| e.in_core).count()
    }

    pub fn shell_enum_count(&self) -> usize {
        self.explicit_enums.iter().filter(|e| !e.in_core).count()
    }

    pub fn shell_suspect_count(&self) -> usize {
        self.implicit_suspects.iter().filter(|s| !s.in_core).count()
    }
}

/// Scan a collection of `(relative_path, source_text, is_in_core)` Rust files.
pub fn scan_rust_files<'a>(
    files: impl IntoIterator<Item = (&'a str, &'a str, bool)>,
    check_purity_in_core: bool,
) -> FsmScanReport {
    let mut report = FsmScanReport::default();

    for (path, src, is_in_core) in files {
        report.files_scanned += 1;
        if is_in_core {
            report.core_files_scanned += 1;
        }

        let prod_clean = extract_rust_prod_code_stripped(src);

        if is_in_core && check_purity_in_core {
            report
                .purity_violations
                .extend(check_rust_purity_stripped(path, &prod_clean));
        }

        let enums = discover_state_enums(path, &prod_clean, is_in_core);
        if !enums.is_empty() {
            let group = group_key_for_path(path);
            *report.enums_by_group.entry(group).or_insert(0) += enums.len();
            report.explicit_enums.extend(enums);
        }

        let suspects = discover_implicit_flag_structs(path, &prod_clean, is_in_core);
        report.implicit_suspects.extend(suspects);
    }

    report.explicit_enums.sort();
    report.implicit_suspects.sort();
    report.purity_violations.sort();
    report
}

/// Convenience entry point for pure-core Sans-I/O boundary verification on one Rust file.
pub fn check_rust_purity(path: &str, src: &str) -> Vec<PurityViolation> {
    let prod_clean = extract_rust_prod_code_stripped(src);
    check_rust_purity_stripped(path, &prod_clean)
}

/// Strip comments (`//`, nested `/* */`), normal/byte strings, raw strings (`r#"..."#`),
/// and char literals while preserving exact `\n` line numbers, then truncate at the first
/// top-level `#[cfg(test)]` block.
pub fn extract_rust_prod_code_stripped(src: &str) -> String {
    let stripped = strip_rust_comments_and_strings(src);
    truncate_at_cfg_test(&stripped)
}

fn strip_rust_comments_and_strings(src: &str) -> String {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n);
    let mut i = 0;

    while i < n {
        let b = bytes[i];
        let next = if i + 1 < n { bytes[i + 1] } else { 0 };

        // Line comment `// ...`
        if b == b'/' && next == b'/' {
            i += 2;
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Nested block comment `/* ... */`
        if b == b'/' && next == b'*' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if i + 1 < n && bytes[i] == b'/' && bytes[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if i + 1 < n && bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if bytes[i] == b'\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }

        // Raw string literal: `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`
        if let Some((prefix_len, hashes)) = match_raw_string_start(bytes, i) {
            out.push_str("\"\"");
            i += prefix_len; // positioned right after opening `"`
            while i < n {
                if bytes[i] == b'"' {
                    let mut h = 0usize;
                    while h < hashes && i + 1 + h < n && bytes[i + 1 + h] == b'#' {
                        h += 1;
                    }
                    if h == hashes {
                        i += 1 + hashes;
                        break;
                    }
                }
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }

        // Regular string literal `"..."`
        if b == b'"' {
            out.push_str("\"\"");
            i += 1;
            while i < n {
                if bytes[i] == b'\\' && i + 1 < n {
                    if bytes[i + 1] == b'\n' {
                        out.push('\n');
                    }
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }

        // Character literal `'a'` or `'\n'` (careful NOT to swallow lifetimes like `'a` or `'static`)
        if b == b'\''
            && let Some(end) = match_char_literal(bytes, i)
        {
            out.push_str("''");
            i = end;
            continue;
        }

        // Preserve UTF-8 characters safely
        let ch = src[i..].chars().next().unwrap_or(' ');
        out.push(ch);
        i += ch.len_utf8();
    }

    out
}

fn match_raw_string_start(bytes: &[u8], i: usize) -> Option<(usize, usize)> {
    let n = bytes.len();
    // Must not be preceded by an identifier character (e.g., `foo_r"..."` is not a raw string)
    if i > 0 && is_ident_char(bytes[i - 1]) {
        return None;
    }
    let mut j = i;
    if bytes[j] == b'b' || bytes[j] == b'c' {
        j += 1;
        if j >= n {
            return None;
        }
    }
    if bytes[j] != b'r' {
        return None;
    }
    j += 1;
    let mut hashes = 0usize;
    while j < n && bytes[j] == b'#' {
        hashes += 1;
        j += 1;
    }
    if j < n && bytes[j] == b'"' {
        Some((j + 1 - i, hashes))
    } else {
        None
    }
}

fn match_char_literal(bytes: &[u8], i: usize) -> Option<usize> {
    let n = bytes.len();
    if i + 2 >= n {
        return None;
    }
    if bytes[i + 1] == b'\\' {
        // Escaped char like `'\''`, `'\n'`, `'\x7f'`, `'\u{1234}'`
        let mut j = i + 2;
        while j < n && j < i + 14 && bytes[j] != b'\n' {
            if bytes[j] == b'\'' {
                return Some(j + 1);
            }
            j += 1;
        }
        None
    } else if bytes[i + 1] != b'\'' && bytes[i + 1] != b'\n' {
        // Single scalar value followed immediately by `'`
        let mut j = i + 1;
        // Skip UTF-8 continuation bytes
        while j + 1 < n && (bytes[j + 1] & 0b1100_0000) == 0b1000_0000 {
            j += 1;
        }
        if j + 1 < n && bytes[j + 1] == b'\'' {
            Some(j + 2)
        } else {
            None
        }
    } else {
        None
    }
}

fn truncate_at_cfg_test(stripped: &str) -> String {
    let mut out = String::with_capacity(stripped.len());
    for line in stripped.split_inclusive('\n') {
        let t = line.trim_start();
        if t.starts_with("#[cfg(test)]") || t.starts_with("#[cfg(all(test,") {
            break;
        }
        out.push_str(line);
    }
    out
}

fn check_rust_purity_stripped(path: &str, prod: &str) -> Vec<PurityViolation> {
    const IDENT_RULES: &[(&str, &str)] = &[
        ("SystemTime", "wall-clock SystemTime"),
        ("Instant", "monotonic Instant"),
        ("HashMap", "non-deterministic HashMap"),
        ("HashSet", "non-deterministic HashSet"),
        ("RandomState", "randomized hasher RandomState"),
        ("unsafe", "unsafe block/fn"),
        ("Mutex", "locking Mutex"),
        ("RwLock", "locking RwLock"),
        ("RefCell", "interior mutability RefCell"),
        ("AtomicBool", "atomic interior mutability"),
        ("AtomicU8", "atomic interior mutability"),
        ("AtomicU16", "atomic interior mutability"),
        ("AtomicU32", "atomic interior mutability"),
        ("AtomicU64", "atomic interior mutability"),
        ("AtomicUsize", "atomic interior mutability"),
        ("AtomicI8", "atomic interior mutability"),
        ("AtomicI16", "atomic interior mutability"),
        ("AtomicI32", "atomic interior mutability"),
        ("AtomicI64", "atomic interior mutability"),
        ("AtomicIsize", "atomic interior mutability"),
        ("AtomicPtr", "atomic interior mutability"),
    ];

    const PATH_RULES: &[(&str, &str)] = &[
        ("std::fs", "filesystem I/O (std::fs)"),
        ("std::net", "network I/O (std::net)"),
        ("std::process", "process spawning (std::process)"),
        ("std::thread", "OS threads (std::thread)"),
        ("std::env", "process env (std::env)"),
        ("tokio::", "async runtime (tokio)"),
        (".await", "await point"),
    ];

    let mut violations = Vec::new();

    for (idx, line) in prod.lines().enumerate() {
        let line_no = idx + 1;

        // Check path/punctuation patterns
        for &(pat, rule) in PATH_RULES {
            if contains_bounded_pattern(line, pat) {
                violations.push(PurityViolation {
                    file: path.to_string(),
                    line: line_no,
                    rule: rule.to_string(),
                    token: pat.to_string(),
                });
            }
        }

        // Tokenize identifiers on this line for exact word-boundary checks + two-token checks
        let tokens = tokenize_words(line);
        for (ti, tok) in tokens.iter().enumerate() {
            for &(ident, rule) in IDENT_RULES {
                if tok == ident {
                    // Ignore `#![forbid(unsafe_code)]` (token is `unsafe_code`, not `unsafe`)
                    violations.push(PurityViolation {
                        file: path.to_string(),
                        line: line_no,
                        rule: rule.to_string(),
                        token: ident.to_string(),
                    });
                }
            }
            if tok == "async" && tokens.get(ti + 1).is_some_and(|n| n == "fn") {
                violations.push(PurityViolation {
                    file: path.to_string(),
                    line: line_no,
                    rule: "async fn".to_string(),
                    token: "async fn".to_string(),
                });
            }
            if tok == "static" && tokens.get(ti + 1).is_some_and(|n| n == "mut") {
                violations.push(PurityViolation {
                    file: path.to_string(),
                    line: line_no,
                    rule: "mutable global static".to_string(),
                    token: "static mut".to_string(),
                });
            }
        }
    }

    violations
}

fn contains_bounded_pattern(line: &str, pat: &str) -> bool {
    let bytes = line.as_bytes();
    let pb = pat.as_bytes();
    let mut start = 0;
    while let Some(pos) = line[start..].find(pat) {
        let abs = start + pos;
        let left_ok = if pat.starts_with('.') {
            true
        } else {
            abs == 0 || !is_ident_char(bytes[abs - 1])
        };
        let end = abs + pb.len();
        let right_ok = if pat.ends_with(':') {
            true
        } else {
            end == bytes.len() || !is_ident_char(bytes[end])
        };
        if left_ok && right_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

fn tokenize_words(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = line.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if is_ident_start(bytes[i]) {
            let start = i;
            i += 1;
            while i < bytes.len() && is_ident_char(bytes[i]) {
                i += 1;
            }
            out.push(line[start..i].to_string());
        } else {
            i += 1;
        }
    }
    out
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn discover_state_enums(path: &str, prod: &str, in_core: bool) -> Vec<ExplicitFsmEnum> {
    let mut out = Vec::new();
    let lines: Vec<&str> = prod.lines().collect();

    for (idx, raw_line) in lines.iter().enumerate() {
        let trimmed = raw_line.trim_start();
        if let Some(name) = parse_decl_name(trimmed, "enum")
            && is_state_enum_name(&name)
        {
            let variant_count = count_enum_variants(&lines, idx);
            out.push(ExplicitFsmEnum {
                file: path.to_string(),
                line: idx + 1,
                name,
                variant_count,
                in_core,
            });
        }
    }

    out
}

fn is_state_enum_name(name: &str) -> bool {
    const SUFFIXES: &[&str] = &["State", "Phase", "Status", "Stage", "Lifecycle"];
    SUFFIXES
        .iter()
        .any(|suf| name.ends_with(suf) && name.len() > suf.len())
        || SUFFIXES.contains(&name)
}

fn parse_decl_name(trimmed: &str, keyword: &str) -> Option<String> {
    let mut rest = trimmed;
    if let Some(after_pub) = rest.strip_prefix("pub") {
        // Must be `pub ` or `pub(...) `
        if after_pub.starts_with('(') {
            let close = after_pub.find(')')?;
            rest = after_pub[close + 1..].trim_start();
        } else if after_pub.starts_with(char::is_whitespace) {
            rest = after_pub.trim_start();
        } else {
            return None;
        }
    }
    let after_kw = rest.strip_prefix(keyword)?;
    if !after_kw.starts_with(char::is_whitespace) {
        return None;
    }
    let ident: String = after_kw
        .trim_start()
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if ident.is_empty() { None } else { Some(ident) }
}

fn count_enum_variants(lines: &[&str], start_idx: usize) -> usize {
    let mut depth = 0i32;
    let mut started = false;
    let mut variants = 0usize;

    for line in &lines[start_idx..] {
        let prev_depth = depth;
        for ch in line.chars() {
            if ch == '{' {
                depth += 1;
                started = true;
            } else if ch == '}' {
                depth -= 1;
            }
        }
        if !started {
            continue;
        }
        if prev_depth == 1 {
            let t = line.trim();
            if !t.is_empty()
                && !t.starts_with('#')
                && !t.starts_with('}')
                && t.chars().next().is_some_and(|c| c.is_ascii_uppercase())
            {
                variants += 1;
            }
        }
        if depth <= 0 {
            break;
        }
    }
    variants
}

fn discover_implicit_flag_structs(
    path: &str,
    prod: &str,
    in_core: bool,
) -> Vec<ImplicitFsmSuspect> {
    let mut out = Vec::new();
    let lines: Vec<&str> = prod.lines().collect();

    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim_start();
        if let Some(struct_name) = parse_decl_name(trimmed, "struct") {
            // Skip config/options/args/request/response/summary/report/metrics/spec DTOs
            if !is_dto_or_config_name(&struct_name)
                && let Some((body_end, flag_fields)) = collect_struct_state_flags(&lines, i)
            {
                if flag_fields.len() >= 2 {
                    out.push(ImplicitFsmSuspect {
                        file: path.to_string(),
                        line: i + 1,
                        struct_name,
                        flag_fields,
                        in_core,
                    });
                }
                i = body_end + 1;
                continue;
            }
        }
        i += 1;
    }

    out
}

fn is_dto_or_config_name(name: &str) -> bool {
    const IGNORE_SUFFIXES: &[&str] = &[
        "Config",
        "Cfg",
        "Options",
        "Opts",
        "Args",
        "Request",
        "Response",
        "Summary",
        "Report",
        "Metrics",
        "Stats",
        "Capabilities",
        "Flags",
        "Spec",
        "Params",
        "Header",
        "Headers",
        "Record",
        "Row",
        "Dto",
        "Payload",
        "Policy",
        "Profile",
        "Input",
        "Output",
    ];
    IGNORE_SUFFIXES.iter().any(|s| name.ends_with(s))
}

fn collect_struct_state_flags(lines: &[&str], start_idx: usize) -> Option<(usize, Vec<String>)> {
    let mut depth = 0i32;
    let mut started = false;
    let mut flags = Vec::new();

    for (offset, line) in lines[start_idx..].iter().enumerate() {
        let line_idx = start_idx + offset;
        let prev_depth = depth;
        if !started && line.contains(';') && !line.contains('{') {
            // Tuple or unit struct
            return None;
        }
        for ch in line.chars() {
            if ch == '{' {
                depth += 1;
                started = true;
            } else if ch == '}' {
                depth -= 1;
            }
        }
        if started
            && prev_depth == 1
            && let Some((field_name, field_ty)) = parse_struct_field(line)
            && is_implicit_state_flag_field(&field_name, &field_ty)
        {
            flags.push(format!("{field_name}: {field_ty}"));
        }
        if started && depth <= 0 {
            return Some((line_idx, flags));
        }
    }
    None
}

fn parse_struct_field(line: &str) -> Option<(String, String)> {
    let mut t = line.trim();
    if t.is_empty() || t.starts_with('#') || t.starts_with('}') {
        return None;
    }
    if let Some(after_pub) = t.strip_prefix("pub") {
        if after_pub.starts_with('(') {
            let close = after_pub.find(')')?;
            t = after_pub[close + 1..].trim_start();
        } else if after_pub.starts_with(char::is_whitespace) {
            t = after_pub.trim_start();
        }
    }
    let (lhs, rhs) = t.split_once(':')?;
    let name = lhs.trim();
    if name.is_empty() || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return None;
    }
    let ty = rhs.trim().trim_end_matches(',').trim();
    if ty.is_empty() {
        return None;
    }
    Some((name.to_string(), ty.to_string()))
}

fn is_implicit_state_flag_field(name: &str, ty: &str) -> bool {
    let is_bool_like = ty == "bool" || ty == "AtomicBool" || ty.ends_with("::AtomicBool");
    if !is_bool_like {
        return false;
    }
    // Exclude static POSIX/inode/descriptor properties (not mutable lifecycle state)
    const STATIC_ATTR_EXACT: &[&str] = &[
        "is_dir",
        "is_file",
        "is_symlink",
        "is_read_only",
        "is_readonly",
        "is_root_device",
        "is_ephemeral",
        "is_executable",
        "is_hidden",
        "is_absolute",
        "is_relative",
        "is_binary",
        "is_chunked",
        "is_websocket_upgrade",
    ];
    if STATIC_ATTR_EXACT.contains(&name) {
        return false;
    }
    const STATE_HINTS: &[&str] = &[
        "is_",
        "has_",
        "in_flight",
        "pending",
        "active",
        "draining",
        "drained",
        "closed",
        "closing",
        "stopped",
        "stopping",
        "started",
        "starting",
        "migrating",
        "fenced",
        "paused",
        "dirty",
        "flushed",
        "ready",
        "sealed",
        "attached",
        "detached",
        "committed",
        "aborted",
        "cancelled",
        "canceled",
        "shutdown",
        "terminating",
        "alive",
        "initialized",
        "mounted",
    ];
    STATE_HINTS.iter().any(|h| name.contains(h))
}

fn group_key_for_path(path: &str) -> String {
    let normalized = path.replace('\\', "/");
    let parts: Vec<&str> = normalized.split('/').collect();
    if let Some(idx) = parts.iter().position(|&p| p == "crates" || p == "packages")
        && let Some(crate_name) = parts.get(idx + 1)
    {
        return (*crate_name).to_string();
    }
    parts.first().copied().unwrap_or("root").to_string()
}
