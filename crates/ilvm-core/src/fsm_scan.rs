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

/// Risk tier for an implicit state-machine suspect discovered outside the pure core.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum SuspectSeverity {
    /// Confirmed runtime-mutated combination (>= 2 dynamically mutated bool/AtomicBool/Option fields).
    High,
    /// Multi-flag struct without confirmed in-file mutation (e.g., cross-file or suppressed clippy bools).
    Medium,
}

impl SuspectSeverity {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::High => "HIGH",
            Self::Medium => "MEDIUM",
        }
    }
}

/// One flag or optional-handle field participating in an implicit state machine.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct StateFlagField {
    pub name: String,
    pub ty: String,
    pub kind: String, // "bool" | "atomic_bool" | "option"
    pub write_lines: Vec<usize>,
}

impl StateFlagField {
    pub fn is_mutated(&self) -> bool {
        !self.write_lines.is_empty()
    }
}

/// A production struct that carries multiple boolean/Option lifecycle flags outside the pure core
/// (the classic "implicit state machine disguised as booleans/Options" smell).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImplicitFsmSuspect {
    pub file: String,
    pub line: usize,
    pub struct_name: String,
    pub severity: SuspectSeverity,
    pub suppressed_clippy_bools: bool,
    pub mutated_flag_count: usize,
    pub combo_states: u64,
    pub fields: Vec<StateFlagField>,
    pub flag_fields: Vec<String>,
    pub in_core: bool,
}

impl Ord for ImplicitFsmSuspect {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.severity
            .cmp(&other.severity)
            .then_with(|| other.mutated_flag_count.cmp(&self.mutated_flag_count))
            .then_with(|| other.combo_states.cmp(&self.combo_states))
            .then_with(|| self.file.cmp(&other.file))
            .then_with(|| self.line.cmp(&other.line))
            .then_with(|| self.struct_name.cmp(&other.struct_name))
    }
}

impl PartialOrd for ImplicitFsmSuspect {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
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

    pub fn shell_high_suspect_count(&self) -> usize {
        self.implicit_suspects
            .iter()
            .filter(|s| !s.in_core && s.severity == SuspectSeverity::High)
            .count()
    }
}

/// Render a deterministic, zero-dependency JSON report of `FsmScanReport` for CI / AI pipelines.
pub fn format_fsm_scan_json(report: &FsmScanReport) -> String {
    let mut out = String::new();
    out.push_str("{\n");
    out.push_str(&format!("  \"files_scanned\": {},\n", report.files_scanned));
    out.push_str(&format!(
        "  \"core_files_scanned\": {},\n",
        report.core_files_scanned
    ));
    out.push_str(&format!(
        "  \"explicit_enum_count\": {},\n",
        report.explicit_enums.len()
    ));
    out.push_str(&format!(
        "  \"core_enum_count\": {},\n",
        report.core_enum_count()
    ));
    out.push_str(&format!(
        "  \"shell_enum_count\": {},\n",
        report.shell_enum_count()
    ));
    out.push_str(&format!(
        "  \"purity_violation_count\": {},\n",
        report.purity_violations.len()
    ));

    out.push_str("  \"implicit_suspects\": [\n");
    let shell_suspects: Vec<&ImplicitFsmSuspect> = report
        .implicit_suspects
        .iter()
        .filter(|s| !s.in_core)
        .collect();
    for (idx, s) in shell_suspects.iter().enumerate() {
        out.push_str("    {\n");
        out.push_str(&format!("      \"severity\": \"{}\",\n", s.severity.as_str()));
        out.push_str(&format!("      \"file\": \"{}\",\n", json_escape(&s.file)));
        out.push_str(&format!("      \"line\": {},\n", s.line));
        out.push_str(&format!(
            "      \"struct_name\": \"{}\",\n",
            json_escape(&s.struct_name)
        ));
        out.push_str(&format!(
            "      \"suppressed_clippy_bools\": {},\n",
            s.suppressed_clippy_bools
        ));
        out.push_str(&format!(
            "      \"mutated_flag_count\": {},\n",
            s.mutated_flag_count
        ));
        out.push_str(&format!("      \"combo_states\": {},\n", s.combo_states));
        out.push_str("      \"fields\": [\n");
        for (fi, f) in s.fields.iter().enumerate() {
            let lines_str: Vec<String> = f.write_lines.iter().map(ToString::to_string).collect();
            out.push_str(&format!(
                "        {{\"name\": \"{}\", \"type\": \"{}\", \"kind\": \"{}\", \"write_lines\": [{}]}}{}\n",
                json_escape(&f.name),
                json_escape(&f.ty),
                f.kind,
                lines_str.join(", "),
                if fi + 1 < s.fields.len() { "," } else { "" }
            ));
        }
        out.push_str("      ]\n");
        out.push_str(&format!(
            "    }}{}\n",
            if idx + 1 < shell_suspects.len() { "," } else { "" }
        ));
    }
    out.push_str("  ],\n");

    out.push_str("  \"purity_violations\": [\n");
    for (idx, v) in report.purity_violations.iter().enumerate() {
        out.push_str(&format!(
            "    {{\"file\": \"{}\", \"line\": {}, \"rule\": \"{}\", \"token\": \"{}\"}}{}\n",
            json_escape(&v.file),
            v.line,
            json_escape(&v.rule),
            json_escape(&v.token),
            if idx + 1 < report.purity_violations.len() {
                ","
            } else {
                ""
            }
        ));
    }
    out.push_str("  ]\n");
    out.push_str("}\n");
    out
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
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
            let suppressed_clippy_bools = has_clippy_excessive_bools_attr(&lines, i);
            // Skip config/options/args/request/response/summary/report/metrics/spec DTOs
            if !is_dto_or_config_name(&struct_name)
                && let Some((body_end, raw_fields)) = collect_candidate_state_fields(&lines, i)
            {
                let mut analyzed: Vec<StateFlagField> = Vec::new();
                for cand in raw_fields {
                    let write_lines =
                        find_field_write_sites(&lines, &cand.name, cand.kind, i, body_end);
                    analyzed.push(StateFlagField {
                        name: cand.name,
                        ty: cand.ty,
                        kind: cand.kind.to_string(),
                        write_lines,
                    });
                }

                // Keep all mutated fields (bool / atomic_bool / option) plus lifecycle-hinted bools.
                // Unmutated Option<...> fields are dropped so static optional attributes never add noise.
                let relevant: Vec<StateFlagField> = analyzed
                    .into_iter()
                    .filter(|f| {
                        if f.kind == "option" {
                            f.is_mutated()
                        } else {
                            f.is_mutated() || is_lifecycle_bool_name(&f.name)
                        }
                    })
                    .collect();

                let mutated_count = relevant.iter().filter(|f| f.is_mutated()).count();
                let unmutated_bool_count = relevant
                    .iter()
                    .filter(|f| !f.is_mutated() && f.kind != "option")
                    .count();

                let severity = if mutated_count >= 2
                    || (suppressed_clippy_bools && mutated_count >= 1 && relevant.len() >= 2)
                {
                    Some(SuspectSeverity::High)
                } else if (suppressed_clippy_bools && relevant.len() >= 2)
                    || (unmutated_bool_count >= 2 && !is_snapshot_or_meta_name(&struct_name))
                {
                    Some(SuspectSeverity::Medium)
                } else {
                    None
                };

                if let Some(sev) = severity {
                    let effective_bits = if sev == SuspectSeverity::High {
                        mutated_count.max(relevant.len())
                    } else {
                        relevant.len()
                    };
                    let combo_states = 1u64 << (effective_bits.min(30) as u32);
                    let flag_fields = relevant
                        .iter()
                        .map(|f| format!("{}: {}", f.name, f.ty))
                        .collect();
                    out.push(ImplicitFsmSuspect {
                        file: path.to_string(),
                        line: i + 1,
                        struct_name,
                        severity: sev,
                        suppressed_clippy_bools,
                        mutated_flag_count: mutated_count,
                        combo_states,
                        fields: relevant,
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

fn has_clippy_excessive_bools_attr(lines: &[&str], struct_line: usize) -> bool {
    let start = struct_line.saturating_sub(6);
    for line in &lines[start..struct_line] {
        if line.contains("struct_excessive_bools") {
            return true;
        }
    }
    false
}

fn is_snapshot_or_meta_name(name: &str) -> bool {
    const META_SUFFIXES: &[&str] = &["Meta", "Metadata", "Snapshot", "StatusView", "Info"];
    META_SUFFIXES.iter().any(|s| name.ends_with(s))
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

struct CandidateField {
    name: String,
    ty: String,
    kind: &'static str,
}

fn collect_candidate_state_fields(
    lines: &[&str],
    start_idx: usize,
) -> Option<(usize, Vec<CandidateField>)> {
    let mut depth = 0i32;
    let mut started = false;
    let mut fields = Vec::new();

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
            && let Some(kind) = classify_state_field_type(&field_name, &field_ty)
        {
            fields.push(CandidateField {
                name: field_name,
                ty: field_ty,
                kind,
            });
        }
        if started && depth <= 0 {
            return Some((line_idx, fields));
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

fn classify_state_field_type(name: &str, ty: &str) -> Option<&'static str> {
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
        return None;
    }
    if ty == "bool" {
        return Some("bool");
    }
    if ty == "AtomicBool" || ty.ends_with("::AtomicBool") || ty.contains("AtomicBool>") {
        return Some("atomic_bool");
    }
    if ty.starts_with("Option<") && ty.ends_with('>') {
        // Ignore trivial scalar/text Option metadata; focus on resource handles, tasks, paths, slots, locks
        let inner = &ty["Option<".len()..ty.len() - 1];
        if !matches!(
            inner,
            "String" | "u8" | "u16" | "u32" | "u64" | "usize" | "i32" | "i64" | "f64" | "bool"
        ) {
            return Some("option");
        }
    }
    None
}

fn is_lifecycle_bool_name(name: &str) -> bool {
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
        "evicted",
        "owns_",
    ];
    STATE_HINTS.iter().any(|h| name.contains(h))
}

/// Find production lines outside the struct definition itself where `.field` is mutated
/// (`= ...`, `.store(`, `.swap(`, `.compare_exchange`, `.take()`, `.replace(`, `.insert(`, `.get_or_insert`).
fn find_field_write_sites(
    lines: &[&str],
    field: &str,
    kind: &str,
    def_start: usize,
    def_end: usize,
) -> Vec<usize> {
    let needle = format!(".{field}");
    let mut write_lines = Vec::new();

    for (idx, line) in lines.iter().enumerate() {
        if idx >= def_start && idx <= def_end {
            continue;
        }
        let mut search_from = 0;
        let mut matched_here = false;
        while let Some(pos) = line[search_from..].find(&needle) {
            let abs = search_from + pos;
            let after_idx = abs + needle.len();
            let rest = &line[after_idx..];
            // Ensure exact field identifier boundary (not `.paused_at`)
            if rest
                .as_bytes()
                .first()
                .is_some_and(|b| is_ident_char(*b))
            {
                search_from = after_idx;
                continue;
            }
            let rtrim = rest.trim_start();
            let is_direct_assign = rtrim.starts_with('=')
                && !rtrim.starts_with("==")
                && !rtrim.starts_with("=>");
            let is_atomic_mut = kind == "atomic_bool"
                && (rtrim.starts_with(".store(")
                    || rtrim.starts_with(".swap(")
                    || rtrim.starts_with(".compare_exchange")
                    || rtrim.starts_with(".fetch_"));
            let is_option_mut = kind == "option"
                && (rtrim.starts_with(".take(")
                    || rtrim.starts_with(".replace(")
                    || rtrim.starts_with(".insert(")
                    || rtrim.starts_with(".get_or_insert"));

            if is_direct_assign || is_atomic_mut || is_option_mut {
                matched_here = true;
                break;
            }
            search_from = after_idx;
        }
        if matched_here {
            write_lines.push(idx + 1);
        }
    }

    write_lines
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
