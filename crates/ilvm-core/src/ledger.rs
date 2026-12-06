use std::collections::{BTreeMap, BTreeSet};

use crate::ast::Diagnostic;

/// A file path referenced inside an invariant ledger row.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct LedgerPathRef {
    pub inv_id: String,
    pub line: usize,
    pub column: String,
    pub raw_path: String,
    /// Optional sibling directory prefixes seen in the same row (e.g., `formal/tla` when the row
    /// references `formal/tla/Foo.tla` and `bugs/Foo_Buggy.cfg`).
    pub sibling_dirs: Vec<String>,
}

/// One parsed invariant entry from a Markdown ledger table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LedgerEntry {
    pub id: String,
    pub line: usize,
    pub columns: BTreeMap<String, String>,
    pub path_refs: Vec<LedgerPathRef>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LedgerCheckConfig {
    pub required_prefixes: Vec<String>,
    pub require_negative_case: bool,
}

impl Default for LedgerCheckConfig {
    fn default() -> Self {
        Self {
            required_prefixes: Vec::new(),
            require_negative_case: true,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LedgerReport {
    pub entries: Vec<LedgerEntry>,
    pub prefix_counts: BTreeMap<String, usize>,
    pub path_refs: Vec<LedgerPathRef>,
    pub errors: Vec<Diagnostic>,
}

impl LedgerReport {
    pub fn is_ok(&self) -> bool {
        self.errors.is_empty()
    }
}

/// Pure, zero-I/O invariant ledger parser & structural validator.
///
/// Works on any Markdown FVDD ledger (such as `mabox`'s `formal/invariants.md` or `ilvm`'s
/// `spec/invariants.md`):
/// - Extracts all `INV-*` table rows.
/// - Rejects empty ledgers, duplicate IDs, missing required prefixes, and blank or placeholder
///   (`TBD` / `TODO` / `N/A` / `-`) cells (especially anti-vacuity negative cases).
/// - Extracts every referenced file path (`LedgerPathRef`) so the CLI shell can verify zero
///   dangling links on disk without introducing I/O into `ilvm-core`.
pub fn check_ledger_markdown(markdown: &str, cfg: &LedgerCheckConfig) -> LedgerReport {
    let mut entries = Vec::new();
    let mut errors = Vec::new();
    let mut seen_ids: BTreeMap<String, usize> = BTreeMap::new();
    let mut prefix_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut all_path_refs = Vec::new();

    let mut current_headers: Vec<String> = Vec::new();
    let mut in_table = false;

    for (idx, raw_line) in markdown.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw_line.trim();
        if !trimmed.starts_with('|') {
            in_table = false;
            current_headers.clear();
            continue;
        }

        let cells = split_markdown_row(trimmed);
        if cells.is_empty() {
            continue;
        }

        // Separator row like `| :--- | :--- |`
        if is_separator_row(&cells) {
            in_table = !current_headers.is_empty();
            continue;
        }

        if !in_table {
            // Treat first pipe row before separator as header row
            current_headers = cells.iter().map(|c| strip_md_decorations(c)).collect();
            continue;
        }

        // Data row inside table: check if first cell holds an `INV-*` ID
        let Some(inv_id) = extract_inv_id(&cells[0]) else {
            continue;
        };

        if let Some(prev_line) = seen_ids.insert(inv_id.clone(), line_no) {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_DUP_ID",
                format!(
                    "line {line_no}: duplicate invariant ID '{inv_id}' (first defined on line {prev_line})"
                ),
            ));
        }

        let prefix = inv_prefix(&inv_id);
        *prefix_counts.entry(prefix).or_insert(0) += 1;

        let mut col_map = BTreeMap::new();
        let mut raw_paths_with_col: Vec<(String, String)> = Vec::new();
        let mut row_dirs: BTreeSet<String> = BTreeSet::new();

        for (col_idx, cell) in cells.iter().enumerate() {
            let col_name = current_headers
                .get(col_idx)
                .cloned()
                .unwrap_or_else(|| format!("col_{col_idx}"));
            let cleaned = cell.trim().to_string();
            col_map.insert(col_name.clone(), cleaned.clone());

            if col_idx == 0 {
                continue;
            }

            let is_neg_col = is_negative_column(&col_name);
            if is_placeholder_cell(&cleaned) {
                if is_neg_col && cfg.require_negative_case {
                    errors.push(Diagnostic::new(
                        None,
                        "E_LEDGER_MISSING_ANTI_VACUITY",
                        format!(
                            "line {line_no}: invariant '{inv_id}' is missing a negative anti-vacuity case in column '{col_name}'"
                        ),
                    ));
                } else if !is_neg_col {
                    errors.push(Diagnostic::new(
                        None,
                        "E_LEDGER_EMPTY_CELL",
                        format!(
                            "line {line_no}: invariant '{inv_id}' has empty/placeholder cell in column '{col_name}'"
                        ),
                    ));
                }
            }

            for path in extract_backtick_paths(&cleaned) {
                if let Some((dir, _)) = path.rsplit_once('/') {
                    // Only treat multi-segment or top-level rooted dirs as sibling hints
                    // (e.g. `formal/tla` from `formal/tla/Foo.tla`).
                    if !dir.is_empty() && dir != "bugs" {
                        row_dirs.insert(dir.to_string());
                    }
                }
                raw_paths_with_col.push((col_name.clone(), path));
            }
        }

        if cfg.require_negative_case
            && !current_headers.iter().any(|h| is_negative_column(h))
        {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_NO_ANTI_VACUITY_COL",
                format!(
                    "line {line_no}: table containing '{inv_id}' has no negative anti-vacuity column"
                ),
            ));
        }

        let sibling_dirs: Vec<String> = row_dirs.into_iter().collect();
        let mut row_refs = Vec::new();
        for (col_name, raw_path) in raw_paths_with_col {
            let pref = LedgerPathRef {
                inv_id: inv_id.clone(),
                line: line_no,
                column: col_name,
                raw_path,
                sibling_dirs: sibling_dirs.clone(),
            };
            all_path_refs.push(pref.clone());
            row_refs.push(pref);
        }

        entries.push(LedgerEntry {
            id: inv_id,
            line: line_no,
            columns: col_map,
            path_refs: row_refs,
        });
    }

    if entries.is_empty() {
        errors.push(Diagnostic::new(
            None,
            "E_LEDGER_EMPTY",
            "no invariant table rows (matching `INV-*`) found in ledger",
        ));
    }

    for req in &cfg.required_prefixes {
        let matched = entries
            .iter()
            .any(|e| e.id.starts_with(req.as_str()));
        if !matched {
            errors.push(Diagnostic::new(
                None,
                "E_LEDGER_MISSING_PREFIX",
                format!("required invariant prefix '{req}' has zero entries in ledger"),
            ));
        }
    }

    LedgerReport {
        entries,
        prefix_counts,
        path_refs: all_path_refs,
        errors,
    }
}

/// Pure helper to check whether a `LedgerPathRef` is resolved given a caller-supplied existence
/// predicate (keeps `ilvm-core` 100% pure / zero-I/O while letting `ilvm-cli` or tests plug in
/// real filesystem or in-memory path checks).
pub fn verify_ledger_paths<F>(report: &LedgerReport, mut exists: F) -> Vec<Diagnostic>
where
    F: FnMut(&str) -> bool,
{
    let mut missing = Vec::new();
    for pref in &report.path_refs {
        if exists(&pref.raw_path) {
            continue;
        }
        let mut resolved_via_sibling = false;
        for dir in &pref.sibling_dirs {
            let candidate = format!("{dir}/{}", pref.raw_path);
            if exists(&candidate) {
                resolved_via_sibling = true;
                break;
            }
        }
        if !resolved_via_sibling {
            missing.push(Diagnostic::new(
                None,
                "E_LEDGER_BROKEN_PATH",
                format!(
                    "line {}: invariant '{}' column '{}' references missing path '{}'",
                    pref.line, pref.inv_id, pref.column, pref.raw_path
                ),
            ));
        }
    }
    missing
}

fn split_markdown_row(line: &str) -> Vec<String> {
    let trimmed = line.trim();
    let inner = trimmed
        .strip_prefix('|')
        .unwrap_or(trimmed)
        .strip_suffix('|')
        .unwrap_or(trimmed);

    let mut cells = Vec::new();
    let mut cur = String::new();
    let mut in_code = false;
    let chars: Vec<char> = inner.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let ch = chars[i];
        if ch == '\\' && i + 1 < chars.len() && chars[i + 1] == '|' {
            cur.push('|');
            i += 2;
            continue;
        }
        if ch == '`' {
            in_code = !in_code;
            cur.push(ch);
            i += 1;
            continue;
        }
        if ch == '|' && !in_code {
            cells.push(cur.trim().to_string());
            cur.clear();
            i += 1;
            continue;
        }
        cur.push(ch);
        i += 1;
    }
    cells.push(cur.trim().to_string());
    cells
}

fn is_separator_row(cells: &[String]) -> bool {
    !cells.is_empty()
        && cells.iter().all(|c| {
            let t = c.trim();
            !t.is_empty() && t.chars().all(|ch| matches!(ch, '-' | ':' | ' ')) && t.contains('-')
        })
}

fn strip_md_decorations(s: &str) -> String {
    s.trim()
        .trim_matches(|c| matches!(c, '*' | '`' | '_' | ' '))
        .to_string()
}

fn extract_inv_id(cell: &str) -> Option<String> {
    let cleaned = strip_md_decorations(cell);
    let token = cleaned.split_whitespace().next()?;
    let token = token.trim_matches(|c| matches!(c, '*' | '`' | '_' | '[' | ']' | ':' | ','));
    if token.starts_with("INV-")
        && token.len() > 4
        && token
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
        && token.chars().any(|c| c.is_ascii_digit())
    {
        Some(token.to_string())
    } else {
        None
    }
}

fn inv_prefix(id: &str) -> String {
    // e.g. `INV-S1` -> `INV-S`, `INV-SEC4` -> `INV-SEC`, `INV-ILVM-1` -> `INV-ILVM`
    if let Some(rest) = id.strip_prefix("INV-") {
        if let Some((head, tail)) = rest.rsplit_once('-')
            && tail.chars().all(|c| c.is_ascii_digit())
        {
            return format!("INV-{head}");
        }
        let alpha: String = rest
            .chars()
            .take_while(|c| c.is_ascii_alphabetic())
            .collect();
        if !alpha.is_empty() {
            return format!("INV-{alpha}");
        }
    }
    "INV".to_string()
}

fn is_negative_column(col: &str) -> bool {
    let lower = col.to_ascii_lowercase();
    lower.contains("negative")
        || lower.contains("anti-vacuity")
        || lower.contains("counterexample")
        || lower.contains("反例")
}

fn is_placeholder_cell(cell: &str) -> bool {
    let cleaned = strip_md_decorations(cell);
    if cleaned.is_empty() {
        return true;
    }
    let lower = cleaned.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "-" | "—" | "n/a" | "none" | "tbd" | "todo" | "wip" | "pending" | "?"
    )
}

fn extract_backtick_paths(cell: &str) -> Vec<String> {
    let mut out = Vec::new();
    let chars: Vec<char> = cell.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '`' {
            i += 1;
            let start = i;
            while i < chars.len() && chars[i] != '`' {
                i += 1;
            }
            if i < chars.len() {
                let span: String = chars[start..i].iter().collect();
                let candidate = span.trim();
                if is_repo_path_token(candidate) {
                    out.push(candidate.to_string());
                }
                i += 1;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn is_repo_path_token(token: &str) -> bool {
    if token.is_empty()
        || !token.contains('/')
        || token.contains(' ')
        || token.contains('*')
        || token.contains("://")
        || token.starts_with('/')
        || token.starts_with("http")
        || token.contains("->")
    {
        return false;
    }
    // Check known file extensions or known workspace root directories (e.g. `crates/mabox-oci`, `formal/lean`)
    let known_exts = [
        ".rs", ".ts", ".tsx", ".js", ".go", ".py", ".ilvm", ".tla", ".cfg", ".lean", ".qnt",
        ".md", ".json", ".jsonl", ".toml", ".yml", ".yaml", ".sh",
    ];
    if known_exts.iter().any(|ext| token.ends_with(ext)) {
        return true;
    }
    let known_roots = [
        "crates/", "src/", "formal/", "spec/", "docs/", "scripts/", "tests/", "examples/",
        "packages/", "cmd/", "internal/",
    ];
    known_roots.iter().any(|root| token.starts_with(root))
}
