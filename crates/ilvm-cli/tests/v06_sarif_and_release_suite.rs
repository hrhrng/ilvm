//! Issue #13 SARIF 2.1.0 Schema Validation & CLI Output Integration Suite.
//!
//! Verifies `--format sarif` across `fsm-scan --ast`, `fsm-scan --purity-check`,
//! `fsm-check`, and `diff --base` using a self-contained RFC 8259 JSON parser +
//! strict OASIS SARIF 2.1.0 structural validator (runs cleanly on Linux/macOS/Windows
//! without external tooling).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::process::Command;

#[derive(Debug, Clone, PartialEq)]
enum JsonVal {
    Null,
    Bool(bool),
    Num(f64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(BTreeMap<String, JsonVal>),
}

impl JsonVal {
    fn as_obj(&self) -> Option<&BTreeMap<String, JsonVal>> {
        match self {
            JsonVal::Obj(m) => Some(m),
            _ => None,
        }
    }
    fn as_arr(&self) -> Option<&[JsonVal]> {
        match self {
            JsonVal::Arr(a) => Some(a),
            _ => None,
        }
    }
    fn as_str(&self) -> Option<&str> {
        match self {
            JsonVal::Str(s) => Some(s),
            _ => None,
        }
    }
    fn as_num(&self) -> Option<f64> {
        match self {
            JsonVal::Num(n) => Some(*n),
            _ => None,
        }
    }
}

struct JsonParser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b' ' | b'\n' | b'\r' | b'\t')
        {
            self.pos += 1;
        }
    }

    fn parse(input: &'a str) -> Result<JsonVal, String> {
        let mut p = Self::new(input);
        let val = p.parse_val()?;
        p.skip_ws();
        if p.pos != p.bytes.len() {
            return Err(format!("trailing bytes at offset {}", p.pos));
        }
        Ok(val)
    }

    fn parse_val(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        if self.pos >= self.bytes.len() {
            return Err("unexpected EOF".to_string());
        }
        match self.bytes[self.pos] {
            b'{' => self.parse_obj(),
            b'[' => self.parse_arr(),
            b'"' => self.parse_str().map(JsonVal::Str),
            b't' => self.expect_kw(b"true", JsonVal::Bool(true)),
            b'f' => self.expect_kw(b"false", JsonVal::Bool(false)),
            b'n' => self.expect_kw(b"null", JsonVal::Null),
            b'-' | b'0'..=b'9' => self.parse_num(),
            other => Err(format!("unexpected byte '{}' at {}", other as char, self.pos)),
        }
    }

    fn expect_kw(&mut self, kw: &[u8], val: JsonVal) -> Result<JsonVal, String> {
        if self.bytes[self.pos..].starts_with(kw) {
            self.pos += kw.len();
            Ok(val)
        } else {
            Err(format!("expected keyword at {}", self.pos))
        }
    }

    fn parse_num(&mut self) -> Result<JsonVal, String> {
        let start = self.pos;
        if self.bytes[self.pos] == b'-' {
            self.pos += 1;
        }
        while self.pos < self.bytes.len()
            && matches!(self.bytes[self.pos], b'0'..=b'9' | b'.' | b'e' | b'E' | b'+' | b'-')
        {
            self.pos += 1;
        }
        let s = std::str::from_utf8(&self.bytes[start..self.pos]).map_err(|e| e.to_string())?;
        let n = s
            .parse::<f64>()
            .map_err(|e| format!("invalid number '{s}': {e}"))?;
        Ok(JsonVal::Num(n))
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.bytes[self.pos] != b'"' {
            return Err(format!("expected '\"' at {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            self.pos += 1;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    if self.pos >= self.bytes.len() {
                        return Err("unterminated escape".to_string());
                    }
                    let esc = self.bytes[self.pos];
                    self.pos += 1;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            if self.pos + 4 > self.bytes.len() {
                                return Err("truncated \\u escape".to_string());
                            }
                            let hex = std::str::from_utf8(&self.bytes[self.pos..self.pos + 4])
                                .map_err(|e| e.to_string())?;
                            let code = u32::from_str_radix(hex, 16)
                                .map_err(|e| format!("invalid hex '{hex}': {e}"))?;
                            if let Some(ch) = char::from_u32(code) {
                                out.push(ch);
                            }
                            self.pos += 4;
                        }
                        other => return Err(format!("invalid escape '\\{}'", other as char)),
                    }
                }
                c if c < 0x20 => return Err(format!("unescaped control byte 0x{c:02x}")),
                _ => {
                    // Decode full UTF-8 char starting at pos - 1
                    let start = self.pos - 1;
                    let rest = std::str::from_utf8(&self.bytes[start..])
                        .map_err(|e| format!("invalid utf8: {e}"))?;
                    let ch = rest.chars().next().ok_or_else(|| "utf8 eof".to_string())?;
                    out.push(ch);
                    self.pos = start + ch.len_utf8();
                }
            }
        }
        Err("unterminated string".to_string())
    }

    fn parse_arr(&mut self) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut items = Vec::new();
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b']' {
            self.pos += 1;
            return Ok(JsonVal::Arr(items));
        }
        loop {
            items.push(self.parse_val()?);
            self.skip_ws();
            if self.pos >= self.bytes.len() {
                return Err("unterminated array".to_string());
            }
            match self.bytes[self.pos] {
                b',' => self.pos += 1,
                b']' => {
                    self.pos += 1;
                    return Ok(JsonVal::Arr(items));
                }
                other => return Err(format!("expected ',' or ']', got '{}'", other as char)),
            }
        }
    }

    fn parse_obj(&mut self) -> Result<JsonVal, String> {
        self.pos += 1;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
            self.pos += 1;
            return Ok(JsonVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let k = self.parse_str()?;
            self.skip_ws();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b':' {
                return Err(format!("expected ':' at {}", self.pos));
            }
            self.pos += 1;
            let v = self.parse_val()?;
            map.insert(k, v);
            self.skip_ws();
            if self.pos >= self.bytes.len() {
                return Err("unterminated object".to_string());
            }
            match self.bytes[self.pos] {
                b',' => self.pos += 1,
                b'}' => {
                    self.pos += 1;
                    return Ok(JsonVal::Obj(map));
                }
                other => return Err(format!("expected ',' or '}}', got '{}'", other as char)),
            }
        }
    }
}

type SarifResultTuple = (String, String, String, usize);

/// Validates strict OASIS SARIF 2.1.0 structure required by GitHub Code Scanning.
fn assert_valid_sarif_2_1_0(raw: &str) -> (BTreeSet<String>, Vec<SarifResultTuple>) {
    let val = JsonParser::parse(raw).unwrap_or_else(|e| panic!("invalid JSON: {e}\n{raw}"));
    let root = val.as_obj().expect("SARIF root must be object");
    assert_eq!(
        root.get("$schema").and_then(JsonVal::as_str),
        Some("https://json.schemastore.org/sarif-2.1.0.json")
    );
    assert_eq!(root.get("version").and_then(JsonVal::as_str), Some("2.1.0"));
    let runs = root
        .get("runs")
        .and_then(JsonVal::as_arr)
        .expect("runs array required");
    assert_eq!(runs.len(), 1, "expected exactly 1 SARIF run");

    let run = runs[0].as_obj().expect("run must be object");
    let driver = run
        .get("tool")
        .and_then(JsonVal::as_obj)
        .and_then(|t| t.get("driver"))
        .and_then(JsonVal::as_obj)
        .expect("tool.driver required");
    assert_eq!(driver.get("name").and_then(JsonVal::as_str), Some("ILVM"));
    assert!(
        driver
            .get("version")
            .and_then(JsonVal::as_str)
            .is_some_and(|v| !v.is_empty()),
        "driver.version required"
    );
    assert!(
        driver
            .get("informationUri")
            .and_then(JsonVal::as_str)
            .is_some_and(|u| u.starts_with("https://")),
        "driver.informationUri required"
    );

    let rules_arr = driver
        .get("rules")
        .and_then(JsonVal::as_arr)
        .expect("tool.driver.rules array required");
    let mut rule_ids = BTreeSet::new();
    for rule in rules_arr {
        let ro = rule.as_obj().expect("rule must be object");
        let rid = ro
            .get("id")
            .and_then(JsonVal::as_str)
            .expect("rule.id required");
        assert!(rule_ids.insert(rid.to_string()), "duplicate rule.id {rid}");
        assert!(
            ro.get("shortDescription")
                .and_then(JsonVal::as_obj)
                .and_then(|d| d.get("text"))
                .and_then(JsonVal::as_str)
                .is_some_and(|t| !t.is_empty()),
            "rule.shortDescription.text required"
        );
    }

    let results_arr = run
        .get("results")
        .and_then(JsonVal::as_arr)
        .expect("runs[0].results array required");
    let mut parsed_results = Vec::new();
    for res in results_arr {
        let ro = res.as_obj().expect("result must be object");
        let rid = ro
            .get("ruleId")
            .and_then(JsonVal::as_str)
            .expect("result.ruleId required");
        assert!(
            rule_ids.contains(rid),
            "result.ruleId `{rid}` must be declared in tool.driver.rules: {rule_ids:?}"
        );
        let level = ro
            .get("level")
            .and_then(JsonVal::as_str)
            .expect("result.level required");
        assert!(
            matches!(level, "error" | "warning" | "note"),
            "invalid SARIF level `{level}`"
        );
        assert!(
            ro.get("message")
                .and_then(JsonVal::as_obj)
                .and_then(|m| m.get("text"))
                .and_then(JsonVal::as_str)
                .is_some_and(|t| !t.is_empty()),
            "result.message.text required"
        );
        let locs = ro
            .get("locations")
            .and_then(JsonVal::as_arr)
            .expect("result.locations array required");
        assert!(!locs.is_empty(), "result.locations must be non-empty");
        let phys = locs[0]
            .as_obj()
            .and_then(|l| l.get("physicalLocation"))
            .and_then(JsonVal::as_obj)
            .expect("physicalLocation required");
        let uri = phys
            .get("artifactLocation")
            .and_then(JsonVal::as_obj)
            .and_then(|a| a.get("uri"))
            .and_then(JsonVal::as_str)
            .expect("artifactLocation.uri required");
        assert!(
            !uri.is_empty() && !uri.contains('\\') && !uri.starts_with('/'),
            "SARIF URI must be normalized forward-slash relative path, got `{uri}`"
        );
        let start_line = phys
            .get("region")
            .and_then(JsonVal::as_obj)
            .and_then(|r| r.get("startLine"))
            .and_then(JsonVal::as_num)
            .expect("region.startLine required") as usize;
        assert!(start_line >= 1, "SARIF startLine must be >= 1");

        let fps = ro
            .get("partialFingerprints")
            .and_then(JsonVal::as_obj)
            .expect("partialFingerprints required");
        assert!(
            fps.get("primaryLocationLineHash")
                .and_then(JsonVal::as_str)
                .is_some_and(|s| !s.is_empty()),
            "partialFingerprints.primaryLocationLineHash required"
        );

        parsed_results.push((rid.to_string(), level.to_string(), uri.to_string(), start_line));
    }

    (rule_ids, parsed_results)
}

fn temp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ilvm_sarif_{tag}_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

#[test]
fn test_sarif_2_1_0_across_fsm_scan_fsm_check_diff_and_purity() {
    let ilvm_bin = env!("CARGO_BIN_EXE_ilvm");

    // 0. `ilvm --version` reports current workspace crate version
    let ver_out = Command::new(ilvm_bin)
        .arg("--version")
        .output()
        .expect("run --version");
    assert!(ver_out.status.success());
    let ver_str = String::from_utf8_lossy(&ver_out.stdout);
    assert_eq!(ver_str.trim(), format!("ilvm {}", env!("CARGO_PKG_VERSION")));

    let dir = temp_dir("e2e");

    let base_ts = r#"
export class WsGate {
  private connecting = false;
  private socket: WebSocket | null = null;
  private closed = false;

  // @ilvm-invariant: connecting => has_socket
  connect(url: string) {
    if (this.closed || this.connecting) return;
    this.connecting = true;
    try {
      this.socket = new WebSocket(url);
    } catch (err) {
      this.connecting = false;
      throw err;
    }
  }

  close() {
    this.closed = true;
    this.socket?.close();
    this.socket = null;
    this.connecting = false;
  }
}
"#;

    let head_buggy_ts = r#"
export class WsGate {
  private connecting = false;
  private socket: WebSocket | null = null;
  private closed = false;

  // @ilvm-invariant: connecting => has_socket
  connect(url: string) {
    if (this.closed || this.connecting) return;
    this.connecting = true;
    this.socket = new WebSocket(url);
  }

  close() {
    this.closed = true;
    this.socket?.close();
    this.socket = null;
    this.connecting = false;
  }
}
"#;

    let impure_core_rs = r#"
use std::fs;
pub fn bad_core() {
    let _ = fs::read_to_string("secret");
}
"#;

    let base_path = dir.join("base.ts");
    let head_path = dir.join("head.ts");
    let impure_path = dir.join("impure_core.rs");
    fs::write(&base_path, base_ts).expect("write base.ts");
    fs::write(&head_path, head_buggy_ts).expect("write head.ts");
    fs::write(&impure_path, impure_core_rs).expect("write impure_core.rs");

    // 1. `ilvm fsm-scan <head.ts> --ast --format sarif`
    let scan_out = Command::new(ilvm_bin)
        .args(["fsm-scan", head_path.to_str().unwrap(), "--ast", "--format", "sarif"])
        .output()
        .expect("run fsm-scan sarif");
    assert!(scan_out.status.success(), "fsm-scan sarif failed: {}", String::from_utf8_lossy(&scan_out.stderr));
    let scan_stdout = String::from_utf8_lossy(&scan_out.stdout);
    let (scan_rules, scan_results) = assert_valid_sarif_2_1_0(&scan_stdout);
    assert!(
        scan_rules.contains("ILVM/EARLY_RETURN_STATE_TEAR"),
        "expected EARLY_RETURN_STATE_TEAR rule in SARIF: {scan_rules:?}"
    );
    assert!(
        scan_results
            .iter()
            .any(|(rid, lvl, _, _)| rid == "ILVM/EARLY_RETURN_STATE_TEAR" && lvl == "error"),
        "expected error-level EARLY_RETURN_STATE_TEAR result: {scan_results:?}"
    );

    // 2. `ilvm fsm-check <head.ts> --type WsGate --format sarif`
    let chk_out = Command::new(ilvm_bin)
        .args([
            "fsm-check",
            head_path.to_str().unwrap(),
            "--type",
            "WsGate",
            "--format",
            "sarif",
        ])
        .output()
        .expect("run fsm-check sarif");
    assert!(!chk_out.status.success(), "buggy fsm-check should exit non-zero");
    let chk_stdout = String::from_utf8_lossy(&chk_out.stdout);
    let (chk_rules, chk_results) = assert_valid_sarif_2_1_0(&chk_stdout);
    assert!(
        chk_rules.contains("ILVM/INVARIANT_VIOLATION"),
        "expected INVARIANT_VIOLATION rule in fsm-check SARIF: {chk_rules:?}"
    );
    assert!(
        chk_results
            .iter()
            .any(|(rid, lvl, _, _)| rid == "ILVM/INVARIANT_VIOLATION" && lvl == "error"),
        "expected error-level INVARIANT_VIOLATION result: {chk_results:?}"
    );

    // 3. `ilvm diff <head.ts> --base <base.ts> --type WsGate --format sarif`
    let diff_out = Command::new(ilvm_bin)
        .args([
            "diff",
            head_path.to_str().unwrap(),
            "--base",
            base_path.to_str().unwrap(),
            "--type",
            "WsGate",
            "--format",
            "sarif",
        ])
        .output()
        .expect("run diff sarif");
    assert!(!diff_out.status.success(), "regressed diff should exit non-zero");
    let diff_stdout = String::from_utf8_lossy(&diff_out.stdout);
    let (diff_rules, diff_results) = assert_valid_sarif_2_1_0(&diff_stdout);
    assert!(
        !diff_rules.is_empty() && !diff_results.is_empty(),
        "expected non-empty SARIF rules and results on regressed PR diff"
    );

    // 4. Clean diff (`base` vs `base`) produces valid empty-results SARIF 2.1.0 with exit code 0!
    let clean_diff = Command::new(ilvm_bin)
        .args([
            "diff",
            base_path.to_str().unwrap(),
            "--base",
            base_path.to_str().unwrap(),
            "--type",
            "WsGate",
            "--format",
            "sarif",
        ])
        .output()
        .expect("run clean diff sarif");
    assert!(clean_diff.status.success(), "clean diff should succeed");
    let (_, clean_results) = assert_valid_sarif_2_1_0(&String::from_utf8_lossy(&clean_diff.stdout));
    assert!(clean_results.is_empty(), "clean diff should emit 0 SARIF results");

    // 5. `ilvm fsm-scan <impure_core.rs> --purity-check --format sarif`
    let pur_out = Command::new(ilvm_bin)
        .args([
            "fsm-scan",
            impure_path.to_str().unwrap(),
            "--purity-check",
            "--format",
            "sarif",
        ])
        .output()
        .expect("run purity-check sarif");
    assert!(!pur_out.status.success(), "impure core should fail purity-check");
    let (pur_rules, pur_results) =
        assert_valid_sarif_2_1_0(&String::from_utf8_lossy(&pur_out.stdout));
    assert!(pur_rules.contains("ILVM/PURITY_VIOLATION"));
    assert!(!pur_results.is_empty());

    let _ = fs::remove_dir_all(&dir);
}
