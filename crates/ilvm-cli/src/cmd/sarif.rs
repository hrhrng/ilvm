//! Pure-stdlib OASIS SARIF 2.1.0 serializer for native GitHub Code Scanning uploads
//! (`--format sarif` across `ilvm fsm-scan`, `ilvm fsm-check`, `ilvm diff --base`, and `ilvm check`).

use std::collections::BTreeMap;

use super::json_escape_cli;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SarifLevel {
    Error,
    Warning,
    Note,
}

impl SarifLevel {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            SarifLevel::Error => "error",
            SarifLevel::Warning => "warning",
            SarifLevel::Note => "note",
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) struct SarifRule {
    pub(crate) id: String,
    pub(crate) name: String,
    pub(crate) short_description: String,
    pub(crate) full_description: String,
    pub(crate) default_level: SarifLevel,
    pub(crate) tags: Vec<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct SarifResult {
    pub(crate) rule_id: String,
    pub(crate) level: SarifLevel,
    pub(crate) message: String,
    pub(crate) uri: String,
    pub(crate) start_line: usize,
    pub(crate) fingerprint: String,
}

#[derive(Debug, Default)]
pub(crate) struct SarifLogBuilder {
    rules: BTreeMap<String, SarifRule>,
    results: Vec<SarifResult>,
}

impl SarifLogBuilder {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn ensure_rule(&mut self, rule: SarifRule) {
        self.rules.entry(rule.id.clone()).or_insert(rule);
    }

    pub(crate) fn push_result(&mut self, result: SarifResult) {
        self.results.push(result);
    }

    pub(crate) fn to_json(&self) -> String {
        let mut out = String::with_capacity(2048);
        out.push_str("{\n");
        out.push_str("  \"$schema\": \"https://json.schemastore.org/sarif-2.1.0.json\",\n");
        out.push_str("  \"version\": \"2.1.0\",\n");
        out.push_str("  \"runs\": [\n");
        out.push_str("    {\n");
        out.push_str("      \"tool\": {\n");
        out.push_str("        \"driver\": {\n");
        out.push_str("          \"name\": \"ILVM\",\n");
        out.push_str(&format!(
            "          \"version\": \"{}\",\n",
            json_escape_cli(env!("CARGO_PKG_VERSION"))
        ));
        out.push_str("          \"informationUri\": \"https://github.com/hrhrng/ilvm\",\n");
        out.push_str("          \"rules\": [");
        if !self.rules.is_empty() {
            out.push('\n');
            for (idx, rule) in self.rules.values().enumerate() {
                if idx > 0 {
                    out.push_str(",\n");
                }
                let tags_json: Vec<String> = rule
                    .tags
                    .iter()
                    .map(|t| format!("\"{}\"", json_escape_cli(t)))
                    .collect();
                out.push_str("            {\n");
                out.push_str(&format!(
                    "              \"id\": \"{}\",\n",
                    json_escape_cli(&rule.id)
                ));
                out.push_str(&format!(
                    "              \"name\": \"{}\",\n",
                    json_escape_cli(&rule.name)
                ));
                out.push_str(&format!(
                    "              \"shortDescription\": {{ \"text\": \"{}\" }},\n",
                    json_escape_cli(&rule.short_description)
                ));
                out.push_str(&format!(
                    "              \"fullDescription\": {{ \"text\": \"{}\" }},\n",
                    json_escape_cli(&rule.full_description)
                ));
                out.push_str(&format!(
                    "              \"defaultConfiguration\": {{ \"level\": \"{}\" }},\n",
                    rule.default_level.as_str()
                ));
                out.push_str(&format!(
                    "              \"properties\": {{ \"tags\": [{}] }}\n",
                    tags_json.join(", ")
                ));
                out.push_str("            }");
            }
            out.push_str("\n          ");
        }
        out.push_str("]\n");
        out.push_str("        }\n");
        out.push_str("      },\n");
        out.push_str("      \"results\": [");
        if !self.results.is_empty() {
            out.push('\n');
            for (idx, r) in self.results.iter().enumerate() {
                if idx > 0 {
                    out.push_str(",\n");
                }
                let uri = normalize_sarif_uri(&r.uri);
                let line = r.start_line.max(1);
                out.push_str("        {\n");
                out.push_str(&format!(
                    "          \"ruleId\": \"{}\",\n",
                    json_escape_cli(&r.rule_id)
                ));
                out.push_str(&format!(
                    "          \"level\": \"{}\",\n",
                    r.level.as_str()
                ));
                out.push_str(&format!(
                    "          \"message\": {{ \"text\": \"{}\" }},\n",
                    json_escape_cli(&r.message)
                ));
                out.push_str("          \"locations\": [\n");
                out.push_str("            {\n");
                out.push_str("              \"physicalLocation\": {\n");
                out.push_str(&format!(
                    "                \"artifactLocation\": {{ \"uri\": \"{}\" }},\n",
                    json_escape_cli(&uri)
                ));
                out.push_str(&format!(
                    "                \"region\": {{ \"startLine\": {line} }}\n"
                ));
                out.push_str("              }\n");
                out.push_str("            }\n");
                out.push_str("          ],\n");
                out.push_str("          \"partialFingerprints\": {\n");
                out.push_str(&format!(
                    "            \"primaryLocationLineHash\": \"{}\",\n",
                    json_escape_cli(&r.fingerprint)
                ));
                out.push_str(&format!(
                    "            \"ilvmFingerprint\": \"{}\"\n",
                    json_escape_cli(&r.fingerprint)
                ));
                out.push_str("          }\n");
                out.push_str("        }");
            }
            out.push_str("\n      ");
        }
        out.push_str("]\n");
        out.push_str("    }\n");
        out.push_str("  ]\n");
        out.push_str("}\n");
        out
    }
}

pub(crate) fn normalize_sarif_uri(path: &str) -> String {
    let mut s = path.replace('\\', "/");
    while let Some(stripped) = s.strip_prefix("./") {
        s = stripped.to_string();
    }
    if let Some(stripped) = s.strip_prefix('/') {
        s = stripped.to_string();
    }
    if s.is_empty() {
        "unknown".to_string()
    } else {
        s
    }
}

pub(crate) fn rule_name_from_code(code: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in code.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap {
                out.push(ch.to_ascii_uppercase());
                cap = false;
            } else {
                out.push(ch.to_ascii_lowercase());
            }
        } else {
            cap = true;
        }
    }
    if out.is_empty() {
        "IlvmRule".to_string()
    } else {
        out
    }
}
