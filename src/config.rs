//! Workspace configuration (`ward.toml`) and inline suppression (`// ward:allow WARD-XXX-NNN`).

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CustomSanitizerConfig {
    pub pattern: String,
    pub clears: Vec<String>,
    #[serde(default)]
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WardConfig {
    /// Minimum severity to fail CI (`none`, `critical`, `high`, `medium`).
    #[serde(default)]
    pub fail_on: Option<String>,
    /// Rule codes suppressed globally across the workspace (e.g. `["WARD-PANIC-007"]`).
    #[serde(default)]
    pub ignore_rules: Vec<String>,
    /// Relative path prefixes or directory names to exclude from scanning.
    #[serde(default)]
    pub exclude_paths: Vec<String>,
    /// Additional JSON rulepack files or directories to merge into the registry.
    #[serde(default)]
    pub extra_rulepacks: Vec<PathBuf>,
    /// Extra auth extractor type substrings (lowercased) that establish route auth.
    #[serde(default)]
    pub custom_auth_extractors: Vec<String>,
    /// Extra auth helper function substrings that establish route auth.
    #[serde(default)]
    pub custom_auth_functions: Vec<String>,
    /// Extra CSRF verification function substrings.
    #[serde(default)]
    pub custom_csrf_functions: Vec<String>,
    /// Extra custom sanitizers clearing specific taint classes.
    #[serde(default)]
    pub custom_sanitizers: Vec<CustomSanitizerConfig>,
    /// Automatically verify `.mcp.json` / `mcp.json` / `claude_desktop_config.json` files in workspace (defaults to `true`).
    #[serde(default = "default_check_mcp_configs")]
    pub check_mcp_configs: bool,
}

const fn default_check_mcp_configs() -> bool {
    true
}

impl Default for WardConfig {
    fn default() -> Self {
        Self {
            fail_on: None,
            ignore_rules: Vec::new(),
            exclude_paths: Vec::new(),
            extra_rulepacks: Vec::new(),
            custom_auth_extractors: Vec::new(),
            custom_auth_functions: Vec::new(),
            custom_csrf_functions: Vec::new(),
            custom_sanitizers: Vec::new(),
            check_mcp_configs: true,
        }
    }
}

impl WardConfig {
    /// Loads `ward.toml` from `root/ward.toml` if present, or returns defaults.
    pub fn load_from_root(root: &Path) -> Result<Self, String> {
        let candidate = root.join("ward.toml");
        if !candidate.exists() {
            return Ok(Self::default());
        }
        Self::load_from_file(&candidate)
    }

    pub fn load_from_file(path: &Path) -> Result<Self, String> {
        let raw = std::fs::read_to_string(path)
            .map_err(|e| format!("failed reading {}: {e}", path.display()))?;
        toml::from_str(&raw).map_err(|e| format!("invalid TOML in {}: {e}", path.display()))
    }

    pub fn starter_template() -> &'static str {
        r#"# cargo-ward workspace configuration (https://github.com/klarionsh/cargo-ward)
# Place this file in your Cargo workspace root.

# Minimum severity that triggers a non-zero exit code: "none" | "critical" | "high" | "medium"
fail_on = "high"

# Suppress specific built-in rule codes globally (or use `// ward:allow WARD-XXX-NNN` inline)
ignore_rules = []

# Additional relative directories or path substrings to skip
exclude_paths = ["migrations", "generated"]

# Load custom company JSON rulepack files or directories
extra_rulepacks = []

# Register custom auth extractors and verification helpers for dominator-tree route proofs
custom_auth_extractors = []
custom_auth_functions = []
custom_csrf_functions = []

# Register custom sanitizers that clear specific taint classes:
# [[custom_sanitizers]]
# pattern = "sanitize_sql_ident("
# clears = ["SQLI"]
# reason = "company strict SQL identifier allowlist"
"#
    }
}

/// Parses inline `// ward:allow WARD-XXX-NNN` (or `// ward:allow ALL`) comments in a Rust source file.
/// A comment on line `L` applies to line `L` AND line `L + 1` (supporting both trailing and above-line annotations).
pub fn parse_inline_suppressions(src: &str) -> HashMap<usize, HashSet<String>> {
    let mut map: HashMap<usize, HashSet<String>> = HashMap::new();
    for (idx, line) in src.lines().enumerate() {
        let line_no = idx + 1;
        let Some(pos) = line.find("ward:allow") else {
            continue;
        };
        let rest = &line[pos + "ward:allow".len()..];
        // Stop at `--` reason delimiter if provided
        let codes_part = rest.split("--").next().unwrap_or(rest);
        let codes: Vec<String> = codes_part
            .split(|c: char| c == ',' || c.is_whitespace() || c == '(' || c == ')')
            .filter(|t| !t.is_empty())
            .map(|t| t.to_ascii_uppercase())
            .filter(|t| t == "ALL" || t.starts_with("WARD-") || t.starts_with("CWE-"))
            .collect();
        if codes.is_empty() {
            continue;
        }
        for target_line in [line_no, line_no + 1] {
            let entry = map.entry(target_line).or_default();
            for c in &codes {
                entry.insert(c.clone());
            }
        }
    }
    map
}
