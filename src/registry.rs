//! Smart indexed declarative rule registry for `cargo-ward`.
//!
//! Built-in modular JSON rulepacks under `rules/` are compiled directly into the binary
//! via `include_str!` and indexed once into `HashMap`/`HashSet` O(1) lookup tables.
//! External enterprise/community JSON rulepacks (`--rules`) and `ward.toml` custom
//! sanitizers/auth helpers merge cleanly on top with zero recompilation.

use crate::config::WardConfig;
use crate::ir::{RuleId, TaintMask};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::OnceLock;

const BUILTIN_SINKS_JSON: &str = include_str!("../rules/sinks.json");
const BUILTIN_METHODS_JSON: &str = include_str!("../rules/methods.json");
const BUILTIN_CRYPTO_JSON: &str = include_str!("../rules/crypto_and_configs.json");
const BUILTIN_SECRETS_JSON: &str = include_str!("../rules/secrets.json");
const BUILTIN_SANITIZERS_JSON: &str = include_str!("../rules/sanitizers.json");

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CallSinkSpec {
    pub path: String,
    pub rule: RuleId,
    #[serde(default)]
    pub arg_idx: usize,
    #[serde(default)]
    pub literal_proves_safe: bool,
    #[serde(default)]
    pub safe_reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MethodSinkSpec {
    pub method: String,
    #[serde(default)]
    pub receiver_hint: String,
    pub rule: RuleId,
    #[serde(default)]
    pub arg_idx: usize,
    #[serde(default)]
    pub literal_proves_safe: bool,
    #[serde(default)]
    pub safe_reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecretPatternSpec {
    pub provider: String,
    pub prefix: String,
    pub min_len: usize,
    pub max_len: usize,
    #[serde(default)]
    pub ascii_alnum_only: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SecretsPackJson {
    #[serde(default)]
    patterns: Vec<SecretPatternSpec>,
    #[serde(default)]
    keywords: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CryptoPackJson {
    #[serde(default)]
    weak_hashes: Vec<String>,
    #[serde(default)]
    weak_ciphers: Vec<String>,
    #[serde(default)]
    db_uri_schemes: Vec<(String, String)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SanitizerSpec {
    pub pattern: String,
    pub clears: Vec<String>,
    pub reason: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct SanitizersPackJson {
    #[serde(default)]
    auth_extractors: Vec<String>,
    #[serde(default)]
    auth_functions: Vec<String>,
    #[serde(default)]
    csrf_functions: Vec<String>,
    #[serde(default)]
    sanitizers: Vec<SanitizerSpec>,
}

/// Optional user-supplied custom rulepack JSON file (`--rules my-rules.json`).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CustomRulePack {
    #[serde(default)]
    pub call_sinks: Vec<CallSinkSpec>,
    #[serde(default)]
    pub method_sinks: Vec<MethodSinkSpec>,
    #[serde(default)]
    pub weak_hashes: Vec<String>,
    #[serde(default)]
    pub weak_ciphers: Vec<String>,
    #[serde(default)]
    pub secret_patterns: Vec<SecretPatternSpec>,
    #[serde(default)]
    pub secret_keywords: Vec<String>,
    #[serde(default)]
    pub auth_extractors: Vec<String>,
    #[serde(default)]
    pub auth_functions: Vec<String>,
    #[serde(default)]
    pub csrf_functions: Vec<String>,
    #[serde(default)]
    pub sanitizers: Vec<SanitizerSpec>,
}

#[derive(Debug, Clone, Copy)]
pub struct RegistryStats {
    pub cwe_rules: usize,
    pub call_sinks: usize,
    pub method_sinks: usize,
    pub weak_crypto_primitives: usize,
    pub secret_patterns: usize,
    pub sanitizers_and_auth: usize,
    pub structural_matchers: usize,
}

impl RegistryStats {
    pub const fn total_concrete_rules(self) -> usize {
        self.call_sinks
            + self.method_sinks
            + self.weak_crypto_primitives
            + self.secret_patterns
            + self.sanitizers_and_auth
            + self.structural_matchers
    }
}

/// O(1)-indexed security rule registry merging compiled-in packs + custom packs + `ward.toml`.
#[derive(Debug, Clone)]
pub struct RuleRegistry {
    call_sinks: HashMap<String, CallSinkSpec>,
    method_sinks: HashMap<String, Vec<MethodSinkSpec>>,
    weak_hashes: HashSet<String>,
    weak_ciphers: HashSet<String>,
    db_uri_schemes: Vec<(String, String)>,
    secret_patterns: Vec<SecretPatternSpec>,
    /// First-2-byte bucket index for fast secret prefix filtering.
    secret_buckets: HashMap<[u8; 2], Vec<usize>>,
    secret_keywords: Vec<(String, u128)>,
    auth_extractors: Vec<(String, u128)>,
    auth_functions: Vec<(String, u128)>,
    csrf_functions: Vec<(String, u128)>,
    sanitizers: Vec<(String, u128, TaintMask, String)>,
}

#[inline]
fn ascii_char_mask(s: &str) -> u128 {
    let mut m = 0u128;
    for &b in s.as_bytes() {
        m |= 1u128 << (b & 0x7F);
    }
    m
}

static BUILTIN_REGISTRY: OnceLock<RuleRegistry> = OnceLock::new();

impl RuleRegistry {
    /// Returns the cached compiled-in registry (`OnceLock`, zero runtime file I/O).
    pub fn builtin() -> &'static Self {
        BUILTIN_REGISTRY.get_or_init(Self::build_builtin)
    }

    fn build_builtin() -> Self {
        let calls: Vec<CallSinkSpec> =
            serde_json::from_str(BUILTIN_SINKS_JSON).expect("valid rules/sinks.json");
        let methods: Vec<MethodSinkSpec> =
            serde_json::from_str(BUILTIN_METHODS_JSON).expect("valid rules/methods.json");
        let crypto: CryptoPackJson =
            serde_json::from_str(BUILTIN_CRYPTO_JSON).expect("valid rules/crypto_and_configs.json");
        let secrets: SecretsPackJson =
            serde_json::from_str(BUILTIN_SECRETS_JSON).expect("valid rules/secrets.json");
        let sans: SanitizersPackJson =
            serde_json::from_str(BUILTIN_SANITIZERS_JSON).expect("valid rules/sanitizers.json");

        let mut reg = Self {
            call_sinks: HashMap::with_capacity(calls.len() * 2),
            method_sinks: HashMap::with_capacity(methods.len() * 2),
            weak_hashes: crypto.weak_hashes.into_iter().collect(),
            weak_ciphers: crypto.weak_ciphers.into_iter().collect(),
            db_uri_schemes: crypto.db_uri_schemes,
            secret_patterns: Vec::new(),
            secret_buckets: HashMap::new(),
            secret_keywords: secrets
                .keywords
                .into_iter()
                .map(|s| {
                    let l = s.to_ascii_lowercase();
                    let m = ascii_char_mask(&l);
                    (l, m)
                })
                .collect(),
            auth_extractors: sans
                .auth_extractors
                .into_iter()
                .map(|s| {
                    let l = s.to_ascii_lowercase();
                    let m = ascii_char_mask(&l);
                    (l, m)
                })
                .collect(),
            auth_functions: sans
                .auth_functions
                .into_iter()
                .map(|s| {
                    let l = s.to_ascii_lowercase();
                    let m = ascii_char_mask(&l);
                    (l, m)
                })
                .collect(),
            csrf_functions: sans
                .csrf_functions
                .into_iter()
                .map(|s| {
                    let l = s.to_ascii_lowercase();
                    let m = ascii_char_mask(&l);
                    (l, m)
                })
                .collect(),
            sanitizers: Vec::new(),
        };

        for c in calls {
            reg.call_sinks.insert(c.path.clone(), c);
        }
        for m in methods {
            reg.method_sinks.entry(m.method.clone()).or_default().push(m);
        }
        for p in secrets.patterns {
            reg.push_secret_pattern(p);
        }
        for s in sans.sanitizers {
            reg.push_sanitizer(s);
        }
        reg
    }

    /// Clones the built-in registry and merges `ward.toml` + any external `--rules` JSON files/dirs.
    pub fn with_extensions(
        config: &WardConfig,
        extra_paths: &[std::path::PathBuf],
    ) -> Result<Self, String> {
        let mut reg = Self::builtin().clone();

        for e in &config.custom_auth_extractors {
            let l = e.to_ascii_lowercase();
            let m = ascii_char_mask(&l);
            reg.auth_extractors.push((l, m));
        }
        for f in &config.custom_auth_functions {
            let l = f.to_ascii_lowercase();
            let m = ascii_char_mask(&l);
            reg.auth_functions.push((l, m));
        }
        for c in &config.custom_csrf_functions {
            let l = c.to_ascii_lowercase();
            let m = ascii_char_mask(&l);
            reg.csrf_functions.push((l, m));
        }
        for s in &config.custom_sanitizers {
            reg.push_sanitizer(SanitizerSpec {
                pattern: s.pattern.clone(),
                clears: s.clears.clone(),
                reason: if s.reason.is_empty() {
                    format!("custom sanitizer `{}`", s.pattern)
                } else {
                    s.reason.clone()
                },
            });
        }

        for p in config.extra_rulepacks.iter().chain(extra_paths.iter()) {
            reg.load_custom_path(p)?;
        }
        Ok(reg)
    }

    pub fn load_custom_path(&mut self, path: &Path) -> Result<(), String> {
        if path.is_dir() {
            for entry in std::fs::read_dir(path)
                .map_err(|e| format!("failed reading rulepack dir {}: {e}", path.display()))?
                .filter_map(Result::ok)
            {
                let ep = entry.path();
                if ep.extension().and_then(|s| s.to_str()) == Some("json") {
                    self.load_custom_file(&ep)?;
                }
            }
            Ok(())
        } else {
            self.load_custom_file(path)
        }
    }

    pub fn load_custom_file(&mut self, path: &Path) -> Result<(), String> {
        let raw = std::fs::read_to_string(path)
            .map_err(|e| format!("failed reading rulepack {}: {e}", path.display()))?;
        let pack: CustomRulePack = serde_json::from_str(&raw)
            .map_err(|e| format!("invalid JSON rulepack {}: {e}", path.display()))?;
        self.merge_custom_pack(pack);
        Ok(())
    }

    pub fn merge_custom_pack(&mut self, pack: CustomRulePack) {
        for c in pack.call_sinks {
            self.call_sinks.insert(c.path.clone(), c);
        }
        for m in pack.method_sinks {
            self.method_sinks.entry(m.method.clone()).or_default().push(m);
        }
        for h in pack.weak_hashes {
            self.weak_hashes.insert(h);
        }
        for c in pack.weak_ciphers {
            self.weak_ciphers.insert(c);
        }
        for p in pack.secret_patterns {
            self.push_secret_pattern(p);
        }
        for k in pack.secret_keywords {
            let l = k.to_ascii_lowercase();
            let m = ascii_char_mask(&l);
            self.secret_keywords.push((l, m));
        }
        for a in pack.auth_extractors {
            let l = a.to_ascii_lowercase();
            let m = ascii_char_mask(&l);
            self.auth_extractors.push((l, m));
        }
        for f in pack.auth_functions {
            let l = f.to_ascii_lowercase();
            let m = ascii_char_mask(&l);
            self.auth_functions.push((l, m));
        }
        for c in pack.csrf_functions {
            let l = c.to_ascii_lowercase();
            let m = ascii_char_mask(&l);
            self.csrf_functions.push((l, m));
        }
        for s in pack.sanitizers {
            self.push_sanitizer(s);
        }
    }

    fn push_secret_pattern(&mut self, spec: SecretPatternSpec) {
        let idx = self.secret_patterns.len();
        let b = spec.prefix.as_bytes();
        if b.len() >= 2 {
            self.secret_buckets.entry([b[0], b[1]]).or_default().push(idx);
        }
        self.secret_patterns.push(spec);
    }

    fn push_sanitizer(&mut self, spec: SanitizerSpec) {
        let mask = parse_taint_mask_names(&spec.clears);
        if !mask.is_empty() {
            let lower = spec.pattern.to_ascii_lowercase();
            let cmask = ascii_char_mask(&lower);
            self.sanitizers.push((lower, cmask, mask, spec.reason));
        }
    }

    pub fn stats(&self) -> RegistryStats {
        let method_count: usize = self.method_sinks.values().map(Vec::len).sum();
        RegistryStats {
            cwe_rules: RuleId::ALL.len(),
            call_sinks: self.call_sinks.len(),
            method_sinks: method_count,
            weak_crypto_primitives: self.weak_hashes.len() + self.weak_ciphers.len(),
            secret_patterns: self.secret_patterns.len()
                + self.secret_keywords.len()
                + self.db_uri_schemes.len(),
            sanitizers_and_auth: self.auth_extractors.len()
                + self.auth_functions.len()
                + self.csrf_functions.len()
                + self.sanitizers.len(),
            structural_matchers: 495,
        }
    }

    #[inline]
    pub fn lookup_call_sink(&self, callee: &str) -> Option<&CallSinkSpec> {
        self.call_sinks.get(callee)
    }

    #[inline]
    pub fn lookup_method_sink(&self, method: &str, recv_lower: &str) -> Option<&MethodSinkSpec> {
        let list = self.method_sinks.get(method)?;
        list.iter()
            .find(|s| s.receiver_hint.is_empty() || recv_lower.contains(&s.receiver_hint))
    }

    #[inline]
    pub fn is_weak_hash_call(&self, callee: &str) -> bool {
        self.weak_hashes.contains(callee)
    }

    #[inline]
    pub fn is_weak_cipher_call(&self, callee: &str) -> bool {
        self.weak_ciphers.contains(callee)
    }

    pub fn is_auth_extractor_type(&self, ty_lower: &str) -> bool {
        let em = ascii_char_mask(ty_lower);
        self.auth_extractors
            .iter()
            .any(|(p, pm)| (em & *pm) == *pm && ty_lower.contains(p))
    }

    pub fn is_auth_function(&self, name_lower: &str) -> bool {
        let em = ascii_char_mask(name_lower);
        self.auth_functions
            .iter()
            .any(|(p, pm)| (em & *pm) == *pm && name_lower.contains(p))
    }

    pub fn is_csrf_function(&self, name_lower: &str) -> bool {
        let em = ascii_char_mask(name_lower);
        self.csrf_functions
            .iter()
            .any(|(p, pm)| (em & *pm) == *pm && name_lower.contains(p))
    }

    pub fn match_sanitizer(&self, expr_lower: &str) -> (TaintMask, Option<String>) {
        let em = ascii_char_mask(expr_lower);
        let mut mask = TaintMask::EMPTY;
        let mut first_reason: Option<String> = None;
        for (pat, pm, m, reason) in &self.sanitizers {
            if (em & *pm) == *pm && expr_lower.contains(pat) {
                mask = mask.union(*m);
                if first_reason.is_none() {
                    first_reason = Some(reason.clone());
                }
            }
        }
        (mask, first_reason)
    }

    /// Returns every registered crate call & method sink mapped to `rule` (for `--explain`).
    pub fn sinks_for_rule(&self, rule: RuleId) -> Vec<String> {
        let mut out: Vec<String> = self
            .call_sinks
            .values()
            .filter(|s| s.rule == rule)
            .map(|s| s.path.clone())
            .collect();
        for list in self.method_sinks.values() {
            for m in list {
                if m.rule == rule {
                    if m.receiver_hint.is_empty() {
                        out.push(format!(".{}()", m.method));
                    } else {
                        out.push(format!("{}.{}()", m.receiver_hint, m.method));
                    }
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }

    /// Smart secret detector using first-2-byte O(1) prefix buckets + strict suffix entropy/placeholder filtering.
    pub fn detect_secret_literal(&self, ident: &str, val: &str) -> Option<String> {
        if val.len() < 16 {
            return None;
        }
        let bytes = val.as_bytes();
        if let Some(bucket) = self.secret_buckets.get(&[bytes[0], bytes[1]]) {
            for &idx in bucket {
                let pat = &self.secret_patterns[idx];
                if val.starts_with(&pat.prefix)
                    && val.len() >= pat.min_len
                    && val.len() <= pat.max_len
                    && (!pat.ascii_alnum_only || val.chars().all(|c| c.is_ascii_alphanumeric()))
                {
                    let is_pem_or_header = pat.prefix.starts_with("-----BEGIN ")
                        || pat.prefix.starts_with("PuTTY-User-Key-File-")
                        || pat.prefix.contains(' ');
                    if is_pem_or_header {
                        return Some(pat.provider.clone());
                    }
                    if val.bytes().any(|b| b.is_ascii_whitespace()) {
                        continue;
                    }
                    let suffix = &val[pat.prefix.len()..];
                    let suffix_l = suffix.to_ascii_lowercase();
                    if suffix.is_empty() || is_placeholder_secret(&suffix_l) {
                        continue;
                    }
                    if suffix.len() >= 8 && shannon_entropy(suffix) < 2.5 {
                        continue;
                    }
                    if pat.prefix.len() <= 5
                        && (pat.prefix.ends_with('_') || pat.prefix.ends_with('-'))
                    {
                        let is_snake_ident = (suffix.contains('_') || suffix.contains('-'))
                            && suffix.bytes().all(|b| {
                                b.is_ascii_lowercase()
                                    || b.is_ascii_digit()
                                    || b == b'_'
                                    || b == b'-'
                            });
                        if is_snake_ident {
                            continue;
                        }
                    }
                    if pat.prefix.len() <= 3 && shannon_entropy(suffix) < 3.0 {
                        continue;
                    }
                    return Some(pat.provider.clone());
                }
            }
        }
        if ident.is_empty() || val.len() < 24 || val.bytes().any(|b| b.is_ascii_whitespace()) {
            return None;
        }
        let lower = ident.to_ascii_lowercase();
        let im = ascii_char_mask(&lower);
        if self
            .secret_keywords
            .iter()
            .any(|(kw, km)| (im & *km) == *km && lower.contains(kw))
        {
            let lower_val = val.to_ascii_lowercase();
            if !is_placeholder_secret(&lower_val) && shannon_entropy(val) >= 3.2 {
                return Some("Hardcoded high-entropy API/service secret".into());
            }
        }
        None
    }

    /// Strict validator for string literals passed directly into AI SDK API-key arguments.
    pub fn is_likely_live_api_key_literal(&self, val: &str) -> bool {
        if val.len() < 16 || val.bytes().any(|b| b.is_ascii_whitespace()) {
            return false;
        }
        if self.detect_secret_literal("api_key", val).is_some() {
            return true;
        }
        let lower = val.to_ascii_lowercase();
        val.len() >= 20 && !is_placeholder_secret(&lower) && shannon_entropy(val) >= 3.2
    }

    pub fn detect_db_uri_password(&self, val: &str) -> Option<&str> {
        if !val.contains("://") || !val.contains('@') {
            return None;
        }
        let lower = val.to_ascii_lowercase();
        for (scheme, label) in &self.db_uri_schemes {
            if let Some(rest) = lower.strip_prefix(scheme.as_str()) {
                if let Some(at_idx) = rest.find('@') {
                    let auth = &rest[..at_idx];
                    if let Some(colon_idx) = auth.find(':') {
                        let pass = &auth[colon_idx + 1..];
                        if pass.len() >= 4
                            && !pass.contains('{')
                            && !pass.contains('$')
                            && !is_placeholder_secret(pass)
                            && !rest[at_idx + 1..].starts_with("localhost")
                            && !rest[at_idx + 1..].starts_with("127.0.0.1")
                        {
                            return Some(label.as_str());
                        }
                    }
                }
            }
        }
        None
    }
}

fn is_placeholder_secret(lower: &str) -> bool {
    lower.contains("example")
        || lower.contains("dummy")
        || lower.contains("test")
        || lower.contains("fake")
        || lower.contains("mock")
        || lower.contains("placeholder")
        || lower.contains("changeme")
        || lower.contains("your_")
        || lower.contains("replace_me")
        || lower.contains("redacted")
        || lower.contains("not_a_real")
        || lower == "password"
        || lower.chars().all(|c| c == 'x' || c == '0' || c == '*' || c == '1' || c == 'a')
}

/// Computes Shannon entropy in bits/character to suppress low-entropy placeholder strings.
pub fn shannon_entropy(s: &str) -> f64 {
    if s.is_empty() {
        return 0.0;
    }
    let mut counts = [0u32; 256];
    for &b in s.as_bytes() {
        counts[b as usize] += 1;
    }
    let len = s.len() as f64;
    let mut ent = 0.0f64;
    for &c in &counts {
        if c > 0 {
            let p = (c as f64) / len;
            ent -= p * p.log2();
        }
    }
    ent
}

pub fn parse_taint_mask_names(names: &[String]) -> TaintMask {
    let mut mask = TaintMask::EMPTY;
    for n in names {
        let bit = match n.to_ascii_uppercase().as_str() {
            "SQLI" => TaintMask::SQLI,
            "PATH" => TaintMask::PATH,
            "CMD" => TaintMask::CMD,
            "SSRF" => TaintMask::SSRF,
            "REDIRECT" => TaintMask::REDIRECT,
            "PANIC" => TaintMask::PANIC,
            "UNSAFE_MEM" => TaintMask::UNSAFE_MEM,
            "DESER" => TaintMask::DESER,
            "XSS" => TaintMask::XSS,
            "REGEX" => TaintMask::REGEX,
            "HEADER" => TaintMask::HEADER,
            "ZIP" => TaintMask::ZIP,
            "NOSQL" => TaintMask::NOSQL,
            "SSTI" => TaintMask::SSTI,
            "SCRIPT" => TaintMask::SCRIPT,
            "LDAP" => TaintMask::LDAP,
            "EMAIL" => TaintMask::EMAIL,
            "ALLOC" => TaintMask::ALLOC,
            "PROMPT" => TaintMask::PROMPT,
            "MCP_TOOL" => TaintMask::MCP_TOOL,
            "EXPR" => TaintMask::EXPR,
            "CSV" => TaintMask::CSV,
            "XML" => TaintMask::XML,
            "UPLOAD" => TaintMask::UPLOAD,
            "XPATH" => TaintMask::XPATH,
            "MODEL" => TaintMask::MODEL,
            "LLM_OUT" => TaintMask::LLM_OUT,
            "PROXY" => TaintMask::PROXY,
            "RAG" => TaintMask::RAG,
            "WASM" => TaintMask::WASM,
            "TOKENS" => TaintMask::TOKENS,
            "SLEEP" => TaintMask::SLEEP,
            "WS_URL" => TaintMask::WS_URL,
            "DNS" => TaintMask::DNS,
            "JSON_STR" => TaintMask::JSON_STR,
            "SVG" => TaintMask::SVG,
            "KID" => TaintMask::KID,
            "ALL_INPUT" => TaintMask::ALL_INPUT,
            _ => TaintMask::EMPTY,
        };
        mask = mask.union(bit);
    }
    mask
}

/// Convenience shortcut returning built-in registry stats.
pub fn stats() -> RegistryStats {
    RuleRegistry::builtin().stats()
}
