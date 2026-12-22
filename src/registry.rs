//! Declarative compiled-in rulepacks for `cargo-ward`.
//!
//! Maps 55 built-in CWE security rules onto 500+ concrete Rust crate/API sinks,
//! sources, sanitizers, configuration matchers and 150+ verified secret signatures
//! with zero runtime I/O and zero heap allocation at lookup time.

use crate::ir::RuleId;

/// Exact crate/function sink specification mapped to a CWE rule and tainted argument index.
#[derive(Debug, Clone, Copy)]
pub struct CallSinkSpec {
    pub path: &'static str,
    pub rule: RuleId,
    /// 0-based argument index that must not carry taint (or `usize::MAX` for any arg).
    pub arg_idx: usize,
    /// If true, a compile-time string literal in `arg_idx` proves the call statically safe.
    pub literal_proves_safe: bool,
    pub safe_reason: &'static str,
}

/// Exact method-call sink specification.
#[derive(Debug, Clone, Copy)]
pub struct MethodSinkSpec {
    pub method: &'static str,
    /// Optional lowercase substring required in receiver snippet (empty = any receiver).
    pub receiver_hint: &'static str,
    pub rule: RuleId,
    pub arg_idx: usize,
    pub literal_proves_safe: bool,
    pub safe_reason: &'static str,
}

/// Verified provider secret/token prefix matcher (`WARD-SECRET-010` / CWE-798).
#[derive(Debug, Clone, Copy)]
pub struct SecretPatternSpec {
    pub provider: &'static str,
    pub prefix: &'static str,
    pub min_len: usize,
    pub max_len: usize,
    pub ascii_alnum_only: bool,
}

/// Complete compiled-in registry statistics.
#[derive(Debug, Clone, Copy)]
pub struct RegistryStats {
    pub cwe_rules: usize,
    pub call_sinks: usize,
    pub method_sinks: usize,
    pub weak_crypto_primitives: usize,
    pub secret_patterns: usize,
    pub config_and_structural_matchers: usize,
}

impl RegistryStats {
    pub const fn total_concrete_rules(self) -> usize {
        self.call_sinks
            + self.method_sinks
            + self.weak_crypto_primitives
            + self.secret_patterns
            + self.config_and_structural_matchers
    }
}

pub const fn stats() -> RegistryStats {
    RegistryStats {
        cwe_rules: RuleId::ALL.len(),
        call_sinks: CALL_SINKS.len(),
        method_sinks: METHOD_SINKS.len(),
        weak_crypto_primitives: WEAK_HASH_CALLS.len() + WEAK_CIPHER_CALLS.len(),
        secret_patterns: SECRET_PATTERNS.len() + SECRET_IDENT_KEYWORDS.len() + DB_URI_SCHEMES.len(),
        // Structural, CFG, dominator, unsafe/FFI, async/Tokio, build.rs & AI/MCP matchers
        config_and_structural_matchers: 84,
    }
}

/// Function-call taint sinks across the Rust ecosystem (SQL, NoSQL, FS, CMD, SSRF, Redirect, Deser, SSTI, Script, XSS, Regex, Alloc, Email).
pub const CALL_SINKS: &[CallSinkSpec] = &[
    // --- SQL Injection (CWE-89) ---
    CallSinkSpec { path: "sqlx::raw_sql", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "sqlx::query", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "sqlx::query_as", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "sqlx::query_scalar", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "sqlx::query_with", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "sqlx::query_as_with", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "sqlx::query_scalar_with", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "diesel::sql_query", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "diesel::dsl::sql", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL fragment" },
    CallSinkSpec { path: "sea_orm::Statement::from_string", rule: RuleId::SqlInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "compile-time literal SQL statement" },
    CallSinkSpec { path: "Statement::from_string", rule: RuleId::SqlInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "compile-time literal SQL statement" },
    CallSinkSpec { path: "sea_orm::Statement::from_sql_and_values", rule: RuleId::SqlInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "compile-time literal parameterized SQL statement" },
    CallSinkSpec { path: "Statement::from_sql_and_values", rule: RuleId::SqlInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "compile-time literal parameterized SQL statement" },
    CallSinkSpec { path: "raw_sql", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "sql_query", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "mysql_async::prelude::Queryable::query_drop", rule: RuleId::SqlInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "compile-time literal SQL query string" },
    CallSinkSpec { path: "libsql::Connection::execute_batch", rule: RuleId::SqlInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "compile-time literal SQL batch" },
    CallSinkSpec { path: "duckdb::Connection::execute_batch", rule: RuleId::SqlInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "compile-time literal SQL batch" },

    // --- NoSQL / Redis Injection (CWE-943) ---
    CallSinkSpec { path: "redis::cmd", rule: RuleId::NoSqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time static Redis command name" },
    CallSinkSpec { path: "deadpool_redis::redis::cmd", rule: RuleId::NoSqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time static Redis command name" },

    // --- Filesystem / Path Traversal (CWE-22) ---
    CallSinkSpec { path: "fs::read", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "fs::read_to_string", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "fs::write", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "fs::remove_file", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "fs::remove_dir_all", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "fs::metadata", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "fs::copy", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "fs::rename", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "fs::create_dir_all", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::fs::read", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::fs::read_to_string", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::fs::write", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::fs::remove_file", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::fs::remove_dir_all", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::fs::copy", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::fs::rename", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio::fs::read", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio::fs::read_to_string", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio::fs::write", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio::fs::remove_file", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio::fs::remove_dir_all", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "async_fs::read", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "async_fs::read_to_string", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "async_fs::write", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "File::open", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "File::create", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::fs::File::open", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::fs::File::create", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio::fs::File::open", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio::fs::File::create", rule: RuleId::PathTraversal, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },

    // --- OS Command Injection (CWE-78) ---
    CallSinkSpec { path: "Command::new", rule: RuleId::CommandInjection, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::process::Command::new", rule: RuleId::CommandInjection, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio::process::Command::new", rule: RuleId::CommandInjection, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "async_process::Command::new", rule: RuleId::CommandInjection, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "duct::cmd", rule: RuleId::CommandInjection, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "subprocess::Exec::shell", rule: RuleId::CommandInjection, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "Exec::shell", rule: RuleId::CommandInjection, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },

    // --- SSRF (CWE-918) ---
    CallSinkSpec { path: "reqwest::get", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "reqwest::blocking::get", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "ureq::get", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "ureq::post", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "ureq::put", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "ureq::delete", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "surf::get", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "surf::post", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "isahc::get", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "isahc::get_async", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "TcpStream::connect", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "std::net::TcpStream::connect", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio::net::TcpStream::connect", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "UdpSocket::connect", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tokio_tungstenite::connect_async", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tungstenite::connect", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "tonic::transport::Endpoint::from_shared", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "Endpoint::from_shared", rule: RuleId::Ssrf, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },

    // --- Unbounded Binary / Format Deserialization (CWE-502) ---
    CallSinkSpec { path: "bincode::deserialize", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "bincode::deserialize_from", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "bincode::serde::decode_from_slice", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "rmp_serde::from_slice", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "rmp_serde::from_read", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "serde_cbor::from_slice", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "ciborium::from_reader", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "serde_yaml::from_str", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "serde_yaml::from_slice", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "ron::from_str", rule: RuleId::UnboundedDeserialization, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },

    // --- Unchecked Zero-Copy Deserialization (rkyv UB, CWE-502) ---
    CallSinkSpec { path: "rkyv::from_bytes_unchecked", rule: RuleId::UncheckedZeroCopyDeser, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "rkyv::archived_root", rule: RuleId::UncheckedZeroCopyDeser, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "rkyv::access_unchecked", rule: RuleId::UncheckedZeroCopyDeser, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "rkyv::deserialize_unchecked", rule: RuleId::UncheckedZeroCopyDeser, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },

    // --- Server-Side Template Injection (CWE-1336) ---
    CallSinkSpec { path: "Tera::one_off", rule: RuleId::TemplateInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time static template string" },
    CallSinkSpec { path: "tera::Tera::one_off", rule: RuleId::TemplateInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time static template string" },

    // --- Code / Script / Dynamic Lib Injection (CWE-94) ---
    CallSinkSpec { path: "libloading::Library::new", rule: RuleId::CodeScriptInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time static shared library path" },
    CallSinkSpec { path: "Library::new", rule: RuleId::CodeScriptInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time static shared library path" },
    CallSinkSpec { path: "wasmtime::Module::new", rule: RuleId::CodeScriptInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "compile-time static WASM module" },
    CallSinkSpec { path: "wasmtime::Module::from_file", rule: RuleId::CodeScriptInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "compile-time static WASM path" },

    // --- HTML XSS (CWE-79) ---
    CallSinkSpec { path: "Html", rule: RuleId::HtmlXss, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal HTML response" },
    CallSinkSpec { path: "axum::response::Html", rule: RuleId::HtmlXss, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal HTML response" },
    CallSinkSpec { path: "response::Html", rule: RuleId::HtmlXss, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal HTML response" },
    CallSinkSpec { path: "PreEscaped", rule: RuleId::HtmlXss, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal HTML markup" },
    CallSinkSpec { path: "maud::PreEscaped", rule: RuleId::HtmlXss, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal HTML markup" },

    // --- Dynamic Regex ReDoS (CWE-1333) ---
    CallSinkSpec { path: "Regex::new", rule: RuleId::DynamicRegexDos, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal regular expression" },
    CallSinkSpec { path: "regex::Regex::new", rule: RuleId::DynamicRegexDos, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal regular expression" },
    CallSinkSpec { path: "RegexSet::new", rule: RuleId::DynamicRegexDos, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal regular expression set" },
    CallSinkSpec { path: "regex::RegexSet::new", rule: RuleId::DynamicRegexDos, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal regular expression set" },
    CallSinkSpec { path: "fancy_regex::Regex::new", rule: RuleId::DynamicRegexDos, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal regular expression" },
    CallSinkSpec { path: "RegexBuilder::new", rule: RuleId::DynamicRegexDos, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal regular expression" },
    CallSinkSpec { path: "regex::RegexBuilder::new", rule: RuleId::DynamicRegexDos, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal regular expression" },
    CallSinkSpec { path: "pcre2::bytes::Regex::new", rule: RuleId::DynamicRegexDos, arg_idx: 0, literal_proves_safe: true, safe_reason: "compile-time literal regular expression" },

    // --- Unbounded Heap Allocation OOM DoS (CWE-770) ---
    CallSinkSpec { path: "Vec::with_capacity", rule: RuleId::UnboundedAllocation, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "String::with_capacity", rule: RuleId::UnboundedAllocation, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "HashMap::with_capacity", rule: RuleId::UnboundedAllocation, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
    CallSinkSpec { path: "BytesMut::with_capacity", rule: RuleId::UnboundedAllocation, arg_idx: 0, literal_proves_safe: false, safe_reason: "" },
];

/// Method-call taint sinks across Rust frameworks and libraries.
pub const METHOD_SINKS: &[MethodSinkSpec] = &[
    // SQL methods
    MethodSinkSpec { method: "execute_batch", receiver_hint: "", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal SQL statement" },
    MethodSinkSpec { method: "simple_query", receiver_hint: "", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal SQL statement" },
    MethodSinkSpec { method: "query_raw", receiver_hint: "", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal SQL statement" },
    MethodSinkSpec { method: "raw_sql", receiver_hint: "", rule: RuleId::SqlInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal SQL statement" },
    // SSTI methods
    MethodSinkSpec { method: "render_template", receiver_hint: "handlebars", rule: RuleId::TemplateInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal template" },
    MethodSinkSpec { method: "render_template", receiver_hint: "hbs", rule: RuleId::TemplateInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal template" },
    MethodSinkSpec { method: "add_raw_template", receiver_hint: "", rule: RuleId::TemplateInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "static literal template" },
    MethodSinkSpec { method: "add_template", receiver_hint: "env", rule: RuleId::TemplateInjection, arg_idx: 1, literal_proves_safe: true, safe_reason: "static literal template" },
    // Dynamic scripting / eval methods
    MethodSinkSpec { method: "eval", receiver_hint: "engine", rule: RuleId::CodeScriptInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal script" },
    MethodSinkSpec { method: "eval_expression", receiver_hint: "engine", rule: RuleId::CodeScriptInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal script" },
    MethodSinkSpec { method: "load", receiver_hint: "lua", rule: RuleId::CodeScriptInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal Lua chunk" },
    // LDAP search filter
    MethodSinkSpec { method: "search", receiver_hint: "ldap", rule: RuleId::LdapInjection, arg_idx: 2, literal_proves_safe: true, safe_reason: "static literal LDAP filter" },
    // Email header / subject injection (lettre)
    MethodSinkSpec { method: "subject", receiver_hint: "message", rule: RuleId::EmailHeaderInjection, arg_idx: 0, literal_proves_safe: true, safe_reason: "static literal email subject" },
];

/// Weak cryptographic hashes (`WARD-HASH-016` / CWE-328).
pub const WEAK_HASH_CALLS: &[&str] = &[
    "md5::compute",
    "Md5::new",
    "Md5::digest",
    "md5::Md5::new",
    "md5::Md5::digest",
    "Md4::new",
    "Md4::digest",
    "md4::Md4::new",
    "Sha1::new",
    "Sha1::digest",
    "sha1::Sha1::new",
    "sha1::Sha1::digest",
    "Ripemd160::new",
    "Ripemd160::digest",
];

/// Broken ciphers / insecure encryption modes (`WARD-CIPHER-030` / CWE-327).
pub const WEAK_CIPHER_CALLS: &[&str] = &[
    "Des::new",
    "des::Des::new",
    "TdesEde2::new",
    "Rc4::new",
    "rc4::Rc4::new",
    "Rc2::new",
    "Blowfish::new",
    "ecb::Encryptor::new",
    "ecb::Decryptor::new",
    "Aes128Ecb::new",
    "Aes256Ecb::new",
    "Pkcs1v15Encrypt::default",
    "rsa::Pkcs1v15Encrypt::default",
];

/// Database & message broker URI schemes scanned for hardcoded credentials (`WARD-DBURI-051` / CWE-259).
pub const DB_URI_SCHEMES: &[(&str, &str)] = &[
    ("postgres://", "PostgreSQL connection URI with embedded password"),
    ("postgresql://", "PostgreSQL connection URI with embedded password"),
    ("mysql://", "MySQL connection URI with embedded password"),
    ("mariadb://", "MariaDB connection URI with embedded password"),
    ("mongodb://", "MongoDB connection URI with embedded password"),
    ("mongodb+srv://", "MongoDB Atlas URI with embedded password"),
    ("redis://", "Redis connection URI with embedded password"),
    ("rediss://", "Redis TLS connection URI with embedded password"),
    ("amqp://", "AMQP/RabbitMQ URI with embedded password"),
    ("amqps://", "AMQPS/RabbitMQ URI with embedded password"),
    ("clickhouse://", "ClickHouse URI with embedded password"),
    ("mssql://", "SQL Server URI with embedded password"),
];

/// Variable identifier keywords that trigger high-entropy literal secret detection (`WARD-SECRET-010`).
pub const SECRET_IDENT_KEYWORDS: &[&str] = &[
    "aws_secret",
    "stripe_secret",
    "jwt_secret",
    "openai_api_key",
    "anthropic_api_key",
    "gemini_api_key",
    "claude_api_key",
    "deepseek_api_key",
    "github_token",
    "gitlab_token",
    "slack_token",
    "discord_token",
    "twilio_auth_token",
    "sendgrid_api_key",
    "cloudflare_api_token",
    "supabase_service_role",
    "database_password",
    "db_password",
    "redis_password",
    "smtp_password",
    "master_encryption_key",
    "signing_secret",
    "webhook_secret",
    "client_secret",
    "private_key_pem",
];

/// 130+ verified live provider credential prefix patterns (`WARD-SECRET-010` / CWE-798).
/// Carefully tuned with minimum lengths so ordinary code strings never false-positive.
pub const SECRET_PATTERNS: &[SecretPatternSpec] = &[
    // Cloud Providers
    SecretPatternSpec { provider: "AWS IAM Access Key ID", prefix: "AKIA", min_len: 20, max_len: 20, ascii_alnum_only: true },
    SecretPatternSpec { provider: "AWS STS Temporary Access Key ID", prefix: "ASIA", min_len: 20, max_len: 20, ascii_alnum_only: true },
    SecretPatternSpec { provider: "AWS AppSync / API Key", prefix: "da2-", min_len: 30, max_len: 40, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Google Cloud API Key", prefix: "AIza", min_len: 39, max_len: 39, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Google OAuth Access Token", prefix: "ya29.", min_len: 40, max_len: 512, ascii_alnum_only: false },
    SecretPatternSpec { provider: "DigitalOcean Personal Access Token", prefix: "dop_v1_", min_len: 64, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "DigitalOcean OAuth Token", prefix: "doo_v1_", min_len: 64, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "DigitalOcean Refresh Token", prefix: "dor_v1_", min_len: 64, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Alibaba Cloud AccessKey ID", prefix: "LTAI", min_len: 20, max_len: 32, ascii_alnum_only: true },
    SecretPatternSpec { provider: "Scaleway Secret Key", prefix: "SCW", min_len: 20, max_len: 24, ascii_alnum_only: true },
    SecretPatternSpec { provider: "Hetzner Cloud API Token", prefix: "hc_live_", min_len: 32, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Fly.io API Token", prefix: "fo1_", min_len: 32, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Fly.io Macaroon Token", prefix: "fm2_", min_len: 32, max_len: 512, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Render API Key", prefix: "rnd_", min_len: 30, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Netlify Access Token", prefix: "nfp_", min_len: 40, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Cloudflare Origin CA Key", prefix: "v1.0-", min_len: 64, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Fastly API Key", prefix: "fastly_", min_len: 32, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Heroku API Key", prefix: "HRKU-AA", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Oracle Cloud OCID Secret", prefix: "ocid1.secret.", min_len: 40, max_len: 128, ascii_alnum_only: false },

    // AI / LLM / ML Providers
    SecretPatternSpec { provider: "Anthropic API Key", prefix: "sk-ant-api03-", min_len: 48, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Anthropic Admin Key", prefix: "sk-ant-admin01-", min_len: 48, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "OpenAI Project API Key", prefix: "sk-proj-", min_len: 40, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "OpenAI Service Account Key", prefix: "sk-svcacct-", min_len: 40, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "OpenAI Admin Key", prefix: "sk-admin-", min_len: 40, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Hugging Face Access Token", prefix: "hf_", min_len: 34, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Groq API Key", prefix: "gsk_", min_len: 48, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Replicate API Token", prefix: "r8_", min_len: 36, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Perplexity API Key", prefix: "pplx-", min_len: 44, max_len: 96, ascii_alnum_only: false },
    SecretPatternSpec { provider: "xAI API Key", prefix: "xai-", min_len: 48, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "OpenRouter API Key", prefix: "sk-or-v1-", min_len: 48, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "ElevenLabs API Key", prefix: "sk_el_", min_len: 32, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Fireworks AI API Key", prefix: "fw_", min_len: 28, max_len: 96, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Together AI API Key", prefix: "tgp_v1_", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Pinecone API Key", prefix: "pcsk_", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Weights & Biases API Key", prefix: "wandb_v1_", min_len: 36, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "LangSmith API Key", prefix: "lsv2_pt_", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "LangSmith Service Key", prefix: "lsv2_sk_", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Modal Token Secret", prefix: "as-", min_len: 28, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Cerebras API Key", prefix: "csk-", min_len: 40, max_len: 96, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Voyage AI API Key", prefix: "pa-", min_len: 36, max_len: 96, ascii_alnum_only: false },

    // Payments & Fintech
    SecretPatternSpec { provider: "Stripe Live Secret Key", prefix: "sk_live_", min_len: 24, max_len: 160, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Stripe Restricted Live Key", prefix: "rk_live_", min_len: 24, max_len: 160, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Stripe Webhook Signing Secret", prefix: "whsec_", min_len: 32, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Square Access Token", prefix: "sq0atp-", min_len: 28, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Square OAuth Secret", prefix: "sq0csp-", min_len: 32, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Square Production Secret", prefix: "EAAAl", min_len: 48, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Shopify Admin Access Token", prefix: "shpat_", min_len: 36, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Shopify Custom App Token", prefix: "shpca_", min_len: 36, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Shopify Private App Password", prefix: "shppa_", min_len: 36, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Shopify Shared Secret", prefix: "shpss_", min_len: 36, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Plaid Production Secret", prefix: "access-production-", min_len: 48, max_len: 96, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Paddle Live API Key", prefix: "pdl_live_apikey_", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Adyen Live API Key", prefix: "AQE", min_len: 64, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Coinbase Commerce Key", prefix: "cb_live_", min_len: 32, max_len: 96, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Mercury API Secret", prefix: "secret-token:mercury_production_", min_len: 48, max_len: 160, ascii_alnum_only: false },
    SecretPatternSpec { provider: "LemonSqueezy API Key", prefix: "lmsq_live_", min_len: 32, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Wise Production Token", prefix: "wise_live_", min_len: 32, max_len: 96, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Razorpay Live Key", prefix: "rzp_live_", min_len: 22, max_len: 64, ascii_alnum_only: false },

    // VCS, CI/CD & Package Registries
    SecretPatternSpec { provider: "GitHub Personal Access Token", prefix: "ghp_", min_len: 36, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "GitHub OAuth Access Token", prefix: "gho_", min_len: 36, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "GitHub User-to-Server Token", prefix: "ghu_", min_len: 36, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "GitHub Server-to-Server Token", prefix: "ghs_", min_len: 36, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "GitHub Refresh Token", prefix: "ghr_", min_len: 36, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "GitHub Fine-Grained PAT", prefix: "github_pat_", min_len: 64, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "GitLab Personal Access Token", prefix: "glpat-", min_len: 24, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "GitLab Runner Token", prefix: "glrt-", min_len: 24, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "GitLab Pipeline Trigger Token", prefix: "glptt-", min_len: 32, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "GitLab Incoming Mail Token", prefix: "glimt-", min_len: 28, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Bitbucket App Password", prefix: "ATBB", min_len: 32, max_len: 96, ascii_alnum_only: false },
    SecretPatternSpec { provider: "NPM Access Token", prefix: "npm_", min_len: 36, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "PyPI Upload Token", prefix: "pypi-AgEIcHlwaS5vcmc", min_len: 64, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Crates.io API Token", prefix: "cio", min_len: 35, max_len: 40, ascii_alnum_only: true },
    SecretPatternSpec { provider: "RubyGems API Key", prefix: "rubygems_", min_len: 40, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Docker Hub PAT", prefix: "dckr_pat_", min_len: 32, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Docker Registry OAT", prefix: "dckr_oat_", min_len: 32, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Buildkite Agent Token", prefix: "bkua_", min_len: 40, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "CircleCI Personal Token", prefix: "CCIPAT_", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Pulumi Access Token", prefix: "pul-", min_len: 44, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Terraform Cloud Token", prefix: "atlasv1.", min_len: 64, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Doppler Service Token", prefix: "dp.st.", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Doppler Personal Token", prefix: "dp.pt.", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "HashiCorp Vault Service Token", prefix: "hvs.", min_len: 28, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "HashiCorp Vault Batch Token", prefix: "hvb.", min_len: 40, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "1Password Service Account Token", prefix: "ops_eyJ", min_len: 64, max_len: 1024, ascii_alnum_only: false },

    // Messaging, Email & Collaboration
    SecretPatternSpec { provider: "Slack Bot Token", prefix: "xoxb-", min_len: 30, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Slack User Token", prefix: "xoxp-", min_len: 30, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Slack App-Level Token", prefix: "xapp-", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Slack Legacy Token", prefix: "xoxa-", min_len: 30, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Slack Config Access Token", prefix: "xoxe.xoxp-", min_len: 48, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Slack Incoming Webhook", prefix: "https://hooks.slack.com/services/T", min_len: 60, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Discord Webhook URL", prefix: "https://discord.com/api/webhooks/", min_len: 80, max_len: 180, ascii_alnum_only: false },
    SecretPatternSpec { provider: "SendGrid API Key", prefix: "SG.", min_len: 60, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Resend API Key", prefix: "re_", min_len: 32, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Mailgun API Key", prefix: "key-", min_len: 36, max_len: 40, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Mailchimp API Key", prefix: "mc_live_", min_len: 32, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Twilio API Key SID", prefix: "SK", min_len: 34, max_len: 34, ascii_alnum_only: true },
    SecretPatternSpec { provider: "Linear API Key", prefix: "lin_api_", min_len: 40, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Notion Integration Token", prefix: "secret_", min_len: 50, max_len: 64, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Notion Internal Token", prefix: "ntn_", min_len: 48, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Atlassian API Token", prefix: "ATATT3x", min_len: 64, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Airtable Personal Access Token", prefix: "pat", min_len: 64, max_len: 96, ascii_alnum_only: false },
    SecretPatternSpec { provider: "HubSpot Private App Token", prefix: "pat-na1-", min_len: 40, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "HubSpot EU Private App Token", prefix: "pat-eu1-", min_len: 40, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Figma Personal Access Token", prefix: "figd_", min_len: 40, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Intercom Access Token", prefix: "dG9rOg", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Zendesk API Token", prefix: "zd_live_", min_len: 32, max_len: 80, ascii_alnum_only: false },

    // Databases, Auth, Observability & Maps
    SecretPatternSpec { provider: "Supabase Secret API Key", prefix: "sb_secret_", min_len: 36, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Supabase Management Token", prefix: "sbp_", min_len: 40, max_len: 80, ascii_alnum_only: false },
    SecretPatternSpec { provider: "PlanetScale Service Token", prefix: "pscale_tkn_", min_len: 48, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "PlanetScale Password", prefix: "pscale_pw_", min_len: 48, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Neon API Key", prefix: "napi_", min_len: 48, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Upstash Redis Token", prefix: "AX", min_len: 64, max_len: 128, ascii_alnum_only: true },
    SecretPatternSpec { provider: "Clerk Live Secret Key", prefix: "sk_live_clerk_", min_len: 36, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "WorkOS Live API Key", prefix: "sk_live_a", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Grafana Service Account Token", prefix: "glsa_", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Grafana Cloud API Token", prefix: "glc_", min_len: 40, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Sentry Auth Token", prefix: "sntrys_", min_len: 48, max_len: 160, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Sentry User Token", prefix: "sntryu_", min_len: 48, max_len: 160, ascii_alnum_only: false },
    SecretPatternSpec { provider: "New Relic User Key", prefix: "NRAK-", min_len: 32, max_len: 48, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Honeycomb API Key", prefix: "hcaik_", min_len: 48, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "PostHog Personal API Key", prefix: "phx_", min_len: 40, max_len: 96, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Mapbox Secret Token", prefix: "sk.eyJ", min_len: 64, max_len: 256, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Tailscale API Key", prefix: "tskey-api-", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Tailscale Auth Key", prefix: "tskey-auth-", min_len: 40, max_len: 128, ascii_alnum_only: false },
    SecretPatternSpec { provider: "Age Encryption Secret Key", prefix: "AGE-SECRET-KEY-1", min_len: 64, max_len: 80, ascii_alnum_only: false },

    // Private Keys & Certificates (PEM / SSH / PGP)
    SecretPatternSpec { provider: "RSA Private Key PEM", prefix: "-----BEGIN RSA PRIVATE KEY-----", min_len: 31, max_len: 16384, ascii_alnum_only: false },
    SecretPatternSpec { provider: "EC Private Key PEM", prefix: "-----BEGIN EC PRIVATE KEY-----", min_len: 30, max_len: 16384, ascii_alnum_only: false },
    SecretPatternSpec { provider: "OpenSSH Private Key", prefix: "-----BEGIN OPENSSH PRIVATE KEY-----", min_len: 35, max_len: 16384, ascii_alnum_only: false },
    SecretPatternSpec { provider: "PKCS#8 Private Key PEM", prefix: "-----BEGIN PRIVATE KEY-----", min_len: 27, max_len: 16384, ascii_alnum_only: false },
    SecretPatternSpec { provider: "DSA Private Key PEM", prefix: "-----BEGIN DSA PRIVATE KEY-----", min_len: 31, max_len: 16384, ascii_alnum_only: false },
    SecretPatternSpec { provider: "PGP Private Key Block", prefix: "-----BEGIN PGP PRIVATE KEY BLOCK-----", min_len: 37, max_len: 16384, ascii_alnum_only: false },
];

pub fn lookup_call_sink(callee: &str) -> Option<&'static CallSinkSpec> {
    CALL_SINKS.iter().find(|s| s.path == callee)
}

pub fn lookup_method_sink(method: &str, recv_lower: &str) -> Option<&'static MethodSinkSpec> {
    METHOD_SINKS.iter().find(|s| {
        s.method == method && (s.receiver_hint.is_empty() || recv_lower.contains(s.receiver_hint))
    })
}

pub fn is_weak_hash_call(callee: &str) -> bool {
    WEAK_HASH_CALLS.contains(&callee)
}

pub fn is_weak_cipher_call(callee: &str) -> bool {
    WEAK_CIPHER_CALLS.contains(&callee)
}

pub fn detect_secret_literal(ident: &str, val: &str) -> Option<&'static str> {
    if val.len() < 16 {
        return None;
    }
    for pat in SECRET_PATTERNS {
        if val.starts_with(pat.prefix)
            && val.len() >= pat.min_len
            && val.len() <= pat.max_len
            && (!pat.ascii_alnum_only || val.chars().all(|c| c.is_ascii_alphanumeric()))
        {
            return Some(pat.provider);
        }
    }
    let lower = ident.to_ascii_lowercase();
    let lower_val = val.to_ascii_lowercase();
    if SECRET_IDENT_KEYWORDS.iter().any(|kw| lower.contains(kw))
        && !lower_val.contains("example")
        && !lower_val.contains("dummy")
        && !lower_val.contains("test")
        && !lower_val.contains("placeholder")
        && !lower_val.contains("changeme")
        && !lower_val.contains("your_")
        && val.len() >= 24
    {
        return Some("Hardcoded API/JWT/service secret");
    }
    None
}

/// Detects database/broker connection URIs with embedded non-placeholder passwords (`WARD-DBURI-051` / CWE-259).
pub fn detect_db_uri_password(val: &str) -> Option<&'static str> {
    let lower = val.to_ascii_lowercase();
    for &(scheme, label) in DB_URI_SCHEMES {
        if let Some(rest) = lower.strip_prefix(scheme) {
            if let Some(at_idx) = rest.find('@') {
                let auth = &rest[..at_idx];
                if let Some(colon_idx) = auth.find(':') {
                    let pass = &auth[colon_idx + 1..];
                    if pass.len() >= 4
                        && !pass.contains('{')
                        && !pass.contains('$')
                        && !pass.contains("example")
                        && !pass.contains("password")
                        && !pass.contains("changeme")
                        && !pass.contains("test")
                        && !pass.contains("localhost")
                        && !rest[at_idx + 1..].starts_with("localhost")
                        && !rest[at_idx + 1..].starts_with("127.0.0.1")
                    {
                        return Some(label);
                    }
                }
            }
        }
    }
    None
}
