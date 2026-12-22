//! Language-agnostic intermediate representation (IR) for formal security verification.
//!
//! Frontends (Rust via `syn` today; TypeScript, Python, Go in future adapters) lower source files
//! into `ProgramIr`, allowing the CFG dominator tree, fixed-point taint lattice and interprocedural
//! call-graph solver to operate identically across languages.

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::path::PathBuf;

/// Bitmask of security taint classes tracked through the dataflow lattice.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub struct TaintMask(pub u16);

impl TaintMask {
    pub const EMPTY: Self = Self(0);
    pub const SQLI: Self = Self(1 << 0);
    pub const PATH: Self = Self(1 << 1);
    pub const CMD: Self = Self(1 << 2);
    pub const SSRF: Self = Self(1 << 3);
    pub const REDIRECT: Self = Self(1 << 4);
    pub const PANIC: Self = Self(1 << 5);
    pub const UNSAFE_MEM: Self = Self(1 << 6);
    pub const DESER: Self = Self(1 << 7);
    pub const XSS: Self = Self(1 << 8);
    pub const REGEX: Self = Self(1 << 9);
    pub const HEADER: Self = Self(1 << 10);
    pub const ZIP: Self = Self(1 << 11);

    pub const ALL_INPUT: Self = Self(
        Self::SQLI.0
            | Self::PATH.0
            | Self::CMD.0
            | Self::SSRF.0
            | Self::REDIRECT.0
            | Self::PANIC.0
            | Self::UNSAFE_MEM.0
            | Self::DESER.0
            | Self::XSS.0
            | Self::REGEX.0
            | Self::HEADER.0,
    );

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    #[inline]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SourceSpan {
    pub file: PathBuf,
    pub line: usize,
    pub col: usize,
}

impl SourceSpan {
    pub fn display_rel(&self, root: &std::path::Path) -> String {
        let rel = self.file.strip_prefix(root).unwrap_or(&self.file);
        format!("{}:{}:{}", rel.display(), self.line, self.col)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum RuleId {
    SqlInjection,
    PathTraversal,
    CommandInjection,
    Ssrf,
    OpenRedirect,
    TimingSideChannel,
    RemotePanicDos,
    UnsafeTaintedReach,
    MissingRouteAuth,
    HardcodedSecret,
    PermissiveCors,
    UnboundedDeserialization,
    DisabledTlsVerification,
    JwtSignatureBypass,
    HtmlXss,
    WeakCryptoHash,
    InsecurePrng,
    ZipSlipTraversal,
    InsecureCookieFlags,
    DynamicRegexDos,
    CleartextSecretLogging,
    HttpHeaderInjection,
}

impl RuleId {
    pub const ALL: &'static [RuleId] = &[
        Self::SqlInjection,
        Self::PathTraversal,
        Self::CommandInjection,
        Self::Ssrf,
        Self::OpenRedirect,
        Self::TimingSideChannel,
        Self::RemotePanicDos,
        Self::UnsafeTaintedReach,
        Self::MissingRouteAuth,
        Self::HardcodedSecret,
        Self::PermissiveCors,
        Self::UnboundedDeserialization,
        Self::DisabledTlsVerification,
        Self::JwtSignatureBypass,
        Self::HtmlXss,
        Self::WeakCryptoHash,
        Self::InsecurePrng,
        Self::ZipSlipTraversal,
        Self::InsecureCookieFlags,
        Self::DynamicRegexDos,
        Self::CleartextSecretLogging,
        Self::HttpHeaderInjection,
    ];

    pub const fn code(self) -> &'static str {
        match self {
            Self::SqlInjection => "WARD-SQLI-001",
            Self::PathTraversal => "WARD-PATH-002",
            Self::CommandInjection => "WARD-CMD-003",
            Self::Ssrf => "WARD-SSRF-004",
            Self::OpenRedirect => "WARD-REDIR-005",
            Self::TimingSideChannel => "WARD-CRYPTO-006",
            Self::RemotePanicDos => "WARD-PANIC-007",
            Self::UnsafeTaintedReach => "WARD-UNSAFE-008",
            Self::MissingRouteAuth => "WARD-AUTH-009",
            Self::HardcodedSecret => "WARD-SECRET-010",
            Self::PermissiveCors => "WARD-CORS-011",
            Self::UnboundedDeserialization => "WARD-DESER-012",
            Self::DisabledTlsVerification => "WARD-TLS-013",
            Self::JwtSignatureBypass => "WARD-JWT-014",
            Self::HtmlXss => "WARD-XSS-015",
            Self::WeakCryptoHash => "WARD-HASH-016",
            Self::InsecurePrng => "WARD-RAND-017",
            Self::ZipSlipTraversal => "WARD-ZIP-018",
            Self::InsecureCookieFlags => "WARD-COOKIE-019",
            Self::DynamicRegexDos => "WARD-REGEX-020",
            Self::CleartextSecretLogging => "WARD-LOG-021",
            Self::HttpHeaderInjection => "WARD-HEADER-022",
        }
    }

    pub const fn cwe(self) -> &'static str {
        match self {
            Self::SqlInjection => "CWE-89",
            Self::PathTraversal => "CWE-22",
            Self::CommandInjection => "CWE-78",
            Self::Ssrf => "CWE-918",
            Self::OpenRedirect => "CWE-601",
            Self::TimingSideChannel => "CWE-208",
            Self::RemotePanicDos => "CWE-248",
            Self::UnsafeTaintedReach => "CWE-119",
            Self::MissingRouteAuth => "CWE-862",
            Self::HardcodedSecret => "CWE-798",
            Self::PermissiveCors => "CWE-942",
            Self::UnboundedDeserialization => "CWE-502",
            Self::DisabledTlsVerification => "CWE-295",
            Self::JwtSignatureBypass => "CWE-347",
            Self::HtmlXss => "CWE-79",
            Self::WeakCryptoHash => "CWE-328",
            Self::InsecurePrng => "CWE-338",
            Self::ZipSlipTraversal => "CWE-22",
            Self::InsecureCookieFlags => "CWE-614",
            Self::DynamicRegexDos => "CWE-1333",
            Self::CleartextSecretLogging => "CWE-532",
            Self::HttpHeaderInjection => "CWE-113",
        }
    }

    pub const fn title(self) -> &'static str {
        match self {
            Self::SqlInjection => "SQL injection via untrusted dynamic query",
            Self::PathTraversal => "Path traversal / absolute-path overwrite via PathBuf::join or fs sink",
            Self::CommandInjection => "OS command injection via untrusted process invocation",
            Self::Ssrf => "Server-side request forgery (SSRF) via untrusted outbound URL",
            Self::OpenRedirect => "Open redirect via unvalidated redirect target",
            Self::TimingSideChannel => "Non-constant-time comparison on cryptographic secret or MAC",
            Self::RemotePanicDos => "Remote panic / UTF-8 slice DoS reachable from untrusted input",
            Self::UnsafeTaintedReach => "Untrusted input reaches unsafe memory operation without bounds proof",
            Self::MissingRouteAuth => "Mutating HTTP route not dominated by authentication guard",
            Self::HardcodedSecret => "Hardcoded live credential or private key literal",
            Self::PermissiveCors => "Permissive CORS configuration allows credentialed cross-origin abuse",
            Self::UnboundedDeserialization => "Unbounded binary deserialization (bincode) on untrusted input risks OOM DoS",
            Self::DisabledTlsVerification => "TLS certificate or hostname verification disabled",
            Self::JwtSignatureBypass => "JWT signature validation disabled or Algorithm::None accepted",
            Self::HtmlXss => "Reflected/stored HTML injection (XSS) via unescaped untrusted input",
            Self::WeakCryptoHash => "Broken cryptographic hash or cipher (MD5 / SHA-1 / DES / RC4)",
            Self::InsecurePrng => "Non-cryptographic or fixed-seed PRNG used in security-sensitive context",
            Self::ZipSlipTraversal => "Archive extraction path traversal (Zip Slip / Tar Slip) without enclosed_name()",
            Self::InsecureCookieFlags => "Insecure cookie security flags (http_only/secure disabled)",
            Self::DynamicRegexDos => "Untrusted dynamic regular expression compilation (ReDoS / resource exhaustion)",
            Self::CleartextSecretLogging => "Cleartext cryptographic secret or credential exposed in log output",
            Self::HttpHeaderInjection => "HTTP header / Set-Cookie / Content-Disposition injection via untrusted input",
        }
    }

    pub const fn severity(self) -> Severity {
        match self {
            Self::SqlInjection
            | Self::CommandInjection
            | Self::Ssrf
            | Self::UnsafeTaintedReach
            | Self::HardcodedSecret
            | Self::DisabledTlsVerification
            | Self::JwtSignatureBypass => Severity::Critical,
            Self::PathTraversal
            | Self::OpenRedirect
            | Self::TimingSideChannel
            | Self::MissingRouteAuth
            | Self::PermissiveCors
            | Self::UnboundedDeserialization
            | Self::HtmlXss
            | Self::WeakCryptoHash
            | Self::InsecurePrng
            | Self::ZipSlipTraversal
            | Self::InsecureCookieFlags
            | Self::CleartextSecretLogging
            | Self::HttpHeaderInjection => Severity::High,
            Self::RemotePanicDos | Self::DynamicRegexDos => Severity::Medium,
        }
    }

    pub const fn required_taint(self) -> TaintMask {
        match self {
            Self::SqlInjection => TaintMask::SQLI,
            Self::PathTraversal => TaintMask::PATH,
            Self::CommandInjection => TaintMask::CMD,
            Self::Ssrf => TaintMask::SSRF,
            Self::OpenRedirect => TaintMask::REDIRECT,
            Self::RemotePanicDos => TaintMask::PANIC,
            Self::UnsafeTaintedReach => TaintMask::UNSAFE_MEM,
            Self::UnboundedDeserialization => TaintMask::DESER,
            Self::HtmlXss => TaintMask::XSS,
            Self::DynamicRegexDos => TaintMask::REGEX,
            Self::HttpHeaderInjection => TaintMask::HEADER,
            Self::ZipSlipTraversal => TaintMask::ZIP,
            Self::TimingSideChannel
            | Self::MissingRouteAuth
            | Self::HardcodedSecret
            | Self::PermissiveCors
            | Self::DisabledTlsVerification
            | Self::JwtSignatureBypass
            | Self::WeakCryptoHash
            | Self::InsecurePrng
            | Self::InsecureCookieFlags
            | Self::CleartextSecretLogging => TaintMask::EMPTY,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    Medium,
    High,
    Critical,
}

impl Severity {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Critical => "critical",
            Self::High => "high",
            Self::Medium => "medium",
        }
    }
}

/// Control-flow graph basic block identifier within a function.
pub type BlockId = usize;

/// Semantic guard fact established along a CFG edge or statement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GuardFact {
    /// Variable refined by this guard (`None` applies to route/function-wide properties such as auth).
    pub target_var: Option<String>,
    /// Taint bits mathematically eliminated when this guard holds.
    pub sanitizes: TaintMask,
    /// Marks authentication / session verification dominance.
    pub establishes_auth: bool,
    /// Marks CSRF / origin verification dominance.
    pub establishes_csrf: bool,
    /// Human-readable proof explanation (e.g. `canonicalize() + starts_with()`).
    pub reason: String,
}

/// Directed CFG edge semantics supporting branch-sensitive refinement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EdgeKind {
    Unconditional,
    /// Edge taken when a condition evaluates to true, refining abstract state.
    RefineTrue(Vec<GuardFact>),
    /// Edge taken when a condition evaluates to false (e.g. continuation after `if !valid { return Err(...); }`).
    RefineFalse(Vec<GuardFact>),
}

/// Single abstract IR statement inside a CFG basic block.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum IrStmt {
    /// Introduces external untrusted taint into `var`.
    TaintSource {
        var: String,
        mask: TaintMask,
        label: String,
        span: SourceSpan,
    },
    /// Introduces a variable tagged as cryptographic secret/MAC/signature/token material.
    SecretSource {
        var: String,
        label: String,
        span: SourceSpan,
    },
    /// Propagates taint/secret tags from `rhs_vars` (and optional callee return summary) into `lhs`.
    Assign {
        lhs: String,
        rhs_vars: Vec<String>,
        /// Optional callee symbol whose return value produces `lhs`.
        callee: Option<String>,
        /// True when `lhs` is constructed via dynamic string formatting (`format!`, `+`, `push_str`).
        is_dynamic_format: bool,
        /// Explicit sanitization cleared on assignment (e.g. `Uuid::parse_str`, `parse::<u64>`, `safe_return_to`).
        sanitizes: TaintMask,
        guard_note: Option<String>,
        span: SourceSpan,
    },
    /// Function/method call whose side effects may establish auth/CSRF or validate arguments (e.g. `validate_url(&u)?;`).
    Call {
        callee: String,
        args: Vec<String>,
        /// True when the call is followed by `?` or an early-return check on failure.
        checked_error: bool,
        span: SourceSpan,
    },
    /// Explicit guard check executed unconditionally in this block (e.g. `assert!`, `?` validator, extractor).
    Guard {
        fact: GuardFact,
        span: SourceSpan,
    },
    /// Security-sensitive sink to verify for taint reachability.
    Sink {
        rule: RuleId,
        sink_name: String,
        arg_vars: Vec<String>,
        /// True when the call itself already guarantees safety (e.g. parameterized SQL `.bind()`).
        statically_safe_reason: Option<String>,
        span: SourceSpan,
    },
    /// Non-constant-time equality check (`==` / `!=`) between two expressions.
    EqualityCheck {
        lhs_vars: Vec<String>,
        rhs_vars: Vec<String>,
        snippet: String,
        span: SourceSpan,
    },
    /// Logging macro call checked for cleartext secret/credential interpolation.
    LogCheck {
        vars: Vec<String>,
        macro_name: String,
        snippet: String,
        span: SourceSpan,
    },
    /// Configuration-level vulnerability (e.g. permissive CORS, disabled TLS, insecure JWT/cookies).
    ConfigFinding {
        rule: RuleId,
        detail: String,
        witness: String,
        span: SourceSpan,
    },
    /// Function return transferring `vars` to the caller for interprocedural summary inference.
    Return {
        vars: Vec<String>,
        span: SourceSpan,
    },
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct BasicBlock {
    pub id: BlockId,
    pub stmts: Vec<IrStmt>,
    pub terminates: bool,
}

/// Complete lowered function IR with CFG blocks and edges.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctionIr {
    pub name: String,
    pub qualified_name: String,
    pub file: PathBuf,
    pub span: SourceSpan,
    pub params: Vec<String>,
    pub is_handler_like: bool,
    pub is_test: bool,
    pub has_auth_extractor: bool,
    pub entry: BlockId,
    pub blocks: Vec<BasicBlock>,
    pub edges: Vec<(BlockId, BlockId, EdgeKind)>,
}

/// Discovered HTTP route registration (Axum / Actix / Rocket).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RouteIr {
    pub method: String,
    pub path: String,
    pub handler_symbol: String,
    pub middleware_auth: bool,
    pub middleware_csrf: bool,
    pub span: SourceSpan,
}

/// Complete lowered program across all parsed source files.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ProgramIr {
    pub files_parsed: usize,
    pub functions: Vec<FunctionIr>,
    pub routes: Vec<RouteIr>,
    pub hardcoded_secrets: Vec<HardcodedSecretIr>,
    pub parse_errors: Vec<String>,
    pub file_hashes: BTreeSet<(String, String)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HardcodedSecretIr {
    pub kind: String,
    pub snippet: String,
    pub span: SourceSpan,
}
