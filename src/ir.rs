//! Language-agnostic intermediate representation (IR) for formal security verification.
//!
//! Frontends (Rust via `syn` today; TypeScript, Python, Go in future adapters) lower source files
//! into `ProgramIr`, allowing the CFG dominator tree, fixed-point taint lattice and interprocedural
//! call-graph solver to operate identically across languages.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::PathBuf;

/// Bitmask of security taint classes tracked through the dataflow lattice.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
pub struct TaintMask(pub u64);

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
    pub const NOSQL: Self = Self(1 << 12);
    pub const SSTI: Self = Self(1 << 13);
    pub const SCRIPT: Self = Self(1 << 14);
    pub const LDAP: Self = Self(1 << 15);
    pub const EMAIL: Self = Self(1 << 16);
    pub const ALLOC: Self = Self(1 << 17);
    pub const PROMPT: Self = Self(1 << 18);
    pub const MCP_TOOL: Self = Self(1 << 19);
    pub const EXPR: Self = Self(1 << 20);
    pub const CSV: Self = Self(1 << 21);
    pub const XML: Self = Self(1 << 22);
    pub const UPLOAD: Self = Self(1 << 23);
    pub const XPATH: Self = Self(1 << 24);
    pub const MODEL: Self = Self(1 << 25);
    pub const LLM_OUT: Self = Self(1 << 26);
    pub const PROXY: Self = Self(1 << 27);
    pub const RAG: Self = Self(1 << 28);
    pub const WASM: Self = Self(1 << 29);
    pub const TOKENS: Self = Self(1 << 30);
    pub const SLEEP: Self = Self(1 << 31);
    pub const WS_URL: Self = Self(1 << 32);
    pub const DNS: Self = Self(1 << 33);
    pub const JSON_STR: Self = Self(1 << 34);
    pub const SVG: Self = Self(1 << 35);
    pub const KID: Self = Self(1 << 36);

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
            | Self::HEADER.0
            | Self::NOSQL.0
            | Self::SSTI.0
            | Self::SCRIPT.0
            | Self::LDAP.0
            | Self::EMAIL.0
            | Self::ALLOC.0
            | Self::PROMPT.0
            | Self::EXPR.0
            | Self::CSV.0
            | Self::XML.0
            | Self::XPATH.0
            | Self::MODEL.0
            | Self::PROXY.0
            | Self::WASM.0
            | Self::TOKENS.0
            | Self::SLEEP.0
            | Self::WS_URL.0
            | Self::DNS.0
            | Self::JSON_STR.0
            | Self::SVG.0,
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
    // Phase 1 Expansion (WARD-023 through WARD-055)
    NoSqlInjection,
    TemplateInjection,
    CodeScriptInjection,
    LdapInjection,
    EmailHeaderInjection,
    JwtExpirationDisabled,
    DebugAuthBypass,
    BrokenCipherMode,
    StaticIvOrNonce,
    WeakAsymmetricKeySize,
    WeakPasswordKdf,
    HardcodedCryptoKey,
    CleartextSecretTransmission,
    WeakTlsProtocolVersion,
    UninitializedMemoryUb,
    CStringUseAfterFree,
    FfiUncaughtPanicUb,
    MutableStaticGlobalUb,
    UncheckedZeroCopyDeser,
    DecompressionBomb,
    InsecureTempFile,
    WorldWritablePermissions,
    DisabledBodyLimit,
    UnboundedAllocation,
    HandlerMemoryLeak,
    BlockingCallInAsync,
    StdMutexAcrossAwait,
    DebugDeriveOnSecretStruct,
    HardcodedDbUriPassword,
    ErrorDebugLeakInResponse,
    McpToolCommandInjection,
    SystemPromptInjection,
    BuildScriptSupplyChain,
    // Phase 2 Registry Expansion (WARD-056 through WARD-070)
    ExpressionInjection,
    CsvFormulaInjection,
    XmlXxe,
    UnrestrictedFileUpload,
    CommandArgumentInjection,
    HostHeaderInjection,
    WebSocketOriginMissing,
    HttpClientNoTimeout,
    FilesystemToctou,
    UnsafeNullPtrDeref,
    UnsafeSendSyncImpl,
    UntrustedDivideByZero,
    HandlerLockPoisoning,
    SecretInQueryParam,
    UnpinnedCargoDependency,
    // Phase 3 Expansion (WARD-071 through WARD-102): AI/MCP, Deep Unsafe/FFI, Auth/Crypto/Web Depth
    UnauthenticatedMcpEndpoint,
    UnsandboxedLlmCodeExec,
    UnboundedAgentLoop,
    LlmToolSecretLeak,
    UnsanitizedLlmHtmlRender,
    UntrustedModelArtifactLoad,
    McpWorkspaceEscape,
    AgentFetcherSsrf,
    UnsafeDoubleFree,
    UnsafeTransmuteUb,
    FfiMissingNullTerminator,
    IncorrectSizeOfReference,
    UnsafeOutOfBoundsWrite,
    UnsafeOutOfBoundsRead,
    UntrustedIntegerOverflowAlloc,
    UnsafeNumericTruncation,
    UncheckedUtf8FromUntrusted,
    MaybeUninitWithoutWrite,
    UnverifiedWebhookHandler,
    HeaderIpAuthSpoofing,
    MissingCsrfOnCookieMutation,
    MassAssignmentOverposting,
    PotentialIdorDirectLookup,
    IgnoredSignatureVerifyResult,
    AeadNonceReuse,
    UnzeroizedKeyMaterial,
    XmlTagInjection,
    XPathInjection,
    SymlinkFollowBeforeMutation,
    BacktraceExposureInResponse,
    UnboundedChannelInHandler,
    BuildScriptSecretExfil,
    // Phase 4 Expansion (WARD-103 through WARD-155): Cloud/K8s/gRPC/GraphQL, Tokio/Async DoS, Deep Crypto/WASM/Agentic/Supply Chain
    UnauthenticatedGrpcHandler,
    GraphqlNoDepthLimit,
    GraphqlIntrospectionEnabled,
    CloudMetadataAccess,
    KubernetesPrivilegedContainer,
    DockerPrivilegedOrSockMount,
    S3PublicBucketAcl,
    HardcodedCloudCredentials,
    OAuthMissingStateOrPkce,
    OidcNonceBypass,
    HttpClientUncheckedRedirect,
    UntrustedHttpProxy,
    OpenSslVerifyNone,
    CookieSameSiteNoneInsecure,
    DisabledHstsHeader,
    UnsafeContentSecurityPolicy,
    UnauthenticatedDebugEndpoint,
    MissingAuthRateLimit,
    BlockingFsInAsyncHandler,
    UnboundedTokioSpawnLoop,
    TokioSelectNonCancelSafe,
    RwLockSelfDeadlock,
    StdRwLockAcrossAwait,
    WeakAtomicLockOrdering,
    UntrustedAsyncSleepDos,
    RegexCompiledInLoop,
    UntrustedRepeatOrVecDos,
    HashDosWeakHasherInHandler,
    UntrustedSplitAtPanic,
    UntrustedUnsignedUnderflow,
    SwallowedSecurityVerifyErr,
    PanicInsideDropImpl,
    ProcessExitInHandler,
    InvalidMemZeroedUb,
    UnalignedPointerCastDeref,
    UnsafeSliceFromRawAlign,
    WeakRngInCryptoSigning,
    WeakRsaOaepSha1,
    WeakPbkdf2OrArgon2Params,
    HardcodedKdfSalt,
    JwtMultiAlgorithmConfusion,
    X509SkipValidityCheck,
    WasmUnboundedExecution,
    WasiHostRootMount,
    McpDynamicToolDescription,
    McpUnvalidatedToolDispatch,
    RagUntrustedContextInSystemPrompt,
    UnboundedLlmMaxTokens,
    AutonomousDestructiveAgentTool,
    ProcMacroSupplyChainExec,
    InsecureHttpCargoDependency,
    SuspiciousCargoPathTraversal,
    DynamicSqlTableOrColumnFormat,
    // Phase 5 Expansion (WARD-156 through WARD-200): 200-Rule Enterprise Completeness
    UntrustedWebSocketConnect,
    UntrustedDnsLookup,
    HttpSmugglingRawHeaders,
    RawCrlfResponseSplit,
    DisabledFrameProtection,
    WildcardPostMessageOrigin,
    GraphqlDynamicQueryFormat,
    LogForgingUntrustedNewlines,
    TerminalEscapeInjection,
    UnsanitizedMarkdownHtml,
    UntrustedSvgHtmlRender,
    DynamicSqlWhereFormat,
    UnescapedSqlLikeWildcard,
    ManualJsonStringFormat,
    UntrustedYamlDeser,
    CatastrophicRegexLiteral,
    IncompleteIpv4OnlySsrfCheck,
    UnsafePtrOffsetTainted,
    DanglingLocalPtrReturn,
    UnsafeCellAliasingMut,
    UnsafeIntToEnumTransmute,
    UnsafeVecFromRawParts,
    BoxIntoRawWithoutReclaim,
    FfiUncheckedBufferCopy,
    ZeroSizeGlobalAllocUb,
    UnsafePtrReplaceUninit,
    UntrustedExternFunctionPointer,
    UnsafePinGetUncheckedMut,
    AtomicPtrDerefWithoutSync,
    TarUncheckedLinkEntry,
    ZipUncheckedDecompressedSize,
    PathNullByteInjection,
    PrivateKeyWorldReadablePerms,
    UnsafeMmapExternalFile,
    UntrustedPickleDeser,
    DirectoryListingEnabled,
    ShortCryptoKeyMaterial,
    StreamCipherNonceReuse,
    WeakEcdsaOrDhGroup,
    InsecureTlsSkipHostname,
    SessionNotRegeneratedOnLogin,
    JwtUnverifiedHeaderTrust,
    SetUidRootOrDropFail,
    SensitivePiiInLogs,
    InsecureReleaseProfileConfig,
    // Phase 6 Expansion (WARD-201 through WARD-240): Modern Web/ORM, Stores, SSTI, 2026 AI/MCP, Deep Unsafe/FFI, Supply Chain
    SeaOrmRawExprInjection,
    WebFrameworkBodyLimitDisabled,
    WebFrameworkWildcardCors,
    WebFrameworkInsecureProxyTrust,
    WebStaticDirRootExposure,
    UnboundedPaginationLimit,
    UnboundedMultipartUploadLoop,
    UnprotectedSessionCookieJar,
    RedisLuaEvalInjection,
    RedisRawRespInjection,
    MongoDbOperatorInjection,
    LdapDnInjection,
    KafkaUnencryptedBrokerConfig,
    KafkaUnauthenticatedBrokerConfig,
    AmqpUnencryptedBrokerConnection,
    RedisCleartextRemoteConnection,
    MiniJinjaMacroSsti,
    AskamaRawSafeFilterXss,
    TemplateAutoEscapeDisabled,
    HandlebarsTripleStacheRawXss,
    LlmOutputToSqlInjection,
    LlmOutputToSsrf,
    OnnxCustomOpsLibraryExec,
    McpStdioTransportCommandInjection,
    McpResourceReadUnvalidatedUri,
    McpSseMissingOriginValidation,
    RigAgentUnboundedMultiTurn,
    RagVectorSearchUnscopedTenant,
    MaybeUninitSliceAssumeInitUb,
    PinNewUncheckedStackMoveUb,
    SliceFromRawPartsNullPtrUb,
    CStringFromRawForeignPtrUb,
    TransmuteLifetimeExtensionUb,
    TransmuteRawPtrToRefUb,
    UnsafeSendSyncRawPtrStruct,
    TransmuteCopySizeMismatchUb,
    BuildScriptShellOrExecDownload,
    ProcMacroHostFsWriteOrSecretRead,
    CargoPatchUnpinnedOrHttpHijack,
    AiSdkHardcodedApiKeyLiteral,
    EnvSetVarMultithreadedUb,
    // Phase 7 Expansion (WARD-242 through WARD-281): Financial/Web3/Crypto, Wasm/Embedded/eBPF, Cloud-Native K8s/AWS/gRPC/GraphQL, Deep Memory/Atomics UB, 2026 AI Agent Frameworks
    FloatMoneyArithmetic,
    NonCryptoRngForKeygen,
    MissingZeroizeOnKeyStruct,
    JwtMissingAudOrIssValidation,
    WeakPasswordKdfParams,
    RustlsInsecureAlpnOrMinProtocol,
    EcdsaNoncePredictableOrReuse,
    RsaPkcs1v15BleichenbacherPadding,
    UncheckedArithmeticFinancialOverflow,
    PlaintextPrivateKeyFileWrite,
    WasmtimeNoFuelOrEpochLimit,
    WasiPreopenRootDirEscape,
    WasmUnboundedLinearMemory,
    UnsafeMmioUnboundedOffset,
    InlineAsmUntrustedInput,
    UnsafeExternStaticMutAlias,
    EbpfUncheckedMapLookupDeref,
    NoStdPanicInInterruptHandler,
    AsyncGraphqlMissingDepthOrComplexityLimit,
    AsyncGraphqlIntrospectionInProd,
    TonicMissingMaxDecodingMessageSize,
    TonicReflectionUnauthenticated,
    KubeRbacWildcardPrivilege,
    KubePodHostNetworkOrHostPath,
    AwsS3PresignedUrlExcessiveExpiry,
    AwsSdkTlsVerificationDisabled,
    SqlxPoolUnboundedMaxConnections,
    UnboundedRegexOrGlobInput,
    AtomicRelaxedLockSyncBug,
    ManuallyDropDoubleDropOrLeak,
    BoxOrArcFromRawDoubleFree,
    StrFromUtf8UncheckedUntrusted,
    NonZeroOrUnreachableUncheckedTainted,
    PtrCopyNonoverlappingOverlapUb,
    MemForgetMutexGuardDeadlock,
    ThreadLocalRefCellBorrowAcrossAwait,
    AgentToolArbitraryEvalOrCodeExec,
    VectorDbFilterInjection,
    UnvalidatedModelWeightDownload,
    AgentMemoryCrossTenantLeak,
    // Phase 8 Expansion (WARD-282 through WARD-320): AI Agent/MCP JSON-RPC & .mcp.json Supply Chain, Systems/Crypto/Async/FFI/Cloud Rust CWEs
    McpJsonRpcArgsToCommand,
    McpJsonRpcArgsToFsTraversal,
    McpJsonRpcArgsToSsrf,
    McpJsonRpcArgsToSql,
    HardcodedAgentPlatformKey,
    PromptTemplateFormatInjection,
    UnboundedJsonRpcStreamDeser,
    McpConfigUnpinnedRemoteExec,
    McpConfigPlaintextEnvSecret,
    McpConfigShellInterpolatedCommand,
    McpConfigUnicodeTagSmuggling,
    McpConfigNonTlsRemoteUrl,
    McpConfigBroadHostPathExposure,
    McpSamplingUnvalidatedPrompt,
    McpTokenPassthroughConfusedDeputy,
    AgentSubprocessEnvInheritance,
    NativeTlsAndQuicSkipVerify,
    JwtInsecureUnverifiedPayloadUse,
    UnsaltedFastHashOnPassword,
    TempFileNonAtomicCreationToctou,
    UnboundedStreamReadToEndDos,
    U64ToUsizeOrU32AllocTruncation,
    CStrFromPtrUnboundedOrNullUb,
    FromRawPartsMutNullOrUnalignedUb,
    CorsOriginReflectionWithCredentials,
    BincodeLengthPrefixAllocBomb,
    XmlOrYamlEntityAndAliasBomb,
    HkdfDomainSeparationCollision,
    RustlsEarlyDataReplayUnchecked,
    UnboundedSpawnBlockingInLoop,
    SecurityAuditChannelSilentDrop,
    AwsStsAssumeRoleMissingExternalId,
    AwsImdsV1UnauthenticatedFetch,
    KubeSecretExposedInContainerArgs,
    TonicClientCleartextRemoteEndpoint,
    Http2UnboundedStreamsOrWindowSize,
    ForwardedHostHeaderUrlPoisoning,
    UntrustedIntToRawPtrDereference,
    FfiCAllocatorFreedByRustBoxOrVec,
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
        Self::NoSqlInjection,
        Self::TemplateInjection,
        Self::CodeScriptInjection,
        Self::LdapInjection,
        Self::EmailHeaderInjection,
        Self::JwtExpirationDisabled,
        Self::DebugAuthBypass,
        Self::BrokenCipherMode,
        Self::StaticIvOrNonce,
        Self::WeakAsymmetricKeySize,
        Self::WeakPasswordKdf,
        Self::HardcodedCryptoKey,
        Self::CleartextSecretTransmission,
        Self::WeakTlsProtocolVersion,
        Self::UninitializedMemoryUb,
        Self::CStringUseAfterFree,
        Self::FfiUncaughtPanicUb,
        Self::MutableStaticGlobalUb,
        Self::UncheckedZeroCopyDeser,
        Self::DecompressionBomb,
        Self::InsecureTempFile,
        Self::WorldWritablePermissions,
        Self::DisabledBodyLimit,
        Self::UnboundedAllocation,
        Self::HandlerMemoryLeak,
        Self::BlockingCallInAsync,
        Self::StdMutexAcrossAwait,
        Self::DebugDeriveOnSecretStruct,
        Self::HardcodedDbUriPassword,
        Self::ErrorDebugLeakInResponse,
        Self::McpToolCommandInjection,
        Self::SystemPromptInjection,
        Self::BuildScriptSupplyChain,
        Self::ExpressionInjection,
        Self::CsvFormulaInjection,
        Self::XmlXxe,
        Self::UnrestrictedFileUpload,
        Self::CommandArgumentInjection,
        Self::HostHeaderInjection,
        Self::WebSocketOriginMissing,
        Self::HttpClientNoTimeout,
        Self::FilesystemToctou,
        Self::UnsafeNullPtrDeref,
        Self::UnsafeSendSyncImpl,
        Self::UntrustedDivideByZero,
        Self::HandlerLockPoisoning,
        Self::SecretInQueryParam,
        Self::UnpinnedCargoDependency,
        Self::UnauthenticatedMcpEndpoint,
        Self::UnsandboxedLlmCodeExec,
        Self::UnboundedAgentLoop,
        Self::LlmToolSecretLeak,
        Self::UnsanitizedLlmHtmlRender,
        Self::UntrustedModelArtifactLoad,
        Self::McpWorkspaceEscape,
        Self::AgentFetcherSsrf,
        Self::UnsafeDoubleFree,
        Self::UnsafeTransmuteUb,
        Self::FfiMissingNullTerminator,
        Self::IncorrectSizeOfReference,
        Self::UnsafeOutOfBoundsWrite,
        Self::UnsafeOutOfBoundsRead,
        Self::UntrustedIntegerOverflowAlloc,
        Self::UnsafeNumericTruncation,
        Self::UncheckedUtf8FromUntrusted,
        Self::MaybeUninitWithoutWrite,
        Self::UnverifiedWebhookHandler,
        Self::HeaderIpAuthSpoofing,
        Self::MissingCsrfOnCookieMutation,
        Self::MassAssignmentOverposting,
        Self::PotentialIdorDirectLookup,
        Self::IgnoredSignatureVerifyResult,
        Self::AeadNonceReuse,
        Self::UnzeroizedKeyMaterial,
        Self::XmlTagInjection,
        Self::XPathInjection,
        Self::SymlinkFollowBeforeMutation,
        Self::BacktraceExposureInResponse,
        Self::UnboundedChannelInHandler,
        Self::BuildScriptSecretExfil,
        Self::UnauthenticatedGrpcHandler,
        Self::GraphqlNoDepthLimit,
        Self::GraphqlIntrospectionEnabled,
        Self::CloudMetadataAccess,
        Self::KubernetesPrivilegedContainer,
        Self::DockerPrivilegedOrSockMount,
        Self::S3PublicBucketAcl,
        Self::HardcodedCloudCredentials,
        Self::OAuthMissingStateOrPkce,
        Self::OidcNonceBypass,
        Self::HttpClientUncheckedRedirect,
        Self::UntrustedHttpProxy,
        Self::OpenSslVerifyNone,
        Self::CookieSameSiteNoneInsecure,
        Self::DisabledHstsHeader,
        Self::UnsafeContentSecurityPolicy,
        Self::UnauthenticatedDebugEndpoint,
        Self::MissingAuthRateLimit,
        Self::BlockingFsInAsyncHandler,
        Self::UnboundedTokioSpawnLoop,
        Self::TokioSelectNonCancelSafe,
        Self::RwLockSelfDeadlock,
        Self::StdRwLockAcrossAwait,
        Self::WeakAtomicLockOrdering,
        Self::UntrustedAsyncSleepDos,
        Self::RegexCompiledInLoop,
        Self::UntrustedRepeatOrVecDos,
        Self::HashDosWeakHasherInHandler,
        Self::UntrustedSplitAtPanic,
        Self::UntrustedUnsignedUnderflow,
        Self::SwallowedSecurityVerifyErr,
        Self::PanicInsideDropImpl,
        Self::ProcessExitInHandler,
        Self::InvalidMemZeroedUb,
        Self::UnalignedPointerCastDeref,
        Self::UnsafeSliceFromRawAlign,
        Self::WeakRngInCryptoSigning,
        Self::WeakRsaOaepSha1,
        Self::WeakPbkdf2OrArgon2Params,
        Self::HardcodedKdfSalt,
        Self::JwtMultiAlgorithmConfusion,
        Self::X509SkipValidityCheck,
        Self::WasmUnboundedExecution,
        Self::WasiHostRootMount,
        Self::McpDynamicToolDescription,
        Self::McpUnvalidatedToolDispatch,
        Self::RagUntrustedContextInSystemPrompt,
        Self::UnboundedLlmMaxTokens,
        Self::AutonomousDestructiveAgentTool,
        Self::ProcMacroSupplyChainExec,
        Self::InsecureHttpCargoDependency,
        Self::SuspiciousCargoPathTraversal,
        Self::DynamicSqlTableOrColumnFormat,
        Self::UntrustedWebSocketConnect,
        Self::UntrustedDnsLookup,
        Self::HttpSmugglingRawHeaders,
        Self::RawCrlfResponseSplit,
        Self::DisabledFrameProtection,
        Self::WildcardPostMessageOrigin,
        Self::GraphqlDynamicQueryFormat,
        Self::LogForgingUntrustedNewlines,
        Self::TerminalEscapeInjection,
        Self::UnsanitizedMarkdownHtml,
        Self::UntrustedSvgHtmlRender,
        Self::DynamicSqlWhereFormat,
        Self::UnescapedSqlLikeWildcard,
        Self::ManualJsonStringFormat,
        Self::UntrustedYamlDeser,
        Self::CatastrophicRegexLiteral,
        Self::IncompleteIpv4OnlySsrfCheck,
        Self::UnsafePtrOffsetTainted,
        Self::DanglingLocalPtrReturn,
        Self::UnsafeCellAliasingMut,
        Self::UnsafeIntToEnumTransmute,
        Self::UnsafeVecFromRawParts,
        Self::BoxIntoRawWithoutReclaim,
        Self::FfiUncheckedBufferCopy,
        Self::ZeroSizeGlobalAllocUb,
        Self::UnsafePtrReplaceUninit,
        Self::UntrustedExternFunctionPointer,
        Self::UnsafePinGetUncheckedMut,
        Self::AtomicPtrDerefWithoutSync,
        Self::TarUncheckedLinkEntry,
        Self::ZipUncheckedDecompressedSize,
        Self::PathNullByteInjection,
        Self::PrivateKeyWorldReadablePerms,
        Self::UnsafeMmapExternalFile,
        Self::UntrustedPickleDeser,
        Self::DirectoryListingEnabled,
        Self::ShortCryptoKeyMaterial,
        Self::StreamCipherNonceReuse,
        Self::WeakEcdsaOrDhGroup,
        Self::InsecureTlsSkipHostname,
        Self::SessionNotRegeneratedOnLogin,
        Self::JwtUnverifiedHeaderTrust,
        Self::SetUidRootOrDropFail,
        Self::SensitivePiiInLogs,
        Self::InsecureReleaseProfileConfig,
        Self::SeaOrmRawExprInjection,
        Self::WebFrameworkBodyLimitDisabled,
        Self::WebFrameworkWildcardCors,
        Self::WebFrameworkInsecureProxyTrust,
        Self::WebStaticDirRootExposure,
        Self::UnboundedPaginationLimit,
        Self::UnboundedMultipartUploadLoop,
        Self::UnprotectedSessionCookieJar,
        Self::RedisLuaEvalInjection,
        Self::RedisRawRespInjection,
        Self::MongoDbOperatorInjection,
        Self::LdapDnInjection,
        Self::KafkaUnencryptedBrokerConfig,
        Self::KafkaUnauthenticatedBrokerConfig,
        Self::AmqpUnencryptedBrokerConnection,
        Self::RedisCleartextRemoteConnection,
        Self::MiniJinjaMacroSsti,
        Self::AskamaRawSafeFilterXss,
        Self::TemplateAutoEscapeDisabled,
        Self::HandlebarsTripleStacheRawXss,
        Self::LlmOutputToSqlInjection,
        Self::LlmOutputToSsrf,
        Self::OnnxCustomOpsLibraryExec,
        Self::McpStdioTransportCommandInjection,
        Self::McpResourceReadUnvalidatedUri,
        Self::McpSseMissingOriginValidation,
        Self::RigAgentUnboundedMultiTurn,
        Self::RagVectorSearchUnscopedTenant,
        Self::MaybeUninitSliceAssumeInitUb,
        Self::PinNewUncheckedStackMoveUb,
        Self::SliceFromRawPartsNullPtrUb,
        Self::CStringFromRawForeignPtrUb,
        Self::TransmuteLifetimeExtensionUb,
        Self::TransmuteRawPtrToRefUb,
        Self::UnsafeSendSyncRawPtrStruct,
        Self::TransmuteCopySizeMismatchUb,
        Self::BuildScriptShellOrExecDownload,
        Self::ProcMacroHostFsWriteOrSecretRead,
        Self::CargoPatchUnpinnedOrHttpHijack,
        Self::AiSdkHardcodedApiKeyLiteral,
        Self::EnvSetVarMultithreadedUb,
        Self::FloatMoneyArithmetic,
        Self::NonCryptoRngForKeygen,
        Self::MissingZeroizeOnKeyStruct,
        Self::JwtMissingAudOrIssValidation,
        Self::WeakPasswordKdfParams,
        Self::RustlsInsecureAlpnOrMinProtocol,
        Self::EcdsaNoncePredictableOrReuse,
        Self::RsaPkcs1v15BleichenbacherPadding,
        Self::UncheckedArithmeticFinancialOverflow,
        Self::PlaintextPrivateKeyFileWrite,
        Self::WasmtimeNoFuelOrEpochLimit,
        Self::WasiPreopenRootDirEscape,
        Self::WasmUnboundedLinearMemory,
        Self::UnsafeMmioUnboundedOffset,
        Self::InlineAsmUntrustedInput,
        Self::UnsafeExternStaticMutAlias,
        Self::EbpfUncheckedMapLookupDeref,
        Self::NoStdPanicInInterruptHandler,
        Self::AsyncGraphqlMissingDepthOrComplexityLimit,
        Self::AsyncGraphqlIntrospectionInProd,
        Self::TonicMissingMaxDecodingMessageSize,
        Self::TonicReflectionUnauthenticated,
        Self::KubeRbacWildcardPrivilege,
        Self::KubePodHostNetworkOrHostPath,
        Self::AwsS3PresignedUrlExcessiveExpiry,
        Self::AwsSdkTlsVerificationDisabled,
        Self::SqlxPoolUnboundedMaxConnections,
        Self::UnboundedRegexOrGlobInput,
        Self::AtomicRelaxedLockSyncBug,
        Self::ManuallyDropDoubleDropOrLeak,
        Self::BoxOrArcFromRawDoubleFree,
        Self::StrFromUtf8UncheckedUntrusted,
        Self::NonZeroOrUnreachableUncheckedTainted,
        Self::PtrCopyNonoverlappingOverlapUb,
        Self::MemForgetMutexGuardDeadlock,
        Self::ThreadLocalRefCellBorrowAcrossAwait,
        Self::AgentToolArbitraryEvalOrCodeExec,
        Self::VectorDbFilterInjection,
        Self::UnvalidatedModelWeightDownload,
        Self::AgentMemoryCrossTenantLeak,
        Self::McpJsonRpcArgsToCommand,
        Self::McpJsonRpcArgsToFsTraversal,
        Self::McpJsonRpcArgsToSsrf,
        Self::McpJsonRpcArgsToSql,
        Self::HardcodedAgentPlatformKey,
        Self::PromptTemplateFormatInjection,
        Self::UnboundedJsonRpcStreamDeser,
        Self::McpConfigUnpinnedRemoteExec,
        Self::McpConfigPlaintextEnvSecret,
        Self::McpConfigShellInterpolatedCommand,
        Self::McpConfigUnicodeTagSmuggling,
        Self::McpConfigNonTlsRemoteUrl,
        Self::McpConfigBroadHostPathExposure,
        Self::McpSamplingUnvalidatedPrompt,
        Self::McpTokenPassthroughConfusedDeputy,
        Self::AgentSubprocessEnvInheritance,
        Self::NativeTlsAndQuicSkipVerify,
        Self::JwtInsecureUnverifiedPayloadUse,
        Self::UnsaltedFastHashOnPassword,
        Self::TempFileNonAtomicCreationToctou,
        Self::UnboundedStreamReadToEndDos,
        Self::U64ToUsizeOrU32AllocTruncation,
        Self::CStrFromPtrUnboundedOrNullUb,
        Self::FromRawPartsMutNullOrUnalignedUb,
        Self::CorsOriginReflectionWithCredentials,
        Self::BincodeLengthPrefixAllocBomb,
        Self::XmlOrYamlEntityAndAliasBomb,
        Self::HkdfDomainSeparationCollision,
        Self::RustlsEarlyDataReplayUnchecked,
        Self::UnboundedSpawnBlockingInLoop,
        Self::SecurityAuditChannelSilentDrop,
        Self::AwsStsAssumeRoleMissingExternalId,
        Self::AwsImdsV1UnauthenticatedFetch,
        Self::KubeSecretExposedInContainerArgs,
        Self::TonicClientCleartextRemoteEndpoint,
        Self::Http2UnboundedStreamsOrWindowSize,
        Self::ForwardedHostHeaderUrlPoisoning,
        Self::UntrustedIntToRawPtrDereference,
        Self::FfiCAllocatorFreedByRustBoxOrVec,
    ];

    pub fn from_code(input: &str) -> Option<Self> {
        let up = input.trim().to_ascii_uppercase();
        Self::ALL
            .iter()
            .copied()
            .find(|r| r.code() == up || r.cwe() == up)
    }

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
            Self::NoSqlInjection => "WARD-NOSQL-023",
            Self::TemplateInjection => "WARD-SSTI-024",
            Self::CodeScriptInjection => "WARD-SCRIPT-025",
            Self::LdapInjection => "WARD-LDAP-026",
            Self::EmailHeaderInjection => "WARD-EMAIL-027",
            Self::JwtExpirationDisabled => "WARD-JWTEXP-028",
            Self::DebugAuthBypass => "WARD-AUTHBYPASS-029",
            Self::BrokenCipherMode => "WARD-CIPHER-030",
            Self::StaticIvOrNonce => "WARD-STATICIV-031",
            Self::WeakAsymmetricKeySize => "WARD-WEAKKEY-032",
            Self::WeakPasswordKdf => "WARD-WEAKKDF-033",
            Self::HardcodedCryptoKey => "WARD-HARDKEY-034",
            Self::CleartextSecretTransmission => "WARD-CLEARTEXT-035",
            Self::WeakTlsProtocolVersion => "WARD-OLDTLS-036",
            Self::UninitializedMemoryUb => "WARD-UNINIT-037",
            Self::CStringUseAfterFree => "WARD-CSTRUAF-038",
            Self::FfiUncaughtPanicUb => "WARD-FFIPANIC-039",
            Self::MutableStaticGlobalUb => "WARD-STATICMUT-040",
            Self::UncheckedZeroCopyDeser => "WARD-RKYV-041",
            Self::DecompressionBomb => "WARD-ZIPBOMB-042",
            Self::InsecureTempFile => "WARD-TEMPFILE-043",
            Self::WorldWritablePermissions => "WARD-CHMOD-044",
            Self::DisabledBodyLimit => "WARD-BODYLIMIT-045",
            Self::UnboundedAllocation => "WARD-OOMALLOC-046",
            Self::HandlerMemoryLeak => "WARD-LEAK-047",
            Self::BlockingCallInAsync => "WARD-ASYNCBLOCK-048",
            Self::StdMutexAcrossAwait => "WARD-MUTEXAWAIT-049",
            Self::DebugDeriveOnSecretStruct => "WARD-DEBUGSECRET-050",
            Self::HardcodedDbUriPassword => "WARD-DBURI-051",
            Self::ErrorDebugLeakInResponse => "WARD-ERRLEAK-052",
            Self::McpToolCommandInjection => "WARD-MCPCMD-053",
            Self::SystemPromptInjection => "WARD-PROMPTINJ-054",
            Self::BuildScriptSupplyChain => "WARD-BUILDRS-055",
            Self::ExpressionInjection => "WARD-EXPR-056",
            Self::CsvFormulaInjection => "WARD-CSV-057",
            Self::XmlXxe => "WARD-XXE-058",
            Self::UnrestrictedFileUpload => "WARD-UPLOAD-059",
            Self::CommandArgumentInjection => "WARD-ARG-060",
            Self::HostHeaderInjection => "WARD-HOST-061",
            Self::WebSocketOriginMissing => "WARD-WSORIG-062",
            Self::HttpClientNoTimeout => "WARD-NOTIMEOUT-063",
            Self::FilesystemToctou => "WARD-TOCTOU-064",
            Self::UnsafeNullPtrDeref => "WARD-RAWDEREF-065",
            Self::UnsafeSendSyncImpl => "WARD-UNSAFESEND-066",
            Self::UntrustedDivideByZero => "WARD-DIVZERO-067",
            Self::HandlerLockPoisoning => "WARD-LOCKPOISON-068",
            Self::SecretInQueryParam => "WARD-QUERYSECRET-069",
            Self::UnpinnedCargoDependency => "WARD-CARGOTOML-070",
            Self::UnauthenticatedMcpEndpoint => "WARD-MCPAUTH-071",
            Self::UnsandboxedLlmCodeExec => "WARD-LLMEXEC-072",
            Self::UnboundedAgentLoop => "WARD-AGENTLOOP-073",
            Self::LlmToolSecretLeak => "WARD-LLMENVLEAK-074",
            Self::UnsanitizedLlmHtmlRender => "WARD-LLMXSS-075",
            Self::UntrustedModelArtifactLoad => "WARD-MODELDESER-076",
            Self::McpWorkspaceEscape => "WARD-MCPFS-077",
            Self::AgentFetcherSsrf => "WARD-RAGSSRF-078",
            Self::UnsafeDoubleFree => "WARD-DOUBLEFREE-079",
            Self::UnsafeTransmuteUb => "WARD-TRANSMUTE-080",
            Self::FfiMissingNullTerminator => "WARD-NULTERM-081",
            Self::IncorrectSizeOfReference => "WARD-SIZEOFREF-082",
            Self::UnsafeOutOfBoundsWrite => "WARD-OOBWRITE-083",
            Self::UnsafeOutOfBoundsRead => "WARD-OOBREAD-084",
            Self::UntrustedIntegerOverflowAlloc => "WARD-INTOVERFLOW-085",
            Self::UnsafeNumericTruncation => "WARD-TRUNCATION-086",
            Self::UncheckedUtf8FromUntrusted => "WARD-UNCHECKEDUTF8-087",
            Self::MaybeUninitWithoutWrite => "WARD-ASSUMEINIT-088",
            Self::UnverifiedWebhookHandler => "WARD-WEBHOOKSIG-089",
            Self::HeaderIpAuthSpoofing => "WARD-XFFSPOOF-090",
            Self::MissingCsrfOnCookieMutation => "WARD-CSRF-091",
            Self::MassAssignmentOverposting => "WARD-MASSASSIGN-092",
            Self::PotentialIdorDirectLookup => "WARD-IDOR-093",
            Self::IgnoredSignatureVerifyResult => "WARD-HMACIGNORE-094",
            Self::AeadNonceReuse => "WARD-NONCEREUSE-095",
            Self::UnzeroizedKeyMaterial => "WARD-ZEROIZE-096",
            Self::XmlTagInjection => "WARD-XMLINJ-097",
            Self::XPathInjection => "WARD-XPATH-098",
            Self::SymlinkFollowBeforeMutation => "WARD-SYMLINK-099",
            Self::BacktraceExposureInResponse => "WARD-BACKTRACE-100",
            Self::UnboundedChannelInHandler => "WARD-UNBOUNDEDCHAN-101",
            Self::BuildScriptSecretExfil => "WARD-BUILDRSSECRET-102",
            Self::UnauthenticatedGrpcHandler => "WARD-GRPCAUTH-103",
            Self::GraphqlNoDepthLimit => "WARD-GQLDEPTH-104",
            Self::GraphqlIntrospectionEnabled => "WARD-GQLINTROSPECT-105",
            Self::CloudMetadataAccess => "WARD-IMDS-106",
            Self::KubernetesPrivilegedContainer => "WARD-K8SPRIV-107",
            Self::DockerPrivilegedOrSockMount => "WARD-DOCKERPRIV-108",
            Self::S3PublicBucketAcl => "WARD-S3ACL-109",
            Self::HardcodedCloudCredentials => "WARD-AWSCREDS-110",
            Self::OAuthMissingStateOrPkce => "WARD-OAUTHSTATE-111",
            Self::OidcNonceBypass => "WARD-OIDCNONCE-112",
            Self::HttpClientUncheckedRedirect => "WARD-SSRFREDIRECT-113",
            Self::UntrustedHttpProxy => "WARD-PROXYBYPASS-114",
            Self::OpenSslVerifyNone => "WARD-CERTPIN-115",
            Self::CookieSameSiteNoneInsecure => "WARD-COOKIESAMESITE-116",
            Self::DisabledHstsHeader => "WARD-HSTS-117",
            Self::UnsafeContentSecurityPolicy => "WARD-CSP-118",
            Self::UnauthenticatedDebugEndpoint => "WARD-OPENMETRICS-119",
            Self::MissingAuthRateLimit => "WARD-RATELIMIT-120",
            Self::BlockingFsInAsyncHandler => "WARD-TOKIOBLOCKFS-121",
            Self::UnboundedTokioSpawnLoop => "WARD-TOKIOSPAWNLEAK-122",
            Self::TokioSelectNonCancelSafe => "WARD-SELECTCANCEL-123",
            Self::RwLockSelfDeadlock => "WARD-RWLKDEADLOCK-124",
            Self::StdRwLockAcrossAwait => "WARD-STDRWLKAWAIT-125",
            Self::WeakAtomicLockOrdering => "WARD-ATOMICORDER-126",
            Self::UntrustedAsyncSleepDos => "WARD-TIMERSLEEP-127",
            Self::RegexCompiledInLoop => "WARD-REGEXLOOP-128",
            Self::UntrustedRepeatOrVecDos => "WARD-UNBOUNDEDREPEAT-129",
            Self::HashDosWeakHasherInHandler => "WARD-HASHFLOOD-130",
            Self::UntrustedSplitAtPanic => "WARD-SPLITATPANIC-131",
            Self::UntrustedUnsignedUnderflow => "WARD-ARITHUNDERFLOW-132",
            Self::SwallowedSecurityVerifyErr => "WARD-SILENTAUTHERR-133",
            Self::PanicInsideDropImpl => "WARD-DROPABORT-134",
            Self::ProcessExitInHandler => "WARD-PROCEXIT-135",
            Self::InvalidMemZeroedUb => "WARD-MEMZEROED-136",
            Self::UnalignedPointerCastDeref => "WARD-UNALIGNEDPTR-137",
            Self::UnsafeSliceFromRawAlign => "WARD-RAWALIGN-138",
            Self::WeakRngInCryptoSigning => "WARD-WEAKSIGNRNG-139",
            Self::WeakRsaOaepSha1 => "WARD-RSAOAEP-140",
            Self::WeakPbkdf2OrArgon2Params => "WARD-PBKDFITER-141",
            Self::HardcodedKdfSalt => "WARD-STATICSALT-142",
            Self::JwtMultiAlgorithmConfusion => "WARD-JWTALGCONFUSE-143",
            Self::X509SkipValidityCheck => "WARD-X509NOEXPIRY-144",
            Self::WasmUnboundedExecution => "WARD-WASMNOFUEL-145",
            Self::WasiHostRootMount => "WARD-WASMHOSTROOT-146",
            Self::McpDynamicToolDescription => "WARD-MCPTOOLPOISON-147",
            Self::McpUnvalidatedToolDispatch => "WARD-MCPDISPATCH-148",
            Self::RagUntrustedContextInSystemPrompt => "WARD-RAGPROMPT-149",
            Self::UnboundedLlmMaxTokens => "WARD-LLMMAXTOKENS-150",
            Self::AutonomousDestructiveAgentTool => "WARD-AGENTDESTRUCT-151",
            Self::ProcMacroSupplyChainExec => "WARD-PROCMACRONET-152",
            Self::InsecureHttpCargoDependency => "WARD-CARGOHTTP-153",
            Self::SuspiciousCargoPathTraversal => "WARD-CARGOPATHTRAV-154",
            Self::DynamicSqlTableOrColumnFormat => "WARD-SQLIDENT-155",
            Self::UntrustedWebSocketConnect => "WARD-WSCONNECT-156",
            Self::UntrustedDnsLookup => "WARD-DNSLOOKUP-157",
            Self::HttpSmugglingRawHeaders => "WARD-SMUGGLE-158",
            Self::RawCrlfResponseSplit => "WARD-CRLF-159",
            Self::DisabledFrameProtection => "WARD-CLICKJACK-160",
            Self::WildcardPostMessageOrigin => "WARD-POSTMSG-161",
            Self::GraphqlDynamicQueryFormat => "WARD-GQLINJ-162",
            Self::LogForgingUntrustedNewlines => "WARD-LOGFORGE-163",
            Self::TerminalEscapeInjection => "WARD-ANSIINJ-164",
            Self::UnsanitizedMarkdownHtml => "WARD-MDXSS-165",
            Self::UntrustedSvgHtmlRender => "WARD-SVGXSS-166",
            Self::DynamicSqlWhereFormat => "WARD-SQLWHERE-167",
            Self::UnescapedSqlLikeWildcard => "WARD-SQLLIKE-168",
            Self::ManualJsonStringFormat => "WARD-JSONINJ-169",
            Self::UntrustedYamlDeser => "WARD-YAMLBOMB-170",
            Self::CatastrophicRegexLiteral => "WARD-REDOSLIT-171",
            Self::IncompleteIpv4OnlySsrfCheck => "WARD-SSRFIPV6-172",
            Self::UnsafePtrOffsetTainted => "WARD-PTROFFSET-173",
            Self::DanglingLocalPtrReturn => "WARD-DANGLINGPTR-174",
            Self::UnsafeCellAliasingMut => "WARD-MUTALIAS-175",
            Self::UnsafeIntToEnumTransmute => "WARD-ENUMCAST-176",
            Self::UnsafeVecFromRawParts => "WARD-VECFROMRAW-177",
            Self::BoxIntoRawWithoutReclaim => "WARD-BOXLEAK-178",
            Self::FfiUncheckedBufferCopy => "WARD-FFICOPY-179",
            Self::ZeroSizeGlobalAllocUb => "WARD-ALLOCZERO-180",
            Self::UnsafePtrReplaceUninit => "WARD-UNINITPTR-181",
            Self::UntrustedExternFunctionPointer => "WARD-FNPTRCAST-182",
            Self::UnsafePinGetUncheckedMut => "WARD-PINMOVE-183",
            Self::AtomicPtrDerefWithoutSync => "WARD-ATOMICPTR-184",
            Self::TarUncheckedLinkEntry => "WARD-TARLINK-185",
            Self::ZipUncheckedDecompressedSize => "WARD-ZIPRATIO-186",
            Self::PathNullByteInjection => "WARD-PATHNUL-187",
            Self::PrivateKeyWorldReadablePerms => "WARD-KEYPERMS-188",
            Self::UnsafeMmapExternalFile => "WARD-MMAPUB-189",
            Self::UntrustedPickleDeser => "WARD-PICKLE-190",
            Self::DirectoryListingEnabled => "WARD-DIRLIST-191",
            Self::ShortCryptoKeyMaterial => "WARD-SHORTKEY-192",
            Self::StreamCipherNonceReuse => "WARD-STREAMIV-193",
            Self::WeakEcdsaOrDhGroup => "WARD-WEAKCURVE-194",
            Self::InsecureTlsSkipHostname => "WARD-TLSHOST-195",
            Self::SessionNotRegeneratedOnLogin => "WARD-SESSFIX-196",
            Self::JwtUnverifiedHeaderTrust => "WARD-JWTKID-197",
            Self::SetUidRootOrDropFail => "WARD-SETUID-198",
            Self::SensitivePiiInLogs => "WARD-PIILOG-199",
            Self::InsecureReleaseProfileConfig => "WARD-RELPROFILE-200",
            Self::SeaOrmRawExprInjection => "WARD-SEAORM-201",
            Self::WebFrameworkBodyLimitDisabled => "WARD-WEBLIMIT-202",
            Self::WebFrameworkWildcardCors => "WARD-WEBCORS-203",
            Self::WebFrameworkInsecureProxyTrust => "WARD-TRUSTPROXY-204",
            Self::WebStaticDirRootExposure => "WARD-STATICROOT-205",
            Self::UnboundedPaginationLimit => "WARD-PAGINATION-206",
            Self::UnboundedMultipartUploadLoop => "WARD-MULTIPART-207",
            Self::UnprotectedSessionCookieJar => "WARD-COOKIESEC-208",
            Self::RedisLuaEvalInjection => "WARD-REDISEVAL-209",
            Self::RedisRawRespInjection => "WARD-REDISRESP-210",
            Self::MongoDbOperatorInjection => "WARD-MONGOOP-211",
            Self::LdapDnInjection => "WARD-LDAPDN-212",
            Self::KafkaUnencryptedBrokerConfig => "WARD-KAFKATLS-213",
            Self::KafkaUnauthenticatedBrokerConfig => "WARD-KAFKAAUTH-214",
            Self::AmqpUnencryptedBrokerConnection => "WARD-AMQPTLS-215",
            Self::RedisCleartextRemoteConnection => "WARD-REDISTLS-216",
            Self::MiniJinjaMacroSsti => "WARD-MINIJINJA-217",
            Self::AskamaRawSafeFilterXss => "WARD-ASKAMA-218",
            Self::TemplateAutoEscapeDisabled => "WARD-NOAUTOESC-219",
            Self::HandlebarsTripleStacheRawXss => "WARD-HBSRAW-220",
            Self::LlmOutputToSqlInjection => "WARD-LLMSQL-221",
            Self::LlmOutputToSsrf => "WARD-LLMSSRF-222",
            Self::OnnxCustomOpsLibraryExec => "WARD-ONNXOPS-223",
            Self::McpStdioTransportCommandInjection => "WARD-MCPSTDIO-224",
            Self::McpResourceReadUnvalidatedUri => "WARD-MCPRESOURCE-225",
            Self::McpSseMissingOriginValidation => "WARD-MCPORIGIN-226",
            Self::RigAgentUnboundedMultiTurn => "WARD-RIGTURN-227",
            Self::RagVectorSearchUnscopedTenant => "WARD-RAGTENANT-228",
            Self::MaybeUninitSliceAssumeInitUb => "WARD-UNINITSLICE-229",
            Self::PinNewUncheckedStackMoveUb => "WARD-PINNEW-230",
            Self::SliceFromRawPartsNullPtrUb => "WARD-RAWPARTSNULL-231",
            Self::CStringFromRawForeignPtrUb => "WARD-CSTRRAW-232",
            Self::TransmuteLifetimeExtensionUb => "WARD-LIFETIMETRANSMUTE-233",
            Self::TransmuteRawPtrToRefUb => "WARD-PTRTOREF-234",
            Self::UnsafeSendSyncRawPtrStruct => "WARD-RAWPTRSEND-235",
            Self::TransmuteCopySizeMismatchUb => "WARD-TRANSMUTECOPY-236",
            Self::BuildScriptShellOrExecDownload => "WARD-BUILDRSSH-237",
            Self::ProcMacroHostFsWriteOrSecretRead => "WARD-PROCMACROFS-238",
            Self::CargoPatchUnpinnedOrHttpHijack => "WARD-CARGOPATCH-239",
            Self::AiSdkHardcodedApiKeyLiteral => "WARD-AISDKKEY-240",
            Self::EnvSetVarMultithreadedUb => "WARD-ENVSETVAR-241",
            Self::FloatMoneyArithmetic => "WARD-FLOATMONEY-242",
            Self::NonCryptoRngForKeygen => "WARD-KEYGENRNG-243",
            Self::MissingZeroizeOnKeyStruct => "WARD-ZEROIZEKEY-244",
            Self::JwtMissingAudOrIssValidation => "WARD-JWTAUDISS-245",
            Self::WeakPasswordKdfParams => "WARD-KDFPARAMS-246",
            Self::RustlsInsecureAlpnOrMinProtocol => "WARD-RUSTLSTLS-247",
            Self::EcdsaNoncePredictableOrReuse => "WARD-ECDSANONCE-248",
            Self::RsaPkcs1v15BleichenbacherPadding => "WARD-RSAPKCS1V15-249",
            Self::UncheckedArithmeticFinancialOverflow => "WARD-FINOVERFLOW-250",
            Self::PlaintextPrivateKeyFileWrite => "WARD-KEYFILEWRITE-251",
            Self::WasmtimeNoFuelOrEpochLimit => "WARD-WASMFUEL-252",
            Self::WasiPreopenRootDirEscape => "WARD-WASIPREOPEN-253",
            Self::WasmUnboundedLinearMemory => "WARD-WASMMEM-254",
            Self::UnsafeMmioUnboundedOffset => "WARD-MMIOOFFSET-255",
            Self::InlineAsmUntrustedInput => "WARD-INLINEASM-256",
            Self::UnsafeExternStaticMutAlias => "WARD-STATICMUTALIAS-257",
            Self::EbpfUncheckedMapLookupDeref => "WARD-EBPFMAPDEREF-258",
            Self::NoStdPanicInInterruptHandler => "WARD-ISRPANIC-259",
            Self::AsyncGraphqlMissingDepthOrComplexityLimit => "WARD-ASYNCGQLDEPTH-260",
            Self::AsyncGraphqlIntrospectionInProd => "WARD-ASYNCGQLINTRO-261",
            Self::TonicMissingMaxDecodingMessageSize => "WARD-TONICMAXSIZE-262",
            Self::TonicReflectionUnauthenticated => "WARD-TONICREFLECT-263",
            Self::KubeRbacWildcardPrivilege => "WARD-KUBERBAC-264",
            Self::KubePodHostNetworkOrHostPath => "WARD-KUBEHOSTPATH-265",
            Self::AwsS3PresignedUrlExcessiveExpiry => "WARD-S3PRESIGN-266",
            Self::AwsSdkTlsVerificationDisabled => "WARD-AWSTLS-267",
            Self::SqlxPoolUnboundedMaxConnections => "WARD-SQLXPOOL-268",
            Self::UnboundedRegexOrGlobInput => "WARD-GLOBINJ-269",
            Self::AtomicRelaxedLockSyncBug => "WARD-ATOMICLOCK-270",
            Self::ManuallyDropDoubleDropOrLeak => "WARD-MANDROP-271",
            Self::BoxOrArcFromRawDoubleFree => "WARD-FROMRAWDF-272",
            Self::StrFromUtf8UncheckedUntrusted => "WARD-UTF8UNCHECKED-273",
            Self::NonZeroOrUnreachableUncheckedTainted => "WARD-UNCHECKEDUB-274",
            Self::PtrCopyNonoverlappingOverlapUb => "WARD-COPYOVERLAP-275",
            Self::MemForgetMutexGuardDeadlock => "WARD-FORGETGUARD-276",
            Self::ThreadLocalRefCellBorrowAcrossAwait => "WARD-REFCELLAWAIT-277",
            Self::AgentToolArbitraryEvalOrCodeExec => "WARD-AGENTEVAL-278",
            Self::VectorDbFilterInjection => "WARD-VECDBFILTER-279",
            Self::UnvalidatedModelWeightDownload => "WARD-MODELHASH-280",
            Self::AgentMemoryCrossTenantLeak => "WARD-AGENTMEMLEAK-281",
            Self::McpJsonRpcArgsToCommand => "WARD-MCPJSONCMD-282",
            Self::McpJsonRpcArgsToFsTraversal => "WARD-MCPJSONFS-283",
            Self::McpJsonRpcArgsToSsrf => "WARD-MCPJSONSSRF-284",
            Self::McpJsonRpcArgsToSql => "WARD-MCPJSONSQL-285",
            Self::HardcodedAgentPlatformKey => "WARD-AGENTKEY-286",
            Self::PromptTemplateFormatInjection => "WARD-PROMPTFMT-287",
            Self::UnboundedJsonRpcStreamDeser => "WARD-MCPRPCSIZE-288",
            Self::McpConfigUnpinnedRemoteExec => "WARD-MCPNPX-289",
            Self::McpConfigPlaintextEnvSecret => "WARD-MCPENVSEC-290",
            Self::McpConfigShellInterpolatedCommand => "WARD-MCPSHELL-291",
            Self::McpConfigUnicodeTagSmuggling => "WARD-MCPUNICODE-292",
            Self::McpConfigNonTlsRemoteUrl => "WARD-MCPCLEARTEXT-293",
            Self::McpConfigBroadHostPathExposure => "WARD-MCPFSROOT-294",
            Self::McpSamplingUnvalidatedPrompt => "WARD-MCPSAMPLING-295",
            Self::McpTokenPassthroughConfusedDeputy => "WARD-MCPOAUTH-296",
            Self::AgentSubprocessEnvInheritance => "WARD-AGENTSANDBOX-297",
            Self::NativeTlsAndQuicSkipVerify => "WARD-TLSCLIENT-298",
            Self::JwtInsecureUnverifiedPayloadUse => "WARD-JWTCLAIMS-299",
            Self::UnsaltedFastHashOnPassword => "WARD-PWFASTHASH-300",
            Self::TempFileNonAtomicCreationToctou => "WARD-TMPTOCTOU-301",
            Self::UnboundedStreamReadToEndDos => "WARD-READTOEND-302",
            Self::U64ToUsizeOrU32AllocTruncation => "WARD-LENCAST-303",
            Self::CStrFromPtrUnboundedOrNullUb => "WARD-CSTRPTR-304",
            Self::FromRawPartsMutNullOrUnalignedUb => "WARD-RAWPARTSMUT-305",
            Self::CorsOriginReflectionWithCredentials => "WARD-CORSMIRROR-306",
            Self::BincodeLengthPrefixAllocBomb => "WARD-BINCODEBOMB-307",
            Self::XmlOrYamlEntityAndAliasBomb => "WARD-XMLYAMLBOMB-308",
            Self::HkdfDomainSeparationCollision => "WARD-HKDFEMPTY-309",
            Self::RustlsEarlyDataReplayUnchecked => "WARD-TLS13EARLY-310",
            Self::UnboundedSpawnBlockingInLoop => "WARD-TOKIOBLOCKING-311",
            Self::SecurityAuditChannelSilentDrop => "WARD-AUDITDROP-312",
            Self::AwsStsAssumeRoleMissingExternalId => "WARD-STSCONFUSED-313",
            Self::AwsImdsV1UnauthenticatedFetch => "WARD-IMDSV1-314",
            Self::KubeSecretExposedInContainerArgs => "WARD-KUBESECRETCLI-315",
            Self::TonicClientCleartextRemoteEndpoint => "WARD-GRPCTLS-316",
            Self::Http2UnboundedStreamsOrWindowSize => "WARD-HTTP2LIMIT-317",
            Self::ForwardedHostHeaderUrlPoisoning => "WARD-FWDHOST-318",
            Self::UntrustedIntToRawPtrDereference => "WARD-INTTOPTR-319",
            Self::FfiCAllocatorFreedByRustBoxOrVec => "WARD-ALLOCMISMATCH-320",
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
            Self::NoSqlInjection => "CWE-943",
            Self::TemplateInjection => "CWE-1336",
            Self::CodeScriptInjection => "CWE-94",
            Self::LdapInjection => "CWE-90",
            Self::EmailHeaderInjection => "CWE-93",
            Self::JwtExpirationDisabled => "CWE-613",
            Self::DebugAuthBypass => "CWE-288",
            Self::BrokenCipherMode => "CWE-327",
            Self::StaticIvOrNonce => "CWE-329",
            Self::WeakAsymmetricKeySize => "CWE-326",
            Self::WeakPasswordKdf => "CWE-916",
            Self::HardcodedCryptoKey => "CWE-321",
            Self::CleartextSecretTransmission => "CWE-319",
            Self::WeakTlsProtocolVersion => "CWE-757",
            Self::UninitializedMemoryUb => "CWE-908",
            Self::CStringUseAfterFree => "CWE-416",
            Self::FfiUncaughtPanicUb => "CWE-248",
            Self::MutableStaticGlobalUb => "CWE-758",
            Self::UncheckedZeroCopyDeser => "CWE-502",
            Self::DecompressionBomb => "CWE-409",
            Self::InsecureTempFile => "CWE-377",
            Self::WorldWritablePermissions => "CWE-732",
            Self::DisabledBodyLimit => "CWE-770",
            Self::UnboundedAllocation => "CWE-770",
            Self::HandlerMemoryLeak => "CWE-401",
            Self::BlockingCallInAsync => "CWE-400",
            Self::StdMutexAcrossAwait => "CWE-833",
            Self::DebugDeriveOnSecretStruct => "CWE-532",
            Self::HardcodedDbUriPassword => "CWE-259",
            Self::ErrorDebugLeakInResponse => "CWE-209",
            Self::McpToolCommandInjection => "CWE-77",
            Self::SystemPromptInjection => "CWE-74",
            Self::BuildScriptSupplyChain => "CWE-506",
            Self::ExpressionInjection => "CWE-917",
            Self::CsvFormulaInjection => "CWE-1236",
            Self::XmlXxe => "CWE-611",
            Self::UnrestrictedFileUpload => "CWE-434",
            Self::CommandArgumentInjection => "CWE-88",
            Self::HostHeaderInjection => "CWE-644",
            Self::WebSocketOriginMissing => "CWE-346",
            Self::HttpClientNoTimeout => "CWE-400",
            Self::FilesystemToctou => "CWE-367",
            Self::UnsafeNullPtrDeref => "CWE-824",
            Self::UnsafeSendSyncImpl => "CWE-362",
            Self::UntrustedDivideByZero => "CWE-369",
            Self::HandlerLockPoisoning => "CWE-662",
            Self::SecretInQueryParam => "CWE-598",
            Self::UnpinnedCargoDependency => "CWE-829",
            Self::UnauthenticatedMcpEndpoint => "CWE-862",
            Self::UnsandboxedLlmCodeExec => "CWE-94",
            Self::UnboundedAgentLoop => "CWE-400",
            Self::LlmToolSecretLeak => "CWE-200",
            Self::UnsanitizedLlmHtmlRender => "CWE-79",
            Self::UntrustedModelArtifactLoad => "CWE-502",
            Self::McpWorkspaceEscape => "CWE-22",
            Self::AgentFetcherSsrf => "CWE-918",
            Self::UnsafeDoubleFree => "CWE-415",
            Self::UnsafeTransmuteUb => "CWE-704",
            Self::FfiMissingNullTerminator => "CWE-170",
            Self::IncorrectSizeOfReference => "CWE-131",
            Self::UnsafeOutOfBoundsWrite => "CWE-787",
            Self::UnsafeOutOfBoundsRead => "CWE-125",
            Self::UntrustedIntegerOverflowAlloc => "CWE-190",
            Self::UnsafeNumericTruncation => "CWE-681",
            Self::UncheckedUtf8FromUntrusted => "CWE-704",
            Self::MaybeUninitWithoutWrite => "CWE-908",
            Self::UnverifiedWebhookHandler => "CWE-345",
            Self::HeaderIpAuthSpoofing => "CWE-290",
            Self::MissingCsrfOnCookieMutation => "CWE-352",
            Self::MassAssignmentOverposting => "CWE-915",
            Self::PotentialIdorDirectLookup => "CWE-639",
            Self::IgnoredSignatureVerifyResult => "CWE-347",
            Self::AeadNonceReuse => "CWE-323",
            Self::UnzeroizedKeyMaterial => "CWE-244",
            Self::XmlTagInjection => "CWE-91",
            Self::XPathInjection => "CWE-643",
            Self::SymlinkFollowBeforeMutation => "CWE-59",
            Self::BacktraceExposureInResponse => "CWE-215",
            Self::UnboundedChannelInHandler => "CWE-400",
            Self::BuildScriptSecretExfil => "CWE-200",
            Self::UnauthenticatedGrpcHandler => "CWE-862",
            Self::GraphqlNoDepthLimit => "CWE-400",
            Self::GraphqlIntrospectionEnabled => "CWE-200",
            Self::CloudMetadataAccess => "CWE-918",
            Self::KubernetesPrivilegedContainer => "CWE-250",
            Self::DockerPrivilegedOrSockMount => "CWE-250",
            Self::S3PublicBucketAcl => "CWE-732",
            Self::HardcodedCloudCredentials => "CWE-798",
            Self::OAuthMissingStateOrPkce => "CWE-352",
            Self::OidcNonceBypass => "CWE-345",
            Self::HttpClientUncheckedRedirect => "CWE-918",
            Self::UntrustedHttpProxy => "CWE-441",
            Self::OpenSslVerifyNone => "CWE-295",
            Self::CookieSameSiteNoneInsecure => "CWE-614",
            Self::DisabledHstsHeader => "CWE-319",
            Self::UnsafeContentSecurityPolicy => "CWE-693",
            Self::UnauthenticatedDebugEndpoint => "CWE-200",
            Self::MissingAuthRateLimit => "CWE-307",
            Self::BlockingFsInAsyncHandler => "CWE-400",
            Self::UnboundedTokioSpawnLoop => "CWE-400",
            Self::TokioSelectNonCancelSafe => "CWE-662",
            Self::RwLockSelfDeadlock => "CWE-833",
            Self::StdRwLockAcrossAwait => "CWE-833",
            Self::WeakAtomicLockOrdering => "CWE-362",
            Self::UntrustedAsyncSleepDos => "CWE-400",
            Self::RegexCompiledInLoop => "CWE-400",
            Self::UntrustedRepeatOrVecDos => "CWE-400",
            Self::HashDosWeakHasherInHandler => "CWE-407",
            Self::UntrustedSplitAtPanic => "CWE-248",
            Self::UntrustedUnsignedUnderflow => "CWE-190",
            Self::SwallowedSecurityVerifyErr => "CWE-755",
            Self::PanicInsideDropImpl => "CWE-248",
            Self::ProcessExitInHandler => "CWE-382",
            Self::InvalidMemZeroedUb => "CWE-908",
            Self::UnalignedPointerCastDeref => "CWE-704",
            Self::UnsafeSliceFromRawAlign => "CWE-704",
            Self::WeakRngInCryptoSigning => "CWE-330",
            Self::WeakRsaOaepSha1 => "CWE-327",
            Self::WeakPbkdf2OrArgon2Params => "CWE-916",
            Self::HardcodedKdfSalt => "CWE-759",
            Self::JwtMultiAlgorithmConfusion => "CWE-347",
            Self::X509SkipValidityCheck => "CWE-298",
            Self::WasmUnboundedExecution => "CWE-400",
            Self::WasiHostRootMount => "CWE-22",
            Self::McpDynamicToolDescription => "CWE-74",
            Self::McpUnvalidatedToolDispatch => "CWE-20",
            Self::RagUntrustedContextInSystemPrompt => "CWE-74",
            Self::UnboundedLlmMaxTokens => "CWE-400",
            Self::AutonomousDestructiveAgentTool => "CWE-269",
            Self::ProcMacroSupplyChainExec => "CWE-506",
            Self::InsecureHttpCargoDependency => "CWE-494",
            Self::SuspiciousCargoPathTraversal => "CWE-829",
            Self::DynamicSqlTableOrColumnFormat => "CWE-89",
            Self::UntrustedWebSocketConnect => "CWE-918",
            Self::UntrustedDnsLookup => "CWE-350",
            Self::HttpSmugglingRawHeaders => "CWE-444",
            Self::RawCrlfResponseSplit => "CWE-93",
            Self::DisabledFrameProtection => "CWE-1021",
            Self::WildcardPostMessageOrigin => "CWE-345",
            Self::GraphqlDynamicQueryFormat => "CWE-943",
            Self::LogForgingUntrustedNewlines => "CWE-117",
            Self::TerminalEscapeInjection => "CWE-150",
            Self::UnsanitizedMarkdownHtml => "CWE-79",
            Self::UntrustedSvgHtmlRender => "CWE-79",
            Self::DynamicSqlWhereFormat => "CWE-89",
            Self::UnescapedSqlLikeWildcard => "CWE-89",
            Self::ManualJsonStringFormat => "CWE-74",
            Self::UntrustedYamlDeser => "CWE-502",
            Self::CatastrophicRegexLiteral => "CWE-1333",
            Self::IncompleteIpv4OnlySsrfCheck => "CWE-918",
            Self::UnsafePtrOffsetTainted => "CWE-787",
            Self::DanglingLocalPtrReturn => "CWE-416",
            Self::UnsafeCellAliasingMut => "CWE-758",
            Self::UnsafeIntToEnumTransmute => "CWE-704",
            Self::UnsafeVecFromRawParts => "CWE-787",
            Self::BoxIntoRawWithoutReclaim => "CWE-401",
            Self::FfiUncheckedBufferCopy => "CWE-120",
            Self::ZeroSizeGlobalAllocUb => "CWE-131",
            Self::UnsafePtrReplaceUninit => "CWE-908",
            Self::UntrustedExternFunctionPointer => "CWE-822",
            Self::UnsafePinGetUncheckedMut => "CWE-758",
            Self::AtomicPtrDerefWithoutSync => "CWE-362",
            Self::TarUncheckedLinkEntry => "CWE-59",
            Self::ZipUncheckedDecompressedSize => "CWE-409",
            Self::PathNullByteInjection => "CWE-158",
            Self::PrivateKeyWorldReadablePerms => "CWE-732",
            Self::UnsafeMmapExternalFile => "CWE-362",
            Self::UntrustedPickleDeser => "CWE-502",
            Self::DirectoryListingEnabled => "CWE-548",
            Self::ShortCryptoKeyMaterial => "CWE-326",
            Self::StreamCipherNonceReuse => "CWE-323",
            Self::WeakEcdsaOrDhGroup => "CWE-326",
            Self::InsecureTlsSkipHostname => "CWE-297",
            Self::SessionNotRegeneratedOnLogin => "CWE-384",
            Self::JwtUnverifiedHeaderTrust => "CWE-347",
            Self::SetUidRootOrDropFail => "CWE-269",
            Self::SensitivePiiInLogs => "CWE-359",
            Self::InsecureReleaseProfileConfig => "CWE-489",
            Self::SeaOrmRawExprInjection => "CWE-89",
            Self::WebFrameworkBodyLimitDisabled => "CWE-770",
            Self::WebFrameworkWildcardCors => "CWE-942",
            Self::WebFrameworkInsecureProxyTrust => "CWE-290",
            Self::WebStaticDirRootExposure => "CWE-538",
            Self::UnboundedPaginationLimit => "CWE-770",
            Self::UnboundedMultipartUploadLoop => "CWE-400",
            Self::UnprotectedSessionCookieJar => "CWE-1004",
            Self::RedisLuaEvalInjection => "CWE-94",
            Self::RedisRawRespInjection => "CWE-943",
            Self::MongoDbOperatorInjection => "CWE-943",
            Self::LdapDnInjection => "CWE-90",
            Self::KafkaUnencryptedBrokerConfig => "CWE-319",
            Self::KafkaUnauthenticatedBrokerConfig => "CWE-306",
            Self::AmqpUnencryptedBrokerConnection => "CWE-319",
            Self::RedisCleartextRemoteConnection => "CWE-319",
            Self::MiniJinjaMacroSsti => "CWE-1336",
            Self::AskamaRawSafeFilterXss => "CWE-79",
            Self::TemplateAutoEscapeDisabled => "CWE-79",
            Self::HandlebarsTripleStacheRawXss => "CWE-79",
            Self::LlmOutputToSqlInjection => "CWE-89",
            Self::LlmOutputToSsrf => "CWE-918",
            Self::OnnxCustomOpsLibraryExec => "CWE-427",
            Self::McpStdioTransportCommandInjection => "CWE-78",
            Self::McpResourceReadUnvalidatedUri => "CWE-918",
            Self::McpSseMissingOriginValidation => "CWE-346",
            Self::RigAgentUnboundedMultiTurn => "CWE-400",
            Self::RagVectorSearchUnscopedTenant => "CWE-639",
            Self::MaybeUninitSliceAssumeInitUb => "CWE-908",
            Self::PinNewUncheckedStackMoveUb => "CWE-758",
            Self::SliceFromRawPartsNullPtrUb => "CWE-476",
            Self::CStringFromRawForeignPtrUb => "CWE-415",
            Self::TransmuteLifetimeExtensionUb => "CWE-416",
            Self::TransmuteRawPtrToRefUb => "CWE-704",
            Self::UnsafeSendSyncRawPtrStruct => "CWE-362",
            Self::TransmuteCopySizeMismatchUb => "CWE-125",
            Self::BuildScriptShellOrExecDownload => "CWE-494",
            Self::ProcMacroHostFsWriteOrSecretRead => "CWE-200",
            Self::CargoPatchUnpinnedOrHttpHijack => "CWE-829",
            Self::AiSdkHardcodedApiKeyLiteral => "CWE-798",
            Self::EnvSetVarMultithreadedUb => "CWE-362",
            Self::FloatMoneyArithmetic => "CWE-682",
            Self::NonCryptoRngForKeygen => "CWE-338",
            Self::MissingZeroizeOnKeyStruct => "CWE-226",
            Self::JwtMissingAudOrIssValidation => "CWE-345",
            Self::WeakPasswordKdfParams => "CWE-916",
            Self::RustlsInsecureAlpnOrMinProtocol => "CWE-327",
            Self::EcdsaNoncePredictableOrReuse => "CWE-330",
            Self::RsaPkcs1v15BleichenbacherPadding => "CWE-327",
            Self::UncheckedArithmeticFinancialOverflow => "CWE-190",
            Self::PlaintextPrivateKeyFileWrite => "CWE-312",
            Self::WasmtimeNoFuelOrEpochLimit => "CWE-400",
            Self::WasiPreopenRootDirEscape => "CWE-22",
            Self::WasmUnboundedLinearMemory => "CWE-770",
            Self::UnsafeMmioUnboundedOffset => "CWE-787",
            Self::InlineAsmUntrustedInput => "CWE-94",
            Self::UnsafeExternStaticMutAlias => "CWE-362",
            Self::EbpfUncheckedMapLookupDeref => "CWE-476",
            Self::NoStdPanicInInterruptHandler => "CWE-248",
            Self::AsyncGraphqlMissingDepthOrComplexityLimit => "CWE-400",
            Self::AsyncGraphqlIntrospectionInProd => "CWE-200",
            Self::TonicMissingMaxDecodingMessageSize => "CWE-770",
            Self::TonicReflectionUnauthenticated => "CWE-200",
            Self::KubeRbacWildcardPrivilege => "CWE-269",
            Self::KubePodHostNetworkOrHostPath => "CWE-250",
            Self::AwsS3PresignedUrlExcessiveExpiry => "CWE-613",
            Self::AwsSdkTlsVerificationDisabled => "CWE-295",
            Self::SqlxPoolUnboundedMaxConnections => "CWE-770",
            Self::UnboundedRegexOrGlobInput => "CWE-1333",
            Self::AtomicRelaxedLockSyncBug => "CWE-362",
            Self::ManuallyDropDoubleDropOrLeak => "CWE-415",
            Self::BoxOrArcFromRawDoubleFree => "CWE-415",
            Self::StrFromUtf8UncheckedUntrusted => "CWE-704",
            Self::NonZeroOrUnreachableUncheckedTainted => "CWE-758",
            Self::PtrCopyNonoverlappingOverlapUb => "CWE-787",
            Self::MemForgetMutexGuardDeadlock => "CWE-833",
            Self::ThreadLocalRefCellBorrowAcrossAwait => "CWE-662",
            Self::AgentToolArbitraryEvalOrCodeExec => "CWE-94",
            Self::VectorDbFilterInjection => "CWE-943",
            Self::UnvalidatedModelWeightDownload => "CWE-494",
            Self::AgentMemoryCrossTenantLeak => "CWE-639",
            Self::McpJsonRpcArgsToCommand => "CWE-78",
            Self::McpJsonRpcArgsToFsTraversal => "CWE-22",
            Self::McpJsonRpcArgsToSsrf => "CWE-918",
            Self::McpJsonRpcArgsToSql => "CWE-89",
            Self::HardcodedAgentPlatformKey => "CWE-798",
            Self::PromptTemplateFormatInjection => "CWE-1336",
            Self::UnboundedJsonRpcStreamDeser => "CWE-770",
            Self::McpConfigUnpinnedRemoteExec => "CWE-829",
            Self::McpConfigPlaintextEnvSecret => "CWE-798",
            Self::McpConfigShellInterpolatedCommand => "CWE-78",
            Self::McpConfigUnicodeTagSmuggling => "CWE-116",
            Self::McpConfigNonTlsRemoteUrl => "CWE-319",
            Self::McpConfigBroadHostPathExposure => "CWE-732",
            Self::McpSamplingUnvalidatedPrompt => "CWE-74",
            Self::McpTokenPassthroughConfusedDeputy => "CWE-441",
            Self::AgentSubprocessEnvInheritance => "CWE-200",
            Self::NativeTlsAndQuicSkipVerify => "CWE-295",
            Self::JwtInsecureUnverifiedPayloadUse => "CWE-347",
            Self::UnsaltedFastHashOnPassword => "CWE-916",
            Self::TempFileNonAtomicCreationToctou => "CWE-377",
            Self::UnboundedStreamReadToEndDos => "CWE-770",
            Self::U64ToUsizeOrU32AllocTruncation => "CWE-197",
            Self::CStrFromPtrUnboundedOrNullUb => "CWE-476",
            Self::FromRawPartsMutNullOrUnalignedUb => "CWE-787",
            Self::CorsOriginReflectionWithCredentials => "CWE-942",
            Self::BincodeLengthPrefixAllocBomb => "CWE-502",
            Self::XmlOrYamlEntityAndAliasBomb => "CWE-776",
            Self::HkdfDomainSeparationCollision => "CWE-326",
            Self::RustlsEarlyDataReplayUnchecked => "CWE-294",
            Self::UnboundedSpawnBlockingInLoop => "CWE-400",
            Self::SecurityAuditChannelSilentDrop => "CWE-778",
            Self::AwsStsAssumeRoleMissingExternalId => "CWE-287",
            Self::AwsImdsV1UnauthenticatedFetch => "CWE-918",
            Self::KubeSecretExposedInContainerArgs => "CWE-526",
            Self::TonicClientCleartextRemoteEndpoint => "CWE-319",
            Self::Http2UnboundedStreamsOrWindowSize => "CWE-400",
            Self::ForwardedHostHeaderUrlPoisoning => "CWE-601",
            Self::UntrustedIntToRawPtrDereference => "CWE-822",
            Self::FfiCAllocatorFreedByRustBoxOrVec => "CWE-762",
        }
    }

    pub const fn domain(self) -> &'static str {
        match self {
            Self::SqlInjection
            | Self::CommandInjection
            | Self::HtmlXss
            | Self::HttpHeaderInjection
            | Self::NoSqlInjection
            | Self::TemplateInjection
            | Self::CodeScriptInjection
            | Self::LdapInjection
            | Self::EmailHeaderInjection
            | Self::ExpressionInjection
            | Self::CsvFormulaInjection
            | Self::CommandArgumentInjection
            | Self::XmlTagInjection
            | Self::XPathInjection
            | Self::DynamicSqlTableOrColumnFormat
            | Self::RawCrlfResponseSplit
            | Self::GraphqlDynamicQueryFormat
            | Self::LogForgingUntrustedNewlines
            | Self::TerminalEscapeInjection
            | Self::UnsanitizedMarkdownHtml
            | Self::UntrustedSvgHtmlRender
            | Self::DynamicSqlWhereFormat
            | Self::UnescapedSqlLikeWildcard
            | Self::ManualJsonStringFormat
            | Self::SeaOrmRawExprInjection
            | Self::RedisLuaEvalInjection
            | Self::RedisRawRespInjection
            | Self::MongoDbOperatorInjection
            | Self::LdapDnInjection
            | Self::MiniJinjaMacroSsti
            | Self::AskamaRawSafeFilterXss
            | Self::TemplateAutoEscapeDisabled
            | Self::HandlebarsTripleStacheRawXss
            | Self::UnboundedRegexOrGlobInput => "Injection",
            Self::MissingRouteAuth
            | Self::JwtSignatureBypass
            | Self::JwtExpirationDisabled
            | Self::DebugAuthBypass
            | Self::InsecureCookieFlags
            | Self::UnverifiedWebhookHandler
            | Self::HeaderIpAuthSpoofing
            | Self::MissingCsrfOnCookieMutation
            | Self::MassAssignmentOverposting
            | Self::PotentialIdorDirectLookup
            | Self::UnauthenticatedGrpcHandler
            | Self::OAuthMissingStateOrPkce
            | Self::OidcNonceBypass
            | Self::CookieSameSiteNoneInsecure
            | Self::UnauthenticatedDebugEndpoint
            | Self::MissingAuthRateLimit
            | Self::SwallowedSecurityVerifyErr
            | Self::JwtMultiAlgorithmConfusion
            | Self::SessionNotRegeneratedOnLogin
            | Self::JwtUnverifiedHeaderTrust
            | Self::WebFrameworkInsecureProxyTrust
            | Self::UnprotectedSessionCookieJar
            | Self::KafkaUnauthenticatedBrokerConfig
            | Self::JwtMissingAudOrIssValidation
            | Self::TonicReflectionUnauthenticated
            | Self::JwtInsecureUnverifiedPayloadUse => "Auth & Session",
            Self::TimingSideChannel
            | Self::DisabledTlsVerification
            | Self::WeakCryptoHash
            | Self::InsecurePrng
            | Self::BrokenCipherMode
            | Self::StaticIvOrNonce
            | Self::WeakAsymmetricKeySize
            | Self::WeakPasswordKdf
            | Self::HardcodedCryptoKey
            | Self::CleartextSecretTransmission
            | Self::WeakTlsProtocolVersion
            | Self::IgnoredSignatureVerifyResult
            | Self::AeadNonceReuse
            | Self::UnzeroizedKeyMaterial
            | Self::OpenSslVerifyNone
            | Self::WeakRngInCryptoSigning
            | Self::WeakRsaOaepSha1
            | Self::WeakPbkdf2OrArgon2Params
            | Self::HardcodedKdfSalt
            | Self::X509SkipValidityCheck
            | Self::ShortCryptoKeyMaterial
            | Self::StreamCipherNonceReuse
            | Self::WeakEcdsaOrDhGroup
            | Self::InsecureTlsSkipHostname
            | Self::KafkaUnencryptedBrokerConfig
            | Self::AmqpUnencryptedBrokerConnection
            | Self::RedisCleartextRemoteConnection
            | Self::FloatMoneyArithmetic
            | Self::NonCryptoRngForKeygen
            | Self::MissingZeroizeOnKeyStruct
            | Self::WeakPasswordKdfParams
            | Self::RustlsInsecureAlpnOrMinProtocol
            | Self::EcdsaNoncePredictableOrReuse
            | Self::RsaPkcs1v15BleichenbacherPadding
            | Self::UncheckedArithmeticFinancialOverflow
            | Self::NativeTlsAndQuicSkipVerify
            | Self::UnsaltedFastHashOnPassword
            | Self::HkdfDomainSeparationCollision
            | Self::RustlsEarlyDataReplayUnchecked => "Crypto & TLS",
            Self::UnsafeTaintedReach
            | Self::UninitializedMemoryUb
            | Self::CStringUseAfterFree
            | Self::FfiUncaughtPanicUb
            | Self::MutableStaticGlobalUb
            | Self::UnsafeNullPtrDeref
            | Self::UnsafeSendSyncImpl
            | Self::UnsafeDoubleFree
            | Self::UnsafeTransmuteUb
            | Self::FfiMissingNullTerminator
            | Self::IncorrectSizeOfReference
            | Self::UnsafeOutOfBoundsWrite
            | Self::UnsafeOutOfBoundsRead
            | Self::UntrustedIntegerOverflowAlloc
            | Self::UnsafeNumericTruncation
            | Self::UncheckedUtf8FromUntrusted
            | Self::MaybeUninitWithoutWrite
            | Self::WeakAtomicLockOrdering
            | Self::PanicInsideDropImpl
            | Self::InvalidMemZeroedUb
            | Self::UnalignedPointerCastDeref
            | Self::UnsafeSliceFromRawAlign
            | Self::UnsafePtrOffsetTainted
            | Self::DanglingLocalPtrReturn
            | Self::UnsafeCellAliasingMut
            | Self::UnsafeIntToEnumTransmute
            | Self::UnsafeVecFromRawParts
            | Self::BoxIntoRawWithoutReclaim
            | Self::FfiUncheckedBufferCopy
            | Self::ZeroSizeGlobalAllocUb
            | Self::UnsafePtrReplaceUninit
            | Self::UntrustedExternFunctionPointer
            | Self::UnsafePinGetUncheckedMut
            | Self::AtomicPtrDerefWithoutSync
            | Self::UnsafeMmapExternalFile
            | Self::SetUidRootOrDropFail
            | Self::MaybeUninitSliceAssumeInitUb
            | Self::PinNewUncheckedStackMoveUb
            | Self::SliceFromRawPartsNullPtrUb
            | Self::CStringFromRawForeignPtrUb
            | Self::TransmuteLifetimeExtensionUb
            | Self::TransmuteRawPtrToRefUb
            | Self::UnsafeSendSyncRawPtrStruct
            | Self::TransmuteCopySizeMismatchUb
            | Self::EnvSetVarMultithreadedUb
            | Self::UnsafeMmioUnboundedOffset
            | Self::InlineAsmUntrustedInput
            | Self::UnsafeExternStaticMutAlias
            | Self::EbpfUncheckedMapLookupDeref
            | Self::NoStdPanicInInterruptHandler
            | Self::AtomicRelaxedLockSyncBug
            | Self::ManuallyDropDoubleDropOrLeak
            | Self::BoxOrArcFromRawDoubleFree
            | Self::StrFromUtf8UncheckedUntrusted
            | Self::NonZeroOrUnreachableUncheckedTainted
            | Self::PtrCopyNonoverlappingOverlapUb
            | Self::U64ToUsizeOrU32AllocTruncation
            | Self::CStrFromPtrUnboundedOrNullUb
            | Self::FromRawPartsMutNullOrUnalignedUb
            | Self::UntrustedIntToRawPtrDereference
            | Self::FfiCAllocatorFreedByRustBoxOrVec => "Unsafe & FFI",
            Self::PathTraversal
            | Self::ZipSlipTraversal
            | Self::UnboundedDeserialization
            | Self::UncheckedZeroCopyDeser
            | Self::DecompressionBomb
            | Self::InsecureTempFile
            | Self::WorldWritablePermissions
            | Self::XmlXxe
            | Self::UnrestrictedFileUpload
            | Self::FilesystemToctou
            | Self::SymlinkFollowBeforeMutation
            | Self::WasiHostRootMount
            | Self::UntrustedYamlDeser
            | Self::TarUncheckedLinkEntry
            | Self::ZipUncheckedDecompressedSize
            | Self::PathNullByteInjection
            | Self::PrivateKeyWorldReadablePerms
            | Self::UntrustedPickleDeser
            | Self::WasiPreopenRootDirEscape
            | Self::TempFileNonAtomicCreationToctou
            | Self::BincodeLengthPrefixAllocBomb
            | Self::XmlOrYamlEntityAndAliasBomb => "FS & Deser",
            Self::Ssrf
            | Self::OpenRedirect
            | Self::PermissiveCors
            | Self::HostHeaderInjection
            | Self::WebSocketOriginMissing
            | Self::HttpClientNoTimeout
            | Self::GraphqlNoDepthLimit
            | Self::GraphqlIntrospectionEnabled
            | Self::CloudMetadataAccess
            | Self::HttpClientUncheckedRedirect
            | Self::UntrustedHttpProxy
            | Self::DisabledHstsHeader
            | Self::UnsafeContentSecurityPolicy
            | Self::UntrustedWebSocketConnect
            | Self::UntrustedDnsLookup
            | Self::HttpSmugglingRawHeaders
            | Self::DisabledFrameProtection
            | Self::WildcardPostMessageOrigin
            | Self::IncompleteIpv4OnlySsrfCheck
            | Self::DirectoryListingEnabled
            | Self::WebFrameworkWildcardCors
            | Self::WebStaticDirRootExposure
            | Self::AsyncGraphqlIntrospectionInProd
            | Self::CorsOriginReflectionWithCredentials
            | Self::TonicClientCleartextRemoteEndpoint
            | Self::Http2UnboundedStreamsOrWindowSize
            | Self::ForwardedHostHeaderUrlPoisoning => "Web & Network",
            Self::KubernetesPrivilegedContainer
            | Self::DockerPrivilegedOrSockMount
            | Self::S3PublicBucketAcl
            | Self::HardcodedCloudCredentials
            | Self::KubeRbacWildcardPrivilege
            | Self::KubePodHostNetworkOrHostPath
            | Self::AwsS3PresignedUrlExcessiveExpiry
            | Self::AwsSdkTlsVerificationDisabled
            | Self::AwsStsAssumeRoleMissingExternalId
            | Self::AwsImdsV1UnauthenticatedFetch
            | Self::KubeSecretExposedInContainerArgs => "Cloud & Infra",
            Self::RemotePanicDos
            | Self::DynamicRegexDos
            | Self::DisabledBodyLimit
            | Self::UnboundedAllocation
            | Self::HandlerMemoryLeak
            | Self::BlockingCallInAsync
            | Self::StdMutexAcrossAwait
            | Self::UntrustedDivideByZero
            | Self::HandlerLockPoisoning
            | Self::UnboundedChannelInHandler
            | Self::BlockingFsInAsyncHandler
            | Self::UnboundedTokioSpawnLoop
            | Self::TokioSelectNonCancelSafe
            | Self::RwLockSelfDeadlock
            | Self::StdRwLockAcrossAwait
            | Self::UntrustedAsyncSleepDos
            | Self::RegexCompiledInLoop
            | Self::UntrustedRepeatOrVecDos
            | Self::HashDosWeakHasherInHandler
            | Self::UntrustedSplitAtPanic
            | Self::UntrustedUnsignedUnderflow
            | Self::ProcessExitInHandler
            | Self::WasmUnboundedExecution
            | Self::CatastrophicRegexLiteral
            | Self::WebFrameworkBodyLimitDisabled
            | Self::UnboundedPaginationLimit
            | Self::UnboundedMultipartUploadLoop
            | Self::WasmtimeNoFuelOrEpochLimit
            | Self::WasmUnboundedLinearMemory
            | Self::AsyncGraphqlMissingDepthOrComplexityLimit
            | Self::TonicMissingMaxDecodingMessageSize
            | Self::SqlxPoolUnboundedMaxConnections
            | Self::MemForgetMutexGuardDeadlock
            | Self::ThreadLocalRefCellBorrowAcrossAwait
            | Self::UnboundedStreamReadToEndDos
            | Self::UnboundedSpawnBlockingInLoop
            | Self::SecurityAuditChannelSilentDrop => "Async & DoS",
            Self::HardcodedSecret
            | Self::CleartextSecretLogging
            | Self::DebugDeriveOnSecretStruct
            | Self::HardcodedDbUriPassword
            | Self::ErrorDebugLeakInResponse
            | Self::SecretInQueryParam
            | Self::BacktraceExposureInResponse
            | Self::SensitivePiiInLogs
            | Self::PlaintextPrivateKeyFileWrite => "Secrets & PII",
            Self::McpToolCommandInjection
            | Self::SystemPromptInjection
            | Self::UnauthenticatedMcpEndpoint
            | Self::UnsandboxedLlmCodeExec
            | Self::UnboundedAgentLoop
            | Self::LlmToolSecretLeak
            | Self::UnsanitizedLlmHtmlRender
            | Self::UntrustedModelArtifactLoad
            | Self::McpWorkspaceEscape
            | Self::AgentFetcherSsrf
            | Self::McpDynamicToolDescription
            | Self::McpUnvalidatedToolDispatch
            | Self::RagUntrustedContextInSystemPrompt
            | Self::UnboundedLlmMaxTokens
            | Self::AutonomousDestructiveAgentTool
            | Self::LlmOutputToSqlInjection
            | Self::LlmOutputToSsrf
            | Self::OnnxCustomOpsLibraryExec
            | Self::McpStdioTransportCommandInjection
            | Self::McpResourceReadUnvalidatedUri
            | Self::McpSseMissingOriginValidation
            | Self::RigAgentUnboundedMultiTurn
            | Self::RagVectorSearchUnscopedTenant
            | Self::AiSdkHardcodedApiKeyLiteral
            | Self::AgentToolArbitraryEvalOrCodeExec
            | Self::VectorDbFilterInjection
            | Self::UnvalidatedModelWeightDownload
            | Self::AgentMemoryCrossTenantLeak
            | Self::McpJsonRpcArgsToCommand
            | Self::McpJsonRpcArgsToFsTraversal
            | Self::McpJsonRpcArgsToSsrf
            | Self::McpJsonRpcArgsToSql
            | Self::HardcodedAgentPlatformKey
            | Self::PromptTemplateFormatInjection
            | Self::UnboundedJsonRpcStreamDeser
            | Self::McpConfigUnpinnedRemoteExec
            | Self::McpConfigPlaintextEnvSecret
            | Self::McpConfigShellInterpolatedCommand
            | Self::McpConfigUnicodeTagSmuggling
            | Self::McpConfigNonTlsRemoteUrl
            | Self::McpConfigBroadHostPathExposure
            | Self::McpSamplingUnvalidatedPrompt
            | Self::McpTokenPassthroughConfusedDeputy
            | Self::AgentSubprocessEnvInheritance => "AI & MCP",
            Self::BuildScriptSupplyChain
            | Self::UnpinnedCargoDependency
            | Self::BuildScriptSecretExfil
            | Self::ProcMacroSupplyChainExec
            | Self::InsecureHttpCargoDependency
            | Self::SuspiciousCargoPathTraversal
            | Self::InsecureReleaseProfileConfig
            | Self::BuildScriptShellOrExecDownload
            | Self::ProcMacroHostFsWriteOrSecretRead
            | Self::CargoPatchUnpinnedOrHttpHijack => "Supply Chain",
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
            Self::UnboundedDeserialization => "Unbounded binary deserialization on untrusted input risks OOM DoS",
            Self::DisabledTlsVerification => "TLS certificate or hostname verification disabled",
            Self::JwtSignatureBypass => "JWT signature validation disabled or Algorithm::None accepted",
            Self::HtmlXss => "Reflected/stored HTML injection (XSS) via unescaped untrusted input",
            Self::WeakCryptoHash => "Broken cryptographic hash primitive (MD5 / MD4 / SHA-1 / RIPEMD-160)",
            Self::InsecurePrng => "Non-cryptographic or fixed-seed PRNG used in security-sensitive context",
            Self::ZipSlipTraversal => "Archive extraction path traversal (Zip Slip / Tar Slip) without enclosed_name()",
            Self::InsecureCookieFlags => "Insecure cookie security flags (http_only/secure disabled)",
            Self::DynamicRegexDos => "Untrusted dynamic regular expression compilation (ReDoS / resource exhaustion)",
            Self::CleartextSecretLogging => "Cleartext cryptographic secret or credential exposed in log output",
            Self::HttpHeaderInjection => "HTTP header / Set-Cookie / Content-Disposition injection via untrusted input",
            Self::NoSqlInjection => "NoSQL / Redis dynamic command or query operator injection",
            Self::TemplateInjection => "Server-side template injection (SSTI) via untrusted template source",
            Self::CodeScriptInjection => "Dynamic script, WASM or shared library execution from untrusted input",
            Self::LdapInjection => "LDAP query filter injection via untrusted input",
            Self::EmailHeaderInjection => "SMTP / email header injection via untrusted subject or recipient",
            Self::JwtExpirationDisabled => "JWT expiration (exp) or not-before (nbf) verification disabled",
            Self::DebugAuthBypass => "Debug or environment-flag authentication bypass backdoor",
            Self::BrokenCipherMode => "Broken cipher or insecure mode (DES / RC4 / AES-ECB / RSA PKCS#1 v1.5)",
            Self::StaticIvOrNonce => "Hardcoded static IV or AEAD nonce breaks semantic security",
            Self::WeakAsymmetricKeySize => "Inadequate asymmetric key length (< 2048-bit RSA)",
            Self::WeakPasswordKdf => "Weak password hashing (fast hash or insufficient bcrypt/PBKDF2 cost)",
            Self::HardcodedCryptoKey => "Hardcoded cryptographic signing/encryption key literal",
            Self::CleartextSecretTransmission => "Cleartext HTTP transmission of sensitive authorization or token data",
            Self::WeakTlsProtocolVersion => "Deprecated TLS 1.0 / 1.1 protocol version permitted",
            Self::UninitializedMemoryUb => "Use of uninitialized memory (`mem::uninitialized` / unverified `assume_init`)",
            Self::CStringUseAfterFree => "Immediate use-after-free via `CString::new(...).as_ptr()` temporary drop",
            Self::FfiUncaughtPanicUb => "Uncaught Rust panic across `extern \"C\"` FFI boundary (process abort on Rust 1.81+ / pre-1.81 UB)",
            Self::MutableStaticGlobalUb => "Mutable global `static mut` risks data races and undefined behavior",
            Self::UncheckedZeroCopyDeser => "Unchecked zero-copy deserialization (`rkyv` unchecked) causes UB on untrusted bytes",
            Self::DecompressionBomb => "Unbounded decompression (`read_to_end`) without `.take()` limit risks OOM bomb",
            Self::InsecureTempFile => "Predictable `/tmp/` file write instead of `tempfile` crate",
            Self::WorldWritablePermissions => "World-writable filesystem permissions (`0o777` / `0o666`)",
            Self::DisabledBodyLimit => "HTTP request body size limit disabled (`DefaultBodyLimit::disable` / `usize::MAX`)",
            Self::UnboundedAllocation => "Unbounded heap allocation (`with_capacity`) controlled by untrusted input",
            Self::HandlerMemoryLeak => "Intentional memory leak (`Box::leak` / `mem::forget`) inside HTTP handler",
            Self::BlockingCallInAsync => "Blocking thread sleep or synchronous HTTP inside `async fn` starves runtime",
            Self::StdMutexAcrossAwait => "`std::sync::Mutex` lock guard held across `.await` risks Tokio deadlock",
            Self::DebugDeriveOnSecretStruct => "`#[derive(Debug)]` on struct containing secret/password/private-key field",
            Self::HardcodedDbUriPassword => "Hardcoded password embedded in database or message broker URI",
            Self::ErrorDebugLeakInResponse => "Raw internal `{:?}` error details returned in HTTP response body",
            Self::McpToolCommandInjection => "Untrusted AI/MCP tool argument reaches OS command, filesystem or SSRF sink",
            Self::SystemPromptInjection => "Untrusted input interpolated into LLM system prompt",
            Self::BuildScriptSupplyChain => "Suspicious network or shell download inside `build.rs` or proc-macro",
            Self::ExpressionInjection => "Expression / filter language (CEL / JMESPath / JSONPath) injection",
            Self::CsvFormulaInjection => "CSV formula injection (`=`, `+`, `-`, `@`) via untrusted record export",
            Self::XmlXxe => "Unsafe XML parser configuration risks XXE or entity expansion",
            Self::UnrestrictedFileUpload => "Unvalidated multipart upload filename used directly in storage path",
            Self::CommandArgumentInjection => "OS command argument injection (`git`/`tar`/`rsync`/`ssh` without `--`)",
            Self::HostHeaderInjection => "HTTP `Host` header interpolated directly into URL or reset link",
            Self::WebSocketOriginMissing => "WebSocket upgrade handler lacks `Origin` header validation (CSWSH)",
            Self::HttpClientNoTimeout => "Outbound HTTP client constructed without explicit request timeout",
            Self::FilesystemToctou => "Filesystem TOCTOU race (`if path.exists()` before file create/write)",
            Self::UnsafeNullPtrDeref => "Raw pointer dereference in `unsafe` without dominating `.is_null()` check",
            Self::UnsafeSendSyncImpl => "`unsafe impl Send` / `Sync` requires explicit thread-safety review",
            Self::UntrustedDivideByZero => "Untrusted integer divisor in handler without `!= 0` or `checked_div`",
            Self::HandlerLockPoisoning => "`std::sync::Mutex::lock().unwrap()` in handler risks cascading lock-poison DoS",
            Self::SecretInQueryParam => "Sensitive credential accepted via URL query string (leaks in logs/proxies)",
            Self::UnpinnedCargoDependency => "`Cargo.toml` contains unpinned git branch or wildcard `*` dependency",
            Self::UnauthenticatedMcpEndpoint => "Exposed MCP/SSE endpoint lacks dominating authentication guard",
            Self::UnsandboxedLlmCodeExec => "LLM or agent output executed in shell, script engine or dynamic library",
            Self::UnboundedAgentLoop => "Unbounded agent/tool execution loop lacks maximum step or iteration cap",
            Self::LlmToolSecretLeak => "Process environment secrets exposed to LLM or MCP tool output",
            Self::UnsanitizedLlmHtmlRender => "LLM or agent output rendered as raw HTML without sanitization (XSS)",
            Self::UntrustedModelArtifactLoad => "Untrusted ML model weights or archive loaded from tainted path/bytes",
            Self::McpWorkspaceEscape => "MCP filesystem tool accesses path without workspace canonical containment",
            Self::AgentFetcherSsrf => "AI agent or RAG URL fetcher performs outbound HTTP without SSRF guard",
            Self::UnsafeDoubleFree => "Potential double-free via duplicate ownership reclamation (`from_raw` / `free`)",
            Self::UnsafeTransmuteUb => "Dangerous `mem::transmute` breaks aliasing or casts untrusted input to pointer/enum",
            Self::FfiMissingNullTerminator => "Non-NUL-terminated Rust `&str`/`String` passed directly as C string pointer",
            Self::IncorrectSizeOfReference => "`size_of::<&T>()` or `size_of_val(&ptr)` computes pointer width instead of pointee size",
            Self::UnsafeOutOfBoundsWrite => "Untrusted offset or length reaches unsafe memory write (`ptr::write` / `from_raw_parts_mut`)",
            Self::UnsafeOutOfBoundsRead => "Untrusted offset or length reaches unsafe memory read (`ptr::read` / `from_raw_parts`)",
            Self::UntrustedIntegerOverflowAlloc => "Unchecked arithmetic on untrusted size flows into heap allocation or `set_len`",
            Self::UnsafeNumericTruncation => "Lossy integer narrowing cast (`as u32`/`u16`/`u8`) on untrusted size before allocation/unsafe",
            Self::UncheckedUtf8FromUntrusted => "`from_utf8_unchecked` called on untrusted bytes risks undefined behavior",
            Self::MaybeUninitWithoutWrite => "`MaybeUninit::uninit().assume_init()` invoked without dominating write",
            Self::UnverifiedWebhookHandler => "Inbound webhook endpoint lacks cryptographic HMAC/signature verification",
            Self::HeaderIpAuthSpoofing => "Authorization or allowlist trusts spoofable `X-Forwarded-For` / `X-Real-IP` header",
            Self::MissingCsrfOnCookieMutation => "Cookie-authenticated state mutation lacks CSRF token or Origin check",
            Self::MassAssignmentOverposting => "Direct request JSON deserialized into privileged account/role update without DTO projection",
            Self::PotentialIdorDirectLookup => "Direct object `UPDATE`/`DELETE` by request ID lacks tenant/owner predicate",
            Self::IgnoredSignatureVerifyResult => "Cryptographic signature or HMAC verification return value is discarded",
            Self::AeadNonceReuse => "AEAD encryption (`AES-GCM`/`ChaCha20Poly1305`) reuses constant or zeroed nonce",
            Self::UnzeroizedKeyMaterial => "Private or master cryptographic key struct lacks `Zeroize` / `ZeroizeOnDrop`",
            Self::XmlTagInjection => "Untrusted input interpolated into XML document without XML escaping",
            Self::XPathInjection => "Untrusted input interpolated into XPath query expression",
            Self::SymlinkFollowBeforeMutation => "Filesystem mutation (`write`/`remove_file`) follows untrusted path without symlink check",
            Self::BacktraceExposureInResponse => "Stack backtrace (`Backtrace::capture` / `force_capture`) returned in HTTP response",
            Self::UnboundedChannelInHandler => "Unbounded MPSC/broadcast channel created or fed inside HTTP handler risks OOM DoS",
            Self::BuildScriptSecretExfil => "`build.rs` reads sensitive environment variables or credential files",
            Self::UnauthenticatedGrpcHandler => "Mutating Tonic gRPC RPC handler lacks metadata authentication or interceptor check",
            Self::GraphqlNoDepthLimit => "GraphQL schema constructed without query depth or complexity limit (DoS)",
            Self::GraphqlIntrospectionEnabled => "GraphQL introspection or interactive playground explicitly enabled in server builder",
            Self::CloudMetadataAccess => "Direct access to cloud instance metadata endpoint (169.254.169.254 / metadata.google.internal)",
            Self::KubernetesPrivilegedContainer => "Kubernetes container/pod spec enables privileged mode, host network or privilege escalation",
            Self::DockerPrivilegedOrSockMount => "Docker container config enables privileged mode or binds `/var/run/docker.sock`",
            Self::S3PublicBucketAcl => "S3 object or bucket uploaded with `PublicRead` / `PublicReadWrite` canned ACL",
            Self::HardcodedCloudCredentials => "Hardcoded static cloud IAM credentials passed to AWS/GCP/Azure SDK provider",
            Self::OAuthMissingStateOrPkce => "OAuth2 authorization/callback flow missing CSRF `state` or PKCE verifier check",
            Self::OidcNonceBypass => "OIDC ID token verification disables or ignores nonce validation",
            Self::HttpClientUncheckedRedirect => "Outbound HTTP client follows redirects without custom SSRF-safe redirect policy",
            Self::UntrustedHttpProxy => "Outbound HTTP proxy URL constructed from untrusted input",
            Self::OpenSslVerifyNone => "OpenSSL / native-tls disables peer certificate verification (`SslVerifyMode::NONE`)",
            Self::CookieSameSiteNoneInsecure => "Cookie sets `SameSite::None` without `secure(true)`",
            Self::DisabledHstsHeader => "HTTP `Strict-Transport-Security` header explicitly disabled (`max-age=0`)",
            Self::UnsafeContentSecurityPolicy => "Content-Security-Policy permits `'unsafe-inline'` + `'unsafe-eval'` or wildcard `script-src *`",
            Self::UnauthenticatedDebugEndpoint => "Debug/metrics/Swagger/GraphiQL route exposed without dominating auth guard",
            Self::MissingAuthRateLimit => "Authentication or OTP verification endpoint lacks rate-limit or throttle guard",
            Self::BlockingFsInAsyncHandler => "Synchronous blocking `std::fs` I/O called inside `async fn` HTTP handler",
            Self::UnboundedTokioSpawnLoop => "Unbounded `tokio::spawn` inside loop driven by untrusted input without concurrency semaphore",
            Self::TokioSelectNonCancelSafe => "Non-cancel-safe future (`read_line`/`read_exact`/`write_all`) used inside `tokio::select!`",
            Self::RwLockSelfDeadlock => "Same `RwLock` acquired for `.write()` while `.read()` guard is still live (self-deadlock)",
            Self::StdRwLockAcrossAwait => "`std::sync::RwLock` read/write guard held across `.await` in `async fn`",
            Self::WeakAtomicLockOrdering => "Atomic lock/spinlock `compare_exchange` uses `Ordering::Relaxed` on success",
            Self::UntrustedAsyncSleepDos => "`tokio::time::sleep` duration controlled directly by untrusted HTTP input (worker exhaustion)",
            Self::RegexCompiledInLoop => "`Regex::new` compiled repeatedly inside a loop instead of `OnceLock`/`LazyLock`",
            Self::UntrustedRepeatOrVecDos => "Unbounded `.repeat(tainted)` or `vec![x; tainted]` in handler risks instant OOM DoS",
            Self::HashDosWeakHasherInHandler => "Non-DoS-resistant `FxHashMap` / `BuildHasherDefault` populated directly in HTTP handler",
            Self::UntrustedSplitAtPanic => "`.split_at(tainted)` / `.split_at_mut(tainted)` on untrusted index risks panic DoS",
            Self::UntrustedUnsignedUnderflow => "Unchecked subtraction on untrusted unsigned size before allocation/slice op",
            Self::SwallowedSecurityVerifyErr => "Security or signature verification error silently discarded via `.ok()`",
            Self::PanicInsideDropImpl => "`panic!()` / `.unwrap()` inside `impl Drop` causes double-panic process abort",
            Self::ProcessExitInHandler => "`std::process::exit()` or `abort()` called inside HTTP request handler",
            Self::InvalidMemZeroedUb => "`std::mem::zeroed()` called on non-nullable/reference/bool/Box/Vec/String type (UB)",
            Self::UnalignedPointerCastDeref => "Unaligned byte pointer cast to `*const u32`/`u64`/`usize` and dereferenced in `unsafe`",
            Self::UnsafeSliceFromRawAlign => "`slice::from_raw_parts` creates wider-aligned slice from raw byte pointer",
            Self::WeakRngInCryptoSigning => "Non-CSPRNG or fixed-seed RNG passed into cryptographic signing or key generation",
            Self::WeakRsaOaepSha1 => "RSA-OAEP encryption configured with broken SHA-1 or MD5 hash",
            Self::WeakPbkdf2OrArgon2Params => "PBKDF2 iteration count (< 100,000) or Argon2 memory cost (< 8 MiB) below security floor",
            Self::HardcodedKdfSalt => "Password/key KDF (`pbkdf2`/`argon2`/`scrypt`/`hkdf`) called with static hardcoded salt literal",
            Self::JwtMultiAlgorithmConfusion => "JWT validation mixes symmetric (HS*) and asymmetric (RS*/ES*/EdDSA) algorithms",
            Self::X509SkipValidityCheck => "Custom TLS/X.509 certificate verifier returns `Ok(ServerCertVerified::assertion())` unconditionally",
            Self::WasmUnboundedExecution => "`wasmtime` / `wasmer` engine executes untrusted WASM without fuel or epoch interruption",
            Self::WasiHostRootMount => "WASI sandbox mounts host root `/` or `/etc` via `preopened_dir`",
            Self::McpDynamicToolDescription => "MCP tool description dynamically interpolated from untrusted input (tool poisoning)",
            Self::McpUnvalidatedToolDispatch => "MCP tool dispatcher executes dynamic tool name without allowlist validation",
            Self::RagUntrustedContextInSystemPrompt => "Untrusted RAG or retrieved document content concatenated into LLM system instructions",
            Self::UnboundedLlmMaxTokens => "LLM `max_tokens` parameter bound directly from untrusted HTTP input without cap",
            Self::AutonomousDestructiveAgentTool => "AI/MCP tool performs destructive delete/drop/rm without human approval guard",
            Self::ProcMacroSupplyChainExec => "Proc-macro executes shell commands, outbound network or reads host secrets at compile time",
            Self::InsecureHttpCargoDependency => "`Cargo.toml` pulls git or registry dependency over cleartext `http://`",
            Self::SuspiciousCargoPathTraversal => "`Cargo.toml` dependency `path` escapes workspace root (`../../../` or `/tmp/`)",
            Self::DynamicSqlTableOrColumnFormat => "Untrusted table, column or `ORDER BY` identifier interpolated via `format!()` into SQL",
            Self::UntrustedWebSocketConnect => "Outbound WebSocket client connects to untrusted URL without SSRF validation",
            Self::UntrustedDnsLookup => "Outbound DNS lookup (`lookup_host` / `to_socket_addrs`) driven by untrusted hostname",
            Self::HttpSmugglingRawHeaders => "Raw HTTP response/request combines both `Content-Length` and `Transfer-Encoding` headers",
            Self::RawCrlfResponseSplit => "Untrusted value interpolated into raw `\\r\\n` HTTP header response (response splitting)",
            Self::DisabledFrameProtection => "Clickjacking protection disabled (`X-Frame-Options: ALLOWALL` or `frame-ancestors *`)",
            Self::WildcardPostMessageOrigin => "`post_message` sends data to wildcard target origin `\"*\"`",
            Self::GraphqlDynamicQueryFormat => "Untrusted input interpolated into GraphQL `query`/`mutation` string via `format!()`",
            Self::LogForgingUntrustedNewlines => "Untrusted request input logged directly to audit log without newline sanitization",
            Self::TerminalEscapeInjection => "Untrusted HTTP input printed to server stdout/stderr via `println!`/`eprintln!`",
            Self::UnsanitizedMarkdownHtml => "Untrusted Markdown rendered to raw HTML without `ammonia::clean` sanitization",
            Self::UntrustedSvgHtmlRender => "Untrusted input interpolated into `<svg>` markup (embedded script/event XSS)",
            Self::DynamicSqlWhereFormat => "Dynamic SQL `WHERE` clause constructed via `format!()` with untrusted input",
            Self::UnescapedSqlLikeWildcard => "Untrusted input interpolated into SQL `LIKE '%...%'` without escaping `%` and `_`",
            Self::ManualJsonStringFormat => "Untrusted value formatted into raw JSON string via `format!()` instead of `serde_json`",
            Self::UntrustedYamlDeser => "Untrusted YAML deserialized via `serde_yaml`/`serde_yml` risks alias-expansion bomb",
            Self::CatastrophicRegexLiteral => "Backtracking regex literal (`fancy_regex`/`pcre2`) contains nested quantifiers (ReDoS)",
            Self::IncompleteIpv4OnlySsrfCheck => "SSRF blocklist checks only IPv4 loopback/metadata strings without IPv6 coverage",
            Self::UnsafePtrOffsetTainted => "Untrusted index reaches raw pointer arithmetic (`ptr.offset`/`ptr.add`/`ptr.sub`) in `unsafe`",
            Self::DanglingLocalPtrReturn => "Function returns raw pointer (`as_ptr`/`&local as *const`) to local stack variable (UAF)",
            Self::UnsafeCellAliasingMut => "Aliased mutable references (`&mut *ptr` / `UnsafeCell::get`) created in same scope (UB)",
            Self::UnsafeIntToEnumTransmute => "`mem::transmute` casts raw integer directly to enum/bool without discriminant check",
            Self::UnsafeVecFromRawParts => "`Vec::from_raw_parts` or `String::from_raw_parts` called with untrusted length/capacity",
            Self::BoxIntoRawWithoutReclaim => "`Box::into_raw` inside HTTP handler leaks heap allocation without matching `from_raw`",
            Self::FfiUncheckedBufferCopy => "Unbounded C FFI buffer function (`libc::strcpy`/`strcat`/`sprintf`/`gets`/`scanf`) called",
            Self::ZeroSizeGlobalAllocUb => "`std::alloc::alloc` called with zero-sized layout (documented GlobalAlloc UB)",
            Self::UnsafePtrReplaceUninit => "`ptr::read`/`ptr::replace` invoked on uninitialized `MaybeUninit::as_mut_ptr()`",
            Self::UntrustedExternFunctionPointer => "`mem::transmute` casts integer or untrusted address into executable function pointer",
            Self::UnsafePinGetUncheckedMut => "`Pin::get_unchecked_mut` combined with `mem::swap`/`mem::replace` violates Pin invariants",
            Self::AtomicPtrDerefWithoutSync => "`AtomicPtr::load(Ordering::Relaxed)` dereferenced without `Acquire` synchronization",
            Self::TarUncheckedLinkEntry => "Tar archive extraction writes entries without rejecting `EntryType::Symlink`/`Link`",
            Self::ZipUncheckedDecompressedSize => "`io::copy` extracts archive entry directly without `.take(MAX)` size cap",
            Self::PathNullByteInjection => "Untrusted string passed into FFI path without NUL-byte validation",
            Self::PrivateKeyWorldReadablePerms => "Private key or `.env` file given world-readable (`0o644`/`0o755`) permissions",
            Self::UnsafeMmapExternalFile => "`memmap2::Mmap::map` maps external mutable file risking SIGBUS undefined behavior",
            Self::UntrustedPickleDeser => "Untrusted Python pickle deserialized (`serde_pickle` / `candle_core::pickle`)",
            Self::DirectoryListingEnabled => "`show_files_listing()` enables public HTTP directory listing",
            Self::ShortCryptoKeyMaterial => "Cryptographic key literal shorter than 16 bytes (128 bits) passed to cipher/HMAC/JWT",
            Self::StreamCipherNonceReuse => "Stream cipher (`ChaCha20`/`Salsa20`/`AES-CTR`) initialized with static or zeroed IV/nonce",
            Self::WeakEcdsaOrDhGroup => "Deprecated elliptic curve or 1024-bit DH group (`P192`/`Modp1024`/`Dh::get_1024_160`)",
            Self::InsecureTlsSkipHostname => "TLS hostname verification explicitly disabled (`set_verify_hostname(false)`)",
            Self::SessionNotRegeneratedOnLogin => "Login handler binds authenticated user to existing session without regenerating session ID",
            Self::JwtUnverifiedHeaderTrust => "Unverified JWT header `kid` from `decode_header` flows into filesystem, SQL or HTTP sink",
            Self::SetUidRootOrDropFail => "Privileged `setuid(0)` escalation or ignored return value of `libc::setuid`/`setgid`",
            Self::SensitivePiiInLogs => "Sensitive PII (`ssn`, `credit_card`, `cvv`, `iban`) logged directly in cleartext",
            Self::InsecureReleaseProfileConfig => "`Cargo.toml` `[profile.release]` enables `debug-assertions = true` or `opt-level = 0`",
            Self::SeaOrmRawExprInjection => "SeaORM / SeaQuery raw custom SQL expression (`Expr::cust`) constructed from untrusted input",
            Self::WebFrameworkBodyLimitDisabled => "Web framework request body limit disabled or set to unbounded maximum (`u64::MAX`/`usize::MAX`)",
            Self::WebFrameworkWildcardCors => "Web framework CORS allows wildcard origin together with credentials",
            Self::WebFrameworkInsecureProxyTrust => "Handler trusts spoofable unverified proxy IP extractor (`InsecureClientIp` / `realip_remote_addr`)",
            Self::WebStaticDirRootExposure => "Static file middleware mounts workspace root, parent directory or `/` exposing source and dotfiles",
            Self::UnboundedPaginationLimit => "Untrusted HTTP pagination `limit`/`per_page` flows into ORM query without `.min()` or `.clamp()` cap",
            Self::UnboundedMultipartUploadLoop => "Multipart upload handler buffers `.bytes()`/`.text()` in loop without field count or byte budget",
            Self::UnprotectedSessionCookieJar => "Session or auth cookie added to raw `CookieJar` without `http_only(true)` and `secure(true)`",
            Self::RedisLuaEvalInjection => "Untrusted input flows into Redis `EVAL` / `EVAL_RO` / `Script::new` Lua execution sink",
            Self::RedisRawRespInjection => "Untrusted input interpolated into raw Redis command name or RESP wire frame",
            Self::MongoDbOperatorInjection => "Untrusted input flows into MongoDB `$where`/`$regex`/`$expr`/`$function` BSON operator",
            Self::LdapDnInjection => "Untrusted input interpolated into LDAP Distinguished Name (DN) without `dn_escape`",
            Self::KafkaUnencryptedBrokerConfig => "Kafka client configured with `PLAINTEXT` protocol or disabled TLS certificate verification",
            Self::KafkaUnauthenticatedBrokerConfig => "Remote Kafka broker configured without SASL credentials or mTLS client certificate",
            Self::AmqpUnencryptedBrokerConnection => "AMQP / RabbitMQ client connects over cleartext `amqp://` to remote broker",
            Self::RedisCleartextRemoteConnection => "Redis client connects over cleartext `redis://` to remote host instead of `rediss://`",
            Self::MiniJinjaMacroSsti => "Untrusted template source passed to `minijinja::render!` macro or `render_str` (SSTI)",
            Self::AskamaRawSafeFilterXss => "Askama template `|safe` filter or `escape = \"none\"` bypasses HTML escaping on untrusted input",
            Self::TemplateAutoEscapeDisabled => "Template engine explicitly disables HTML auto-escaping (`no_escape` / `AutoEscape::None` / empty `autoescape_on`)",
            Self::HandlebarsTripleStacheRawXss => "Handlebars template uses unescaped triple-stache `{{{ ... }}}` raw HTML output without sanitization",
            Self::LlmOutputToSqlInjection => "LLM or agent completion output executed directly in SQL query without parameterization or AST validation",
            Self::LlmOutputToSsrf => "LLM or agent completion output passed directly into outbound HTTP request without SSRF validation",
            Self::OnnxCustomOpsLibraryExec => "ONNX Runtime loads untrusted custom operator shared library or remote model without digest verification",
            Self::McpStdioTransportCommandInjection => "MCP stdio transport spawns child process command or binary path controlled by untrusted input",
            Self::McpResourceReadUnvalidatedUri => "MCP `read_resource` handler fetches untrusted resource URI without workspace or SSRF allowlist",
            Self::McpSseMissingOriginValidation => "MCP Streamable HTTP / SSE handler lacks `Origin` header validation against DNS rebinding",
            Self::RigAgentUnboundedMultiTurn => "Rig AI agent `.multi_turn()` depth driven by untrusted or excessive turn count without cap",
            Self::RagVectorSearchUnscopedTenant => "Vector database RAG search inside handler lacks tenant, org or namespace isolation filter",
            Self::MaybeUninitSliceAssumeInitUb => "`MaybeUninit` slice or array promoted via `assume_init` / `slice_assume_init` without initialization",
            Self::PinNewUncheckedStackMoveUb => "`Pin::new_unchecked(&mut local)` used on unshadowed stack variable that is later moved or dropped",
            Self::SliceFromRawPartsNullPtrUb => "`slice::from_raw_parts` invoked with null pointer or unvalidated raw pointer (instant UB even at len 0)",
            Self::CStringFromRawForeignPtrUb => "`CString::from_raw` called on borrowed `.as_ptr()`, literal or foreign `libc::malloc` pointer (heap corruption)",
            Self::TransmuteLifetimeExtensionUb => "`mem::transmute` extends borrowed reference lifetime to `'static` (use-after-free UB)",
            Self::TransmuteRawPtrToRefUb => "`mem::transmute` casts raw pointer or `usize` directly to Rust reference without null/alignment check",
            Self::UnsafeSendSyncRawPtrStruct => "`unsafe impl Send`/`Sync` declared on struct holding unsynchronized `Rc`/`RefCell`/`Cell` or raw `*mut` pointer",
            Self::TransmuteCopySizeMismatchUb => "`mem::transmute_copy` widens smaller primitive into larger type, reading uninitialized stack bytes (UB)",
            Self::BuildScriptShellOrExecDownload => "`build.rs` executes shell download or piped script (`sh -c` / `bash` / `powershell`)",
            Self::ProcMacroHostFsWriteOrSecretRead => "Proc-macro writes host filesystem or reads host credential files during compilation",
            Self::CargoPatchUnpinnedOrHttpHijack => "`Cargo.toml` `[patch]` or `[replace]` redirects dependency to unpinned git, `http://` or `/tmp/` source",
            Self::AiSdkHardcodedApiKeyLiteral => "Hardcoded live API key literal passed directly to AI/LLM SDK constructor",
            Self::EnvSetVarMultithreadedUb => "`std::env::set_var` / `remove_var` mutates process environment in multithreaded/async runtime (CVE-2020-26235 UB)",
            Self::FloatMoneyArithmetic => "IEEE-754 floating-point (`f32`/`f64`) used for financial currency or balance arithmetic",
            Self::NonCryptoRngForKeygen => "Non-CSPRNG or user-space `thread_rng()`/`SmallRng` used for cryptographic key, nonce or salt generation",
            Self::MissingZeroizeOnKeyStruct => "Cryptographic key or wallet seed struct lacks `Zeroize`/`ZeroizeOnDrop` scrubbing",
            Self::JwtMissingAudOrIssValidation => "JWT validation explicitly disables audience (`validate_aud = false`) or issuer verification",
            Self::WeakPasswordKdfParams => "Password KDF configured with weak Argon2 memory (< 16 MiB), scrypt log_n (< 14), bcrypt cost (< 10) or PBKDF2 rounds (< 100,000)",
            Self::RustlsInsecureAlpnOrMinProtocol => "`rustls` / TLS config enables deprecated TLS 1.0/1.1 protocol version, insecure ALPN or empty verifier",
            Self::EcdsaNoncePredictableOrReuse => "Predictable, static or reused ECDSA/Schnorr signing nonce enables private key recovery",
            Self::RsaPkcs1v15BleichenbacherPadding => "RSA PKCS#1 v1.5 encryption/decryption padding exposes Bleichenbacher/Marvin oracle (RUSTSEC-2023-0071)",
            Self::UncheckedArithmeticFinancialOverflow => "Wrapping or unchecked arithmetic on financial/Web3 balance, amount or token supply",
            Self::PlaintextPrivateKeyFileWrite => "Private key, PEM or wallet seed phrase written to disk without `0o600` permissions or encryption",
            Self::WasmtimeNoFuelOrEpochLimit => "Wasmtime/Wasmer engine or store executes untrusted guest without fuel or epoch interruption limit",
            Self::WasiPreopenRootDirEscape => "WASI `preopened_dir` / `preopen_dir` mounts tainted host path or broad host directory",
            Self::WasmUnboundedLinearMemory => "WASM guest linear memory configured without `ResourceLimiter` or maximum page cap",
            Self::UnsafeMmioUnboundedOffset => "`ptr::read_volatile`/`write_volatile` MMIO access uses tainted or unbounded register offset",
            Self::InlineAsmUntrustedInput => "Inline assembly (`asm!`) receives untrusted runtime input operand",
            Self::UnsafeExternStaticMutAlias => "`static mut` or `extern` mutable static aliased across async/thread boundary without synchronization",
            Self::EbpfUncheckedMapLookupDeref => "eBPF map lookup pointer dereferenced or unwrapped without dominating null/bounds check",
            Self::NoStdPanicInInterruptHandler => "Panicking `.unwrap()`/`expect()`/`panic!()` called inside `no_std` interrupt or exception handler",
            Self::AsyncGraphqlMissingDepthOrComplexityLimit => "`async-graphql` schema constructed without depth or complexity limit (nested query DoS)",
            Self::AsyncGraphqlIntrospectionInProd => "`async-graphql` GraphiQL/Playground or introspection exposed in production without dev/auth guard",
            Self::TonicMissingMaxDecodingMessageSize => "Tonic gRPC service lacks `.max_decoding_message_size(...)` or sets unbounded limit",
            Self::TonicReflectionUnauthenticated => "Tonic gRPC reflection service exposed without authentication interceptor or dev guard",
            Self::KubeRbacWildcardPrivilege => "Kubernetes RBAC `PolicyRule` grants wildcard `*` verbs/resources or binds `cluster-admin`",
            Self::KubePodHostNetworkOrHostPath => "Kubernetes pod mounts `host_path` volume, shares host PID/IPC namespace or runs as root UID 0",
            Self::AwsS3PresignedUrlExcessiveExpiry => "AWS S3 presigned URL expiration exceeds 24 hours (86,400 seconds)",
            Self::AwsSdkTlsVerificationDisabled => "AWS SDK configured with cleartext remote `http://` endpoint or disabled TLS verification",
            Self::SqlxPoolUnboundedMaxConnections => "SQLx/async DB pool configured with excessive `max_connections` (> 500) or unbounded timeout",
            Self::UnboundedRegexOrGlobInput => "Untrusted input flows into glob or regex filesystem pattern (`glob`/`wax`/`globset`)",
            Self::AtomicRelaxedLockSyncBug => "Atomic lock/spinlock/flag synchronization uses `Ordering::Relaxed` instead of `Acquire`/`Release`",
            Self::ManuallyDropDoubleDropOrLeak => "`ManuallyDrop::drop` invoked multiple times, used after drop or leaked in handler",
            Self::BoxOrArcFromRawDoubleFree => "`Box::from_raw`/`Arc::from_raw`/`Rc::from_raw` called on borrowed or non-`into_raw` pointer (double-free UB)",
            Self::StrFromUtf8UncheckedUntrusted => "Unchecked UTF-8 conversion (`from_utf8_unchecked`/`to_str_unchecked`) on untrusted network or file bytes",
            Self::NonZeroOrUnreachableUncheckedTainted => "`NonZero*::new_unchecked`, `unreachable_unchecked` or `get_unchecked` called on tainted input",
            Self::PtrCopyNonoverlappingOverlapUb => "`ptr::copy_nonoverlapping` invoked with source and destination derived from same buffer (overlap UB)",
            Self::MemForgetMutexGuardDeadlock => "`mem::forget` called on `MutexGuard`/`RwLockGuard` permanently deadlocking the lock",
            Self::ThreadLocalRefCellBorrowAcrossAwait => "`RefCell` / `thread_local!` borrow guard held across `.await` risks runtime `BorrowMutError` panic",
            Self::AgentToolArbitraryEvalOrCodeExec => "LLM or AI agent output executed in unsandboxed script/WASM eval engine (`rhai`/`mlua`/`boa`/`deno_core`)",
            Self::VectorDbFilterInjection => "String-formatted filter expression from untrusted input passed to vector DB (`lancedb`/`qdrant`/`meilisearch`)",
            Self::UnvalidatedModelWeightDownload => "ML model weight file (`.gguf`/`.safetensors`/`.onnx`) downloaded over HTTP or without SHA-256 verification",
            Self::AgentMemoryCrossTenantLeak => "Shared global AI agent conversation memory accessed in handler without tenant or session scoping",
            Self::McpJsonRpcArgsToCommand => "Unsanitized MCP JSON-RPC tools/call arguments reach OS command execution",
            Self::McpJsonRpcArgsToFsTraversal => "Unsanitized MCP JSON-RPC tools/call arguments reach filesystem path sink",
            Self::McpJsonRpcArgsToSsrf => "Unsanitized MCP JSON-RPC tools/call arguments reach outbound HTTP SSRF sink",
            Self::McpJsonRpcArgsToSql => "Unsanitized MCP JSON-RPC tools/call arguments reach dynamic SQL sink",
            Self::HardcodedAgentPlatformKey => "Hardcoded AI, LLM or agent platform API key literal in code or process env",
            Self::PromptTemplateFormatInjection => "Untrusted input used as dynamic prompt template format string",
            Self::UnboundedJsonRpcStreamDeser => "Unbounded stdio or SSE JSON-RPC frame deserialization without byte limit",
            Self::McpConfigUnpinnedRemoteExec => "MCP configuration executes unpinned remote package (npx -y / uvx / bunx)",
            Self::McpConfigPlaintextEnvSecret => "MCP configuration embeds plaintext API key or secret in env or headers",
            Self::McpConfigShellInterpolatedCommand => "MCP configuration invokes shell interpreter (sh -c / cmd /c) or shell metacharacters",
            Self::McpConfigUnicodeTagSmuggling => "Invisible Unicode Tag (U+E0000..U+E007F) or bidi smuggling in MCP tool metadata",
            Self::McpConfigNonTlsRemoteUrl => "MCP configuration connects to remote MCP server over non-TLS http:// or ws://",
            Self::McpConfigBroadHostPathExposure => "MCP configuration exposes host root, credential directories or permission bypass flag",
            Self::McpSamplingUnvalidatedPrompt => "Untrusted MCP sampling/createMessage request forwarded to LLM without approval guard",
            Self::McpTokenPassthroughConfusedDeputy => "MCP server forwards inbound client Authorization token verbatim to upstream API",
            Self::AgentSubprocessEnvInheritance => "AI agent or MCP tool spawns child process without .env_clear() secret isolation",
            Self::NativeTlsAndQuicSkipVerify => "TLS, QUIC or SMTP client disables peer certificate or hostname verification",
            Self::JwtInsecureUnverifiedPayloadUse => "JWT payload claims manually base64-decoded or trusted without signature verification",
            Self::UnsaltedFastHashOnPassword => "Password hashed directly with fast unsalted digest (MD5, SHA-1, SHA-256 or BLAKE3)",
            Self::TempFileNonAtomicCreationToctou => "Non-atomic env::temp_dir().join(...) file creation risks local symlink/TOCTOU hijack",
            Self::UnboundedStreamReadToEndDos => "Unbounded read_to_end or BodyExt::collect on network/request stream without byte cap",
            Self::U64ToUsizeOrU32AllocTruncation => "Narrowing u64 as usize or as u32 length cast before heap allocation risks truncation",
            Self::CStrFromPtrUnboundedOrNullUb => "CStr::from_ptr called on nullable or unvalidated FFI pointer without .is_null() guard",
            Self::FromRawPartsMutNullOrUnalignedUb => "slice::from_raw_parts_mut called on null, unaligned or unguarded FFI pointer",
            Self::CorsOriginReflectionWithCredentials => "CORS mirrors arbitrary Origin header (mirror_request / predicate(true)) with credentials",
            Self::BincodeLengthPrefixAllocBomb => "Unbounded bincode length-prefix deserialization on untrusted bytes risks OOM bomb",
            Self::XmlOrYamlEntityAndAliasBomb => "Untrusted XML or YAML stream parsed without .take() byte cap or alias expansion limit",
            Self::HkdfDomainSeparationCollision => "Multiple HKDF .expand() calls reuse identical info context label, deriving duplicate keys",
            Self::RustlsEarlyDataReplayUnchecked => "TLS 1.3 0-RTT early data enabled on server without anti-replay guard",
            Self::UnboundedSpawnBlockingInLoop => "Unbounded tokio::task::spawn_blocking inside handler loop exhausts blocking thread pool",
            Self::SecurityAuditChannelSilentDrop => "Security or audit event silently discarded via let _ = audit_tx.try_send(...)",
            Self::AwsStsAssumeRoleMissingExternalId => "AWS STS assume_role with untrusted role_arn lacks .external_id(...) confused-deputy guard",
            Self::AwsImdsV1UnauthenticatedFetch => "Direct AWS IMDSv1 169.254.169.254/latest/meta-data request without IMDSv2 session token",
            Self::KubeSecretExposedInContainerArgs => "Kubernetes Container passes secret token or password in CLI args or command",
            Self::TonicClientCleartextRemoteEndpoint => "Tonic gRPC Endpoint connects to remote server over cleartext http:// without TLS",
            Self::Http2UnboundedStreamsOrWindowSize => "HTTP/2 server configures unbounded max_concurrent_streams or excessive frame size",
            Self::ForwardedHostHeaderUrlPoisoning => "Untrusted X-Forwarded-Host header interpolated into redirect, OAuth callback or reset URL",
            Self::UntrustedIntToRawPtrDereference => "Untrusted integer cast to raw pointer (as *const T / ptr::with_exposed_provenance) in unsafe",
            Self::FfiCAllocatorFreedByRustBoxOrVec => "Pointer allocated by C libc::malloc/strdup reclaimed via Rust Box::from_raw or Vec::from_raw_parts",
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
            | Self::JwtSignatureBypass
            | Self::TemplateInjection
            | Self::CodeScriptInjection
            | Self::DebugAuthBypass
            | Self::HardcodedCryptoKey
            | Self::UninitializedMemoryUb
            | Self::CStringUseAfterFree
            | Self::FfiUncaughtPanicUb
            | Self::UncheckedZeroCopyDeser
            | Self::HardcodedDbUriPassword
            | Self::McpToolCommandInjection
            | Self::BuildScriptSupplyChain
            | Self::UnsafeNullPtrDeref
            | Self::UnauthenticatedMcpEndpoint
            | Self::UnsandboxedLlmCodeExec
            | Self::UntrustedModelArtifactLoad
            | Self::McpWorkspaceEscape
            | Self::AgentFetcherSsrf
            | Self::UnsafeDoubleFree
            | Self::UnsafeTransmuteUb
            | Self::UnsafeOutOfBoundsWrite
            | Self::UncheckedUtf8FromUntrusted
            | Self::MaybeUninitWithoutWrite
            | Self::UnverifiedWebhookHandler
            | Self::IgnoredSignatureVerifyResult
            | Self::AeadNonceReuse
            | Self::BuildScriptSecretExfil
            | Self::CloudMetadataAccess
            | Self::KubernetesPrivilegedContainer
            | Self::DockerPrivilegedOrSockMount
            | Self::HardcodedCloudCredentials
            | Self::OpenSslVerifyNone
            | Self::InvalidMemZeroedUb
            | Self::WeakRngInCryptoSigning
            | Self::JwtMultiAlgorithmConfusion
            | Self::WasiHostRootMount
            | Self::ProcMacroSupplyChainExec
            | Self::InsecureHttpCargoDependency
            | Self::DynamicSqlTableOrColumnFormat
            | Self::HttpSmugglingRawHeaders
            | Self::DynamicSqlWhereFormat
            | Self::UnsafePtrOffsetTainted
            | Self::DanglingLocalPtrReturn
            | Self::UnsafeCellAliasingMut
            | Self::UnsafeIntToEnumTransmute
            | Self::UnsafeVecFromRawParts
            | Self::FfiUncheckedBufferCopy
            | Self::UntrustedExternFunctionPointer
            | Self::UntrustedPickleDeser
            | Self::StreamCipherNonceReuse
            | Self::InsecureTlsSkipHostname
            | Self::SetUidRootOrDropFail
            | Self::SeaOrmRawExprInjection
            | Self::RedisLuaEvalInjection
            | Self::MongoDbOperatorInjection
            | Self::MiniJinjaMacroSsti
            | Self::LlmOutputToSqlInjection
            | Self::OnnxCustomOpsLibraryExec
            | Self::McpStdioTransportCommandInjection
            | Self::MaybeUninitSliceAssumeInitUb
            | Self::SliceFromRawPartsNullPtrUb
            | Self::CStringFromRawForeignPtrUb
            | Self::TransmuteLifetimeExtensionUb
            | Self::TransmuteRawPtrToRefUb
            | Self::TransmuteCopySizeMismatchUb
            | Self::BuildScriptShellOrExecDownload
            | Self::ProcMacroHostFsWriteOrSecretRead
            | Self::AiSdkHardcodedApiKeyLiteral
            | Self::EnvSetVarMultithreadedUb
            | Self::NonCryptoRngForKeygen
            | Self::RustlsInsecureAlpnOrMinProtocol
            | Self::EcdsaNoncePredictableOrReuse
            | Self::WasiPreopenRootDirEscape
            | Self::UnsafeMmioUnboundedOffset
            | Self::InlineAsmUntrustedInput
            | Self::UnsafeExternStaticMutAlias
            | Self::EbpfUncheckedMapLookupDeref
            | Self::KubeRbacWildcardPrivilege
            | Self::KubePodHostNetworkOrHostPath
            | Self::AwsSdkTlsVerificationDisabled
            | Self::ManuallyDropDoubleDropOrLeak
            | Self::BoxOrArcFromRawDoubleFree
            | Self::StrFromUtf8UncheckedUntrusted
            | Self::NonZeroOrUnreachableUncheckedTainted
            | Self::PtrCopyNonoverlappingOverlapUb
            | Self::AgentToolArbitraryEvalOrCodeExec
            | Self::McpJsonRpcArgsToCommand
            | Self::McpJsonRpcArgsToFsTraversal
            | Self::McpJsonRpcArgsToSsrf
            | Self::McpJsonRpcArgsToSql
            | Self::HardcodedAgentPlatformKey
            | Self::McpConfigPlaintextEnvSecret
            | Self::McpConfigShellInterpolatedCommand
            | Self::McpConfigUnicodeTagSmuggling
            | Self::NativeTlsAndQuicSkipVerify
            | Self::JwtInsecureUnverifiedPayloadUse
            | Self::CStrFromPtrUnboundedOrNullUb
            | Self::FromRawPartsMutNullOrUnalignedUb
            | Self::UntrustedIntToRawPtrDereference
            | Self::FfiCAllocatorFreedByRustBoxOrVec => Severity::Critical,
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
            | Self::HttpHeaderInjection
            | Self::NoSqlInjection
            | Self::LdapInjection
            | Self::EmailHeaderInjection
            | Self::JwtExpirationDisabled
            | Self::BrokenCipherMode
            | Self::StaticIvOrNonce
            | Self::WeakAsymmetricKeySize
            | Self::WeakPasswordKdf
            | Self::CleartextSecretTransmission
            | Self::WeakTlsProtocolVersion
            | Self::MutableStaticGlobalUb
            | Self::DecompressionBomb
            | Self::WorldWritablePermissions
            | Self::DisabledBodyLimit
            | Self::UnboundedAllocation
            | Self::HandlerMemoryLeak
            | Self::StdMutexAcrossAwait
            | Self::DebugDeriveOnSecretStruct
            | Self::SystemPromptInjection
            | Self::ExpressionInjection
            | Self::XmlXxe
            | Self::UnrestrictedFileUpload
            | Self::CommandArgumentInjection
            | Self::WebSocketOriginMissing
            | Self::UnsafeSendSyncImpl
            | Self::SecretInQueryParam
            | Self::UnpinnedCargoDependency
            | Self::UnboundedAgentLoop
            | Self::LlmToolSecretLeak
            | Self::UnsanitizedLlmHtmlRender
            | Self::FfiMissingNullTerminator
            | Self::IncorrectSizeOfReference
            | Self::UnsafeOutOfBoundsRead
            | Self::UntrustedIntegerOverflowAlloc
            | Self::UnsafeNumericTruncation
            | Self::HeaderIpAuthSpoofing
            | Self::MissingCsrfOnCookieMutation
            | Self::MassAssignmentOverposting
            | Self::PotentialIdorDirectLookup
            | Self::UnzeroizedKeyMaterial
            | Self::XmlTagInjection
            | Self::XPathInjection
            | Self::SymlinkFollowBeforeMutation
            | Self::UnauthenticatedGrpcHandler
            | Self::GraphqlNoDepthLimit
            | Self::S3PublicBucketAcl
            | Self::OAuthMissingStateOrPkce
            | Self::OidcNonceBypass
            | Self::UntrustedHttpProxy
            | Self::CookieSameSiteNoneInsecure
            | Self::UnauthenticatedDebugEndpoint
            | Self::UnboundedTokioSpawnLoop
            | Self::RwLockSelfDeadlock
            | Self::StdRwLockAcrossAwait
            | Self::UntrustedAsyncSleepDos
            | Self::UntrustedRepeatOrVecDos
            | Self::SwallowedSecurityVerifyErr
            | Self::PanicInsideDropImpl
            | Self::ProcessExitInHandler
            | Self::UnalignedPointerCastDeref
            | Self::UnsafeSliceFromRawAlign
            | Self::WeakRsaOaepSha1
            | Self::WeakPbkdf2OrArgon2Params
            | Self::HardcodedKdfSalt
            | Self::X509SkipValidityCheck
            | Self::WasmUnboundedExecution
            | Self::McpDynamicToolDescription
            | Self::McpUnvalidatedToolDispatch
            | Self::RagUntrustedContextInSystemPrompt
            | Self::AutonomousDestructiveAgentTool
            | Self::SuspiciousCargoPathTraversal
            | Self::UntrustedWebSocketConnect
            | Self::RawCrlfResponseSplit
            | Self::GraphqlDynamicQueryFormat
            | Self::UnsanitizedMarkdownHtml
            | Self::UntrustedSvgHtmlRender
            | Self::ManualJsonStringFormat
            | Self::UntrustedYamlDeser
            | Self::IncompleteIpv4OnlySsrfCheck
            | Self::ZeroSizeGlobalAllocUb
            | Self::UnsafePtrReplaceUninit
            | Self::UnsafePinGetUncheckedMut
            | Self::AtomicPtrDerefWithoutSync
            | Self::TarUncheckedLinkEntry
            | Self::ZipUncheckedDecompressedSize
            | Self::PathNullByteInjection
            | Self::PrivateKeyWorldReadablePerms
            | Self::UnsafeMmapExternalFile
            | Self::ShortCryptoKeyMaterial
            | Self::WeakEcdsaOrDhGroup
            | Self::SessionNotRegeneratedOnLogin
            | Self::JwtUnverifiedHeaderTrust
            | Self::WebFrameworkBodyLimitDisabled
            | Self::WebFrameworkWildcardCors
            | Self::WebFrameworkInsecureProxyTrust
            | Self::WebStaticDirRootExposure
            | Self::UnprotectedSessionCookieJar
            | Self::RedisRawRespInjection
            | Self::LdapDnInjection
            | Self::KafkaUnencryptedBrokerConfig
            | Self::KafkaUnauthenticatedBrokerConfig
            | Self::AmqpUnencryptedBrokerConnection
            | Self::AskamaRawSafeFilterXss
            | Self::TemplateAutoEscapeDisabled
            | Self::HandlebarsTripleStacheRawXss
            | Self::LlmOutputToSsrf
            | Self::McpResourceReadUnvalidatedUri
            | Self::McpSseMissingOriginValidation
            | Self::RagVectorSearchUnscopedTenant
            | Self::PinNewUncheckedStackMoveUb
            | Self::UnsafeSendSyncRawPtrStruct
            | Self::CargoPatchUnpinnedOrHttpHijack
            | Self::FloatMoneyArithmetic
            | Self::MissingZeroizeOnKeyStruct
            | Self::JwtMissingAudOrIssValidation
            | Self::WeakPasswordKdfParams
            | Self::RsaPkcs1v15BleichenbacherPadding
            | Self::UncheckedArithmeticFinancialOverflow
            | Self::PlaintextPrivateKeyFileWrite
            | Self::WasmtimeNoFuelOrEpochLimit
            | Self::WasmUnboundedLinearMemory
            | Self::NoStdPanicInInterruptHandler
            | Self::AsyncGraphqlMissingDepthOrComplexityLimit
            | Self::TonicMissingMaxDecodingMessageSize
            | Self::TonicReflectionUnauthenticated
            | Self::UnboundedRegexOrGlobInput
            | Self::AtomicRelaxedLockSyncBug
            | Self::MemForgetMutexGuardDeadlock
            | Self::ThreadLocalRefCellBorrowAcrossAwait
            | Self::VectorDbFilterInjection
            | Self::UnvalidatedModelWeightDownload
            | Self::AgentMemoryCrossTenantLeak
            | Self::PromptTemplateFormatInjection
            | Self::UnboundedJsonRpcStreamDeser
            | Self::McpConfigUnpinnedRemoteExec
            | Self::McpConfigNonTlsRemoteUrl
            | Self::McpConfigBroadHostPathExposure
            | Self::McpSamplingUnvalidatedPrompt
            | Self::McpTokenPassthroughConfusedDeputy
            | Self::AgentSubprocessEnvInheritance
            | Self::UnsaltedFastHashOnPassword
            | Self::TempFileNonAtomicCreationToctou
            | Self::UnboundedStreamReadToEndDos
            | Self::U64ToUsizeOrU32AllocTruncation
            | Self::CorsOriginReflectionWithCredentials
            | Self::BincodeLengthPrefixAllocBomb
            | Self::XmlOrYamlEntityAndAliasBomb
            | Self::HkdfDomainSeparationCollision
            | Self::RustlsEarlyDataReplayUnchecked
            | Self::AwsStsAssumeRoleMissingExternalId
            | Self::AwsImdsV1UnauthenticatedFetch
            | Self::TonicClientCleartextRemoteEndpoint
            | Self::ForwardedHostHeaderUrlPoisoning => Severity::High,
            Self::RemotePanicDos
            | Self::DynamicRegexDos
            | Self::InsecureTempFile
            | Self::BlockingCallInAsync
            | Self::ErrorDebugLeakInResponse
            | Self::CsvFormulaInjection
            | Self::HostHeaderInjection
            | Self::HttpClientNoTimeout
            | Self::FilesystemToctou
            | Self::UntrustedDivideByZero
            | Self::HandlerLockPoisoning
            | Self::BacktraceExposureInResponse
            | Self::UnboundedChannelInHandler
            | Self::GraphqlIntrospectionEnabled
            | Self::HttpClientUncheckedRedirect
            | Self::DisabledHstsHeader
            | Self::UnsafeContentSecurityPolicy
            | Self::MissingAuthRateLimit
            | Self::BlockingFsInAsyncHandler
            | Self::TokioSelectNonCancelSafe
            | Self::WeakAtomicLockOrdering
            | Self::RegexCompiledInLoop
            | Self::HashDosWeakHasherInHandler
            | Self::UntrustedSplitAtPanic
            | Self::UntrustedUnsignedUnderflow
            | Self::UnboundedLlmMaxTokens
            | Self::UntrustedDnsLookup
            | Self::DisabledFrameProtection
            | Self::WildcardPostMessageOrigin
            | Self::LogForgingUntrustedNewlines
            | Self::TerminalEscapeInjection
            | Self::UnescapedSqlLikeWildcard
            | Self::CatastrophicRegexLiteral
            | Self::BoxIntoRawWithoutReclaim
            | Self::DirectoryListingEnabled
            | Self::SensitivePiiInLogs
            | Self::InsecureReleaseProfileConfig
            | Self::UnboundedPaginationLimit
            | Self::UnboundedMultipartUploadLoop
            | Self::RedisCleartextRemoteConnection
            | Self::RigAgentUnboundedMultiTurn
            | Self::AsyncGraphqlIntrospectionInProd
            | Self::AwsS3PresignedUrlExcessiveExpiry
            | Self::SqlxPoolUnboundedMaxConnections
            | Self::UnboundedSpawnBlockingInLoop
            | Self::SecurityAuditChannelSilentDrop
            | Self::KubeSecretExposedInContainerArgs
            | Self::Http2UnboundedStreamsOrWindowSize => Severity::Medium,
        }
    }

    pub const fn required_taint(self) -> TaintMask {
        match self {
            Self::SqlInjection => TaintMask::SQLI,
            Self::PathTraversal => TaintMask::PATH,
            Self::CommandInjection | Self::CommandArgumentInjection => TaintMask::CMD,
            Self::Ssrf => TaintMask::SSRF,
            Self::OpenRedirect => TaintMask::REDIRECT,
            Self::RemotePanicDos | Self::UntrustedDivideByZero => TaintMask::PANIC,
            Self::UnsafeTaintedReach | Self::UnsafeNullPtrDeref => TaintMask::UNSAFE_MEM,
            Self::UnboundedDeserialization | Self::UncheckedZeroCopyDeser => TaintMask::DESER,
            Self::HtmlXss => TaintMask::XSS,
            Self::DynamicRegexDos => TaintMask::REGEX,
            Self::HttpHeaderInjection => TaintMask::HEADER,
            Self::ZipSlipTraversal => TaintMask::ZIP,
            Self::NoSqlInjection => TaintMask::NOSQL,
            Self::TemplateInjection => TaintMask::SSTI,
            Self::CodeScriptInjection => TaintMask::SCRIPT,
            Self::LdapInjection => TaintMask::LDAP,
            Self::EmailHeaderInjection => TaintMask::EMAIL,
            Self::UnboundedAllocation => TaintMask::ALLOC,
            Self::SystemPromptInjection => TaintMask::PROMPT,
            Self::McpToolCommandInjection => TaintMask::MCP_TOOL,
            Self::ExpressionInjection => TaintMask::EXPR,
            Self::CsvFormulaInjection => TaintMask::CSV,
            Self::XmlXxe | Self::XmlTagInjection => TaintMask::XML,
            Self::UnrestrictedFileUpload => TaintMask::UPLOAD,
            Self::XPathInjection => TaintMask::XPATH,
            Self::UntrustedModelArtifactLoad => TaintMask::MODEL,
            Self::UnsanitizedLlmHtmlRender => TaintMask::LLM_OUT,
            Self::UnsandboxedLlmCodeExec => TaintMask::LLM_OUT,
            Self::McpWorkspaceEscape => TaintMask::PATH,
            Self::AgentFetcherSsrf => TaintMask::SSRF,
            Self::UnsafeOutOfBoundsWrite
            | Self::UnsafeOutOfBoundsRead
            | Self::UnsafeTransmuteUb
            | Self::UncheckedUtf8FromUntrusted => TaintMask::UNSAFE_MEM,
            Self::UntrustedIntegerOverflowAlloc
            | Self::UnsafeNumericTruncation
            | Self::UntrustedRepeatOrVecDos
            | Self::UntrustedUnsignedUnderflow => TaintMask::ALLOC,
            Self::SymlinkFollowBeforeMutation => TaintMask::PATH,
            Self::UntrustedHttpProxy => TaintMask::PROXY,
            Self::UntrustedAsyncSleepDos => TaintMask::SLEEP,
            Self::UntrustedSplitAtPanic => TaintMask::PANIC,
            Self::WasmUnboundedExecution => TaintMask::WASM,
            Self::RagUntrustedContextInSystemPrompt => TaintMask::RAG.union(TaintMask::PROMPT),
            Self::McpDynamicToolDescription => TaintMask::PROMPT.union(TaintMask::MCP_TOOL),
            Self::UnboundedLlmMaxTokens => TaintMask::TOKENS,
            Self::DynamicSqlTableOrColumnFormat
            | Self::DynamicSqlWhereFormat
            | Self::UnescapedSqlLikeWildcard => TaintMask::SQLI,
            Self::UntrustedWebSocketConnect => TaintMask::WS_URL,
            Self::UntrustedDnsLookup => TaintMask::DNS,
            Self::RawCrlfResponseSplit | Self::LogForgingUntrustedNewlines => TaintMask::HEADER,
            Self::GraphqlDynamicQueryFormat => TaintMask::NOSQL,
            Self::TerminalEscapeInjection => TaintMask::HEADER,
            Self::UnsanitizedMarkdownHtml => TaintMask::XSS,
            Self::UntrustedSvgHtmlRender => TaintMask::SVG,
            Self::ManualJsonStringFormat => TaintMask::JSON_STR,
            Self::UntrustedYamlDeser | Self::UntrustedPickleDeser => TaintMask::DESER,
            Self::UnsafePtrOffsetTainted | Self::UnsafeVecFromRawParts => TaintMask::UNSAFE_MEM,
            Self::PathNullByteInjection | Self::UnsafeMmapExternalFile => TaintMask::PATH,
            Self::JwtUnverifiedHeaderTrust => TaintMask::KID,
            Self::SeaOrmRawExprInjection => TaintMask::SQLI,
            Self::UnboundedPaginationLimit | Self::RigAgentUnboundedMultiTurn => TaintMask::ALLOC,
            Self::RedisLuaEvalInjection => TaintMask::SCRIPT.union(TaintMask::NOSQL),
            Self::RedisRawRespInjection | Self::MongoDbOperatorInjection => TaintMask::NOSQL,
            Self::LdapDnInjection => TaintMask::LDAP,
            Self::MiniJinjaMacroSsti => TaintMask::SSTI,
            Self::AskamaRawSafeFilterXss => TaintMask::XSS,
            Self::LlmOutputToSqlInjection | Self::LlmOutputToSsrf => TaintMask::LLM_OUT,
            Self::OnnxCustomOpsLibraryExec => TaintMask::MODEL.union(TaintMask::PATH),
            Self::McpStdioTransportCommandInjection => TaintMask::CMD.union(TaintMask::MCP_TOOL),
            Self::McpResourceReadUnvalidatedUri => TaintMask::MCP_TOOL,
            Self::WasiPreopenRootDirEscape => TaintMask::PATH.union(TaintMask::WASM),
            Self::UnsafeMmioUnboundedOffset => TaintMask::UNSAFE_MEM,
            Self::InlineAsmUntrustedInput => TaintMask::UNSAFE_MEM.union(TaintMask::CMD),
            Self::UnboundedRegexOrGlobInput => TaintMask::PATH.union(TaintMask::REGEX),
            Self::StrFromUtf8UncheckedUntrusted => TaintMask::UNSAFE_MEM,
            Self::NonZeroOrUnreachableUncheckedTainted => TaintMask::UNSAFE_MEM.union(TaintMask::PANIC),
            Self::AgentToolArbitraryEvalOrCodeExec => TaintMask::LLM_OUT.union(TaintMask::MCP_TOOL),
            Self::VectorDbFilterInjection => TaintMask::NOSQL.union(TaintMask::SQLI).union(TaintMask::EXPR),
            Self::UnvalidatedModelWeightDownload => TaintMask::SSRF.union(TaintMask::MODEL),
            Self::McpJsonRpcArgsToCommand => TaintMask::CMD,
            Self::McpJsonRpcArgsToFsTraversal => TaintMask::PATH,
            Self::McpJsonRpcArgsToSsrf => TaintMask::SSRF,
            Self::McpJsonRpcArgsToSql => TaintMask::SQLI,
            Self::PromptTemplateFormatInjection => TaintMask::PROMPT.union(TaintMask::SSTI),
            Self::McpSamplingUnvalidatedPrompt => TaintMask::MCP_TOOL.union(TaintMask::PROMPT),
            Self::U64ToUsizeOrU32AllocTruncation => TaintMask::ALLOC,
            Self::BincodeLengthPrefixAllocBomb => TaintMask::DESER,
            Self::XmlOrYamlEntityAndAliasBomb => TaintMask::DESER,
            Self::AwsStsAssumeRoleMissingExternalId => TaintMask::SSRF,
            Self::ForwardedHostHeaderUrlPoisoning => TaintMask::HEADER.union(TaintMask::REDIRECT),
            Self::UntrustedIntToRawPtrDereference => TaintMask::UNSAFE_MEM,
            _ => TaintMask::EMPTY,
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
        /// Optional positional argument identifier lists for `callee` (`[receiver?, arg0, arg1, ...]`),
        /// enabling exact per-parameter return-flow filtering via `FunctionSummary::return_param_mask`.
        callee_arg_slots: Vec<Vec<String>>,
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
        /// Exact per-argument identifier lists preserving positional parameter indices.
        #[serde(default)]
        arg_slots: Vec<Vec<String>>,
        /// True when lowered from a method call (`recv.method(...)`) rather than a free/associated call.
        #[serde(default)]
        is_method_call: bool,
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
    #[serde(default)]
    pub param_types: Vec<String>,
    #[serde(default)]
    pub has_self: bool,
    pub is_handler_like: bool,
    pub is_test: bool,
    pub has_auth_extractor: bool,
    #[serde(default)]
    pub uses_cookie_auth: bool,
    #[serde(default)]
    pub has_csrf_guard: bool,
    #[serde(default)]
    pub has_rate_limit: bool,
    #[serde(default)]
    pub verifies_password_or_otp: bool,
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
    #[serde(default)]
    pub middleware_rate_limit: bool,
    pub span: SourceSpan,
}

/// Complete lowered program across all parsed source files.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ProgramIr {
    pub files_parsed: usize,
    pub functions: Vec<FunctionIr>,
    pub routes: Vec<RouteIr>,
    pub hardcoded_secrets: Vec<HardcodedSecretIr>,
    pub module_findings: Vec<ModuleFindingIr>,
    #[serde(default)]
    pub module_proofs: Vec<ModuleProofIr>,
    #[serde(skip)]
    pub inline_suppressions: HashMap<PathBuf, HashMap<usize, HashSet<String>>>,
    #[serde(skip)]
    pub redacted_debug_types: HashSet<String>,
    pub parse_errors: Vec<String>,
    pub file_hashes: BTreeSet<(String, String)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModuleFindingIr {
    pub rule: RuleId,
    pub subject: String,
    pub detail: String,
    pub witness: String,
    #[serde(default)]
    pub field_type: Option<String>,
    pub span: SourceSpan,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModuleProofIr {
    pub rule: RuleId,
    pub function: String,
    pub subject: String,
    pub proof_basis: String,
    pub span: SourceSpan,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HardcodedSecretIr {
    pub kind: String,
    pub snippet: String,
    pub span: SourceSpan,
}
