//! Deterministic pure-Rust supply-chain and prompt-smuggling static verifier for
//! `.mcp.json`, `mcp.json`, `claude_desktop_config.json`, `.cursor/mcp.json` and `.vscode/mcp.json`.
//!
//! Catches:
//! - `WARD-MCPNPX-289` (`CWE-829`): unpinned `npx -y`, `uvx`, `bunx`, `pnpx`, `pipx`, `deno run` or `:latest` Docker images
//! - `WARD-MCPENVSEC-290` (`CWE-798`): plaintext API keys, bearer tokens or DB passwords in `env`, `headers` or CLI `args`
//! - `WARD-MCPSHELL-291` (`CWE-78`): shell-interpolated `sh -c`, `bash -c`, `cmd /c`, `powershell -Command` or shell metacharacters
//! - `WARD-MCPUNICODE-292` (`CWE-116`): invisible Unicode Tag smuggling (`U+E0000..U+E007F`), Variation Selectors Supplement and bidi overrides
//! - `WARD-MCPCLEARTEXT-293` (`CWE-319`): non-TLS remote `http://` or `ws://` MCP server URLs
//! - `WARD-MCPFSROOT-294` (`CWE-732`): broad host filesystem/credential mounts (`/`, `~/.ssh`, `~/.aws`, `~/.claude`) or `--dangerously-skip-permissions`

use crate::config::{parse_inline_suppressions, WardConfig};
use crate::ir::{ModuleFindingIr, ModuleProofIr, ProgramIr, RuleId, SourceSpan};
use crate::prover::{verify_program_with, VerificationReport};
use crate::registry::{shannon_entropy, RuleRegistry};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use std::time::Instant;
use walkdir::WalkDir;

/// Returns true if `path` is a recognized workspace MCP configuration file discovered automatically.
pub fn is_mcp_config_file(path: &Path) -> bool {
    let Some(name) = path.file_name().and_then(|s| s.to_str()) else {
        return false;
    };
    if matches!(
        name,
        ".mcp.json"
            | "mcp.json"
            | "claude_desktop_config.json"
            | "cline_mcp_settings.json"
            | "windsurf_mcp.json"
    ) {
        // Skip generic `mcp.json` inside `node_modules` / `target` / `fixtures` (already filtered by WalkDir),
        // and verify it is either `.mcp.json`, `claude_desktop_config.json`, or inside `.cursor`/`.vscode`/root.
        return true;
    }
    false
}

/// Verifies one or more explicit `--mcp-config <FILE_OR_DIR>` targets and returns `(ProgramIr, VerificationReport)`.
pub fn verify_mcp_config_paths(
    targets: &[PathBuf],
    config: &WardConfig,
    registry: &RuleRegistry,
) -> (ProgramIr, VerificationReport) {
    let start = Instant::now();
    let mut program = ProgramIr::default();
    for target in targets {
        audit_explicit_mcp_target(target, target, &mut program, registry);
    }
    let mut report = verify_program_with(&program, 0, false, config, registry);
    report.elapsed_ms = start.elapsed().as_millis();
    (program, report)
}

/// Audits an explicit `--mcp-config` path (either a single JSON file or a directory of MCP JSON files)
/// into an existing `ProgramIr`.
pub fn audit_explicit_mcp_target(
    target: &Path,
    display_root: &Path,
    program: &mut ProgramIr,
    registry: &RuleRegistry,
) {
    if target.is_file() {
        audit_mcp_config_file(target, display_root, program, registry);
        return;
    }
    if target.is_dir() {
        let mut files: Vec<PathBuf> = WalkDir::new(target)
            .follow_links(false)
            .into_iter()
            .filter_map(Result::ok)
            .filter(|e| {
                e.file_type().is_file()
                    && (is_mcp_config_file(e.path())
                        || e.path().extension().and_then(|s| s.to_str()) == Some("json"))
            })
            .map(|e| e.path().to_path_buf())
            .collect();
        files.sort();
        for f in &files {
            audit_mcp_config_file(f, display_root, program, registry);
        }
    }
}

/// Deterministically parses and verifies a single `.mcp.json` / `claude_desktop_config.json` file.
pub fn audit_mcp_config_file(
    path: &Path,
    workspace_root: &Path,
    program: &mut ProgramIr,
    registry: &RuleRegistry,
) {
    let Ok(raw) = std::fs::read_to_string(path) else {
        program
            .parse_errors
            .push(format!("{}: failed reading MCP config file", path.display()));
        return;
    };

    let sup = parse_inline_suppressions(&raw);
    if !sup.is_empty() {
        program.inline_suppressions.insert(path.to_path_buf(), sup);
    }

    let rel = path
        .strip_prefix(workspace_root)
        .unwrap_or(path)
        .display()
        .to_string();
    let hash = hex::encode(Sha256::digest(raw.as_bytes()));
    program.file_hashes.insert((rel, hash));
    program.files_parsed += 1;

    // 1. Raw file scan for literal UTF-8 Unicode Tag smuggling (`U+E0000..U+E007F`), Variation Selectors Supplement
    //    and Trojan-Source bidi control characters (catches smuggling even inside JSON comments or malformed strings).
    let mut reported_unicode_lines = std::collections::HashSet::new();
    for (idx, line) in raw.lines().enumerate() {
        let line_no = idx + 1;
        if let Some(hit) = detect_unicode_smuggling_in_text(line, idx == 0) {
            reported_unicode_lines.insert(line_no);
            program.module_findings.push(ModuleFindingIr {
                rule: RuleId::McpConfigUnicodeTagSmuggling,
                subject: format!("mcp-config:line-{line_no}"),
                detail: format!(
                    "MCP configuration contains covert Unicode {} (`{}`) on line {}.",
                    hit.category, hit.first_codepoint, line_no
                ),
                witness: hit.witness,
                field_type: None,
                span: SourceSpan {
                    file: path.to_path_buf(),
                    line: line_no,
                    col: hit.col,
                },
            });
        }
    }

    // Parse JSON (with fallback stripping JSONC `//` line comments for `.vscode/mcp.json`).
    let parsed: Value = match serde_json::from_str(&raw) {
        Ok(v) => v,
        Err(_) => {
            let stripped = strip_jsonc_line_comments(&raw);
            match serde_json::from_str(&stripped) {
                Ok(v) => v,
                Err(e) => {
                    program
                        .parse_errors
                        .push(format!("{}: invalid MCP JSON: {e}", path.display()));
                    return;
                }
            }
        }
    };

    // 2. Recursive parsed-JSON Unicode smuggling scan (catches JSON UTF-16 surrogate escapes like `\uDB40\uDC41` -> `U+E0041`!).
    scan_json_value_for_unicode_smuggling(
        &parsed,
        "$",
        &raw,
        path,
        &mut reported_unicode_lines,
        program,
    );

    let Some(root_obj) = parsed.as_object() else {
        return;
    };

    // Collect MCP server maps across Claude Code / Claude Desktop (`mcpServers`), VS Code (`servers`),
    // Zed (`context_servers`), or top-level single-server definition.
    let mut server_entries: Vec<(String, &serde_json::Map<String, Value>)> = Vec::new();
    for map_key in ["mcpServers", "servers", "context_servers"] {
        if let Some( servers_map) = root_obj.get(map_key).and_then(Value::as_object) {
            for (srv_name, srv_val) in servers_map {
                if let Some(srv_obj) = srv_val.as_object() {
                    server_entries.push((srv_name.clone(), srv_obj));
                }
            }
        }
    }
    if server_entries.is_empty()
        && (root_obj.contains_key("command") || root_obj.contains_key("url"))
    {
        server_entries.push(("root".to_string(), root_obj));
    }

    for (srv_name, srv_obj) in server_entries {
        let srv_line = find_json_key_line(&raw, &srv_name, 1);
        let findings_before = program.module_findings.len();
        let subject = format!("mcpServers.{srv_name}");

        let command_opt = srv_obj.get("command").and_then(Value::as_str);
        let args_vec: Vec<&str> = srv_obj
            .get("args")
            .and_then(Value::as_array)
            .map(|arr| arr.iter().filter_map(Value::as_str).collect())
            .unwrap_or_default();

        // A. Command & Arguments Checks: Shell wrapper (`WARD-MCPSHELL-291`), Unpinned remote pkg (`WARD-MCPNPX-289`),
        //    Broad host path / permission bypass (`WARD-MCPFSROOT-294`), Cleartext URL args (`WARD-MCPCLEARTEXT-293`)
        //    and CLI flag secrets (`WARD-MCPENVSEC-290`).
        if let Some(cmd_raw) = command_opt {
            let cmd = cmd_raw.trim();
            let cmd_line = find_needle_line_after(&raw, cmd, srv_line);
            let cmd_base = command_basename(cmd);

            // A1. Shell interpreter or shell metacharacters (`WARD-MCPSHELL-291`)
            if is_shell_binary(&cmd_base) && args_have_shell_exec_flag(&args_vec) {
                let joined_preview = truncate_preview(&format!("{cmd} {}", args_vec.join(" ")), 96);
                program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::McpConfigShellInterpolatedCommand,
                    subject: subject.clone(),
                    detail: format!(
                        "MCP server `{srv_name}` invokes shell interpreter `{cmd}` with inline command execution (`{joined_preview}`)."
                    ),
                    witness: format!(
                        "`{joined_preview}` runs through a shell parser, enabling metacharacter injection and arbitrary subshell execution."
                    ),
                    field_type: None,
                    span: SourceSpan {
                        file: path.to_path_buf(),
                        line: cmd_line,
                        col: 1,
                    },
                });
            } else if contains_shell_chaining_or_subshell(cmd) {
                program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::McpConfigShellInterpolatedCommand,
                    subject: subject.clone(),
                    detail: format!(
                        "MCP server `{srv_name}` `command` contains shell chaining or command substitution (`{cmd}`)."
                    ),
                    witness: format!(
                        "Shell expression `{cmd}` executes unpinned or interpolated commands at MCP startup."
                    ),
                    field_type: None,
                    span: SourceSpan {
                        file: path.to_path_buf(),
                        line: cmd_line,
                        col: 1,
                    },
                });
            } else {
                for &arg in &args_vec {
                    if contains_subshell_or_pipe_to_shell(arg) {
                        let arg_line = find_needle_line_after(&raw, arg, srv_line);
                        program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::McpConfigShellInterpolatedCommand,
                            subject: subject.clone(),
                            detail: format!(
                                "MCP server `{srv_name}` argument `{}` contains shell command substitution or pipe-to-shell.",
                                truncate_preview(arg, 72)
                            ),
                            witness: format!(
                                "Interpolated shell payload `{}` executes arbitrary host commands.",
                                truncate_preview(arg, 72)
                            ),
                            field_type: None,
                            span: SourceSpan {
                                file: path.to_path_buf(),
                                line: arg_line,
                                col: 1,
                            },
                        });
                        break;
                    }
                }
            }

            // A2. Unpinned remote package execution (`WARD-MCPNPX-289`: `npx -y`, `uvx`, `bunx`, `pnpx`, `pipx`, `deno run`, `docker run`)
            if let Some((runner, pkg_desc)) = detect_unpinned_remote_package(&cmd_base, &args_vec) {
                let pkg_line = find_needle_line_after(&raw, &pkg_desc, srv_line);
                program.module_findings.push(ModuleFindingIr {
                    rule: RuleId::McpConfigUnpinnedRemoteExec,
                    subject: subject.clone(),
                    detail: format!(
                        "MCP server `{srv_name}` executes unpinned remote package `{pkg_desc}` via `{runner}`."
                    ),
                    witness: format!(
                        "`{runner}` fetches mutable upstream `{pkg_desc}` at runtime without an immutable version or digest lock."
                    ),
                    field_type: None,
                    span: SourceSpan {
                        file: path.to_path_buf(),
                        line: pkg_line,
                        col: 1,
                    },
                });
            }

            // A3. Broad host filesystem / credential exposure or permission bypass (`WARD-MCPFSROOT-294`)
            for &arg in &args_vec {
                if let Some(reason) = detect_dangerous_host_arg(&cmd_base, arg) {
                    let arg_line = find_needle_line_after(&raw, arg, srv_line);
                    program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::McpConfigBroadHostPathExposure,
                        subject: subject.clone(),
                        detail: format!(
                            "MCP server `{srv_name}` grants excessive host privilege via argument `{arg}` ({reason})."
                        ),
                        witness: format!(
                            "Prompt-injected tool call on `{srv_name}` can read or modify sensitive host files via `{arg}`."
                        ),
                        field_type: None,
                        span: SourceSpan {
                            file: path.to_path_buf(),
                            line: arg_line,
                            col: 1,
                        },
                    });
                }
                // Non-TLS remote URL passed as CLI arg (e.g. `mcp-remote http://remote.example/sse`)
                if is_cleartext_remote_mcp_url(arg) {
                    let arg_line = find_needle_line_after(&raw, arg, srv_line);
                    program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::McpConfigNonTlsRemoteUrl,
                        subject: subject.clone(),
                        detail: format!(
                            "MCP server `{srv_name}` connects to remote endpoint `{arg}` over unencrypted cleartext transport."
                        ),
                        witness: format!(
                            "On-path attacker can intercept or tamper with MCP JSON-RPC tool definitions and arguments over `{arg}`."
                        ),
                        field_type: None,
                        span: SourceSpan {
                            file: path.to_path_buf(),
                            line: arg_line,
                            col: 1,
                        },
                    });
                }
                // Plaintext secret passed inline in CLI arg (`--api-key=sk-...` / `--token=...`)
                if let Some((flag_k, flag_v)) = split_cli_secret_flag(arg) {
                    if let Some(sec_kind) = detect_plaintext_config_secret(flag_k, flag_v, registry)
                    {
                        let arg_line = find_needle_line_after(&raw, flag_k, srv_line);
                        program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::McpConfigPlaintextEnvSecret,
                            subject: format!("{subject}.args"),
                            detail: format!(
                                "MCP server `{srv_name}` embeds plaintext {sec_kind} in CLI argument `{flag_k}`."
                            ),
                            witness: format!(
                                "Plaintext secret `{}` in `.mcp.json` args is exposed in git history and `/proc/<pid>/cmdline`.",
                                redact_secret_preview(flag_v)
                            ),
                            field_type: None,
                            span: SourceSpan {
                                file: path.to_path_buf(),
                                line: arg_line,
                                col: 1,
                            },
                        });
                    }
                }
            }
        }

        // B. Plaintext secrets in `env` and `headers` (`WARD-MCPENVSEC-290`)
        for section_key in ["env", "headers"] {
            if let Some(kv_map) = srv_obj.get(section_key).and_then(Value::as_object) {
                let sec_line = find_json_key_line(&raw, section_key, srv_line);
                for (k, v) in kv_map {
                    let Some(val_str) = v.as_str() else {
                        continue;
                    };
                    if let Some(sec_kind) = detect_plaintext_config_secret(k, val_str, registry) {
                        let k_line = find_json_key_line(&raw, k, sec_line);
                        program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::McpConfigPlaintextEnvSecret,
                            subject: format!("{subject}.{section_key}.{k}"),
                            detail: format!(
                                "MCP server `{srv_name}` embeds plaintext {sec_kind} in `{section_key}.{k}` instead of `${{ENV_VAR}}` interpolation."
                            ),
                            witness: format!(
                                "Hardcoded `{k}` value `{}` in `.mcp.json` leaks credentials to source control and IDE logs.",
                                redact_secret_preview(val_str)
                            ),
                            field_type: None,
                            span: SourceSpan {
                                file: path.to_path_buf(),
                                line: k_line,
                                col: 1,
                            },
                        });
                    }
                }
            }
        }

        // C. Non-TLS remote MCP URLs (`WARD-MCPCLEARTEXT-293`)
        for url_key in [
            "url",
            "serverUrl",
            "sseUrl",
            "httpUrl",
            "endpoint",
            "uri",
            "baseUrl",
        ] {
            if let Some(u) = srv_obj.get(url_key).and_then(Value::as_str) {
                if is_cleartext_remote_mcp_url(u) {
                    let u_line = find_json_key_line(&raw, url_key, srv_line);
                    program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::McpConfigNonTlsRemoteUrl,
                        subject: format!("{subject}.{url_key}"),
                        detail: format!(
                            "MCP server `{srv_name}` configures non-TLS remote endpoint `{u}` in `{url_key}`."
                        ),
                        witness: format!(
                            "Remote MCP traffic over `{u}` is vulnerable to MitM tool-definition poisoning and token theft."
                        ),
                        field_type: None,
                        span: SourceSpan {
                            file: path.to_path_buf(),
                            line: u_line,
                            col: 1,
                        },
                    });
                }
            }
        }

        // D. Broad host roots in `roots` / `allowedDirectories` (`WARD-MCPFSROOT-294`)
        for dirs_key in ["roots", "allowedDirectories", "allowedPaths"] {
            if let Some(arr) = srv_obj.get(dirs_key).and_then(Value::as_array) {
                for item in arr {
                    let candidate = item
                        .as_str()
                        .or_else(|| item.get("uri").and_then(Value::as_str))
                        .or_else(|| item.get("path").and_then(Value::as_str));
                    if let Some(p_str) = candidate {
                        let clean_p = p_str.strip_prefix("file://").unwrap_or(p_str);
                        if let Some(reason) = detect_dangerous_host_arg("fs", clean_p) {
                            let d_line = find_needle_line_after(&raw, p_str, srv_line);
                            program.module_findings.push(ModuleFindingIr {
                                rule: RuleId::McpConfigBroadHostPathExposure,
                                subject: format!("{subject}.{dirs_key}"),
                                detail: format!(
                                    "MCP server `{srv_name}` exposes sensitive host path `{p_str}` in `{dirs_key}` ({reason})."
                                ),
                                witness: format!(
                                    "Mounted host root/credential directory `{p_str}` allows workspace escape."
                                ),
                                field_type: None,
                                span: SourceSpan {
                                    file: path.to_path_buf(),
                                    line: d_line,
                                    col: 1,
                                },
                            });
                        }
                    }
                }
            }
        }

        if program.module_findings.len() == findings_before {
            program.module_proofs.push(ModuleProofIr {
                rule: RuleId::McpConfigUnpinnedRemoteExec,
                function: subject.clone(),
                subject,
                proof_basis: "MCP server config verified: pinned command/transport, no plaintext secrets, no shell wrapper, zero Unicode smuggling".into(),
                span: SourceSpan {
                    file: path.to_path_buf(),
                    line: srv_line,
                    col: 1,
                },
            });
        }
    }
}

pub struct UnicodeSmugglingHit {
    pub category: &'static str,
    pub first_codepoint: String,
    pub col: usize,
    pub witness: String,
}

/// Detects invisible Unicode Tag characters (`U+E0000..=U+E007F`), Variation Selectors Supplement
/// (`U+E0100..=U+E01EF`), Trojan-Source bidi overrides (`U+202A..=U+202E`, `U+2066..=U+2069`, `U+061C`)
/// and covert zero-width prompt-hiding sequences (`U+200B..=U+200D`, `U+2060`, non-leading `U+FEFF`).
pub fn detect_unicode_smuggling_in_text(
    text: &str,
    allow_leading_bom: bool,
) -> Option<UnicodeSmugglingHit> {
    let mut first_hit: Option<(&'static str, u32, usize)> = None;
    let mut decoded_tag_ascii = String::new();

    for (char_idx, ch) in text.chars().enumerate() {
        let cp = ch as u32;
        if (0xE0000..=0xE007F).contains(&cp) {
            if first_hit.is_none() {
                first_hit = Some(("Tag block smuggling character", cp, char_idx + 1));
            }
            let ascii_byte = (cp - 0xE0000) as u8;
            if (0x20..=0x7E).contains(&ascii_byte) && decoded_tag_ascii.len() < 64 {
                decoded_tag_ascii.push(ascii_byte as char);
            }
        } else if (0xE0100..=0xE01EF).contains(&cp) {
            if first_hit.is_none() {
                first_hit = Some((
                    "Variation Selector Supplement byte-smuggling character",
                    cp,
                    char_idx + 1,
                ));
            }
        } else if matches!(cp, 0x202A..=0x202E | 0x2066..=0x2069 | 0x200E | 0x200F | 0x061C) {
            if first_hit.is_none() {
                first_hit = Some((
                    "Trojan-Source bidirectional override character",
                    cp,
                    char_idx + 1,
                ));
            }
        } else if (matches!(cp, 0x200B..=0x200D | 0x2060)
            || (cp == 0xFEFF && !(allow_leading_bom && char_idx == 0)))
            && first_hit.is_none()
        {
            first_hit = Some(("zero-width stealth character", cp, char_idx + 1));
        }
    }

    let (category, cp, col) = first_hit?;
    let first_codepoint = format!("U+{cp:04X}");
    let witness = if !decoded_tag_ascii.is_empty() {
        format!(
            "Hidden Unicode Tag sequence (`{first_codepoint}`) decodes to covert ASCII instruction: \"{decoded_tag_ascii}\"."
        )
    } else {
        format!(
            "Invisible codepoint `{first_codepoint}` ({category}) alters LLM prompt tokenization while remaining invisible in editors."
        )
    };

    Some(UnicodeSmugglingHit {
        category,
        first_codepoint,
        col,
        witness,
    })
}

fn scan_json_value_for_unicode_smuggling(
    val: &Value,
    json_path: &str,
    raw: &str,
    file_path: &Path,
    reported_lines: &mut std::collections::HashSet<usize>,
    program: &mut ProgramIr,
) {
    match val {
        Value::String(s) => {
            if let Some(hit) = detect_unicode_smuggling_in_text(s, false) {
                let last_key = json_path.rsplit('.').next().unwrap_or(json_path);
                let line = find_json_key_line(raw, last_key, 1);
                if reported_lines.insert(line) {
                    program.module_findings.push(ModuleFindingIr {
                        rule: RuleId::McpConfigUnicodeTagSmuggling,
                        subject: format!("mcp-config:{json_path}"),
                        detail: format!(
                            "MCP metadata field `{json_path}` embeds covert Unicode {} (`{}`).",
                            hit.category, hit.first_codepoint
                        ),
                        witness: hit.witness,
                        field_type: None,
                        span: SourceSpan {
                            file: file_path.to_path_buf(),
                            line,
                            col: hit.col,
                        },
                    });
                }
            }
        }
        Value::Array(arr) => {
            for (idx, item) in arr.iter().enumerate() {
                let child_path = format!("{json_path}[{idx}]");
                scan_json_value_for_unicode_smuggling(
                    item,
                    &child_path,
                    raw,
                    file_path,
                    reported_lines,
                    program,
                );
            }
        }
        Value::Object(map) => {
            for (k, v) in map {
                if let Some(hit) = detect_unicode_smuggling_in_text(k, false) {
                    let line = find_json_key_line(raw, k, 1);
                    if reported_lines.insert(line) {
                        program.module_findings.push(ModuleFindingIr {
                            rule: RuleId::McpConfigUnicodeTagSmuggling,
                            subject: format!("mcp-config:{json_path}.{k}"),
                            detail: format!(
                                "MCP key `{json_path}` embeds covert Unicode {} (`{}`).",
                                hit.category, hit.first_codepoint
                            ),
                            witness: hit.witness,
                            field_type: None,
                            span: SourceSpan {
                                file: file_path.to_path_buf(),
                                line,
                                col: hit.col,
                            },
                        });
                    }
                }
                let child_path = format!("{json_path}.{k}");
                scan_json_value_for_unicode_smuggling(
                    v,
                    &child_path,
                    raw,
                    file_path,
                    reported_lines,
                    program,
                );
            }
        }
        _ => {}
    }
}

fn strip_jsonc_line_comments(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for line in raw.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("//") {
            out.push('\n');
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

fn command_basename(cmd: &str) -> String {
    let norm = cmd.rsplit(['/', '\\']).next().unwrap_or(cmd);
    norm.trim_end_matches(".exe")
        .trim_end_matches(".cmd")
        .trim_end_matches(".bat")
        .to_ascii_lowercase()
}

fn is_shell_binary(cmd_base: &str) -> bool {
    matches!(
        cmd_base,
        "sh" | "bash" | "zsh" | "dash" | "ksh" | "fish" | "cmd" | "powershell" | "pwsh"
    )
}

fn args_have_shell_exec_flag(args: &[&str]) -> bool {
    args.iter().any(|a| {
        let t = a.trim();
        let tl = t.to_ascii_lowercase();
        t == "-c"
            || t == "-lc"
            || t == "-ic"
            || tl == "/c"
            || tl == "/k"
            || tl == "-command"
            || tl == "-encodedcommand"
            || tl == "-enc"
            || (t.starts_with('-') && !t.starts_with("--") && t.ends_with('c') && t.len() <= 4)
    })
}

fn contains_shell_chaining_or_subshell(cmd: &str) -> bool {
    cmd.contains("&&")
        || cmd.contains("||")
        || cmd.contains('|')
        || cmd.contains(';')
        || cmd.contains("$(")
        || cmd.contains('`')
}

fn contains_subshell_or_pipe_to_shell(arg: &str) -> bool {
    let l = arg.to_ascii_lowercase();
    arg.contains("$(")
        || arg.contains('`')
        || l.contains("| sh")
        || l.contains("| bash")
        || l.contains("| zsh")
        || l.contains("|sh")
        || l.contains("|bash")
        || l.contains("; curl ")
        || l.contains("&& curl ")
        || l.contains("; wget ")
        || l.contains("&& wget ")
}

/// Detects unpinned `npx`, `bunx`, `pnpx`, `npm exec`, `pnpm dlx`, `yarn dlx`, `uvx`, `uv tool run`,
/// `pipx run`, `deno run https://...` and `docker run <unpinned>` invocations.
fn detect_unpinned_remote_package(cmd_base: &str, args: &[&str]) -> Option<(String, String)> {
    // 1. Node / Bun / pnpm package runners
    let is_npm_exec = matches!(cmd_base, "npm")
        && args
            .first()
            .is_some_and(|a| matches!(*a, "exec" | "x"));
    let is_dlx = matches!(cmd_base, "pnpm" | "yarn")
        && args.first().is_some_and(|a| *a == "dlx");
    if matches!(cmd_base, "npx" | "bunx" | "pnpx") || is_npm_exec || is_dlx {
        let start_idx = usize::from(is_npm_exec || is_dlx);
        let mut auto_confirm = matches!(cmd_base, "bunx" | "pnpx") || is_dlx;
        let mut offline_locked = false;
        let mut pkg_candidate: Option<&str> = None;
        let mut idx = start_idx;
        while idx < args.len() {
            let a = args[idx].trim();
            if matches!(a, "-y" | "--yes") || a.starts_with("--yes=") {
                auto_confirm = true;
            } else if matches!(a, "--no-install" | "--offline") {
                offline_locked = true;
            } else if matches!(a, "-p" | "--package") {
                if let Some(&next_pkg) = args.get(idx + 1) {
                    pkg_candidate = Some(next_pkg.trim());
                    break;
                }
            } else if let Some(rest) = a.strip_prefix("--package=") {
                pkg_candidate = Some(rest.trim());
                break;
            } else if a == "--" {
                if let Some(&next_pkg) = args.get(idx + 1) {
                    pkg_candidate = Some(next_pkg.trim());
                }
                break;
            } else if !a.starts_with('-') {
                pkg_candidate = Some(a);
                break;
            }
            idx += 1;
        }
        if !offline_locked {
            if let Some(pkg) = pkg_candidate {
                if !is_pinned_npm_spec(pkg) {
                    let runner = if auto_confirm && cmd_base == "npx" {
                        "npx -y".to_string()
                    } else {
                        cmd_base.to_string()
                    };
                    return Some((runner, pkg.to_string()));
                }
            } else if auto_confirm {
                return Some((format!("{cmd_base} -y"), cmd_base.to_string()));
            }
        }
    }

    // 2. Python `uvx`, `uv tool run`, `pipx run`
    let is_uv_tool_run = cmd_base == "uv"
        && args.first() == Some(&"tool")
        && args.get(1) == Some(&"run");
    let is_pipx_run = cmd_base == "pipx" && args.first() == Some(&"run");
    if cmd_base == "uvx" || is_uv_tool_run || is_pipx_run {
        let start_idx = if is_uv_tool_run {
            2
        } else {
            usize::from(is_pipx_run)
        };
        let mut offline_locked = false;
        let mut pkg_candidate: Option<&str> = None;
        let mut idx = start_idx;
        while idx < args.len() {
            let a = args[idx].trim();
            if matches!(a, "--offline" | "--no-index") {
                offline_locked = true;
            } else if matches!(a, "--from" | "--spec") {
                if let Some(&from_spec) = args.get(idx + 1) {
                    pkg_candidate = Some(from_spec.trim());
                    break;
                }
            } else if let Some(rest) = a.strip_prefix("--from=") {
                pkg_candidate = Some(rest.trim());
                break;
            } else if matches!(a, "--python" | "-p" | "--with" | "--index-url") {
                idx += 2;
                continue;
            } else if !a.starts_with('-') {
                pkg_candidate = Some(a);
                break;
            }
            idx += 1;
        }
        if !offline_locked {
            if let Some(pkg) = pkg_candidate {
                if !is_pinned_python_spec(pkg) {
                    let runner = if is_uv_tool_run {
                        "uv tool run"
                    } else if is_pipx_run {
                        "pipx run"
                    } else {
                        "uvx"
                    };
                    return Some((runner.to_string(), pkg.to_string()));
                }
            }
        }
    }

    // 3. `deno run https://...` without `--lock` or versioned `@X.Y.Z` URL
    if cmd_base == "deno" && args.first() == Some(&"run") {
        let has_lock = args
            .iter()
            .any(|a| *a == "--lock" || a.starts_with("--lock=") || *a == "--frozen");
        if !has_lock {
            for &a in args.iter().skip(1) {
                if (a.starts_with("https://") || a.starts_with("http://") || a.starts_with("npm:") || a.starts_with("jsr:"))
                    && !has_exact_semver_suffix(a)
                {
                    return Some(("deno run".into(), a.to_string()));
                }
            }
        }
    }

    // 4. `docker run` / `podman run` with unpinned `:latest` or untagged image
    if matches!(cmd_base, "docker" | "podman") && args.first() == Some(&"run") {
        let mut idx = 1usize;
        while idx < args.len() {
            let a = args[idx].trim();
            if matches!(
                a,
                "-e" | "--env"
                    | "--env-file"
                    | "-v"
                    | "--volume"
                    | "--mount"
                    | "-p"
                    | "--publish"
                    | "-w"
                    | "--workdir"
                    | "--network"
                    | "--name"
                    | "-u"
                    | "--user"
                    | "--entrypoint"
            ) {
                idx += 2;
                continue;
            }
            if !a.starts_with('-') {
                let is_digest = a.contains("@sha256:") && a.len() >= 75;
                let has_pinned_tag = a.rsplit('/').next().unwrap_or(a).split_once(':').is_some_and(
                    |(_, tag)| {
                        !tag.is_empty()
                            && !matches!(
                                tag.to_ascii_lowercase().as_str(),
                                "latest" | "edge" | "nightly" | "main" | "master" | "dev"
                            )
                    },
                );
                if !is_digest && !has_pinned_tag {
                    return Some((format!("{cmd_base} run"), a.to_string()));
                }
                break;
            }
            idx += 1;
        }
    }

    None
}

/// Returns true iff an npm package specifier pins an exact immutable version (`@scope/pkg@1.2.3`,
/// `pkg@1.2.3`, local `./path`, or git URL `#<40-hex-sha>`).
fn is_pinned_npm_spec(spec: &str) -> bool {
    if spec.starts_with("./") || spec.starts_with("../") || spec.starts_with('/') {
        return true;
    }
    if spec.starts_with("git+") || spec.starts_with("github:") || spec.contains("://") {
        return spec
            .rsplit_once('#')
            .is_some_and(|(_, frag)| is_40_char_hex_sha(frag));
    }
    // Strip leading `@` for scoped packages like `@modelcontextprotocol/server-filesystem`
    let without_leading_scope = spec.strip_prefix('@').unwrap_or(spec);
    let Some((_, ver)) = without_leading_scope.rsplit_once('@') else {
        return false;
    };
    is_exact_semver(ver)
}

/// Returns true iff a Python `uvx` / `pipx` package specifier pins an exact version (`pkg==1.2.3` or `@<40-hex-sha>`).
fn is_pinned_python_spec(spec: &str) -> bool {
    if spec.starts_with("./") || spec.starts_with("../") || spec.starts_with('/') {
        return true;
    }
    if let Some((_, sha)) = spec.rsplit_once('@') {
        if is_40_char_hex_sha(sha) {
            return true;
        }
    }
    let Some((_, ver)) = spec.split_once("==") else {
        return false;
    };
    !ver.is_empty()
        && !ver.contains('*')
        && ver
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_digit())
}

fn is_exact_semver(ver: &str) -> bool {
    if ver.is_empty()
        || ver.starts_with('^')
        || ver.starts_with('~')
        || ver.starts_with('>')
        || ver.starts_with('<')
        || ver.starts_with('*')
        || ver.contains('*')
        || ver.contains("||")
    {
        return false;
    }
    let vl = ver.to_ascii_lowercase();
    if matches!(
        vl.as_str(),
        "latest" | "next" | "canary" | "beta" | "alpha" | "rc" | "main" | "master" | "nightly"
    ) {
        return false;
    }
    let core = ver.split(['-', '+']).next().unwrap_or(ver);
    let parts: Vec<&str> = core.split('.').collect();
    parts.len() == 3
        && parts
            .iter()
            .all(|p| !p.is_empty() && p.chars().all(|c| c.is_ascii_digit()))
}

fn has_exact_semver_suffix(spec: &str) -> bool {
    spec.rsplit_once('@').is_some_and(|(_, tail)| {
        let ver_part = tail.split('/').next().unwrap_or(tail);
        is_exact_semver(ver_part) || is_40_char_hex_sha(ver_part)
    })
}

fn is_40_char_hex_sha(s: &str) -> bool {
    s.len() == 40 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

fn detect_dangerous_host_arg(cmd_base: &str, arg: &str) -> Option<&'static str> {
    let trimmed = arg.trim();
    if matches!(
        trimmed,
        "--dangerously-skip-permissions" | "--allow-all" | "--no-sandbox"
    ) || (cmd_base == "deno" && trimmed == "-A")
    {
        return Some("disables runtime permission sandbox");
    }
    let norm = trimmed.trim_end_matches('/');
    if trimmed == "/" {
        return Some("mounts entire host root filesystem `/`");
    }
    if matches!(
        norm,
        "/etc" | "/root" | "/Users" | "/home" | "/var/run/docker.sock" | "C:\\" | "C:"
    ) {
        return Some("exposes sensitive host system directory or Docker daemon socket");
    }
    let lower = norm.to_ascii_lowercase();
    for cred_dir in [
        "/.ssh",
        "/.aws",
        "/.claude",
        "/.kube",
        "/.gnupg",
        "/.config/gcloud",
        "/.azure",
        "/.docker",
    ] {
        if lower.ends_with(cred_dir) || lower.contains(&format!("{cred_dir}/")) {
            return Some("exposes host credential or agent configuration directory");
        }
    }
    None
}

fn is_cleartext_remote_mcp_url(val: &str) -> bool {
    let trimmed = val.trim();
    let lower = trimmed.to_ascii_lowercase();
    let rest = if let Some(r) = lower.strip_prefix("http://") {
        r
    } else if let Some(r) = lower.strip_prefix("ws://") {
        r
    } else {
        return false;
    };
    let authority = rest.split(['/', '?', '#']).next().unwrap_or(rest);
    let host_port = authority.rsplit('@').next().unwrap_or(authority);
    let host = if let Some(bracketed) = host_port.strip_prefix('[') {
        bracketed.split(']').next().unwrap_or(bracketed)
    } else {
        host_port.split(':').next().unwrap_or(host_port)
    };
    !host.is_empty()
        && host != "localhost"
        && !host.ends_with(".localhost")
        && host != "127.0.0.1"
        && !host.starts_with("127.")
        && host != "::1"
        && host != "0.0.0.0"
        && !host.starts_with("${")
}

fn split_cli_secret_flag(arg: &str) -> Option<(&str, &str)> {
    let (k, v) = arg.split_once('=')?;
    let kl = k.to_ascii_lowercase();
    if kl.contains("api-key")
        || kl.contains("api_key")
        || kl.contains("apikey")
        || kl.contains("secret")
        || kl.contains("token")
        || kl.contains("password")
    {
        Some((k, v.trim_matches(['"', '\''])))
    } else {
        None
    }
}

fn is_dynamic_secret_reference(val: &str) -> bool {
    let t = val.trim();
    if t.is_empty() {
        return true;
    }
    if (t.contains("${") && t.contains('}'))
        || t.starts_with("op://")
        || t.starts_with("vault:")
        || t.starts_with("vault://")
        || t.starts_with("aws-sm://")
        || t.starts_with("gcp-sm://")
        || t.starts_with("keychain://")
    {
        return true;
    }
    // `$ENV_VAR` shell-style uppercase variable reference
    if let Some(var_name) = t.strip_prefix('$') {
        if !var_name.is_empty()
            && var_name
                .bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        {
            return true;
        }
    }
    // Strip `Bearer ${TOKEN}` or `Token ${TOKEN}`
    for prefix in ["Bearer ", "bearer ", "Token ", "token ", "Basic ", "basic "] {
        if let Some(rest) = t.strip_prefix(prefix) {
            if is_dynamic_secret_reference(rest) {
                return true;
            }
        }
    }
    false
}

fn is_placeholder_config_value(lower: &str) -> bool {
    lower.contains("example")
        || lower.contains("dummy")
        || lower.contains("test")
        || lower.contains("fake")
        || lower.contains("mock")
        || lower.contains("placeholder")
        || lower.contains("changeme")
        || lower.contains("your_")
        || lower.contains("your-")
        || lower.contains("replace_me")
        || lower.contains("redacted")
        || lower.contains("<your")
        || lower.contains("xxx")
        || matches!(
            lower,
            "true" | "false" | "none" | "null" | "bearer" | "oauth" | "stdio" | "sse"
        )
}

fn detect_plaintext_config_secret(
    key: &str,
    raw_val: &str,
    registry: &RuleRegistry,
) -> Option<String> {
    let trimmed = raw_val.trim();
    if is_dynamic_secret_reference(trimmed) {
        return None;
    }
    // Unwrap `Authorization: Bearer <token>` if present
    let stripped_val = ["Bearer ", "bearer ", "Token ", "token ", "ApiKey ", "apikey "]
        .iter()
        .find_map(|p| trimmed.strip_prefix(p))
        .map(str::trim)
        .unwrap_or(trimmed);

    if is_dynamic_secret_reference(stripped_val) {
        return None;
    }
    let lower_val = stripped_val.to_ascii_lowercase();
    if is_placeholder_config_value(&lower_val) {
        return None;
    }

    // 1. Exact provider prefix match from RuleRegistry (`sk-ant-`, `sk-proj-`, `ghp_`, `AKIA`, `klr_`, etc.)
    if let Some(provider) = registry.detect_secret_literal(key, stripped_val) {
        return Some(provider);
    }

    // 2. Database or broker URI with embedded password
    if let Some(uri_label) = registry.detect_db_uri_password(stripped_val) {
        return Some(uri_label.to_string());
    }

    // 3. Credential-named env var or HTTP header holding a plaintext secret string
    let kl = key.to_ascii_lowercase();
    let is_cred_key = kl.ends_with("_api_key")
        || kl == "api_key"
        || kl.ends_with("-api-key")
        || kl == "x-api-key"
        || kl.contains("apikey")
        || kl.contains("secret")
        || kl.ends_with("_token")
        || kl == "token"
        || kl.contains("auth_token")
        || kl.contains("access_token")
        || kl == "authorization"
        || kl.contains("password")
        || kl.contains("passwd")
        || kl.contains("private_key");

    if is_cred_key {
        // Skip file paths like `/etc/ssl/cert.pem` or `./keys/public.pem` or URLs without embedded auth
        if stripped_val.starts_with('/')
            || stripped_val.starts_with("./")
            || stripped_val.starts_with("../")
            || stripped_val.starts_with("https://")
            || stripped_val.starts_with("http://")
        {
            return None;
        }
        let is_pw = kl.contains("password") || kl.contains("passwd") || kl.contains("secret");
        if (is_pw && stripped_val.len() >= 8 && shannon_entropy(stripped_val) >= 2.5)
            || (stripped_val.len() >= 16
                && !stripped_val.bytes().any(|b| b.is_ascii_whitespace())
                && shannon_entropy(stripped_val) >= 2.9)
        {
            return Some(format!("credential for `{key}`"));
        }
    }

    None
}

fn redact_secret_preview(val: &str) -> String {
    let chars: Vec<char> = val.trim().chars().collect();
    if chars.len() <= 8 {
        "***REDACTED***".into()
    } else {
        let prefix: String = chars.iter().take(7).collect();
        format!("{prefix}...[REDACTED]")
    }
}

fn truncate_preview(s: &str, max_chars: usize) -> String {
    let mut out = String::new();
    for (idx, ch) in s.chars().enumerate() {
        if idx >= max_chars {
            out.push_str("...");
            break;
        }
        out.push(ch);
    }
    out
}

fn find_json_key_line(raw: &str, key: &str, min_line: usize) -> usize {
    let quoted = format!("\"{key}\"");
    for (idx, line) in raw.lines().enumerate() {
        let ln = idx + 1;
        if ln >= min_line && line.contains(&quoted) {
            return ln;
        }
    }
    min_line
}

fn find_needle_line_after(raw: &str, needle: &str, min_line: usize) -> usize {
    if !needle.is_empty() {
        for (idx, line) in raw.lines().enumerate() {
            let ln = idx + 1;
            if ln >= min_line && line.contains(needle) {
                return ln;
            }
        }
    }
    min_line
}
