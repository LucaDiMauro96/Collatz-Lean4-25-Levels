#!/usr/bin/env python3
"""Lean source scanning shared by the Level 17 assembly and release gates.

This is a static audit, not a Lean compiler or a proof checker. It removes
nested comments and string contents before looking for forbidden commands.
"""
from __future__ import annotations

import re
from dataclasses import dataclass


class AuditError(ValueError):
    """Malformed input that cannot be audited faithfully."""


def sanitize_lean(text: str) -> str:
    """Blank nested comments and strings while preserving positions/newlines."""
    out: list[str] = []
    i = 0
    comment_depth = 0
    in_string = False
    while i < len(text):
        pair = text[i:i + 2]
        char = text[i]
        if comment_depth:
            if pair == "/-":
                comment_depth += 1
                out.extend("  ")
                i += 2
            elif pair == "-/":
                comment_depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if char == "\n" else " ")
                i += 1
        elif in_string:
            if char == "\\":
                if i + 1 >= len(text):
                    raise AuditError("unterminated escape in Lean string")
                out.extend("  ")
                i += 2
            elif char == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if char == "\n" else " ")
                i += 1
        elif pair == "/-":
            comment_depth = 1
            out.extend("  ")
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            out.extend(" " * (end - i))
            i = end
        elif char == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(char)
            i += 1
    if comment_depth:
        raise AuditError("unterminated nested Lean comment")
    if in_string:
        raise AuditError("unterminated Lean string")
    return "".join(out)


BANNED_PATTERNS = {
    "sorry": r"\bsorry\b|\bsorryAx\b",
    "admit": r"\badmit\b",
    "native_decide": r"\bnative_decide\b",
    "opaque": r"\bopaque\b",
    "unsafe": r"\bunsafe\b",
    "partial": r"\bpartial\b",
    "custom_axiom": r"^\s*(?:private\s+|protected\s+)?axiom\s+",
    "kernel_skip": (
        r"\bskipKernelTC\b|\btrustCompiler\b|"
        r"^\s*set_option\s+(?:debug\.)?skip[^\s]*\s+true\b|"
        r"^\s*set_option\s+kernel[^\s]*\s+(?:false|true)\b"
    ),
    "macro_native_evaluation": r"\bimplemented_by\b|\bextern\b",
}


def banned_hits(clean: str) -> dict[str, list[str]]:
    result: dict[str, list[str]] = {}
    for label, pattern in BANNED_PATTERNS.items():
        hits = [match.group(0).strip() for match in re.finditer(pattern, clean, re.M)]
        if hits:
            result[label] = hits
    return result


def imports_and_options(clean: str) -> tuple[list[str], list[str]]:
    imports = re.findall(r"(?m)^\s*import\s+(.+?)\s*$", clean)
    options = re.findall(r"(?m)^\s*set_option\s+(.+?)\s*$", clean)
    return imports, options


@dataclass(frozen=True)
class Declaration:
    name: str
    kind: str
    line: int


_DECL_RE = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?"
    r"(?P<modifiers>(?:(?:private|protected|noncomputable)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+"
    r"(?P<name>[^\s:{(]+)"
)
_NAMESPACE_RE = re.compile(r"^namespace\s+([^\s]+)\s*$")
_SECTION_RE = re.compile(r"^section(?:\s+([^\s]+))?\s*$")
_END_RE = re.compile(r"^end(?:\s+([^\s]+))?\s*$")


def public_declarations(text: str) -> list[Declaration]:
    """Return source-level public declarations with namespace qualification.

    Components are required to use balanced namespace/section blocks. Local,
    private, and protected declarations are deliberately not put in the axiom
    report list; forbidden constructs are still scanned in the whole source.
    """
    clean = sanitize_lean(text)
    scopes: list[tuple[str, str | None]] = []
    result: list[Declaration] = []
    seen: set[str] = set()
    for line_no, raw in enumerate(clean.splitlines(), 1):
        line = raw.strip()
        if not line:
            continue
        namespace = _NAMESPACE_RE.match(line)
        if namespace:
            scopes.append(("namespace", namespace.group(1)))
            continue
        section = _SECTION_RE.match(line)
        if section:
            scopes.append(("section", section.group(1)))
            continue
        end = _END_RE.match(line)
        if end:
            if not scopes:
                raise AuditError(f"unmatched end at line {line_no}")
            scope_kind, scope_name = scopes.pop()
            if end.group(1) is not None and end.group(1) != scope_name:
                raise AuditError(
                    f"end {end.group(1)} at line {line_no} closes "
                    f"{scope_kind} {scope_name}"
                )
            continue
        match = _DECL_RE.match(line)
        if not match:
            continue
        modifiers = match.group("modifiers")
        if "private" in modifiers or "protected" in modifiers:
            continue
        local_name = match.group("name")
        if local_name in {"_", ":"}:
            continue
        namespaces = [name for kind, name in scopes if kind == "namespace" and name]
        name = ".".join([*namespaces, local_name])
        if name in seen:
            raise AuditError(f"duplicate public declaration {name} at line {line_no}")
        seen.add(name)
        result.append(Declaration(name, match.group("kind"), line_no))
    if scopes:
        raise AuditError(f"unclosed Lean scopes: {scopes!r}")
    return result


def audit_certificate_manifest(data: object) -> list[str]:
    """Validate exact 3<=n<4096 coverage by at most 16 small chunks."""
    failures: list[str] = []
    if not isinstance(data, dict):
        return ["certificate manifest is not a JSON object"]
    if data.get("lower") != 3 or data.get("upper") != 4096:
        failures.append("certificate bounds must be exactly lower=3 and upper=4096")
    chunks = data.get("chunks")
    if not isinstance(chunks, list):
        return [*failures, "certificate chunks must be a list"]
    if not 1 <= len(chunks) <= 16:
        failures.append(f"certificate has {len(chunks)} chunks, expected 1..16")
    ranges: list[tuple[int, int]] = []
    sizes: list[int] = []
    names: set[str] = set()
    for index, chunk in enumerate(chunks):
        if not isinstance(chunk, dict):
            failures.append(f"chunk {index} is not an object")
            continue
        start, length = chunk.get("start"), chunk.get("length")
        name = chunk.get("theorem")
        if not isinstance(start, int) or isinstance(start, bool):
            failures.append(f"chunk {index} has invalid start")
            continue
        if not isinstance(length, int) or isinstance(length, bool) or not 1 <= length <= 256:
            failures.append(f"chunk {index} has invalid length {length!r}")
            continue
        if not isinstance(name, str) or not name:
            failures.append(f"chunk {index} has no theorem name")
        elif name in names:
            failures.append(f"duplicate chunk theorem {name}")
        names.add(name)
        ranges.append((start, start + length))
        sizes.append(length)
    ordered = sorted(ranges)
    cursor = 3
    for start, stop in ordered:
        if start != cursor:
            failures.append(f"coverage gap/overlap: expected chunk start {cursor}, got {start}")
        cursor = stop
    if cursor != 4096:
        failures.append(f"coverage ends at {cursor}, expected 4096")
    if sum(sizes) != 4093:
        failures.append(f"chunk inputs total {sum(sizes)}, expected 4093")
    return failures
