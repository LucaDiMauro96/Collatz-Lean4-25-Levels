#!/usr/bin/env python3
"""Fail-closed source/manifest/axiom audit for an autonomous Lean module.

The declaration scanner deliberately accepts only the ordinary declaration
surface used by the Collatz components. Unsupported declaration-like commands
are errors rather than silently omitted from the axiom report.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys

DECL_RE = re.compile(
    r"^\s*(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:private|protected|noncomputable)\s+)*)"
    r"(?P<kind>def|abbrev|theorem|lemma|structure|class|inductive|instance)\s+"
    r"(?P<name>[A-Za-z_][A-Za-z0-9_'.!?]*)(?![A-Za-z0-9_'.!?])"
)
DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:def|abbrev|theorem|lemma|structure|class|inductive|instance|axiom|"
    r"constant|opaque)\b"
)
NAMESPACE_RE = re.compile(r"^namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
SECTION_RE = re.compile(r"^section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
END_RE = re.compile(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
FORBIDDEN = ("sorry", "admit", "native_decide", "opaque", "unsafe", "partial")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
KERNEL_SKIP_OPTIONS = ("debug.skipKernelTC",)
DECIDE_RE = re.compile(r"(?<![A-Za-z0-9_])(?:by\s+)?decide(?![A-Za-z0-9_])")


def strip_comments_and_strings(text: str) -> str:
    """Preserve layout while removing nested comments and string contents."""
    out: list[str] = []
    depth = 0
    i = 0
    in_string = False
    while i < len(text):
        if in_string:
            if text[i] == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            elif text[i] == '"':
                out.append(" ")
                in_string = False
                i += 1
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif depth == 0 and text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                out.extend(" " * (len(text) - i))
                break
            out.extend(" " * (end - i))
            i = end
        elif text.startswith("/-", i):
            depth += 1
            out.extend("  ")
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            out.extend("  ")
            i += 2
        elif depth == 0 and text[i] == '"':
            out.append(" ")
            in_string = True
            i += 1
        else:
            ch = text[i]
            out.append(ch if depth == 0 or ch == "\n" else " ")
            i += 1
    if depth:
        raise ValueError("unclosed Lean block comment")
    if in_string:
        raise ValueError("unclosed Lean string literal")
    return "".join(out)


def parse_declarations(code: str) -> tuple[list[dict], int, list[dict]]:
    records: list[dict] = []
    private_count = 0
    standalone_attributes: list[dict] = []
    scopes: list[tuple[str, str | None]] = []
    pending = ""
    pending_line = 0
    lines = code.splitlines()
    for index, raw in enumerate(lines):
        line = raw.strip()
        lineno = index + 1
        if pending:
            pending += " " + line
        elif line.startswith("@["):
            pending = line
            pending_line = lineno
            # A same-line declaration is handled below after finding its end.
            if not re.search(r"\]\s*(?:(?:private|protected|noncomputable)\s+)*"
                             r"(?:def|abbrev|theorem|lemma|structure|class|inductive|instance)\b",
                             line):
                continue
        if not pending and not line:
            continue
        candidate = pending or line
        candidate_line = pending_line if pending else lineno
        match = DECL_RE.match(candidate)
        if match:
            pending = ""
            visibility = "private" if "private" in match.group("mods").split() else (
                "protected" if "protected" in match.group("mods").split() else None)
            if visibility == "private":
                private_count += 1
                continue
            namespaces = [name for kind, name in scopes if kind == "namespace" and name]
            attrs = re.findall(r"@\[([^\]]*)\]", match.group("attrs"))
            records.append({
                "name": ".".join(namespaces + [match.group("name")]),
                "kind": match.group("kind"),
                "line": candidate_line,
                "protected": visibility == "protected",
                "attributes": attrs,
                "apostrophe": "'" in match.group("name"),
            })
            continue
        if pending:
            # Attribute syntax may span lines; fail if it runs past a plausible block.
            if len(pending) > 16384 or lineno - pending_line > 100:
                raise ValueError(f"could not parse declaration attribute at line {pending_line}")
            continue
        ns = NAMESPACE_RE.match(line)
        if ns:
            scopes.append(("namespace", ns.group(1)))
            continue
        sec = SECTION_RE.match(line)
        if sec:
            scopes.append(("section", sec.group(1)))
            continue
        end = END_RE.match(line)
        if end:
            if not scopes:
                raise ValueError(f"unmatched end at line {lineno}")
            kind, name = scopes.pop()
            if end.group(1) and end.group(1) != name:
                raise ValueError(f"scope mismatch at line {lineno}: {line}")
            continue
        if re.match(r"^attribute\s", line):
            standalone_attributes.append({"line": lineno, "command": line})
            continue
        if DECL_START_RE.match(line):
            raise ValueError(f"unsupported or unparsed declaration at line {lineno}: {line}")
    if pending:
        raise ValueError(f"unterminated declaration attribute at line {pending_line}")
    if scopes:
        raise ValueError(f"unclosed scopes: {scopes}")
    names = [r["name"] for r in records]
    duplicates = sorted({name for name in names if names.count(name) > 1})
    if duplicates:
        raise ValueError(f"duplicate public declarations: {duplicates}")
    if not records:
        raise ValueError("no public declarations found")
    return records, private_count, standalone_attributes


def source_audit(source: Path, module: str, out: Path) -> dict:
    code = strip_comments_and_strings(source.read_text())
    imports = re.findall(r"(?m)^\s*import\s+(\S+)\s*$", code)
    if imports != ["Mathlib"]:
        raise ValueError(f"expected sole import Mathlib, found {imports}")
    warning_settings = re.findall(
        r"\bset_option\s+warningAsError\s+(true|false)\b", code)
    if not warning_settings or any(value != "true" for value in warning_settings):
        raise ValueError(
            f"warningAsError must be enabled and never overridden: {warning_settings}")
    forbidden: dict[str, list[int]] = {}
    lines = code.splitlines()
    for token in FORBIDDEN:
        hits = [i for i, line in enumerate(lines, 1)
                if re.search(rf"(?<![A-Za-z0-9_]){token}(?![A-Za-z0-9_])", line)]
        if hits:
            forbidden[token] = hits
    for option in KERNEL_SKIP_OPTIONS:
        skipped_kernel = [i for i, line in enumerate(lines, 1)
                          if re.search(rf"\bset_option\s+{re.escape(option)}\b", line)]
        if skipped_kernel:
            forbidden[option] = skipped_kernel
    custom_axioms = [i for i, line in enumerate(lines, 1)
                     if re.match(r"^\s*(?:(?:private|protected)\s+)*(?:axiom|constant)\s", line)]
    if custom_axioms:
        forbidden["custom_axiom"] = custom_axioms
    if forbidden:
        raise ValueError(f"forbidden constructs: {forbidden}")
    records, private_count, standalone_attributes = parse_declarations(code)
    out.mkdir(parents=True, exist_ok=True)
    manifest = {
        "source": str(source),
        "module": module,
        "declarations": records,
        "private_count": private_count,
        "standalone_attributes": standalone_attributes,
        "apostrophe_declarations": [r["name"] for r in records if r["apostrophe"]],
        "attributed_declarations": [
            {"name": r["name"], "attributes": r["attributes"]}
            for r in records if r["attributes"]],
    }
    (out / "declarations.json").write_text(json.dumps(manifest, indent=2) + "\n")
    axiom_lines = [f"import {module}", "",
                   "/-! Generated: every named public source declaration. -/", "",
                   "set_option warningAsError true", ""]
    axiom_lines.extend(f"#print axioms {r['name']}" for r in records)
    (out / "Axioms.lean").write_text("\n".join(axiom_lines) + "\n")
    source_summary = {
        "source": str(source), "imports": imports, "warningAsError": True,
        "forbidden_constructs": {}, "custom_axioms": [],
        "public_declarations": len(records), "private_declarations": private_count,
        "apostrophe_declarations": manifest["apostrophe_declarations"],
        "attributed_declarations": manifest["attributed_declarations"],
        "standalone_attribute_commands": standalone_attributes,
        "decide_sites": [
            {"line": i, "text": raw.strip()}
            for i, raw in enumerate(code.splitlines(), 1)
            if DECIDE_RE.search(raw)
        ],
    }
    (out / "source-summary.json").write_text(json.dumps(source_summary, indent=2) + "\n")
    return source_summary


REPORT_RE = re.compile(
    r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)


def check_axiom_log(out: Path, log_path: Path) -> dict:
    manifest = json.loads((out / "declarations.json").read_text())
    expected = [r["name"] for r in manifest["declarations"]]
    log = log_path.read_text()
    reports = [(m.group(1), m.group(2) or "") for m in REPORT_RE.finditer(log)]
    names = [name for name, _ in reports]
    if len(names) != len(set(names)):
        raise ValueError("duplicate axiom reports")
    missing = sorted(set(expected) - set(names))
    extra = sorted(set(names) - set(expected))
    if missing or extra or len(names) != len(expected):
        raise ValueError(f"coverage failure: expected={len(expected)} reports={len(names)} "
                         f"missing={missing} extra={extra}")
    used: set[str] = set()
    for name, deps in reports:
        found = {item.strip() for item in deps.split(",") if item.strip()}
        bad = found - ALLOWED_AXIOMS
        if bad:
            raise ValueError(f"unexpected axioms for {name}: {sorted(bad)}")
        used |= found
    summary = {
        "declarations": len(expected), "reports": len(reports),
        "coverage": f"{len(reports)}/{len(expected)}",
        "allowed_axioms_seen": sorted(used), "unexpected_axioms": [],
        "apostrophe_declarations_checked": [
            name for name in manifest["apostrophe_declarations"] if name in names],
        "private_declarations_checked_by_module_build": manifest["private_count"],
    }
    (out / "axioms-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    return summary


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("--module", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--check-log", type=Path)
    args = parser.parse_args()
    try:
        summary = source_audit(args.source, args.module, args.out)
        print(f"PASS source: sole Mathlib import; warningAsError; "
              f"{summary['public_declarations']} public declarations")
        print(f"PASS attributes/apostrophes: "
              f"{len(summary['attributed_declarations'])} attributed; "
              f"{len(summary['apostrophe_declarations'])} with apostrophes")
        print(f"INVENTORY ordinary decide sites: {len(summary['decide_sites'])}; "
              "chunk size/coverage requires the separate chunk-manifest audit")
        if args.check_log:
            axioms = check_axiom_log(args.out, args.check_log)
            print(f"PASS axioms: {axioms['coverage']}; "
                  f"only {', '.join(axioms['allowed_axioms_seen']) or 'none'}")
    except (OSError, ValueError, json.JSONDecodeError) as exc:
        print(f"AUDIT FAILURE: {exc}", file=sys.stderr)
        raise SystemExit(1) from exc


if __name__ == "__main__":
    main()
