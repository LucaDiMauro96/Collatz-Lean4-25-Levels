#!/usr/bin/env python3
"""Static source/axiom gate for the assembled Level 16 Lean module.

This script does not compile Lean and does not treat a numerical audit as a
proof.  It checks the actual build log produced by the ordinary Lean kernel.
"""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGET = ROOT / "Collatz/Level16_IslandZeroCompensation/CollatzIslandCompensation.lean"
ASSEMBLY = ROOT / "checks/assembly.json"
BUILD_LOG = ROOT / "checks/build.log"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sanitize_lean(text: str) -> str:
    """Replace comments and string contents by spaces, preserving line breaks."""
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
            if char == "\\" and i + 1 < len(text):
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
    if comment_depth or in_string:
        raise SystemExit("unterminated Lean comment or string")
    return "".join(out)


def main() -> None:
    source = TARGET.read_text(encoding="utf-8")
    clean = sanitize_lean(source)
    assembly = json.loads(ASSEMBLY.read_text(encoding="utf-8"))
    build_log = BUILD_LOG.read_text(encoding="utf-8")
    expected = assembly["public_declarations"]
    failures: list[str] = []

    imports = re.findall(r"(?m)^\s*import\s+(.+?)\s*$", clean)
    if imports != ["Mathlib"]:
        failures.append(f"imports are {imports!r}, expected exactly ['Mathlib']")
    options = re.findall(r"(?m)^\s*set_option\s+(.+?)\s*$", clean)
    required_options = ["warningAsError true", "autoImplicit false", "maxRecDepth 10000", "maxHeartbeats 1000000"]
    if options != required_options:
        failures.append(f"options are {options!r}, expected {required_options!r}")

    banned_patterns = {
        "sorry": r"\bsorry\b",
        "admit": r"\badmit\b",
        "native_decide": r"\bnative_decide\b",
        "opaque": r"\bopaque\b",
        "unsafe": r"\bunsafe\b",
        "partial": r"\bpartial\b",
        "custom_axiom_declaration": r"(?m)^\s*(?:private\s+)?axiom\s+",
        "kernel_skip": r"skipKernelTC|set_option\s+kernel|set_option\s+debug\.skip",
        "macro_native_evaluation": r"\bimplemented_by\b|\bextern\b",
    }
    banned_hits = {}
    for label, pattern in banned_patterns.items():
        hits = [match.group(0) for match in re.finditer(pattern, clean)]
        if hits:
            banned_hits[label] = hits
            failures.append(f"forbidden {label}: {hits}")

    apostrophes = [name for name in expected if "'" in name]
    if apostrophes:
        failures.append(f"apostrophes in public names: {apostrophes}")
    attributes = []
    for line_no, line in enumerate(source.splitlines(), 1):
        if re.match(r"\s*@\[", line) or re.match(r"\s*attribute\s*\[", line):
            attributes.append({"line": line_no, "text": line.strip()})

    reports: dict[str, list[str]] = {}
    pattern = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.S)
    for match in pattern.finditer(build_log):
        name = match.group(1)
        axioms = [item.strip() for item in match.group(2).replace("\n", " ").split(",") if item.strip()]
        reports[name] = axioms
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", build_log):
        reports[match.group(1)] = []
    missing = sorted(set(expected) - set(reports))
    unexpected = sorted(set(reports) - set(expected))
    nonstandard = {
        name: [axiom for axiom in axioms if axiom not in ALLOWED_AXIOMS]
        for name, axioms in reports.items()
        if any(axiom not in ALLOWED_AXIOMS for axiom in axioms)
    }
    if missing:
        failures.append(f"missing public axiom reports: {missing}")
    if unexpected:
        failures.append(f"unexpected axiom reports: {unexpected}")
    if nonstandard:
        failures.append(f"nonstandard axioms: {nonstandard}")
    diagnostics = []
    for line_no, line in enumerate(build_log.splitlines(), 1):
        if re.search(r"\b(error|warning):", line):
            diagnostics.append({"line": line_no, "text": line})
    if diagnostics:
        failures.append(f"build diagnostics: {diagnostics}")

    source_report = {
        "target": str(TARGET.relative_to(ROOT)),
        "sha256": hashlib.sha256(source.encode("utf-8")).hexdigest(),
        "imports": imports,
        "options": options,
        "banned_hits": banned_hits,
        "public_declaration_count": len(expected),
        "apostrophes": apostrophes,
        "attributes": attributes,
        "diagnostics": diagnostics,
    }
    axiom_report = {
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "expected_count": len(expected),
        "report_count": len(reports),
        "missing": missing,
        "unexpected": unexpected,
        "nonstandard": nonstandard,
        "reports": dict(sorted(reports.items())),
    }
    (ROOT / "checks/source-audit.json").write_text(
        json.dumps(source_report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    (ROOT / "checks/axioms-summary.json").write_text(
        json.dumps(axiom_report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    status = {"pass": not failures, "failures": failures}
    (ROOT / "checks/release-gate.json").write_text(
        json.dumps(status, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"source": source_report, "axiom_summary": {
        key: value for key, value in axiom_report.items() if key != "reports"
    }, "gate": status}, indent=2, sort_keys=True))
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
