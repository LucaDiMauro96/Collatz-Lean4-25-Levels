#!/usr/bin/env python3
"""Adversarial source and kernel-log audit for the integrated release."""
from __future__ import annotations
from pathlib import Path
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "Collatz/Level15_MultiStepBarrierDynamics/CollatzBarrierDynamics.lean"
BUILD_LOG = ROOT / "checks/build.log"
CHECKS = ROOT / "checks"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def code_only(text: str) -> str:
    """Erase nested comments, line comments, and strings, preserving newlines."""
    out: list[str] = []
    i = 0
    depth = 0
    string = False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                out.extend("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif string:
            if text[i] == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            elif text[i] == '"':
                string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif pair == "/-":
            depth = 1
            out.extend("  ")
            i += 2
        elif pair == "--":
            end = text.find("\n", i)
            if end < 0:
                out.extend(" " * (len(text) - i))
                break
            out.extend(" " * (end - i))
            i = end
        elif text[i] == '"':
            string = True
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    if depth or string:
        raise ValueError("unterminated Lean comment or string")
    return "".join(out)


def main() -> int:
    errors: list[str] = []
    raw = SOURCE.read_text(encoding="utf-8")
    code = code_only(raw)
    imports = re.findall(r"(?m)^\s*import\s+([^\s]+)\s*$", code)
    if imports != ["Mathlib"]:
        errors.append(f"imports must be exactly ['Mathlib'], got {imports}")
    if not re.search(r"(?m)^set_option warningAsError true\s*$", code):
        errors.append("missing `set_option warningAsError true`")

    banned = {
        "sorry/admit": r"\b(?:sorry|admit)\b",
        "native_decide": r"\bnative_decide\b",
        "opaque/unsafe/partial": r"\b(?:opaque|unsafe|partial)\b",
        "custom axiom": r"(?m)^\s*axiom\s+",
        "kernel skip": r"debug\.skipKernelTC|skipKernel|trustCompiler",
        "unlimited heartbeats": r"set_option\s+maxHeartbeats\s+0\b",
    }
    for label, pattern in banned.items():
        match = re.search(pattern, code)
        if match:
            errors.append(f"banned {label}: {match.group(0)!r}")

    options = re.findall(r"(?m)^\s*set_option\s+([^\n]+)$", code)
    for option in options:
        if not (
            option in {"warningAsError true", "autoImplicit false"}
            or re.fullmatch(r"maxRecDepth [1-9][0-9]*( in)?", option)
            or re.fullmatch(r"maxHeartbeats [1-9][0-9]*( in)?", option)
        ):
            errors.append(f"unapproved option: set_option {option}")

    decl_pattern = re.compile(
        r"(?m)^\s*(?:@\[[^\n]+\]\s*)?"
        r"(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance)\s+"
        r"([A-Za-z0-9_.']+)"
    )
    declarations = decl_pattern.findall(code)
    apostrophes = [name for name in declarations if "'" in name]
    attributes = sorted(set(re.findall(r"(?m)^\s*@\[([^\n]+)\]", code)))
    printed = re.findall(r"(?m)^#print axioms\s+([A-Za-z0-9_.']+)\s*$", code)
    if len(printed) != len(set(printed)):
        errors.append("duplicate #print axioms targets")

    log = BUILD_LOG.read_text(encoding="utf-8") if BUILD_LOG.exists() else ""
    if re.search(r"\b(?:error|warning):", log):
        errors.append("build log contains an error or warning diagnostic")
    if "EXIT=0" not in log:
        errors.append("build log lacks the successful timed exit marker EXIT=0")

    axiom_rows: dict[str, list[str]] = {}
    for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[(.*?)\]", log, re.S):
        name, body = match.groups()
        axioms = sorted(x.strip() for x in body.replace("\n", " ").split(",") if x.strip())
        axiom_rows[name] = axioms
        bad = set(axioms) - ALLOWED_AXIOMS
        if bad:
            errors.append(f"{name} uses disallowed axioms {sorted(bad)}")
    for match in re.finditer(r"'([^']+)' does not depend on any axioms", log):
        axiom_rows.setdefault(match.group(1), [])
    missing = sorted(set(printed) - set(axiom_rows))
    if missing:
        errors.append(f"missing axiom reports: {missing}")
    public_targets = [
        "Nat.popCount" if name == "popCount" else f"CollatzBarrierDynamics.{name}"
        for name in declarations
    ]
    missing_public = sorted(set(public_targets) - set(axiom_rows))
    if missing_public:
        errors.append(f"public declarations without axiom reports: {missing_public}")

    source_summary = {
        "source": str(SOURCE.relative_to(ROOT)),
        "sha256": hashlib.sha256(raw.encode()).hexdigest(),
        "bytes": len(raw.encode()),
        "lines": len(raw.splitlines()),
        "imports": imports,
        "options": options,
        "declarationCount": len(declarations),
        "declarations": declarations,
        "publicAxiomTargets": public_targets,
        "missingPublicAxiomTargets": missing_public,
        "attributes": attributes,
        "apostropheDeclarationNames": apostrophes,
        "printAxiomsTargets": printed,
        "errors": errors,
    }
    axiom_summary = {
        "allowed": sorted(ALLOWED_AXIOMS),
        "reports": axiom_rows,
        "reportCount": len(axiom_rows),
        "missing": missing,
        "missingPublic": missing_public,
        "errors": errors,
    }
    CHECKS.mkdir(exist_ok=True)
    (CHECKS / "source-summary.json").write_text(json.dumps(source_summary, indent=2) + "\n")
    (CHECKS / "axioms-summary.json").write_text(json.dumps(axiom_summary, indent=2) + "\n")
    (CHECKS / "source-audit.log").write_text(
        f"source={SOURCE.relative_to(ROOT)}\nsha256={source_summary['sha256']}\n"
        f"imports={imports}\noptions={options}\nattributes={attributes}\n"
        f"apostropheDeclarationNames={apostrophes}\nerrors={errors}\n"
    )
    (CHECKS / "axioms-check.log").write_text(
        "\n".join(f"{name}: {axioms}" for name, axioms in sorted(axiom_rows.items()))
        + f"\nmissing={missing}\nerrors={errors}\n"
    )
    print(json.dumps({"source": source_summary, "axioms": axiom_summary}, indent=2))
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
