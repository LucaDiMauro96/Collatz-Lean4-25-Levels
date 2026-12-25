#!/usr/bin/env python3
"""Deterministically assemble the standalone Level 16 module in this directory."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
COMPONENTS = ROOT / "components"
TARGET = ROOT / "Collatz/Level16_IslandZeroCompensation/CollatzIslandCompensation.lean"
HEADER = """import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
"""

DECL_RE = re.compile(
    r"^(?:@\[[^\n]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class)\s+"
    r"([^\s:{(]+)")
NS_RE = re.compile(r"^namespace\s+([^\s]+)")
END_RE = re.compile(r"^end\s+([^\s]+)")


def public_declarations(text: str) -> list[str]:
    """Recover source-level public names, tracking named namespaces."""
    namespaces: list[str] = []
    result: list[str] = []
    for raw in text.splitlines():
        line = raw.strip()
        namespace = NS_RE.match(line)
        if namespace:
            namespaces.append(namespace.group(1))
            continue
        end = END_RE.match(line)
        if end and namespaces and end.group(1) == namespaces[-1]:
            namespaces.pop()
            continue
        if line.startswith("private ") or line.startswith("protected "):
            continue
        declaration = DECL_RE.match(line)
        if declaration:
            name = declaration.group(2)
            if name in {"_", ":"}:
                continue
            result.append(".".join([*namespaces, name]))
    if len(result) != len(set(result)):
        duplicates = sorted({name for name in result if result.count(name) > 1})
        raise SystemExit(f"duplicate public declarations: {duplicates}")
    return result


def main() -> None:
    paths = sorted(COMPONENTS.glob("[0-9][0-9]_*.inc.lean"))
    if not paths:
        raise SystemExit("no numbered components found")
    chunks = [HEADER]
    manifest = []
    for path in paths:
        text = path.read_text(encoding="utf-8")
        for line_no, line in enumerate(text.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith("import ") or stripped.startswith("set_option "):
                raise SystemExit(f"component-level import/option: {path}:{line_no}")
        chunks.append(f"\n/-! ## Integrated component: `{path.name}` -/\n\n")
        chunks.append(text.rstrip() + "\n")
        manifest.append({
            "component": path.name,
            "bytes": len(text.encode("utf-8")),
            "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
        })
    declarations = public_declarations("".join(chunks))
    axiom_commands = "".join(f"\n#print axioms {name}\n" for name in declarations)
    target_text = "".join(chunks) + axiom_commands
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    TARGET.write_text(target_text, encoding="utf-8")
    report = {
        "target": str(TARGET.relative_to(ROOT)),
        "sha256": hashlib.sha256(target_text.encode("utf-8")).hexdigest(),
        "bytes": len(target_text.encode("utf-8")),
        "public_declaration_count": len(declarations),
        "public_declarations": declarations,
        "components": manifest,
    }
    (ROOT / "checks/assembly.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
