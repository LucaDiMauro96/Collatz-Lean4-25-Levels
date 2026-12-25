#!/usr/bin/env python3
"""Audit imports and forbidden constructs in the integrated Lean source."""
from pathlib import Path
import json
import re

LEVEL = Path(__file__).resolve().parents[2]
SOURCE = LEVEL / "CollatzBitRunSieve.lean"


def strip_comments(text: str) -> str:
    out, depth, i = [], 0, 0
    while i < len(text):
        if depth == 0 and text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                break
            out.append("\n")
            i = end + 1
        elif text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        else:
            ch = text[i]
            out.append(ch if depth == 0 or ch == "\n" else " ")
            i += 1
    if depth:
        raise SystemExit("Unclosed Lean block comment")
    return "".join(out)


code = strip_comments(SOURCE.read_text())
imports = re.findall(r"(?m)^\s*import\s+(\S+)\s*$", code)
if imports != ["Mathlib"]:
    raise SystemExit(f"Import failure: expected exactly ['Mathlib'], got {imports}")
forbidden = {}
for token in ("sorry", "admit", "native_decide", "opaque", "unsafe"):
    hits = [i for i, line in enumerate(code.splitlines(), 1)
            if re.search(rf"(?<![A-Za-z0-9_]){token}(?![A-Za-z0-9_])", line)]
    if hits:
        forbidden[token] = hits
custom_axioms = [i for i, line in enumerate(code.splitlines(), 1)
                 if re.match(r"^\s*(?:private\s+|protected\s+)?axiom\s", line)]
if custom_axioms:
    forbidden["axiom"] = custom_axioms
if forbidden:
    raise SystemExit(f"Forbidden constructs: {forbidden}")
if "set_option warningAsError true" not in code:
    raise SystemExit("warningAsError is not enabled")
for name in ("acceleratedStep", "acceleratedOrbit"):
    count = len(re.findall(rf"(?m)^def {name}\s", code))
    if count != 1:
        raise SystemExit(f"Expected exactly one definition of {name}, got {count}")
summary = {
    "source": SOURCE.name,
    "lines": len(code.splitlines()),
    "imports": imports,
    "warningAsError": True,
    "forbidden_constructs": {},
    "custom_axioms": [],
}
summary_path = LEVEL / "checks" / "bit_sieve" / "source-summary.json"
summary_path.parent.mkdir(parents=True, exist_ok=True)
summary_path.write_text(json.dumps(summary, indent=2) + "\n")
print("PASS: sole import Mathlib")
print("PASS: warningAsError enabled")
print("PASS: zero sorry/admit/native_decide/opaque/unsafe/custom axiom declarations "
      "after stripping nested comments")
print("PASS: exactly one acceleratedStep and one acceleratedOrbit definition")
