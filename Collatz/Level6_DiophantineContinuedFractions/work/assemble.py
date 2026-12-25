#!/usr/bin/env python3
"""Assemble verified autonomous components into the Level 6 module."""
from pathlib import Path
import re

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]
COMP = LEVEL / "work" / "components"
OUT = LEVEL / "CollatzContinuedFractions.lean"
COMPONENTS = [
    ("Level3Bridge.lean", "CollatzDiophantineRigidity"),
    ("CollatzLevel6Integration.lean", "CollatzLevel6Integration"),
    ("ContinuedFractions.lean", "CollatzLevel6"),
    ("LiteratureApiAudit.lean", "CollatzLevel6LiteratureAudit"),
    ("CorrectionWords.lean", "CollatzLevel6Correction"),
    ("Level3SharpRatio.lean", "CollatzDiophantineRigidity"),
    ("BitLengthBalance.lean", "CollatzLevel6BitBalance"),
    ("Level78Architecture.lean", "CollatzLevel78Architecture"),
    ("SmallPeriod.lean", "CollatzLevel6SmallPeriod"),
    ("IndependentAudit.lean", "CollatzL6IndependentAudit"),
]


def body(name: str, namespace: str) -> str:
    text = (COMP / name).read_text()
    text = re.sub(r"(?m)^import .*\n", "", text)
    lines = []
    for line in text.splitlines():
        if line in {f"namespace {namespace}", f"end {namespace}"}:
            continue
        if line.startswith("#print axioms") or line.startswith("#check "):
            continue
        if line in {"set_option warningAsError true", "set_option autoImplicit false"}:
            continue
        lines.append(line)
    return "\n".join(lines).strip()


header = r'''import Mathlib

/-!
# Level 6: continued fractions, exact cycle bounds and carry balance

This autonomous module distinguishes proved arithmetic [P], conditional
closures [C], and open interfaces [H]. It makes no unconditional Collatz
claim. Correction factors and subcritical cases remain explicit.
-/

set_option warningAsError true
'''
integration = (LEVEL / "work" / "Integration.txt").read_text()
parts = [header]
for filename, namespace in COMPONENTS:
    parts.append(f"namespace {namespace}\n" + body(filename, namespace) +
                 f"\nend {namespace}")
parts.append(integration)
OUT.write_text("\n\n".join(parts))
print(f"Wrote {OUT.relative_to(ROOT)}")
