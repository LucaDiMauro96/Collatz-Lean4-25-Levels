#!/usr/bin/env python3
"""Assemble the verified autonomous Level 7 components."""
from pathlib import Path
import re

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]
COMP = LEVEL / "work" / "components"
OUT = LEVEL / "CollatzPenultimateBridge.lean"
COMPONENTS = [
    ("BitBalance.lean", "CollatzPenultimateBit"),
    ("Carry.lean", "CollatzLevel7Carry"),
    ("Architecture.lean", "CollatzPenultimateBridge"),
    ("FiniteKernel.lean", "CollatzLevel7FiniteKernel"),
    ("SharpDelta.lean", "CollatzLevel7SharpDelta"),
    ("Countermodels.lean", "CollatzLevel7Countermodels"),
    ("BakerRhin.lean", "CollatzLevel7BakerRhinAudit"),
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
# Level 7: an audited penultimate bridge

This autonomous module separates proved arithmetic [P], conditional closures
[C], and open interfaces [H].  It makes no unconditional Collatz claim.

Two statement boundaries are explicit: the correction/Baker lower bounds need
an additional actual-cycle comparison for cycle exclusion, and the requested
Carry principle is equivalent to Level 8, even when restricted to its
`Nat.size`-only alternative. The two-field closure is proved via Carry;
`EffectiveBakerLogLinearBound` and `smallPeriod19_fin_certificate` belong to
the separate finite/diophantine nontrivial-cycle exclusion branch.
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
