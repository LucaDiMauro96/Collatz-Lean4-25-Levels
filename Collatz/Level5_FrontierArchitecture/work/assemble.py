#!/usr/bin/env python3
"""Assemble accepted autonomous components into the Level 5 module."""
from pathlib import Path
import re

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]
COMP = LEVEL / "work" / "components"
OUT = LEVEL / "CollatzFrontierReduction.lean"

COMPONENTS = [
    ("BitLengthDynamics.lean", "CollatzLevel5BitLength"),
    ("BoundedBitSupport.lean", "CollatzLevel5Bounded"),
    ("CoherentStabilization.lean", "CollatzLevel5Coherent"),
    ("PeriodicFinitaryObstruction.lean", "CollatzLevel5Periodic"),
    ("Level67Architecture.lean", "CollatzFrontierReduction"),
    ("RefinedCarry.lean", "CollatzFrontierReduction"),
    ("FrontierCountermodels.lean", "CollatzFrontierCountermodels"),
    ("FrontierAudit.lean", "CollatzFrontierAudit"),
]


def body(name: str, namespace: str) -> str:
    text = (COMP / name).read_text()
    text = re.sub(r"(?m)^import .*\n", "", text)
    text = text.split(f"\nend {namespace}\n", 1)[0].strip()
    text = text.replace(f"namespace {namespace}\n", "")
    lines = []
    for line in text.splitlines():
        if line.startswith("#print axioms"):
            continue
        if line in {"set_option warningAsError true", "set_option autoImplicit false"}:
            continue
        lines.append(line)
    return "\n".join(lines)


header = r'''import Mathlib

/-!
# Level 5: frontier architecture and constructive reductions

This autonomous module separates proved reductions [P], conditional closures
[C], and open interfaces [H]. It makes no unconditional Collatz claim. The
ordinary binary observable `Nat.testBit` is kept distinct from accelerated
orbit parity, and `liminf` is not identified with `limsup`.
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
