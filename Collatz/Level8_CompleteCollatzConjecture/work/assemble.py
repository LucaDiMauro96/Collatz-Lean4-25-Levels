#!/usr/bin/env python3
"""Assemble the master module from autonomous proof sources, without imports."""
from pathlib import Path
import re

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]
OUT = LEVEL / "CollatzMasterArchitecture.lean"
PRIOR = [
    "Collatz/Level1_TerrasDensity/Standalone/CollatzDeltaErgodic.lean",
    "Collatz/Level2_SublinearEntropy/CollatzSublinearEntropy.lean",
    "Collatz/Level4_2AdicFinitaryBridge/Collatz2AdicFinitaryBridge.lean",
    "Collatz/Level5_FrontierArchitecture/CollatzFrontierReduction.lean",
    "Collatz/Level6_DiophantineContinuedFractions/CollatzContinuedFractions.lean",
    "Collatz/Level7_PenultimateBridge/CollatzPenultimateBridge.lean",
]
NEW = [
    "StandardEquivalence.lean",
    "MasterEquivalences.lean",
    "DiophantineFrontierV2.lean",
    "FrontierAdapter.lean",
    "Hierarchy.lean",
]


def body(path: Path) -> str:
    text = path.read_text()
    text = re.sub(r"(?m)^import .*\n", "", text)
    lines = []
    for line in text.splitlines():
        stripped = line.lstrip()
        if stripped.startswith("#print axioms") or stripped.startswith("#check "):
            continue
        if line == "set_option warningAsError true":
            continue
        lines.append(line)
    return "\n".join(lines).strip()


header = r'''import Mathlib

/-!
# Level 8: master Collatz architecture

This module assembles proof terms from the autonomous earlier levels and adds
exact standard/accelerated equivalences, master structural equivalences, an
explicit conditional diophantine-descent closure, and a kernel-instantiated
hierarchy record.  No open principle is inhabited and no unconditional
Collatz theorem is asserted.
-/

set_option warningAsError true
'''
parts = [header]
parts.extend(body(ROOT / path) for path in PRIOR)
parts.extend(body(LEVEL / "work" / "components" / name) for name in NEW)
OUT.write_text("\n\n".join(parts) + "\n")
print(f"Wrote {OUT.relative_to(ROOT)}")
