#!/usr/bin/env python3
"""Assemble the verified Level 4 components into one autonomous Lean module."""
from pathlib import Path
import re

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]
COMP = LEVEL / "work" / "components"
OUT = LEVEL / "Collatz2AdicFinitaryBridge.lean"


def body(name: str, namespace: str) -> str:
    text = (COMP / name).read_text()
    text = re.sub(r"(?m)^import .*\n", "", text)
    text = text.split(f"\nend {namespace}\n", 1)[0].strip()
    text = text.replace(f"namespace {namespace}\n", "")
    return "\n".join(line for line in text.splitlines()
                     if not line.startswith("#print axioms"))


residue = body("TwoAdicResidue.lean", "CollatzTwoAdicFinitary")
coherent = body("Coherent.lean", "CollatzFinitaryBridge")
coherent = coherent.replace("open CollatzDeltaErgodic\n", "")
coherent = """
/-- The accelerated Collatz map on natural numbers. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem acceleratedStep_of_even {n : ℕ} (h : n % 2 = 0) :
    acceleratedStep n = n / 2 := by simp [acceleratedStep, h]

theorem acceleratedStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    acceleratedStep n = (3 * n + 1) / 2 := by simp [acceleratedStep, h]
""" + coherent
periodic = body("PeriodicBridge.lean", "CollatzFinitaryBridge")
parity = body("ParityRealization.lean", "CollatzFinitaryBridge")
audit = body("Level4Audit.lean", "CollatzLevel4Audit")
modal = body("FinitaryModal.lean", "CollatzLevel4Finitary")
closure = body("ConditionalClosure.lean", "CollatzLevel4Closure")

header = r'''import Mathlib

/-!
# Level 4: coherent 2-adic integers and the finitary bridge

This autonomous module separates exact projective arithmetic [P], conditional
closure [C], and the new finitary/carry hypotheses [H]. No global Collatz claim
and no custom foundational axiom is made. The source keeps the three earlier
modules independent by copying only the elementary accelerated-map definitions.

The finitary obstruction of the brief is stated with `liminf`. The older
finite-prefix rigidity instead uses `limsup`; these interfaces are not silently
identified. The displayed Level 4 → Level 5 closure takes
`FinitaryCarryObstruction`, `DiophantineFinitePrefixRigidity`, and
`LyapunovDescentHypothesis`, but rigidity plus Lyapunov descent already imply
global convergence by well-founded descent. Under rigidity, Lyapunov descent
is equivalent to the conclusion; the finitary/cycle route is not a weaker
independent convergence hypothesis.

The Euler–Lagarias `parityState` and the finite-word `periodicState` are kept
distinct: no unjustified periodicity assumption identifies them. Likewise,
`binaryBits` reads the `j`-th binary digit with `Nat.testBit`; it is not the
accelerated Collatz parity vector and is not the zeroth bit of each residue.
-/

namespace Collatz2AdicFinitaryBridge
'''

aliases = (LEVEL / "work" / "Integration.txt").read_text()

text = "\n\n".join([
    header,
    "namespace CollatzTwoAdicFinitary\n" + residue + "\nend CollatzTwoAdicFinitary",
    "namespace CollatzFinitaryBridge\n" + coherent + "\nend CollatzFinitaryBridge",
    "namespace CollatzFinitaryBridge\n" + periodic + "\nend CollatzFinitaryBridge",
    "namespace CollatzFinitaryBridge\n" + parity + "\nend CollatzFinitaryBridge",
    "namespace CollatzLevel4Finitary\n" + modal + "\nend CollatzLevel4Finitary",
    "namespace CollatzLevel4Closure\n" + closure + "\nend CollatzLevel4Closure",
    "namespace CollatzLevel4Audit\n" + audit + "\nend CollatzLevel4Audit",
    aliases,
    "end Collatz2AdicFinitaryBridge\n",
])
OUT.write_text(text)
print(f"Wrote {OUT.relative_to(ROOT)}")
