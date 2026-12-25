#!/usr/bin/env python3
"""Assemble verified Level 3 components without changing their proof terms."""
from pathlib import Path
import re

LEVEL = Path(__file__).resolve().parents[1]
ROOT = LEVEL.parents[1]
COMP = LEVEL / "work" / "components"
OUT = LEVEL / "CollatzDiophantineRigidity.lean"


def body(name: str, namespace: str) -> str:
    text = (COMP / name).read_text()
    text = re.sub(r"(?m)^import .*\n", "", text)
    text = text.split(f"\nend {namespace}\n", 1)[0].strip()
    text = text.replace(f"namespace {namespace}\n", "")
    return "\n".join(line for line in text.splitlines()
                     if not line.startswith("#print axioms"))


cycle = body("CycleEquation.lean", "CollatzRigidity")
extras = body("CycleExtras.lean", "CollatzDiophantineRigidity")
sharp = body("SharpBound.lean", "CollatzDiophantineRigidity")
log = body("LogReduction.lean", "CollatzDiophantine")
modal = body("Modal.lean", "CollatzLevel3Modal")
conditional = body("Conditional.lean", "CollatzDiophantineRigidity")
# The brief uses real Baker parameters; the power is therefore real `rpow`.
conditional = conditional.replace("D : ℕ", "D : ℝ")
# Reuse the root accelerated map in the modal component.
modal = modal.replace("/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/\ndef acceleratedStep (n : ℕ) : ℕ :=\n  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2\n\n", "")

header = r'''import Mathlib

/-!
# Level 3: exact cycle arithmetic, Diophantine hypotheses and modal transfer

This autonomous module separates unconditional arithmetic [P], conditional
consequences [C], and explicit open hypotheses [H]. It does not assert the
Collatz conjecture and uses no meta-theoretic assumption beyond ordinary Lean
and Mathlib.

The primary cycle equation is derived first in the integers. The single-odd-
step classification preserves both trivial witnesses `(1,2,0)` and `(2,2,1)`;
oddness of the starting point is what selects `n = 1`. The dyadic-to-pointwise
direction is not claimed for arbitrary predicates.
-/

namespace CollatzDiophantineRigidity
'''

text = "\n\n".join([
    header,
    cycle,
    "def oddCount (n k : ℕ) : ℕ := cycleOdds n k",
    extras,
    sharp,
    "namespace LogReduction\n" + log + "\nend LogReduction",
    "namespace Modal\n" + modal + "\nend Modal",
    "namespace Conditional\n" + conditional + "\nend Conditional",
    r'''
/-- Public aliases matching the Level 1/2 conventions. -/
def NoDivergentOrbitHypothesis : Prop := Modal.NoDivergentOrbitHypothesis
def BoxPointwise (P : ℕ → Prop) : Prop := Modal.BoxPointwise P
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop :=
  Modal.BoxQuantDyadic k p P
def BoxAsDyadic (P : ℕ → Prop) : Prop := Modal.BoxAsDyadic P
def BoxAsDyadicFamily (P : ℕ → ℕ → Prop) : Prop :=
  Modal.BoxAsDyadicFamily P
def BoxPointwiseTransferHypothesis (P : ℕ → Prop) : Prop :=
  Modal.BoxPointwiseTransferHypothesis P

/-- Pointwise necessity implies asymptotic dyadic necessity. -/
theorem boxAsDyadic_of_boxPointwise {P : ℕ → Prop}
    (hP : BoxPointwise P) : BoxAsDyadic P :=
  Modal.boxAsDyadic_of_boxPointwise hP

/-- The inverse direction is retained only as an explicit [H] interface. -/
theorem boxPointwise_of_boxAsDyadic {P : ℕ → Prop}
    (H : BoxPointwiseTransferHypothesis P) (h : BoxAsDyadic P) :
    BoxPointwise P :=
  Modal.boxPointwise_of_boxAsDyadic H h

/-- Real-parameter effective Baker hypothesis, with a real power in its bound. -/
def BakerEffectiveGapHypothesis (c κ : ℝ) : Prop :=
  Conditional.BakerEffectiveGapHypothesis c κ

/-- Canonical extraction: period, odd count and exact correction all come from
one and the same periodic point. -/
noncomputable def canonicalCycleEquationExtraction :
    Conditional.NontrivialCycleEquationExtraction Conditional.acceleratedStep := by
  intro x hx _hx2
  let p := Classical.choose hx.2
  have hp : 0 < p := (Classical.choose_spec hx.2).1
  have hper : Conditional.acceleratedStep^[p] x = x :=
    (Classical.choose_spec hx.2).2
  exact {
    k := p
    S := cycleOdds x p
    c := cycleCorrection x p
    correction_pos := cycleCorrection_pos_of_cycleOdds_pos
      (cycleOdds_pos_of_cycle hx.1 hp hper)
    equation := by
      change 2 ^ p * x = 3 ^ cycleOdds x p * x + cycleCorrection x p
      exact cycle_eq_add hper
  }

/-- The open correction-exclusion inequality for the canonical cycle witness. -/
def NontrivialCycleExclusionBound (c κ : ℝ) : Prop :=
  Conditional.NontrivialCycleExclusionBound c κ canonicalCycleEquationExtraction

/-- [C] No positive periodic point outside the trivial two-cycle can satisfy
both the effective Baker gap and the witness-specific correction exclusion. -/
theorem no_nontrivial_cycle_of_diophantine_gap {c κ : ℝ}
    (hB : BakerEffectiveGapHypothesis c κ)
    (hexclude : NontrivialCycleExclusionBound c κ) :
    Conditional.OnlyTrivialPositiveCycles Conditional.acceleratedStep :=
  Conditional.onlyTrivialPositiveCycles_of_baker hB
    canonicalCycleEquationExtraction hexclude

/-- [C] Global convergence from no-divergence and effective Diophantine rigidity. -/
theorem collatz_global_convergence_of_rigidity
    (hb : NoDivergentOrbitHypothesis) {c κ : ℝ}
    (hB : BakerEffectiveGapHypothesis c κ)
    (hexclude : NontrivialCycleExclusionBound c κ) :
    ∀ n : ℕ, 0 < n → Conditional.ReachesOne Conditional.acceleratedStep n := by
  have hb' : Conditional.NoDivergentOrbitHypothesis := by
    intro n hn
    exact hb n hn
  exact Conditional.reachesOne_of_noDivergent_and_baker hb' hB
    canonicalCycleEquationExtraction hexclude
''',
    "end CollatzDiophantineRigidity\n",
])
OUT.write_text(text)

names = []
for match in re.finditer(r"^(?:@\[simp\]\s*)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)", text, re.M):
    name = match.group(1)
    if name not in names:
        names.append(name)
# Determine the currently open namespace by tracking namespace/end lines.
namespace_stack = ["CollatzDiophantineRigidity"]
current = []
qualified = []
for line in text.splitlines():
    stripped = line.strip()
    if stripped.startswith("namespace "):
        current.append(stripped.split()[1])
    elif stripped in {"end LogReduction", "end Modal", "end Conditional"}:
        if current:
            current.pop()
    match = re.match(r"(?:@\[simp\]\s*)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)", stripped)
    if match:
        qualified.append(".".join(current + [match.group(1)]))
with OUT.open("a") as f:
    f.write("\n-- Mechanical dependency audit of every public named theorem/lemma.\n")
    for name in qualified:
        f.write(f"#print axioms {name}\n")
print(f"Wrote {OUT.relative_to(ROOT)} with {len(qualified)} axiom checks")
