#!/usr/bin/env python3
"""Assemble the checked Collatz components into one standalone Lean module."""
from pathlib import Path
import re

C = Path(__file__).resolve().parents[1]
ROOT = C.parents[1]
COMP = C / "work" / "components"
OUT = C / "Standalone" / "CollatzDeltaErgodic.lean"


def body(name: str) -> str:
    text = (COMP / name).read_text()
    text = text.replace("import Mathlib\n", "")
    text = text.split("\nend CollatzDeltaErgodic\n", 1)[0].strip()
    text = text.replace("namespace CollatzDeltaErgodic\n", "")
    return "\n".join(line for line in text.splitlines()
                     if not line.startswith("#print axioms"))


def drop(text: str, start: str, end: str) -> str:
    assert start in text, start
    assert end in text, end
    before, rest = text.split(start, 1)
    _, after = rest.split(end, 1)
    return before + end + after


base = body("Base.lean")

prefix = body("Prefix.lean").replace("letI : NeZero", "let : NeZero")
prefix = drop(prefix, "/-- The accelerated Collatz map:", "/-- The first `k` bits")
# Restore the docstring consumed as the end marker by `drop`.
prefix = prefix.replace("/-- The infinite accelerated parity vector. -/\ndef parityVector (n : ℕ) : ℕ → Bool :=\n  fun k => oddBit (acceleratedStep^[k] n)\n\n", "")

lyap = body("Lyapunov.lean") if (COMP / "Lyapunov.lean").exists() else body("LyapunovSource.lean")
lyap = lyap.replace("collatzAcc", "acceleratedStep")
lyap = drop(lyap, "/-- The Terras map:", "/-- The natural-number odd indicator")
lyap = lyap.replace("oddCount", "oddCountLyapunov")
lyap = lyap.replace("oddIndicator", "oddIndicatorNat")
lyap = drop(lyap, "lemma acceleratedStep_pos", "lemma acceleratedStep_one_le")

cycle = body("Cycle.lean")
cycle = drop(cycle, "/-- The classical Collatz map", "/-- The same observable")
cycle = drop(cycle, "lemma acceleratedStep_pos", "lemma accelerated_orbit_one_bounded")

measure = body("Measure.lean") if (COMP / "Measure.lean").exists() else body("Bernoulli.lean")
measure = drop(measure, "/-- The one-sided shift", "/-- The fair coin")
measure = measure.replace("ih, Nat.succ_eq_add_one,\n", "ih,\n")

density_full = (COMP / "Density.lean").read_text()
density_marker = "/-- The one-step estimate used for Terras density:"
assert density_marker in density_full
density = density_marker + density_full.split(density_marker, 1)[1]
density = density.split("#print axioms", 1)[0]
density = density.replace("namespace CollatzDeltaErgodic\n", "")
density = density.replace("end CollatzDeltaErgodic\n", "")
density = density.replace("Set.mem_setOf_eq", "Set.mem_ofPred_eq")
density = density.replace("simp [div_pow, div_eq_mul_inv]", "simp [div_eq_mul_inv]")
density = density.replace("      field_simp [ne_of_gt hpR]\n      <;> ring",
                          "      field_simp [ne_of_gt hpR]")

extra = r'''
/-!
# Bridge between the finite odd counts

`oddCount` counts through the Boolean observable, while `oddCountLyapunov` is
the natural-indicator form used in Euler's product formula.  They are equal;
the two forms are retained so that each checked proof remains transparent.
-/

lemma oddCountLyapunov_eq_oddCount (n N : ℕ) :
    oddCountLyapunov n N = oddCount n N := by
  unfold oddCountLyapunov oddCount
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : (acceleratedStep^[k] n) % 2 = 1 <;>
    simp [oddIndicatorNat, parityVector, oddBit, acceleratedOrbit, h]

/-- The exact Euler product formula, expressed with the module's public odd count. -/
theorem acceleratedOrbit_eq_eulerProduct {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (acceleratedOrbit n N : ℝ) =
      (n : ℝ) * (3 : ℝ) ^ oddCount n N / (2 : ℝ) ^ N *
        correctionProduct n N := by
  rw [acceleratedOrbit, ← oddCountLyapunov_eq_oddCount]
  exact acceleratedStep_iterate_eq_factorProduct hn N

/-- The finite logarithmic Lyapunov estimate in Cesàro form. -/
theorem log_acceleratedOrbit_sub_log_le_cesaro {n N : ℕ}
    (hn : 1 ≤ n) (hN : 0 < N) :
    Real.log (acceleratedOrbit n N : ℝ) - Real.log n ≤
      (N : ℝ) * (cesaroMean n N * Real.log 3 - Real.log 2) +
        correctionSum n N := by
  rw [acceleratedOrbit, cesaroMean, ← oddCountLyapunov_eq_oddCount]
  exact log_iterate_sub_log_le_cesaro hn hN

/-- Unconditional finite descent when strictly fewer than half the steps are odd. -/
theorem acceleratedOrbit_lt_of_two_oddCount_lt {n N : ℕ} (hn : 1 ≤ n)
    (hN : 2 * oddCount n N < N) : acceleratedOrbit n N < n := by
  rw [← oddCountLyapunov_eq_oddCount] at hN
  exact acceleratedStep_iterate_lt_of_two_oddCountLyapunov_lt hn hN

/-- Uniform finite-prefix/cylinder identity for the Terras parity code. -/
theorem parityPrefix_fraction_eq_cylinder (k : ℕ) (w : Fin k → Bool) :
    (((Finset.range (2 ^ k)).filter fun n => parityPrefix k n = w).card : ℝ≥0∞) /
        (2 ^ k : ℝ≥0∞) = bernMeasure (cylinder w) :=
  rangePrefix_fraction_eq_cylinder_of_card (parityPrefix k) w
    (card_range_parityPrefix_eq k w)

/-!
# Explicit open interfaces: Lyapunov descent and Diophantine rigidity

The following definitions do **not** assert the open statements as theorems.
`DiophantineFinitePrefixRigidity` is the Level 4 exclusion hypothesis requested
in the brief.  `LyapunovDescentHypothesis` isolates the separate implication
from a low upper Cesàro frequency to an actual descent.  The latter is not a
consequence of the coarse estimate `correctionSum ≤ N/3` alone: that estimate
concerns the *coefficient* `3^S/2^N`, whose relation to actual stopping is the
well-known coefficient-stopping-time problem.
-/

/-- The upper Cesàro frequency of odd accelerated steps is below `θ`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < θ

/-- Level 4 hypothesis: the upper Cesàro frequency is below `thetaCrit` for
every positive integer `n > 1`.  This is an asymptotic limsup condition, not a
claim that every finite prefix avoids the symbolic high-frequency set. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- The separate Level 1 descent implication required by the brief.  It is an
input to the conditional boundedness and convergence reductions below, not a
proved assertion.  In contrast, `terras_density` above is an unconditional
asymptotic density theorem and does not discharge this interface. -/
def LyapunovDescentHypothesis : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- Conditional boundedness with both open interfaces visible.  Rigidity gives
the low-frequency premise for every integer; the descent interface converts it
into the well-founded stopping-time hypothesis used by `collatz_bounded_of_descent`. -/
theorem collatz_bounded_of_diophantine_rigidity_and_descent
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 1 ≤ n → OrbitBounded n := by
  have hdesc : ∀ n : ℕ, 1 < n → ∃ k : ℕ, acceleratedStep^[k] n < n := by
    intro n hn
    obtain ⟨N, hN, hdescent⟩ := hD n hn (hR.below_threshold n hn)
    exact ⟨N, hdescent⟩
  intro n hn
  have hbounded := collatz_bounded_of_descent hdesc n hn
  rcases hbounded with ⟨B, hB⟩
  exact ⟨B, fun k => hB k⟩

/-- Conditional convergence with both open interfaces visible.  The descent
interface already yields reaching `1` by strong induction; boundedness is only
its corollary.  This conditional reduction is separate from the unconditional
asymptotic statement `terras_density`, which supplies neither `hR` nor `hD`. -/
theorem collatz_reachesOne_of_diophantine_rigidity_and_descent
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  have hdesc : ∀ n : ℕ, 1 < n → ∃ k : ℕ, acceleratedStep^[k] n < n := by
    intro n hn
    obtain ⟨N, hN, hdescent⟩ := hD n hn (hR.below_threshold n hn)
    exact ⟨N, hdescent⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · exact ⟨0, by simp [hn1]⟩
      · have hnlt : 1 < n := by omega
        obtain ⟨k, hk⟩ := hdesc n hnlt
        have hm : 1 ≤ acceleratedOrbit n k :=
          acceleratedOrbit_pos (by omega) k
        obtain ⟨j, hj⟩ := ih (acceleratedOrbit n k) hk hm
        refine ⟨k + j, ?_⟩
        rw [acceleratedOrbit_add, hj]
'''

header = r'''import Mathlib

/-!
# Collatz: finite symbolic dynamics, Euler estimates and Bernoulli frequencies

This standalone module collects the *proved* Level 1 infrastructure in pure
Lean/Mathlib.  It makes no global Collatz claim.  Every theorem uses only the
ordinary logical axioms reported by `#print axioms`; there are no custom axioms,
unfinished proof holes, or decision procedures outside Lean's trusted kernel.

The final section isolates two hypotheses which the brief does not prove:
actual Lyapunov descent and Diophantine finite-prefix rigidity.  In particular,
a coefficient inequality `3^S < 2^N` is not silently identified with actual
Collatz descent.
-/
'''

text = "\n\n".join([header, "namespace CollatzDeltaErgodic", base, prefix, lyap, cycle, measure, density, extra, "end CollatzDeltaErgodic\n"])
OUT.write_text(text)

# Audit all non-private named theorems/lemmas.  Key equivalences are definitions
# with substantial bijectivity proofs, so include them explicitly as well.
names = []
for match in re.finditer(r"^(?:@\[simp\]\s*)?(?:theorem|lemma)\s+([A-Za-z0-9_']+)", text, re.M):
    name = match.group(1)
    if name not in names:
        names.append(name)
for name in ["parityPrefixFinEquiv", "parityPrefixZModEquiv"]:
    if name not in names:
        names.append(name)
with OUT.open("a") as f:
    f.write("\n-- Mechanical dependency audit of every public named theorem/lemma.\n")
    for name in names:
        f.write(f"#print axioms CollatzDeltaErgodic.{name}\n")
print(f"Wrote {OUT.relative_to(ROOT)} with {len(names)} axiom checks")
