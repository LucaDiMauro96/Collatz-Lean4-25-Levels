import Collatz.Level7_PenultimateBridge.work.components.Core
import Collatz.Level7_PenultimateBridge.work.components.DiophantineAudit

/-!
# Baker lower bound and the additional actual-cycle comparison

`EffectiveBakerLogLinearBound` is the lower-bound/finite-exclusion package
requested in the brief.  It does not contain a hidden full-cycle exclusion.
`EffectiveBakerCycleExclusion` adds the missing upper/lower comparison only for
actual closed accelerated orbits.  Existentials in `Prop` keep the witnesses
shared without attempting to project data out of a proof-irrelevant structure.
-/

namespace CollatzPenultimateBaker

open CollatzPenultimateCore
open CollatzPenultimateDiophantine

set_option warningAsError true

/-- A positive point with a positive, not necessarily minimal, return time. -/
def PositivePeriodicPoint (n : ℕ) : Prop :=
  0 < n ∧ ∃ k : ℕ, 0 < k ∧ acceleratedOrbit n k = n

/-- Every positive periodic point is one of the two trivial values. -/
def OnlyTrivialPositiveCycles : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint n → n = 1 ∨ n = 2

/-- The effective logarithmic lower bound for fixed witnesses. -/
def BakerLowerBound (K0 : ℕ) (c κ : ℝ) : Prop :=
  ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k → 3 ^ S < 2 ^ k →
    c / (k : ℝ) ^ κ ≤ cycleLogForm k S

/-- Exclusion of all positive closed orbits with period at most `K0`. -/
def FiniteCycleExclusion (K0 : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k ≤ K0 →
    acceleratedOrbit n k = n → n = 1 ∨ n = 2

/-- The additional comparison, only for actual closed accelerated orbits.
Abstract affine data are excluded deliberately: the compiled countermodel
shows that quantifying over all such data would be false. -/
def ActualCycleUpperComparison (K0 : ℕ) (c κ : ℝ) : Prop :=
  ∀ n k : ℕ, 3 ≤ n → K0 < k → acceleratedOrbit n k = n →
    unifiedCycleUpper k (cycleOdds n k) < c / (k : ℝ) ^ κ

/-- [H] The effective lower bound and finite exclusion requested in the brief,
with shared existential witnesses and no hidden full-cycle exclusion. -/
def EffectiveBakerLogLinearBound : Prop :=
  ∃ K0 : ℕ, ∃ c κ : ℝ, 12 ≤ K0 ∧ 0 < c ∧ 0 < κ ∧
    BakerLowerBound K0 c κ ∧ FiniteCycleExclusion K0

/-- [H] The sufficient strengthening: the same witnesses also satisfy the
necessary upper/lower comparison for every actual large-period cycle. -/
def EffectiveBakerCycleExclusion : Prop :=
  ∃ K0 : ℕ, ∃ c κ : ℝ, 12 ≤ K0 ∧ 0 < c ∧ 0 < κ ∧
    BakerLowerBound K0 c κ ∧ FiniteCycleExclusion K0 ∧
    ActualCycleUpperComparison K0 c κ

/-- The strengthened cycle-exclusion package contains the requested Baker
lower-bound package; no implication in the reverse direction is asserted. -/
theorem effectiveBakerLogLinearBound_of_cycleExclusion
    (H : EffectiveBakerCycleExclusion) : EffectiveBakerLogLinearBound := by
  rcases H with ⟨K0, c, κ, hK0, hc, hκ, hlower, hfinite, _⟩
  exact ⟨K0, c, κ, hK0, hc, hκ, hlower, hfinite⟩

/-- The sufficient Baker principle excludes every positive nontrivial cycle,
whether or not its odd-count ratio is a continued-fraction convergent. -/
theorem onlyTrivialPositiveCycles_of_effectiveBakerCycleExclusion
    (H : EffectiveBakerCycleExclusion) : OnlyTrivialPositiveCycles := by
  rcases H with ⟨K0, c, κ, _, _, _, hlower, hfinite, hcomparison⟩
  intro n hnperiodic
  rcases hnperiodic with ⟨hn, k, hk, hcycle⟩
  by_cases hn3 : 3 ≤ n
  · by_cases hk0 : k ≤ K0
    · exact hfinite n k hn hk hk0 hcycle
    · have hkK : K0 < k := by omega
      have hS : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hn hk hcycle
      have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
      have hcpos : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
      have hpowR : (3 : ℝ) ^ cycleOdds n k < (2 : ℝ) ^ k :=
        (cycleCorrection_pos_iff_gap_pos hn hcycle).mp hcpos
      have hpow : 3 ^ cycleOdds n k < 2 ^ k := by exact_mod_cast hpowR
      have hlo := hlower k (cycleOdds n k) hkK hS hSk hpow
      have hupper : cycleLogForm k (cycleOdds n k) <
          unifiedCycleUpper k (cycleOdds n k) :=
        cycleLogForm_lt_unifiedCycleUpper_nat hk hn3 (cycle_eq_add hcycle)
          (cycleCorrection_bound n k)
      have hcmp := hcomparison n k hn3 hkK hcycle
      linarith
  · omega

end CollatzPenultimateBaker

#print axioms CollatzPenultimateBaker.effectiveBakerLogLinearBound_of_cycleExclusion
#print axioms CollatzPenultimateBaker.onlyTrivialPositiveCycles_of_effectiveBakerCycleExclusion
