import Collatz.Level8_CompleteCollatzConjecture.work.components.CycleCore
import Collatz.Level8_CompleteCollatzConjecture.work.components.FiniteKernel
import Collatz.Level8_CompleteCollatzConjecture.work.components.SharpDelta
import Collatz.Level8_CompleteCollatzConjecture.work.components.BakerRhin
import Collatz.Level8_CompleteCollatzConjecture.work.components.MasterEquivalences

/-!
# Conditional closure from a diophantine cycle frontier and descent

The cycle package has two explicit components: the numerical Baker lower
bound/finite exclusion and `SharpCorrectionComparison` for the same actual
cycle witness.  The divergence package is `LyapunovDescentHypothesis`.  No
inhabitant of either open problem is constructed.
-/

namespace CollatzMasterFrontier

open CollatzMasterCore
open CollatzLevel7BakerRhinAudit

set_option warningAsError true

/-- Actual-orbit exclusion for all positive periods at most `K0`. -/
def FinitePositiveCycleExclusion (K0 : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k ≤ K0 →
    acceleratedOrbit n k = n → n = 1 ∨ n = 2

/-- [H] Numerical Baker lower bound and finite actual-orbit exclusion. -/
structure EffectiveBakerLogLinearBound (K0 : ℕ) (c kappa : ℝ) : Prop where
  K0_ge_twelve : 12 ≤ K0
  c_pos : 0 < c
  kappa_pos : 0 < kappa
  log_linear_lower : ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k →
    3 ^ S < 2 ^ k → c / (k : ℝ) ^ kappa ≤
      (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3
  finite_cycle_exclusion : FinitePositiveCycleExclusion K0

/-- Actual large-period data, with the odd count definitionally tied to the
closed accelerated orbit. -/
def ActualLargeCycleData (K0 : ℕ) (n k S : ℕ) : Prop :=
  3 ≤ n ∧ K0 < k ∧ acceleratedOrbit n k = n ∧ S = cycleOdds n k

/-- The two cycle-side obligations, including the reverse comparison on the
same actual witness. -/
def DiophantineCycleFrontier (K0 : ℕ) (c kappa : ℝ) : Prop :=
  EffectiveBakerLogLinearBound K0 c kappa ∧
    SharpCorrectionComparison c kappa (ActualLargeCycleData K0)

/-- [H] Positive-time Lyapunov descent for the actual accelerated map. -/
def LyapunovDescentHypothesis : Prop :=
  CollatzMaster.StrictDescent acceleratedStep

/-- The requested two open problem groups: cycles and divergence. -/
structure DiophantineDescentFrontier (K0 : ℕ) (c kappa : ℝ) : Prop where
  cycles : DiophantineCycleFrontier K0 c kappa
  divergence : LyapunovDescentHypothesis

/-- Equality of the autonomous finite-kernel and cycle-core steps. -/
theorem finite_acceleratedStep_eq :
    acceleratedStep = CollatzLevel7FiniteKernel.acceleratedStep := by
  funext n
  rfl

/-- Equality of their orbits, after the step equality. -/
theorem finite_acceleratedOrbit_eq (n k : ℕ) :
    acceleratedOrbit n k = CollatzLevel7FiniteKernel.acceleratedOrbit n k := by
  unfold acceleratedOrbit CollatzLevel7FiniteKernel.acceleratedOrbit
  rw [finite_acceleratedStep_eq]

/-- [P] The finite kernel supplies finite actual-orbit exclusion at `K0 = 19`. -/
theorem finitePositiveCycleExclusion_19 : FinitePositiveCycleExclusion 19 := by
  intro n k hn hk hk19 hcycle
  apply CollatzLevel7FiniteKernel.eq_one_or_two_of_cycle_of_period_le_19 hn hk hk19
  rw [← finite_acceleratedOrbit_eq]
  exact hcycle

/-- Baker lower bound plus the same-witness sharp comparison excludes every
positive nontrivial cycle, both convergent and nonconvergent. -/
theorem onlyTrivialPositiveCycles_of_diophantineCycleFrontier {K0 : ℕ} {c kappa : ℝ}
    (H : DiophantineCycleFrontier K0 c kappa) :
    CollatzMaster.OnlyTrivialPositiveCycles acceleratedStep := by
  rcases H with ⟨HB, Hcompare⟩
  intro n hnperiodic
  rcases hnperiodic with ⟨hn, k, hk, hcycle⟩
  change acceleratedOrbit n k = n at hcycle
  by_cases hn3 : 3 ≤ n
  · by_cases hk0 : k ≤ K0
    · exact HB.finite_cycle_exclusion n k hn hk hk0 hcycle
    · have hkK : K0 < k := by omega
      have hS : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hn hk hcycle
      have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
      have hcpos : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
      have hpowR : (3 : ℝ) ^ cycleOdds n k < (2 : ℝ) ^ k :=
        (cycleCorrection_pos_iff_gap_pos hn hcycle).mp hcpos
      have hpow : 3 ^ cycleOdds n k < 2 ^ k := by exact_mod_cast hpowR
      have hlo := HB.log_linear_lower k (cycleOdds n k) hkK hS hSk hpow
      have hup : CollatzLevel7SharpDelta.logDelta k (cycleOdds n k) <
          ((2 : ℝ) ^ (k - cycleOdds n k) - 1) / 4 := by
        apply CollatzLevel7SharpDelta.logDelta_lt_two_pow_sub_one_div_four hn3 hpow
        · simpa [Nat.mul_comm] using cycle_eq_sub hcycle
        · exact cycleCorrection_bound n k
      have hdata : ActualLargeCycleData K0 n k (cycleOdds n k) :=
        ⟨hn3, hkK, hcycle, rfl⟩
      have hcmp : ((2 : ℝ) ^ (k - cycleOdds n k) - 1) / 4 ≤
          c / (k : ℝ) ^ kappa := by
        simpa [SharpCorrectionComparison, SameWitnessComparison, SharpLinearUpper] using
          Hcompare n k (cycleOdds n k) hdata
      unfold CollatzLevel7SharpDelta.logDelta at hup
      linarith
  · omega

/-- The trivial tail based at one is bounded. -/
theorem core_one_bounded : CollatzMaster.BoundedOrbit acceleratedStep 1 := by
  apply CollatzMaster.boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Conditional reaches-one from the two open problem groups, before converting
between the autonomous core and master namespaces. -/
theorem reachesOne_of_diophantineDescentFrontier {K0 : ℕ} {c kappa : ℝ}
    (H : DiophantineDescentFrontier K0 c kappa) (n : ℕ) (hn : 0 < n) :
    CollatzMaster.ReachesOne acceleratedStep n := by
  have hbounded := CollatzMaster.boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hm => acceleratedStep_pos hm) core_one_bounded H.divergence
  exact CollatzMaster.reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) hn (hbounded n hn)
    (onlyTrivialPositiveCycles_of_diophantineCycleFrontier H.cycles)
    (by norm_num [acceleratedStep])

/-- Equality of the cycle-core and master steps. -/
theorem core_acceleratedStep_eq : acceleratedStep = CollatzMaster.acceleratedStep := by
  funext n
  rfl

/-- Equality of the cycle-core and master orbits. -/
theorem core_acceleratedOrbit_eq (n k : ℕ) :
    acceleratedOrbit n k = CollatzMaster.acceleratedOrbit n k := by
  unfold acceleratedOrbit CollatzMaster.acceleratedOrbit
  rw [core_acceleratedStep_eq]

/-- **Conditional final closure.** Once the cycle frontier and Lyapunov descent
are supplied, both canonical Collatz statements follow entirely in ZFC. -/
theorem collatz_of_diophantine_and_descent_frontier {K0 : ℕ} {c kappa : ℝ}
    (H : DiophantineDescentFrontier K0 c kappa) :
    CollatzMaster.AcceleratedCollatzConjecture ∧
      CollatzMaster.StandardCollatzConjecture := by
  have hacc : CollatzMaster.AcceleratedCollatzConjecture := by
    intro n hn
    obtain ⟨k, hk⟩ := reachesOne_of_diophantineDescentFrontier H n (by omega)
    refine ⟨k, ?_⟩
    rw [← core_acceleratedOrbit_eq]
    exact hk
  exact ⟨hacc, CollatzMaster.acceleratedCollatz_iff_standardCollatz.mp hacc⟩

end CollatzMasterFrontier

#print axioms CollatzMasterFrontier.onlyTrivialPositiveCycles_of_diophantineCycleFrontier
#print axioms CollatzMasterFrontier.reachesOne_of_diophantineDescentFrontier
#print axioms CollatzMasterFrontier.collatz_of_diophantine_and_descent_frontier
