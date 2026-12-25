import Collatz.Level8_CompleteCollatzConjecture.work.components.DiophantineFrontierV2
import Collatz.Level8_CompleteCollatzConjecture.work.components.MasterEquivalences

/-!
# Exact legacy diophantine/Lyapunov frontier adapter

The direct strict-descent hypothesis is deliberately not used here.  The
legacy Lyapunov hypothesis retains its frequency premise and is applied after
`DiophantineFinitePrefixRigidity`.  The two fields group cycles and divergence;
rigidity remains a separate visible open proposition inside the latter.
-/

namespace CollatzMasterFrontier

open CollatzMasterArchitecture

set_option warningAsError true

/-- Cycle side after the proved finite-period and one-odd exclusions. -/
def DiophantineCycleFrontier (c kappa : ℝ) : Prop :=
  EffectiveBakerLogLinearTail c kappa 19 ∧
    SharpCorrectionComparison c kappa ResidualLargeCycleData

/-- Divergence side, retaining both exact legacy open propositions. -/
def LyapunovFrontier : Prop :=
  DiophantineFinitePrefixRigidity ∧ LyapunovDescentHypothesis

/-- Two open problem groups, without hiding rigidity inside strict descent. -/
structure DiophantineDescentFrontier (c kappa : ℝ) : Prop where
  cycles : DiophantineCycleFrontier c kappa
  divergence : LyapunovFrontier

/-- The V2 and master accelerated steps are equal by their formulas. -/
theorem arch_acceleratedStep_eq :
    acceleratedStep = CollatzMaster.acceleratedStep := by
  funext n
  rfl

/-- The corresponding orbit equality. -/
theorem arch_acceleratedOrbit_eq (n k : ℕ) :
    acceleratedOrbit n k = CollatzMaster.acceleratedOrbit n k := by
  unfold acceleratedOrbit CollatzMaster.acceleratedOrbit
  rw [arch_acceleratedStep_eq]

/-- **Conditional final closure with the exact legacy hypotheses.** The finite
`k ≤ 19` and `S = 1` inputs are discharged in V2. -/
theorem collatz_of_diophantine_and_descent_frontier {c kappa : ℝ}
    (H : DiophantineDescentFrontier c kappa) :
    CollatzMaster.AcceleratedCollatzConjecture ∧
      CollatzMaster.StandardCollatzConjecture := by
  have hacc : CollatzMaster.AcceleratedCollatzConjecture := by
    intro n hn
    obtain ⟨k, hk⟩ := collatz_of_diophantine_and_descent_frontier_proved_finite
      H.cycles.1 H.cycles.2 H.divergence.1 H.divergence.2 n (by omega)
    refine ⟨k, ?_⟩
    rw [← arch_acceleratedOrbit_eq]
    exact hk
  exact ⟨hacc, CollatzMaster.acceleratedCollatz_iff_standardCollatz.mp hacc⟩

/-- The exact legacy rigidity and Lyapunov pair already implies the accelerated
conclusion.  Baker and sharp comparison are therefore redundant for this
combined theorem, though they independently exclude cycles. -/
theorem accelerated_of_legacy_rigidity_and_lyapunov
    (H : LyapunovFrontier) : CollatzMaster.AcceleratedCollatzConjecture := by
  intro n hn
  obtain ⟨k, hk⟩ := acceleratedCollatz_of_rigidity_and_lyapunov
    H.1 H.2 n (by omega)
  refine ⟨k, ?_⟩
  rw [← arch_acceleratedOrbit_eq]
  exact hk

end CollatzMasterFrontier

#print axioms CollatzMasterFrontier.collatz_of_diophantine_and_descent_frontier
#print axioms CollatzMasterFrontier.accelerated_of_legacy_rigidity_and_lyapunov
