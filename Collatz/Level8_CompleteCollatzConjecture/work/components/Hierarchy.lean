import Collatz.Level8_CompleteCollatzConjecture.work.components.FrontierAdapter
import Collatz.Level7_PenultimateBridge.CollatzPenultimateBridge
import Collatz.Level1_TerrasDensity.Standalone.CollatzDeltaErgodic
import Collatz.Level2_SublinearEntropy.CollatzSublinearEntropy
import Collatz.Level4_2AdicFinitaryBridge.Collatz2AdicFinitaryBridge
import Collatz.Level5_FrontierArchitecture.CollatzFrontierReduction
import Collatz.Level6_DiophantineContinuedFractions.CollatzContinuedFractions

/-!
# Kernel-checked hierarchy record

Every field is inhabited by a declaration already proved in this module.  The
`Type` record can therefore include an actual coherent 2-adic witness as well
as proof fields.  It does not contain an inhabitant of the open diophantine or
Lyapunov frontier: only the universally quantified conditional closure.
-/

namespace CollatzMaster

open Filter Topology

set_option warningAsError true

/-- Exact Terras density statement from Level 1. -/
abbrev TerrasDensityClaim : Prop :=
  Tendsto (fun N : ℕ =>
    (((Finset.Ico 2 (2 ^ N)).filter (fun n =>
      ∀ k ≤ N, n ≤ CollatzDeltaErgodic.acceleratedOrbit n k)).card : ℝ) /
    ((Finset.Ico 2 (2 ^ N)).card : ℝ)) atTop (𝓝 0)

/-- Exact expanded density-one statement from Level 2. -/
abbrev KorecDensityClaim (θ : ℝ) : Prop :=
  Tendsto (fun k : ℕ => ((CollatzSublinearEntropy.goodBlock θ k).card : ℝ) /
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ)) atTop (𝓝 1)

/-- Exact integer Böhm–Sontacchi identity from the Level 3 arithmetic core. -/
abbrev BoehmSontacchiClaim : Prop :=
  ∀ n k : ℕ, (2 : ℤ) ^ k *
      (CollatzDiophantineRigidity.acceleratedOrbit n k : ℤ) =
    (3 : ℤ) ^ CollatzDiophantineRigidity.cycleOdds n k * (n : ℤ) +
      CollatzDiophantineRigidity.cycleCorrectionZ n k

/-- Exact constructive finitary pigeonhole from Level 5. -/
abbrev ConstructivePigeonholeClaim : Prop :=
  ∀ {n : ℕ}, CollatzLevel5Bounded.OrbitBounded n →
    ∃ L i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      CollatzLevel5Bounded.acceleratedOrbit
        (CollatzLevel5Bounded.acceleratedOrbit n i) p =
        CollatzLevel5Bounded.acceleratedOrbit n i

/-- Installed Legendre approximation criterion used in Level 6. -/
abbrev LegendreClaim : Prop :=
  ∀ {ξ : ℝ} {q : ℚ}, |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) →
    ∃ j : ℕ, (GenContFract.of ξ).convs j = (q : ℝ)

/-- Exact ordinary-kernel certificate for periods through nineteen. -/
abbrev SmallPeriod19Claim : Prop :=
  ∀ n : Fin 573, ∀ k : Fin 20, 3 ≤ n.val → 1 ≤ k.val →
    CollatzLevel7FiniteKernel.acceleratedOrbit n.val k.val ≠ n.val

/-- Conjunction of the master equivalences proved in this module. -/
abbrev MasterEquivalencesClaim : Prop :=
  (AcceleratedCollatzConjecture ↔ CarryOverflowNonPersistence) ∧
    (AcceleratedCollatzConjecture ↔
      GlobalOrbitBounded ∧ OnlyTrivialPositiveCycles acceleratedStep) ∧
    (AcceleratedCollatzConjecture ↔
      BoxPointwise (fun n => ∃ m, acceleratedOrbit n m = 1))

/-- Final hierarchy record.  Every field is discharged below. -/
structure DeltaZFC_Collatz_Hierarchy : Type where
  terras_density : TerrasDensityClaim
  korec_density_one : ∀ θ : ℝ, CollatzSublinearEntropy.thetaKorec < θ → θ < 1 →
    KorecDensityClaim θ
  boehm_sontacchi : BoehmSontacchiClaim
  coherent_2adic_witness : Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.Coherent2AdicInt
  constructive_pigeonhole : ConstructivePigeonholeClaim
  legendre_criterion : LegendreClaim
  small_period_19 : SmallPeriod19Claim
  standard_equivalence : AcceleratedCollatzConjecture ↔ StandardCollatzConjecture
  master_equivalences : MasterEquivalencesClaim
  /-- The open frontier is an input of this universally quantified closure,
  not an inhabited field of the hierarchy record. -/
  conditional_frontier_closure : ∀ {c kappa : ℝ},
    CollatzMasterFrontier.DiophantineDescentFrontier c kappa →
      AcceleratedCollatzConjecture ∧ StandardCollatzConjecture

/-- The complete, kernel-instantiated hierarchy certificate. -/
def deltaZFC_collatz_hierarchy : DeltaZFC_Collatz_Hierarchy where
  terras_density := CollatzDeltaErgodic.terras_density
  korec_density_one := CollatzSublinearEntropy.korec_dyadic_density_one
  boehm_sontacchi :=
    CollatzDiophantineRigidity.two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ
  coherent_2adic_witness := Collatz2AdicFinitaryBridge.CollatzFinitaryBridge.natTo2Adic 1
  constructive_pigeonhole := CollatzLevel5Bounded.exists_positive_period_of_orbitBounded
  legendre_criterion := CollatzContinuedFractions.legendre_of_exact_hypothesis
  small_period_19 := CollatzLevel7FiniteKernel.smallPeriod19_fin_certificate
  standard_equivalence := acceleratedCollatz_iff_standardCollatz
  master_equivalences := collatz_master_equivalences
  conditional_frontier_closure :=
    CollatzMasterFrontier.collatz_of_diophantine_and_descent_frontier

end CollatzMaster

#print axioms CollatzMaster.deltaZFC_collatz_hierarchy
