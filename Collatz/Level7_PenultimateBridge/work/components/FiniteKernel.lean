import Mathlib

/-!
# Autonomous finite-kernel component for Level 7

This file proves two different things, and keeps them separate:

* an affine correction bound `n ≤ 572` for period at most `19`;
* an ordinary-`decide` certificate for the *actual* accelerated orbit on the
  resulting finite rectangle.

The conclusion is only exclusion of nontrivial positive cycles with a period
at most `19`.  It is not a proof of `OnlyTrivialPositiveCycles`, nor of the
Collatz conjecture.  An explicit affine countermodel shows why the arithmetic
bound alone cannot replace the orbit certificate.  No native decision
procedure or project-level import is used.
-/

set_option warningAsError true

namespace CollatzLevel7FiniteKernel

/-- The Terras--Lagarias accelerated map, exactly as in Levels 3 and 6. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Number of odd terms before time `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

/-- Böhm--Sontacchi additive correction; there is no truncated subtraction. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if acceleratedOrbit n k % 2 = 0 then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

theorem cycleCorrection_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleCorrection n (k + 1) = cycleCorrection n k := by
  simp [cycleCorrection, h]

theorem cycleCorrection_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleCorrection n (k + 1) = 3 * cycleCorrection n k + 2 ^ k := by
  simp [cycleCorrection, h]

/-- The exact affine orbit identity, proved directly in `ℕ`. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correction (n : ℕ) :
    ∀ k : ℕ, 2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · have hstep : 2 * acceleratedStep (acceleratedOrbit n k) =
            acceleratedOrbit n k := by
          simp only [acceleratedStep, h, ↓reduceIte]
          omega
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_even h,
          cycleCorrection_succ_of_even h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * acceleratedOrbit n k := by rw [hstep]
          _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := ih
      · have hstep : 2 * acceleratedStep (acceleratedOrbit n k) =
            3 * acceleratedOrbit n k + 1 := by
          simp only [acceleratedStep, h, ↓reduceIte]
          omega
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd h,
          cycleCorrection_succ_of_odd h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by
            rw [pow_succ]
            linear_combination (2 ^ k) * hstep
          _ = 3 * (3 ^ cycleOdds n k * n + cycleCorrection n k) + 2 ^ k := by
            rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
              (3 * cycleCorrection n k + 2 ^ k) := by ring

/-- The additive equation attached to an actual closed orbit. -/
theorem cycle_eq_add {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    2 ^ k * n = 3 ^ cycleOdds n k * n + cycleCorrection n k := by
  simpa [hcycle] using two_pow_mul_orbit_eq_three_pow_mul_add_correction n k

/-- There are at most `k` odd steps before time `k`. -/
theorem cycleOdds_le (n : ℕ) (k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h]
        exact ih.trans (Nat.le_succ k)
      · rw [cycleOdds_succ_of_odd h]
        exact Nat.succ_le_succ ih

/-- Sharp subtraction-free scaled correction bound from Level 6. -/
theorem cycleCorrection_scaled_bound (n : ℕ) (k : ℕ) :
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
      3 ^ cycleOdds n k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h, cycleCorrection_succ_of_even h]
        calc
          2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ (k + 1)) ≤
              2 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            nlinarith [Nat.zero_le (2 ^ cycleOdds n k * cycleCorrection n k)]
          _ ≤ 2 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ cycleOdds n k * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring
      · rw [cycleOdds_succ_of_odd h, cycleCorrection_succ_of_odd h]
        calc
          2 ^ (cycleOdds n k + 1) *
                (3 * cycleCorrection n k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            ring
          _ ≤ 6 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (cycleOdds n k + 1) * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring

/-- Abstract affine data.  These hypotheses do not say that `S` and `C` came
from a parity word, much less from the actual Collatz orbit. -/
def AffineCycleData (n k S C : ℕ) : Prop :=
  2 ^ k * n = 3 ^ S * n + C ∧
    2 ^ S * (C + 2 ^ k) ≤ 3 ^ S * 2 ^ k

/-- Finite affine/divisibility arithmetic gives the uniform bound `n ≤ 572`.
The worst case is `k = 16`, `S = 10`; no real logarithm or division is used. -/
theorem affine_cycle_le_572_of_period_le_19 {n k S C : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hk19 : k ≤ 19) (hSk : S ≤ k)
    (hdata : AffineCycleData n k S C) : n ≤ 572 := by
  rcases hdata with ⟨heq, hbound⟩
  have hS19 : S ≤ 19 := hSk.trans hk19
  interval_cases hSval : S <;> interval_cases k <;>
    norm_num at heq hbound ⊢ <;> omega

/-- An actual closed orbit supplies the abstract affine data with its own odd
count and correction. -/
theorem affineCycleData_of_cycle {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    AffineCycleData n k (cycleOdds n k) (cycleCorrection n k) :=
  ⟨cycle_eq_add hcycle, cycleCorrection_scaled_bound n k⟩

/-- Uniform height bound for an actual positive closed orbit of period at most
`19`.  This theorem alone does not exclude any orbit. -/
theorem cycle_le_572_of_period_le_19 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk19 : k ≤ 19) (hcycle : acceleratedOrbit n k = n) : n ≤ 572 := by
  exact affine_cycle_le_572_of_period_le_19 hn hk hk19 (cycleOdds_le n k)
    (affineCycleData_of_cycle hcycle)

set_option maxRecDepth 1000000 in
/-- Exhaustive actual-orbit certificate.  The proof is ordinary kernel
`decide`; no external or code-generating decision procedure is used. -/
theorem smallPeriod19_fin_certificate :
    ∀ n : Fin 573, ∀ k : Fin 20,
      3 ≤ n.val → 1 ≤ k.val → acceleratedOrbit n.val k.val ≠ n.val := by
  set_option maxHeartbeats 4000000 in
    decide

/-- Actual-orbit exclusion for every value at least three and every positive
period at most `19`. -/
theorem no_cycle_of_three_le_of_period_le_19 {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hk19 : k ≤ 19) : acceleratedOrbit n k ≠ n := by
  intro hcycle
  have hn572 : n ≤ 572 :=
    cycle_le_572_of_period_le_19 (by omega) (by omega) hk19 hcycle
  have hcert := smallPeriod19_fin_certificate
    (⟨n, by omega⟩ : Fin 573) (⟨k, by omega⟩ : Fin 20) hn hk
  exact hcert hcycle

/-- Both representatives of the trivial accelerated two-cycle survive the
finite exclusion. -/
theorem trivial_cycle_witnesses_preserved :
    (acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1) ∧
      (acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1) := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds]

/-- The only positive points having an accelerated period between one and
`19` are `1` and `2`.  Longer periods are not addressed. -/
theorem eq_one_or_two_of_cycle_of_period_le_19 {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hk19 : k ≤ 19) (hcycle : acceleratedOrbit n k = n) :
    n = 1 ∨ n = 2 := by
  by_cases hn3 : 3 ≤ n
  · exact (no_cycle_of_three_le_of_period_le_19 hn3 hk hk19 hcycle).elim
  · omega

/-- This abstract affine model has `n ≥ 3`, so affine/divisibility checks are
not, by themselves, actual-orbit exclusion. -/
theorem affine_countermodel_3_5_3_15 : AffineCycleData 3 5 3 15 := by
  norm_num [AffineCycleData]

/-- The same numerical parameters do not describe a closed actual orbit. -/
theorem affine_countermodel_actual_orbit : acceleratedOrbit 3 5 = 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep]

/-- The affine countermodel also has the wrong actual odd count and correction. -/
theorem affine_countermodel_actual_parameters :
    cycleOdds 3 5 = 2 ∧ cycleCorrection 3 5 = 5 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]

/-- The affine height bound is attained at the worst parameters `(k,S)=(16,10)`.
This is an abstract arithmetic witness, not an actual closed orbit. -/
theorem affine_bound_sharp_witness : AffineCycleData 572 16 10 3710564 := by
  norm_num [AffineCycleData]

/-- Increasing that witness to `573` violates the scaled correction bound, so
`572` is the exact integer cutoff for the abstract finite arithmetic. -/
theorem affine_bound_sharp_failure : ¬ AffineCycleData 573 16 10 3717051 := by
  norm_num [AffineCycleData]

/-- The denominator-`19` continued-fraction ratio is `12 / 19`. -/
theorem denominator_19_ratio : (12 / 19 : ℚ).den = 19 := by
  norm_num

/-- The denominator-`19` convergent is on the wrong side for a positive
correction: `2^19 < 3^12`.  This is only an integer power check, not the
actual-orbit period-`19` certificate above. -/
theorem denominator_19_ratio_has_negative_gap : 2 ^ 19 < 3 ^ 12 := by
  norm_num

/-- More generally, an actual positive closed orbit of period `19` has at most
`11` odd steps. -/
theorem cycleOdds_le_11_of_period_19 {n : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n 19 = n) : cycleOdds n 19 ≤ 11 := by
  by_contra! h
  have h12 : 12 ≤ cycleOdds n 19 := by omega
  have hpow : 3 ^ 12 ≤ 3 ^ cycleOdds n 19 :=
    Nat.pow_le_pow_right (by norm_num) h12
  have hgap : 2 ^ 19 < 3 ^ cycleOdds n 19 :=
    denominator_19_ratio_has_negative_gap.trans_le hpow
  have hmul : 2 ^ 19 * n < 3 ^ cycleOdds n 19 * n :=
    Nat.mul_lt_mul_of_pos_right hgap hn
  have heq := cycle_eq_add hcycle
  omega

#print axioms CollatzLevel7FiniteKernel.affine_cycle_le_572_of_period_le_19
#print axioms CollatzLevel7FiniteKernel.smallPeriod19_fin_certificate
#print axioms CollatzLevel7FiniteKernel.no_cycle_of_three_le_of_period_le_19
#print axioms CollatzLevel7FiniteKernel.eq_one_or_two_of_cycle_of_period_le_19
#print axioms CollatzLevel7FiniteKernel.affine_countermodel_3_5_3_15
#print axioms CollatzLevel7FiniteKernel.affine_bound_sharp_witness
#print axioms CollatzLevel7FiniteKernel.cycleOdds_le_11_of_period_19

end CollatzLevel7FiniteKernel
