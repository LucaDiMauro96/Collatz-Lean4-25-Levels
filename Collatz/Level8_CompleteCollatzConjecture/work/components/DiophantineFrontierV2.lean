import Mathlib

open Filter Function

/- Merge audit: proved finite/S=1 arithmetic followed by the unique frontier declarations. -/

/-!
# Autonomous finite arithmetic for the Level 8 master architecture

This file keeps three different strengths separate:

* an affine correction bound `n ≤ 572` for period at most `19`;
* an ordinary-`decide` certificate for the *actual* accelerated orbit on the
  resulting finite rectangle;
* the exact zero-odd and one-odd (`S = 1`) classifications for actual closed
  orbits, including both trivial-cycle representatives.

The finite conclusion excludes nontrivial positive cycles only when their
return time is between one and nineteen.  The `S = 1` conclusion concerns only
its stated odd-count case.  Neither is a proof of `OnlyTrivialPositiveCycles`
or of the Collatz conjecture.  Explicit affine countermodels show why the
arithmetic bound alone cannot replace the actual-orbit certificate.  No
external decision procedure or project-level import is used.
-/

set_option warningAsError true

namespace CollatzMasterArchitecture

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

/-- If a prefix has no odd steps, its correction vanishes. -/
theorem cycleCorrection_eq_zero_of_cycleOdds_eq_zero {n k : ℕ}
    (hS : cycleOdds n k = 0) : cycleCorrection n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleOdds_succ_of_odd h] at hS
        omega

/-- Exactly one odd step at time `i` makes the actual-orbit correction exactly
`2 ^ i`.  This is the trajectory form of the Level 3 parity-word lemma. -/
theorem exists_correction_eq_two_pow_of_cycleOdds_eq_one (n : ℕ) :
    ∀ k : ℕ, cycleOdds n k = 1 →
      ∃ i : ℕ, i < k ∧ acceleratedOrbit n i % 2 ≠ 0 ∧
        cycleCorrection n k = 2 ^ i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      intro hcount
      by_cases h : acceleratedOrbit n k % 2 = 0
      · have hprev : cycleOdds n k = 1 := by
          simpa [cycleOdds_succ_of_even h] using hcount
        obtain ⟨i, hi, hodd, hcorr⟩ := ih hprev
        refine ⟨i, Nat.lt_succ_of_lt hi, hodd, ?_⟩
        rw [cycleCorrection_succ_of_even h]
        exact hcorr
      · have hprev : cycleOdds n k = 0 := by
          rw [cycleOdds_succ_of_odd h] at hcount
          omega
        refine ⟨k, Nat.lt_succ_self k, h, ?_⟩
        rw [cycleCorrection_succ_of_odd h,
          cycleCorrection_eq_zero_of_cycleOdds_eq_zero hprev]
        simp

/-- The Diophantine heart of the `S = 1` case.  Both points of the accelerated
`trivial` cycle occur: starting at `1` gives `(n,k,i) = (1,2,0)`, while starting
at `2` gives `(2,2,1)`.  The proof avoids truncated natural subtraction. -/
theorem oneOdd_equation_classification {n k i : ℕ} (hn : 0 < n) (hik : i < k)
    (hcycle : (n : ℤ) * ((2 : ℤ) ^ k - 3) = (2 : ℤ) ^ i) :
    (n = 1 ∧ k = 2 ∧ i = 0) ∨ (n = 2 ∧ k = 2 ∧ i = 1) := by
  have hnZ : 0 < (n : ℤ) := by exact_mod_cast hn
  by_cases hk : k < 2
  · have hk1 : k = 1 := by omega
    have hi0 : i = 0 := by omega
    subst k
    subst i
    norm_num at hcycle
    omega
  · have hk2 : 2 ≤ k := by omega
    have h3pow : 3 ≤ 2 ^ k := by
      have hmono : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
      norm_num at hmono
      omega
    have hdcast : (((2 ^ k - 3 : ℕ) : ℤ)) = (2 : ℤ) ^ k - 3 := by
      rw [Nat.cast_sub h3pow]
      norm_num
    have hnat : n * (2 ^ k - 3) = 2 ^ i := by
      apply Int.ofNat.inj
      change (n : ℤ) * (((2 ^ k - 3 : ℕ) : ℤ)) = (2 : ℤ) ^ i
      rw [hdcast]
      exact hcycle
    have hkpos : 0 < k := by omega
    have heven : 2 ∣ 2 ^ k := dvd_pow_self 2 (Nat.ne_of_gt hkpos)
    have hodd : ¬ 2 ∣ 2 ^ k - 3 := by
      intro hd
      rcases hd with ⟨a, ha⟩
      rcases heven with ⟨b, hb⟩
      have hsub := Nat.sub_add_cancel h3pow
      omega
    have hdvd : 2 ^ k - 3 ∣ 2 ^ i := by
      refine ⟨n, ?_⟩
      simpa [Nat.mul_comm] using hnat.symm
    have hcop : Nat.Coprime (2 ^ k - 3) (2 ^ i) :=
      Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hodd
    have hd1 : 2 ^ k - 3 = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop (dvd_refl _) hdvd
    have hsub := Nat.sub_add_cancel h3pow
    have hp4 : 2 ^ k = 4 := by omega
    have hk_eq : k = 2 := by
      apply Nat.pow_right_injective (a := 2) (by norm_num)
      norm_num
      exact hp4
    subst k
    have hi2 : i < 2 := hik
    interval_cases i <;> norm_num at hnat ⊢ <;> omega

/-- The first `S = 1` witness is the odd step `1 ↦ 2`. -/
theorem oneOdd_equation_witness_one :
    ((1 : ℕ) : ℤ) * ((2 : ℤ) ^ 2 - 3) = (2 : ℤ) ^ 0 := by
  norm_num

/-- The second `S = 1` witness starts at `2`; hence `S = 1` does not force
`n = 1` without an odd-start hypothesis. -/
theorem oneOdd_equation_witness_two :
    ((2 : ℕ) : ℤ) * ((2 : ℤ) ^ 2 - 3) = (2 : ℤ) ^ 1 := by
  norm_num

/-- Full correction-based `S = 1` classification for an actual closed
accelerated orbit, including the location of its unique odd step. -/
theorem oneOdd_cycle_classification {n k : ℕ} (hn : 0 < n)
    (hcount : cycleOdds n k = 1) (hcycle : acceleratedOrbit n k = n) :
    ∃ i : ℕ, i < k ∧ acceleratedOrbit n i % 2 ≠ 0 ∧
      ((n = 1 ∧ k = 2 ∧ i = 0) ∨ (n = 2 ∧ k = 2 ∧ i = 1)) := by
  obtain ⟨i, hi, hodd, hcorr⟩ :=
    exists_correction_eq_two_pow_of_cycleOdds_eq_one n k hcount
  have heqZ : (2 : ℤ) ^ k * (n : ℤ) =
      (3 : ℤ) ^ cycleOdds n k * (n : ℤ) + (cycleCorrection n k : ℤ) := by
    exact_mod_cast cycle_eq_add hcycle
  rw [hcount, hcorr] at heqZ
  norm_num only [pow_one] at heqZ
  push_cast at heqZ
  have heq : (n : ℤ) * ((2 : ℤ) ^ k - 3) = (2 : ℤ) ^ i := by
    linear_combination heqZ
  exact ⟨i, hi, hodd, oneOdd_equation_classification hn hi heq⟩

/-- A positive actual cycle with exactly one odd step is based at `1` or `2`. -/
theorem eq_one_or_two_of_cycle_of_cycleOdds_eq_one {n k : ℕ} (hn : 0 < n)
    (hcount : cycleOdds n k = 1) (hcycle : acceleratedOrbit n k = n) :
    n = 1 ∨ n = 2 := by
  obtain ⟨i, _, _, hclass⟩ := oneOdd_cycle_classification hn hcount hcycle
  rcases hclass with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Oddness of the starting value selects the representative `n = 1`. -/
theorem oneOdd_cycle_start_eq_one_of_odd {n k : ℕ} (hn : 0 < n)
    (hnodd : n % 2 = 1) (hcount : cycleOdds n k = 1)
    (hcycle : acceleratedOrbit n k = n) : n = 1 := by
  obtain ⟨i, _, _, hclass⟩ := oneOdd_cycle_classification hn hcount hcycle
  rcases hclass with h | h <;> omega

/-- A positive-period actual cycle cannot have zero odd steps. -/
theorem zeroOdd_no_positive_cycle {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcount : cycleOdds n k = 0) (hcycle : acceleratedOrbit n k = n) : False := by
  have hcorr := cycleCorrection_eq_zero_of_cycleOdds_eq_zero hcount
  have heq := cycle_eq_add hcycle
  rw [hcount, pow_zero, one_mul, hcorr, add_zero] at heq
  have hpow : 1 < 2 ^ k := Nat.one_lt_pow (Nat.ne_of_gt hk) (by norm_num)
  have hlt : n < 2 ^ k * n := by
    simpa using Nat.mul_lt_mul_of_pos_right hpow hn
  omega

/-- Every positive-period actual cycle has a positive odd count. -/
theorem cycleOdds_pos_of_cycle {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) : 0 < cycleOdds n k := by
  by_contra! hS
  exact zeroOdd_no_positive_cycle hn hk (by omega) hcycle

/-- The proved one-odd-step exclusion principle, with no arbitrary-period
assumption beyond the actual closed orbit and `cycleOdds = 1`. -/
def OneOddPositiveCycleExclusion : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → acceleratedOrbit n k = n →
    cycleOdds n k = 1 → n = 1 ∨ n = 2

theorem oneOddPositiveCycleExclusion : OneOddPositiveCycleExclusion := by
  intro n k hn _hk hcycle hcount
  exact eq_one_or_two_of_cycle_of_cycleOdds_eq_one hn hcount hcycle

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

/-- Actual-orbit exclusion for every positive period at most `K0`.
This predicate does not quantify over arbitrary affine equations. -/
def FinitePositiveCycleExclusion (K0 : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k ≤ K0 →
    acceleratedOrbit n k = n → n = 1 ∨ n = 2

/-- The proved finite exclusion at the exact Level 7 cutoff. -/
theorem finitePositiveCycleExclusion_19 : FinitePositiveCycleExclusion 19 := by
  intro n k hn hk hk19 hcycle
  exact eq_one_or_two_of_cycle_of_period_le_19 hn hk hk19 hcycle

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

/-- Difference form of the actual closed-orbit equation. -/
theorem cycle_eq_sub {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    (2 ^ k - 3 ^ cycleOdds n k) * n = cycleCorrection n k := by
  have h := cycle_eq_add hcycle
  rw [Nat.sub_mul]
  omega


/-- A prefix with an odd step has strictly positive correction. -/
theorem cycleCorrection_pos_of_cycleOdds_pos {n k : ℕ}
    (hS : 0 < cycleOdds n k) : 0 < cycleCorrection n k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleCorrection_succ_of_odd h]
        positivity

/-- Positive actual cycles with an odd step have a strict exponential gap. -/
theorem three_pow_lt_two_pow_of_cycle {n k : ℕ} (_hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    3 ^ cycleOdds n k < 2 ^ k := by
  have hc : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have heq := cycle_eq_sub hcycle
  have hprod : 0 < (2 ^ k - 3 ^ cycleOdds n k) * n := by rwa [heq]
  have hgap : 0 < 2 ^ k - 3 ^ cycleOdds n k := by
    by_contra! hnot
    have hz : 2 ^ k - 3 ^ cycleOdds n k = 0 := by omega
    rw [hz, zero_mul] at hprod
    exact (Nat.lt_irrefl 0) hprod
  omega


/-- Conventional sharp correction bound; `S ≤ k` is discharged internally. -/
theorem cycleCorrection_bound (n : ℕ) (k : ℕ) :
    cycleCorrection n k + 2 ^ k ≤
      3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ cycleOdds n k) _ (by positivity)
  calc
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
        3 ^ cycleOdds n k * 2 ^ k := cycleCorrection_scaled_bound n k
    _ = 2 ^ cycleOdds n k *
        (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k)) := by
      have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- The two-term logarithmic form attached to exponents `k` and `S`. -/
noncomputable def logGap (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The strict linear upper envelope from the sharp correction estimate. -/
noncomputable def SharpLinearUpper (_n k S : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k - S) - 1) / 4

/-- A strict power comparison forces the exponent comparison. -/
theorem exponent_lt_of_three_pow_lt_two_pow {k S : ℕ}
    (hpow : 3 ^ S < 2 ^ k) : S < k := by
  by_contra! hks
  have hbase : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
  have hexponent : 3 ^ k ≤ 3 ^ S := Nat.pow_le_pow_right (by omega) hks
  omega

/-- Exact real cast of the Nat-subtraction cycle equation. -/
theorem cycle_equation_real {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C) :
    (n : ℝ) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) = (C : ℝ) := by
  have heqR : (n : ℝ) * (((2 ^ k - 3 ^ S : ℕ) : ℝ)) = (C : ℝ) := by
    exact_mod_cast heq
  rw [Nat.cast_sub hpow.le] at heqR
  norm_num at heqR ⊢
  exact heqR

/-- Exact real cast of the sharp correction bound. -/
theorem correction_bound_real {k S C : ℕ}
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    (C : ℝ) + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
  have hcorrR : ((C + 2 ^ k : ℕ) : ℝ) ≤
      ((3 ^ S * 2 ^ (k - S) : ℕ) : ℝ) := by exact_mod_cast hcorr
  norm_num at hcorrR ⊢
  exact hcorrR

/-- Subtraction-free bound on the positive exponential gap. -/
theorem scaled_gap_bound {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((n : ℝ) + 1) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) ≤
      (3 : ℝ) ^ S * ((2 : ℝ) ^ (k - S) - 1) := by
  have heqR := cycle_equation_real hpow heq
  have hcorrR := correction_bound_real hcorr
  nlinarith

/-- Normalized-gap consequence of the sharp correction inequality. -/
theorem normalized_gap_le {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ h3 hn1]
  simpa [mul_comm] using scaled_gap_bound hpow heq hcorr

/-- The logarithmic gap is the logarithm of the power ratio. -/
theorem logGap_eq_log_ratio (k S : ℕ) :
    logGap k S = Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rfl

/-- Strict linear bound obtained from `log (1+x) < x` for positive `x`. -/
theorem logGap_lt_linear {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logGap k S < ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hpowR : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by exact_mod_cast hpow
  have hgap : (0 : ℝ) < ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S :=
    div_pos (sub_pos.mpr hpowR) h3
  have hne : 1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≠ 1 := by
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (by linarith :
    (0 : ℝ) < 1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) hne
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  have hdelta : logGap k S =
      Real.log (1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) := by
    rw [logGap_eq_log_ratio, hratio]
  have hloglt : Real.log (1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) <
      ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    convert hlog using 1
    ring
  rw [hdelta]
  exact hloglt.trans_le (normalized_gap_le hpow heq hcorr)

/-- The sharp upper bound for `n ≥ 3`, depending only on `k,S`. -/
theorem logGap_lt_sharpLinearUpper {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logGap k S < SharpLinearUpper n k S := by
  have hQ : (1 : ℝ) < (2 : ℝ) ^ (k - S) := by
    have hSk : S < k := exponent_lt_of_three_pow_lt_two_pow hpow
    have hpos : 0 < k - S := Nat.sub_pos_iff_lt.mpr hSk
    exact one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hpos)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold SharpLinearUpper
  apply (logGap_lt_linear hpow heq hcorr).trans_le
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (by norm_num : (0 : ℝ) < 4)]
  nlinarith



/-- [H] Exact Level 7 numerical Baker bound plus finite exclusions. -/
structure EffectiveBakerLogLinearBound (K0 : ℕ) (c kappa : ℝ) : Prop where
  K0_ge_twelve : 12 ≤ K0
  c_pos : 0 < c
  kappa_pos : 0 < kappa
  log_linear_lower : ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k →
    3 ^ S < 2 ^ k →
      c / (k : ℝ) ^ kappa ≤ logGap k S
  finite_cycle_exclusion : FinitePositiveCycleExclusion K0

/-- [H] The numerical Baker tail without a hidden finite-cycle field. -/
def EffectiveBakerLogLinearTail (c κ : ℝ) (K0 : ℕ) : Prop :=
  0 < c ∧ 0 < κ ∧
    ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k → 3 ^ S < 2 ^ k →
      c / (k : ℝ) ^ κ ≤ logGap k S

/-- Attach a separately proved finite exclusion to a numerical Baker tail. -/
theorem effectiveBakerLogLinearBound_of_tail {K0 : ℕ} {c kappa : ℝ}
    (hK0 : 12 ≤ K0) (hTail : EffectiveBakerLogLinearTail c kappa K0)
    (hfinite : FinitePositiveCycleExclusion K0) :
    EffectiveBakerLogLinearBound K0 c kappa :=
  ⟨hK0, hTail.1, hTail.2.1, hTail.2.2, hfinite⟩

/-- Comparison of lower and upper bounds for the same admissible witness. -/
def SameWitnessComparison (c κ : ℝ)
    (Admissible : ℕ → ℕ → ℕ → Prop) (Upper : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ n k S, Admissible n k S → Upper n k S ≤ c / (k : ℝ) ^ κ

/-- [H] The additional comparison not supplied by Baker's lower bound. -/
def SharpCorrectionComparison (c κ : ℝ)
    (Admissible : ℕ → ℕ → ℕ → Prop) : Prop :=
  SameWitnessComparison c κ Admissible SharpLinearUpper

/-- Actual nontrivial cycles of period greater than the finite cutoff `19`. -/
def NontrivialLargeCycleData (n k S : ℕ) : Prop :=
  3 ≤ n ∧ 19 < k ∧ acceleratedOrbit n k = n ∧ S = cycleOdds n k

/-- A positive point with some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point is one of the two trivial-cycle values. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Baker and the sharp comparison exclude every actual large-period witness. -/
theorem no_nontrivialLargeCycleData {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa NontrivialLargeCycleData)
    {n k S : ℕ} (hdata : NontrivialLargeCycleData n k S) : False := by
  rcases hdata with ⟨hn, hk, hcycle, hS⟩
  subst S
  have hnpos : 0 < n := by omega
  have hkpos : 0 < k := by omega
  have hSpos : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hnpos hkpos hcycle
  have hpow : 3 ^ cycleOdds n k < 2 ^ k :=
    three_pow_lt_two_pow_of_cycle hnpos hcycle hSpos
  have hlower := hB.log_linear_lower k (cycleOdds n k) hk (by omega)
    (cycleOdds_le n k) hpow
  have heq : n * (2 ^ k - 3 ^ cycleOdds n k) = cycleCorrection n k := by
    rw [mul_comm]
    exact cycle_eq_sub hcycle
  have hupper : logGap k (cycleOdds n k) <
      SharpLinearUpper n k (cycleOdds n k) :=
    logGap_lt_sharpLinearUpper hn hpow heq (cycleCorrection_bound n k)
  have hcmp := hcompare n k (cycleOdds n k) ⟨hn, hk, hcycle, rfl⟩
  linarith

/-- Conditional full positive-cycle exclusion. The finite field is used only
for periods at most `19`; it is never promoted to arbitrary periods. -/
theorem onlyTrivialPositiveCycles_of_baker_and_sharpComparison {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa NontrivialLargeCycleData) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  change acceleratedOrbit x p = x at hper
  by_cases hp19 : p ≤ 19
  · exact hB.finite_cycle_exclusion x p hx.1 hp hp19 hper
  by_cases hx3 : 3 ≤ x
  · exfalso
    exact no_nontrivialLargeCycleData hB hcompare
      ⟨hx3, by omega, hper, rfl⟩
  · have hxpos : 0 < x := hx.1
    omega


/-- Large actual cycle data remaining after the proved one-odd-step case. -/
def ResidualLargeCycleData (n k S : ℕ) : Prop :=
  NontrivialLargeCycleData n k S ∧ S ≠ 1

/-- No residual large cycle survives Baker and its restricted comparison. -/
theorem no_residualLargeCycleData {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa ResidualLargeCycleData)
    {n k S : ℕ} (hdata : ResidualLargeCycleData n k S) : False := by
  rcases hdata.1 with ⟨hn, hk, hcycle, hS⟩
  subst S
  have hnpos : 0 < n := by omega
  have hkpos : 0 < k := by omega
  have hSpos : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hnpos hkpos hcycle
  have hpow : 3 ^ cycleOdds n k < 2 ^ k :=
    three_pow_lt_two_pow_of_cycle hnpos hcycle hSpos
  have hlower := hB.log_linear_lower k (cycleOdds n k) hk (by omega)
    (cycleOdds_le n k) hpow
  have heq : n * (2 ^ k - 3 ^ cycleOdds n k) = cycleCorrection n k := by
    rw [mul_comm]
    exact cycle_eq_sub hcycle
  have hupper : logGap k (cycleOdds n k) <
      SharpLinearUpper n k (cycleOdds n k) :=
    logGap_lt_sharpLinearUpper hn hpow heq (cycleCorrection_bound n k)
  have hcmp := hcompare n k (cycleOdds n k)
    ⟨⟨hn, hk, hcycle, rfl⟩, hdata.2⟩
  linarith

/-- Minimal cycle closure: finite periods, one odd step, and the residual
sharp comparison are handled by three separate arguments. -/
theorem onlyTrivialPositiveCycles_of_baker_residualComparison_and_oneOdd
    {c kappa : ℝ} (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa ResidualLargeCycleData)
    (honeOdd : OneOddPositiveCycleExclusion) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  change acceleratedOrbit x p = x at hper
  by_cases hp19 : p ≤ 19
  · exact hB.finite_cycle_exclusion x p hx.1 hp hp19 hper
  by_cases hx3 : 3 ≤ x
  · by_cases hS1 : cycleOdds x p = 1
    · exact honeOdd x p hx.1 hp hper hS1
    · exfalso
      exact no_residualLargeCycleData hB hcompare
        ⟨⟨hx3, by omega, hper, rfl⟩, hS1⟩
  · have hxpos : 0 < x := hx.1
    omega


/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (acceleratedOrbit n k) = true then 1 else 0

/-- Finite Cesàro mean of accelerated-orbit parity. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic critical frequency used in Levels 1, 4, and 5. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- Upper accelerated odd-parity Cesàro frequency below `θ`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < θ

/-- [H] Finite-prefix rigidity, exactly as in the preceding levels. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- [H] Low upper frequency to actual positive-time strict descent. -/
def LyapunovDescentHypothesis : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- A natural-valued deterministic orbit has a uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- The accelerated instance used by the master architecture. -/
def GlobalOrbitBounded : Prop := EveryPositiveOrbitBounded acceleratedStep

/-- Actual strict descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- The canonical accelerated Collatz conclusion. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Positive accelerated inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Positive-time strict descent gives arrival at `1` by strong induction. -/
theorem reachesOne_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n) (hdesc : StrictDescent T) :
    ∀ n : ℕ, 0 < n → ReachesOne T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      have hnlt : 1 < n := by omega
      obtain ⟨k, _hk, hk⟩ := hdesc n hnlt
      have hkpos : 0 < T^[k] n := iterate_pos hpos hn k
      obtain ⟨l, hl⟩ := ih (T^[k] n) hk hkpos
      refine ⟨l + k, ?_⟩
      rw [Function.iterate_add_apply, hl]

/-- **Redundancy audit:** the exact rigidity/Lyapunov pair already proves the
accelerated conclusion, without Baker, a cycle comparison, or boundedness. -/
theorem acceleratedCollatz_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : AcceleratedCollatzConjecture := by
  have hdesc : StrictDescent acceleratedStep := by
    intro m hm
    obtain ⟨N, hN, hlt⟩ := hD m hm (hR.below_threshold m hm)
    exact ⟨N, by omega, hlt⟩
  intro n hn
  exact reachesOne_of_strictDescent acceleratedStep
    (fun _ hm => acceleratedStep_pos hm) hdesc n (by omega)

/-- Boundedness gives an ordered repetition in a deterministic orbit. -/
theorem exists_lt_iterate_eq_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  obtain ⟨B, hB⟩ := h
  exact Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => T^[k] n) (t := Set.Iic B)
    (fun k => hB k) (Set.finite_Iic B)

/-- A bounded deterministic orbit meets a point of positive period. -/
theorem boundedOrbit_meets_positive_period {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i p : ℕ, 0 < p ∧ T^[p] (T^[i] n) = T^[i] n := by
  obtain ⟨i, j, hij, heq⟩ := exists_lt_iterate_eq_of_boundedOrbit h
  refine ⟨i, j - i, by omega, ?_⟩
  rw [← Function.iterate_add_apply]
  rw [show j - i + i = j by omega, heq]

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Well-founded positive-time descent gives boundedness. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Rigidity supplies the frequency premise; Lyapunov supplies descent. -/
theorem strictDescent_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : StrictDescent acceleratedStep := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hR.below_threshold n hn)
  exact ⟨N, by omega, hdesc⟩

/-- Both open interfaces are visible in conditional global boundedness. -/
theorem globalOrbitBounded_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : GlobalOrbitBounded := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded
    (strictDescent_of_rigidity_and_lyapunov hR hD)

/-- Boundedness and positive-cycle exclusion force arrival at `1`. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  rcases hcycles (T^[i] n) ⟨hi, p, hp, hper⟩ with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- Conditional closure of bounded positive orbits and cycle exclusion. -/
theorem acceleratedCollatz_of_bounded_and_cycles
    (hb : GlobalOrbitBounded) (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    AcceleratedCollatzConjecture := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) (by omega)
    (hb n (by omega)) hcycles acceleratedStep_two

/-- [H] All remaining frontier inputs, without any carry field. The finite
exclusion inside `baker` must be supplied by the proved `k ≤ 19` certificate
when this interface is assembled. -/
structure DiophantineAndDescentFrontier (c kappa : ℝ) : Prop where
  baker : EffectiveBakerLogLinearBound 19 c kappa
  sharpComparison : SharpCorrectionComparison c kappa NontrivialLargeCycleData
  finitePrefixRigidity : DiophantineFinitePrefixRigidity
  lyapunovDescent : LyapunovDescentHypothesis

/-- **Conditional Level 8 closure.** Baker and the sharp comparison exclude
nontrivial cycles; finite-prefix rigidity and Lyapunov descent rule out
unbounded positive orbits. No unconditional Collatz claim is made.
`acceleratedCollatz_of_rigidity_and_lyapunov` shows that the last two inputs
alone already suffice; the Baker/comparison inputs are therefore redundant
for this combined implication, though not for standalone cycle exclusion. -/
theorem collatz_of_diophantine_and_descent_frontier {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound 19 c kappa)
    (hcompare : SharpCorrectionComparison c kappa NontrivialLargeCycleData)
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_bounded_and_cycles
    (globalOrbitBounded_of_rigidity_and_lyapunov hR hD)
    (onlyTrivialPositiveCycles_of_baker_and_sharpComparison hB hcompare)

/-- Residual form with the numerical Baker tail separated from the two proved
finite cycle inputs. This is the minimal interface after the `k ≤ 19` and
`S = 1` certificates have been supplied. -/
theorem collatz_of_diophantine_and_descent_frontier_residual {c kappa : ℝ}
    (hTail : EffectiveBakerLogLinearTail c kappa 19)
    (hcompare : SharpCorrectionComparison c kappa ResidualLargeCycleData)
    (hfinite : FinitePositiveCycleExclusion 19)
    (honeOdd : OneOddPositiveCycleExclusion)
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : AcceleratedCollatzConjecture := by
  have hB : EffectiveBakerLogLinearBound 19 c kappa :=
    effectiveBakerLogLinearBound_of_tail (by norm_num) hTail hfinite
  exact acceleratedCollatz_of_bounded_and_cycles
    (globalOrbitBounded_of_rigidity_and_lyapunov hR hD)
    (onlyTrivialPositiveCycles_of_baker_residualComparison_and_oneOdd
      hB hcompare honeOdd)

/-- Packaged form of the same conditional closure. -/
theorem collatz_of_frontier_package {c kappa : ℝ}
    (h : DiophantineAndDescentFrontier c kappa) : AcceleratedCollatzConjecture :=
  collatz_of_diophantine_and_descent_frontier
    h.baker h.sharpComparison h.finitePrefixRigidity h.lyapunovDescent


/-- Final residual frontier with the finite `k ≤ 19` and `S = 1` inputs
already discharged by the proved arithmetic component. -/
theorem collatz_of_diophantine_and_descent_frontier_proved_finite {c kappa : ℝ}
    (hTail : EffectiveBakerLogLinearTail c kappa 19)
    (hcompare : SharpCorrectionComparison c kappa ResidualLargeCycleData)
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : AcceleratedCollatzConjecture :=
  collatz_of_diophantine_and_descent_frontier_residual hTail hcompare
    finitePositiveCycleExclusion_19 oneOddPositiveCycleExclusion hR hD

end CollatzMasterArchitecture

#print axioms CollatzMasterArchitecture.collatz_of_diophantine_and_descent_frontier_proved_finite
#print axioms CollatzMasterArchitecture.acceleratedCollatz_of_rigidity_and_lyapunov
