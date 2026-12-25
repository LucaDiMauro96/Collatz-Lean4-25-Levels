import Mathlib

set_option warningAsError true

open scoped BigOperators

/-!
# Exact affine arithmetic for the accelerated Collatz map

This component is self-contained apart from `Mathlib`. The correction is a
natural number throughout. The sharp upper bound is first proved in the
subtraction-free form `2 ^ S * (C + 2 ^ k) ≤ 3 ^ S * 2 ^ k`.
The form with natural subtraction follows only after proving `S ≤ k`.
All results, including the bound, also hold at `k = 0`.
-/

namespace CollatzNonDescentRigidity

/-- The accelerated Terras map: one odd step is followed immediately by a
halving. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- The number of odd inputs among the first `k` accelerated steps. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

/-- The natural additive correction in the exact affine orbit equation. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Even (acceleratedOrbit n k) then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleOdds_succ_of_even {n k : ℕ} (h : Even (acceleratedOrbit n k)) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ} (h : ¬ Even (acceleratedOrbit n k)) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

theorem cycleCorrection_succ_of_even {n k : ℕ}
    (h : Even (acceleratedOrbit n k)) :
    cycleCorrection n (k + 1) = cycleCorrection n k := by
  simp [cycleCorrection, h]

theorem cycleCorrection_succ_of_odd {n k : ℕ}
    (h : ¬ Even (acceleratedOrbit n k)) :
    cycleCorrection n (k + 1) = 3 * cycleCorrection n k + 2 ^ k := by
  simp [cycleCorrection, h]

/-- Exact doubling equation for an even accelerated step. -/
theorem two_mul_acceleratedStep_of_even {n : ℕ} (h : Even n) :
    2 * acceleratedStep n = n := by
  have hdiv : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp h)
  simp only [acceleratedStep, h, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- Exact doubling equation for an odd accelerated step. -/
theorem two_mul_acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
  have hmod : n % 2 ≠ 0 := fun hm => hn (Nat.even_iff.mpr hm)
  have hdiv : 2 ∣ 3 * n + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    omega
  simp only [acceleratedStep, hn, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- The exact affine equation over the naturals. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correction (n : ℕ) :
    ∀ k : ℕ, 2 ^ k * acceleratedOrbit n k =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [acceleratedOrbit_succ, cycleOdds_succ_of_even h,
          cycleCorrection_succ_of_even h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * acceleratedOrbit n k := by
            rw [two_mul_acceleratedStep_of_even h]
          _ = 3 ^ (cycleOdds n k) * n + cycleCorrection n k := ih
      · rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd h,
          cycleCorrection_succ_of_odd h]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by
            rw [two_mul_acceleratedStep_of_odd (Nat.not_even_iff_odd.mp h)]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ (cycleOdds n k) * n + cycleCorrection n k) + 2 ^ k := by
            rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
              (3 * cycleCorrection n k + 2 ^ k) := by ring

/-- There are at most `k` odd steps among the first `k` steps. -/
theorem cycleOdds_le (n : ℕ) (k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [cycleOdds_succ_of_even h]
        exact ih.trans (Nat.le_succ k)
      · rw [cycleOdds_succ_of_odd h]
        exact Nat.succ_le_succ ih

/-- Odd counts are monotone in the length of the prefix. -/
theorem cycleOdds_monotone (n : ℕ) : Monotone (cycleOdds n) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases h : Even (acceleratedOrbit n k)
  · rw [cycleOdds_succ_of_even h]
  · rw [cycleOdds_succ_of_odd h]
    omega

/-- If a prefix has no odd steps, its correction vanishes. -/
theorem cycleCorrection_eq_zero_of_cycleOdds_eq_zero {n k : ℕ}
    (hS : cycleOdds n k = 0) : cycleCorrection n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleOdds_succ_of_odd h] at hS
        omega

/-- A prefix with an odd step has strictly positive correction. -/
theorem cycleCorrection_pos_of_cycleOdds_pos {n k : ℕ}
    (hS : 0 < cycleOdds n k) : 0 < cycleCorrection n k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleCorrection_succ_of_odd h]
        positivity

/-- Positivity of the correction is equivalent to the presence of an odd
step. No positivity hypothesis on `n` is needed. -/
theorem cycleCorrection_pos_iff_cycleOdds_pos (n : ℕ) (k : ℕ) :
    0 < cycleCorrection n k ↔ 0 < cycleOdds n k := by
  constructor
  · intro hC
    by_contra hS
    have hS0 : cycleOdds n k = 0 := by omega
    have hC0 := cycleCorrection_eq_zero_of_cycleOdds_eq_zero hS0
    omega
  · exact cycleCorrection_pos_of_cycleOdds_pos

/-- The contribution of time `i` to a correction whose final odd count is
`S`. Here `cycleOdds n (i + 1)` counts odd steps through time `i`. -/
def correctionSummand (n S i : ℕ) : ℕ :=
  if Even (acceleratedOrbit n i) then 0
  else 3 ^ (S - cycleOdds n (i + 1)) * 2 ^ i

/-- Increasing the final odd count by one multiplies every earlier nonzero
summand by three. -/
theorem correctionSummand_add_one (n S i : ℕ)
    (hS : cycleOdds n (i + 1) ≤ S) :
    correctionSummand n (S + 1) i = 3 * correctionSummand n S i := by
  unfold correctionSummand
  split_ifs with h
  · simp
  · have hexponent : S + 1 - cycleOdds n (i + 1) =
        (S - cycleOdds n (i + 1)) + 1 := by omega
    rw [hexponent, pow_succ]
    ring

/-- Expanded correction formula in zero-based time. With `i' = i + 1`, the
nonzero term is exactly `3 ^ (S - S_i') * 2 ^ (i' - 1)`. -/
theorem cycleCorrection_eq_sum (n : ℕ) :
    ∀ k : ℕ, cycleCorrection n k =
      ∑ i ∈ Finset.range k, correctionSummand n (cycleOdds n k) i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [cycleCorrection_succ_of_even h, cycleOdds_succ_of_even h,
          Finset.sum_range_succ]
        have hlast : correctionSummand n (cycleOdds n k) k = 0 := by
          simp [correctionSummand, h]
        rw [hlast, add_zero, ih]
      · rw [cycleCorrection_succ_of_odd h, cycleOdds_succ_of_odd h,
          Finset.sum_range_succ]
        have hsum :
            (∑ i ∈ Finset.range k,
              correctionSummand n (cycleOdds n k + 1) i) =
              3 * ∑ i ∈ Finset.range k, correctionSummand n (cycleOdds n k) i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          apply correctionSummand_add_one
          apply cycleOdds_monotone n
          have hik : i < k := Finset.mem_range.mp hi
          omega
        have hlast : correctionSummand n (cycleOdds n k + 1) k = 2 ^ k := by
          simp [correctionSummand, h, cycleOdds_succ_of_odd h]
        calc
          3 * cycleCorrection n k + 2 ^ k =
              3 * (∑ i ∈ Finset.range k,
                correctionSummand n (cycleOdds n k) i) + 2 ^ k := by rw [ih]
          _ = (∑ i ∈ Finset.range k,
                correctionSummand n (cycleOdds n k + 1) i) + 2 ^ k := by rw [hsum]
          _ = (∑ i ∈ Finset.range k,
                correctionSummand n (cycleOdds n k + 1) i) +
              correctionSummand n (cycleOdds n k + 1) k := by rw [hlast]

/-- Sharp subtraction-free correction bound. -/
theorem cycleCorrection_scaled_bound (n : ℕ) (k : ℕ) :
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
      3 ^ cycleOdds n k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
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

/-- Equivalent conventional form, with no subtraction on the left. -/
theorem cycleCorrection_add_two_pow_bound (n : ℕ) (k : ℕ) :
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

/-- Requested sharp bound. Truncated subtraction is harmless: the theorem
also covers `k = 0`, `S = 0`, and `S = k`. -/
theorem cycleCorrection_bound (n : ℕ) (k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hsub :
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k) =
        3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) - 2 ^ k := by
    rw [Nat.sub_mul, hpow]
  rw [hsub]
  exact Nat.le_sub_of_add_le (cycleCorrection_add_two_pow_bound n k)

/-- Every odd entry is followed only by odd entries in the prefix. -/
def OddSuffix (n k : ℕ) : Prop :=
  ∀ {i j : ℕ}, i < j → j < k →
    ¬ Even (acceleratedOrbit n i) → ¬ Even (acceleratedOrbit n j)

/-- An entirely even prefix has zero odd count. -/
theorem cycleOdds_eq_zero_of_all_even (n : ℕ) {k : ℕ}
    (h : ∀ i < k, Even (acceleratedOrbit n i)) : cycleOdds n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk : Even (acceleratedOrbit n k) := h k (Nat.lt_succ_self k)
      have hprev : cycleOdds n k = 0 :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      rw [cycleOdds_succ_of_even hk, hprev]

/-- Equality in the scaled bound when all odd steps form a suffix. -/
theorem cycleCorrection_scaled_bound_eq_of_oddSuffix (n : ℕ) :
    ∀ k : ℕ, OddSuffix n k →
      2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) =
        3 ^ cycleOdds n k * 2 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
      intro hsuffix
      by_cases h : Even (acceleratedOrbit n k)
      · have hall : ∀ i < k, Even (acceleratedOrbit n i) := by
          intro i hi
          by_contra hodd
          exact (hsuffix hi (Nat.lt_succ_self k) hodd) h
        have hS0 : cycleOdds n k = 0 := cycleOdds_eq_zero_of_all_even n hall
        have hC0 : cycleCorrection n k = 0 :=
          cycleCorrection_eq_zero_of_cycleOdds_eq_zero hS0
        rw [cycleOdds_succ_of_even h, cycleCorrection_succ_of_even h, hS0, hC0]
        simp
      · have hprev : OddSuffix n k := by
          intro i j hij hjk hodd
          exact hsuffix hij (Nat.lt_trans hjk (Nat.lt_succ_self k)) hodd
        rw [cycleOdds_succ_of_odd h, cycleCorrection_succ_of_odd h]
        calc
          2 ^ (cycleOdds n k + 1) *
                (3 * cycleCorrection n k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            ring
          _ = 6 * (3 ^ cycleOdds n k * 2 ^ k) := by rw [ih hprev]
          _ = 3 ^ (cycleOdds n k + 1) * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring

/-- Equality in the conventional bound for an even-prefix/odd-suffix word. -/
theorem cycleCorrection_add_two_pow_eq_of_oddSuffix {n k : ℕ}
    (hsuffix : OddSuffix n k) :
    cycleCorrection n k + 2 ^ k =
      3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ cycleOdds n k)
  calc
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) =
        3 ^ cycleOdds n k * 2 ^ k :=
      cycleCorrection_scaled_bound_eq_of_oddSuffix n k hsuffix
    _ = 2 ^ cycleOdds n k *
        (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k)) := by
      rw [← hpow]
      ring

/-- The requested bound is attained whenever the odd steps are last. -/
theorem cycleCorrection_bound_eq_of_oddSuffix {n k : ℕ}
    (hsuffix : OddSuffix n k) :
    cycleCorrection n k =
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hsub :
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k) =
        3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) - 2 ^ k := by
    rw [Nat.sub_mul, hpow]
  rw [hsub]
  exact Nat.eq_sub_of_add_eq (cycleCorrection_add_two_pow_eq_of_oddSuffix hsuffix)

end CollatzNonDescentRigidity


#print axioms CollatzNonDescentRigidity.acceleratedStep
#print axioms CollatzNonDescentRigidity.acceleratedOrbit
#print axioms CollatzNonDescentRigidity.cycleOdds
#print axioms CollatzNonDescentRigidity.cycleCorrection
#print axioms CollatzNonDescentRigidity.correctionSummand
#print axioms CollatzNonDescentRigidity.OddSuffix
#print axioms CollatzNonDescentRigidity.acceleratedOrbit_zero
#print axioms CollatzNonDescentRigidity.acceleratedOrbit_succ
#print axioms CollatzNonDescentRigidity.cycleOdds_zero
#print axioms CollatzNonDescentRigidity.cycleCorrection_zero
#print axioms CollatzNonDescentRigidity.cycleOdds_succ_of_even
#print axioms CollatzNonDescentRigidity.cycleOdds_succ_of_odd
#print axioms CollatzNonDescentRigidity.cycleCorrection_succ_of_even
#print axioms CollatzNonDescentRigidity.cycleCorrection_succ_of_odd
#print axioms CollatzNonDescentRigidity.two_mul_acceleratedStep_of_even
#print axioms CollatzNonDescentRigidity.two_mul_acceleratedStep_of_odd
#print axioms CollatzNonDescentRigidity.two_pow_mul_orbit_eq_three_pow_mul_add_correction
#print axioms CollatzNonDescentRigidity.cycleOdds_le
#print axioms CollatzNonDescentRigidity.cycleOdds_monotone
#print axioms CollatzNonDescentRigidity.cycleCorrection_eq_zero_of_cycleOdds_eq_zero
#print axioms CollatzNonDescentRigidity.cycleCorrection_pos_of_cycleOdds_pos
#print axioms CollatzNonDescentRigidity.cycleCorrection_pos_iff_cycleOdds_pos
#print axioms CollatzNonDescentRigidity.correctionSummand_add_one
#print axioms CollatzNonDescentRigidity.cycleCorrection_eq_sum
#print axioms CollatzNonDescentRigidity.cycleCorrection_scaled_bound
#print axioms CollatzNonDescentRigidity.cycleCorrection_add_two_pow_bound
#print axioms CollatzNonDescentRigidity.cycleCorrection_bound
#print axioms CollatzNonDescentRigidity.cycleOdds_eq_zero_of_all_even
#print axioms CollatzNonDescentRigidity.cycleCorrection_scaled_bound_eq_of_oddSuffix
#print axioms CollatzNonDescentRigidity.cycleCorrection_add_two_pow_eq_of_oddSuffix
#print axioms CollatzNonDescentRigidity.cycleCorrection_bound_eq_of_oddSuffix
