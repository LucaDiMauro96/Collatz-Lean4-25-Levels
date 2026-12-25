import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

/-! ## Integrated component: `00_Affine` -/

/-!
# Exact affine arithmetic for the accelerated Collatz map

This component is self-contained apart from `Mathlib`. The correction is a
natural number throughout. The sharp upper bound is first proved in the
subtraction-free form `2 ^ S * (C + 2 ^ k) ≤ 3 ^ S * 2 ^ k`.
The form with natural subtraction follows only after proving `S ≤ k`.
All results, including the bound, also hold at `k = 0`.
-/

namespace CollatzNonDescentRigidity

open scoped BigOperators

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

/-! ## Integrated component: `05_OrbitWords` -/


/-!
Reusable definitions and elementary API for accelerated Collatz prefixes.

`parityWord n k` is a chronological list: its entry at zero-based position `j`
is the parity of `acceleratedOrbit n j`.  The `List.ofFn` representation gives
length, lookup and extensionality directly.  Both successor decompositions are
proved: append the last bit for end induction, and split off the first bit for
residue and tail induction.
-/

namespace CollatzNonDescentRigidity


/-- One accelerated Collatz step; an odd step includes its first halving. -/
def parityBit (n : ℕ) : Bool := decide (Odd n)

/-- The infinite chronological parity vector of an accelerated orbit. -/
def parityVector (n j : ℕ) : Bool := parityBit (acceleratedOrbit n j)

/-- The first `k` orbit parities in chronological order. -/
def parityWord (n k : ℕ) : List Bool :=
  List.ofFn (fun j : Fin k => parityVector n j.val)

/-- Number of odd inputs to the first `k` accelerated steps. -/
@[simp] theorem parityVector_zero (n : ℕ) : parityVector n 0 = parityBit n := rfl

@[simp] theorem parityWord_zero (n : ℕ) : parityWord n 0 = [] := by
  simp [parityWord]

@[simp] theorem parityWord_length (n k : ℕ) : (parityWord n k).length = k := by
  simp [parityWord]

theorem acceleratedOrbit_succ_apply (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

@[simp] theorem acceleratedOrbit_one (n : ℕ) :
    acceleratedOrbit n 1 = acceleratedStep n := by
  simpa using acceleratedOrbit_succ n 0

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

theorem parityVector_succ (n k : ℕ) :
    parityVector n (k + 1) = parityVector (acceleratedStep n) k := by
  simp [parityVector, acceleratedOrbit_succ_apply]

theorem parityVector_succ' (n k : ℕ) :
    parityVector n (k + 1) = parityBit (acceleratedStep (acceleratedOrbit n k)) := by
  simp [parityVector, acceleratedOrbit_succ]

@[simp] theorem parityBit_of_odd {n : ℕ} (h : Odd n) : parityBit n = true := by
  simp [parityBit, h]

@[simp] theorem parityBit_of_even {n : ℕ} (h : Even n) : parityBit n = false := by
  have hn : ¬Odd n := Nat.not_odd_iff_even.mpr h
  simp [parityBit, hn]

@[simp] theorem parityBit_eq_true {n : ℕ} : parityBit n = true ↔ Odd n := by
  simp [parityBit]

@[simp] theorem parityBit_eq_false {n : ℕ} : parityBit n = false ↔ Even n := by
  simp [parityBit]

theorem parityBit_eq_decide_mod (n : ℕ) : parityBit n = decide (n % 2 = 1) := by
  simp [parityBit, Nat.odd_iff]

theorem acceleratedStep_of_even {n : ℕ} (h : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, h]

theorem acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hn : ¬Even n := Nat.not_even_iff_odd.mpr h
  simp [acceleratedStep, hn]

/-- End extension by the parity of the last input. -/
theorem parityWord_succ (n k : ℕ) :
    parityWord n (k + 1) = parityWord n k ++ [parityVector n k] := by
  simpa [parityWord, List.concat_eq_append] using
    (List.ofFn_succ' (fun j : Fin (k + 1) => parityVector n j.val))

/-- Head/tail decomposition after one accelerated step. -/
theorem parityWord_succ_cons (n k : ℕ) :
    parityWord n (k + 1) = parityBit n :: parityWord (acceleratedStep n) k := by
  simp [parityWord, parityVector, List.ofFn_succ, acceleratedOrbit_succ_apply]

@[simp] theorem parityWord_get (n k : ℕ) (j : Fin (parityWord n k).length) :
    (parityWord n k).get j = parityVector n j.val := by
  rw [List.get_eq_getElem]
  simp [parityWord]

/-- Equality of words is equality of their finitely many chronological bits. -/
theorem parityWord_eq_iff (n m k : ℕ) :
    parityWord n k = parityWord m k ↔
      ∀ j : Fin k, parityVector n j.val = parityVector m j.val := by
  unfold parityWord
  rw [List.ofFn_inj]
  exact ⟨fun h j => congrFun h j, fun h => funext h⟩

/-- Time-additivity of chronological words. -/
theorem parityWord_add (n j k : ℕ) :
    parityWord n (j + k) = parityWord n j ++ parityWord (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.add_succ, parityWord_succ, ih, parityWord_succ]
      have hbit : parityVector n (j + k) = parityVector (acceleratedOrbit n j) k := by
        unfold parityVector
        rw [acceleratedOrbit_add]
      rw [hbit, List.append_assoc]

@[simp] theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) = cycleOdds n k +
      if Even (acceleratedOrbit n k) then 0 else 1 := rfl

/-- The odd count is exactly the number of `true` entries in the word. -/
theorem cycleOdds_eq_count_true (n k : ℕ) :
    cycleOdds n k = (parityWord n k).count true := by
  induction k with
  | zero => simp [cycleOdds, parityWord]
  | succ k ih =>
      rw [cycleOdds_succ, parityWord_succ, List.count_append]
      by_cases h : Even (acceleratedOrbit n k)
      · have hn : ¬Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
        simp [ih, parityVector, parityBit, h, hn]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        simp [ih, parityVector, parityBit, h, ho]

theorem cycleOdds_add_count_false (n k : ℕ) :
    cycleOdds n k + (parityWord n k).count false = k := by
  rw [cycleOdds_eq_count_true]
  have h := List.count_true_add_count_false (parityWord n k)
  rw [parityWord_length n k] at h
  exact h

theorem count_false_parityWord (n k : ℕ) :
    (parityWord n k).count false = k - cycleOdds n k := by
  have h := cycleOdds_add_count_false n k
  omega

theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j + cycleOdds (acceleratedOrbit n j) k := by
  simp only [cycleOdds_eq_count_true, parityWord_add, List.count_append]

/-- Odd-count recursion in the head/tail orientation. -/
theorem cycleOdds_succ_apply (n k : ℕ) :
    cycleOdds n (k + 1) = (if Odd n then 1 else 0) + cycleOdds (acceleratedStep n) k := by
  simp only [cycleOdds_eq_count_true, parityWord_succ_cons, List.count_cons]
  by_cases h : Odd n <;> simp [parityBit, h, Nat.add_comm]

/-- An odd prefix step is visible exactly when the odd count is positive. -/
theorem cycleOdds_pos_iff (n k : ℕ) :
    0 < cycleOdds n k ↔ ∃ j < k, Odd (acceleratedOrbit n j) := by
  induction k with
  | zero => simp [cycleOdds]
  | succ k ih =>
      constructor
      · intro hk
        rw [cycleOdds_succ] at hk
        by_cases h : Even (acceleratedOrbit n k)
        · have hprev : 0 < cycleOdds n k := by simpa [h] using hk
          obtain ⟨j, hj, hodd⟩ := ih.mp hprev
          exact ⟨j, hj.trans (Nat.lt_succ_self k), hodd⟩
        · exact ⟨k, Nat.lt_succ_self k, Nat.not_even_iff_odd.mp h⟩
      · rintro ⟨j, hj, hodd⟩
        rw [cycleOdds_succ]
        by_cases h : Even (acceleratedOrbit n k)
        · have hne : j ≠ k := by
            intro hje
            subst j
            exact (Nat.not_even_iff_odd.mpr hodd) h
          have hjk : j < k := by omega
          have hprev : 0 < cycleOdds n k := ih.mpr ⟨j, hjk, hodd⟩
          simpa [h] using hprev
        · simp [h]

theorem true_mem_parityWord_iff (n k : ℕ) :
    true ∈ parityWord n k ↔ ∃ j < k, Odd (acceleratedOrbit n j) := by
  rw [← cycleOdds_pos_iff, cycleOdds_eq_count_true]
  exact List.count_pos_iff.symm

theorem cycleOdds_eq_zero_iff (n k : ℕ) :
    cycleOdds n k = 0 ↔ ∀ j < k, Even (acceleratedOrbit n j) := by
  constructor
  · intro h j hj
    apply Nat.not_odd_iff_even.mp
    intro hodd
    have hp : 0 < cycleOdds n k := (cycleOdds_pos_iff n k).mpr ⟨j, hj, hodd⟩
    omega
  · intro h
    by_contra hn
    have hp : 0 < cycleOdds n k := Nat.pos_of_ne_zero hn
    obtain ⟨j, hj, hodd⟩ := (cycleOdds_pos_iff n k).mp hp
    exact (Nat.not_even_iff_odd.mpr hodd) (h j hj)

/-- Exact division-free step equations for affine induction. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : Even n
  · rw [acceleratedStep_of_even h]
    obtain ⟨q, hq⟩ := h
    rw [hq]
    exact Nat.div_pos (by omega) (by norm_num)
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [acceleratedStep_of_odd ho]
    exact Nat.div_pos (by omega) (by norm_num)

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- A return at time `k` makes every translate by `k` stationary. -/
theorem acceleratedOrbit_add_eq_of_cycle {n k : ℕ}
    (h : acceleratedOrbit n k = n) (j : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit n j := by
  rw [Nat.add_comm, acceleratedOrbit_add, h]

/-- Iterating a return gives periodicity on every arithmetic progression. -/
theorem acceleratedOrbit_add_mul_of_cycle {n k : ℕ}
    (h : acceleratedOrbit n k = n) (j q : ℕ) :
    acceleratedOrbit n (j + q * k) = acceleratedOrbit n j := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, acceleratedOrbit_add, ih,
        ← acceleratedOrbit_add, acceleratedOrbit_add_eq_of_cycle h]

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  simp [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

end CollatzNonDescentRigidity

/-! ## Integrated component: `10_WordData` -/

/-!
Word-only odd counts and corrections, plus their orbit bridge.

Integration prerequisites in namespace `CollatzNonDescentRigidity`:
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `parityVector`, `parityWord`,
`cycleOdds_eq_count_true`, `parityWord_succ`, and `parityWord_length`.
The header owns the sole Mathlib import and all options.
-/

namespace CollatzNonDescentRigidity

/-- Update `(elapsed time, correction)` by one chronological Boolean bit. -/
def wordNext (tc : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (tc.1 + 1, if b = true then 3 * tc.2 + 2 ^ tc.1 else tc.2)

/-- Fold an entire chronological word from time zero and correction zero. -/
def wordData (w : List Bool) : ℕ × ℕ := w.foldl wordNext (0, 0)

/-- Odd count determined by a word alone. -/
def wordOdds (w : List Bool) : ℕ := w.count true

/-- Natural correction determined by a word alone. -/
def wordCorrection (w : List Bool) : ℕ := (wordData w).2

@[simp] theorem wordData_nil : wordData [] = (0, 0) := rfl

@[simp] theorem wordOdds_nil : wordOdds [] = 0 := rfl

@[simp] theorem wordCorrection_nil : wordCorrection [] = 0 := rfl

theorem wordData_snoc (w : List Bool) (b : Bool) :
    wordData (w ++ [b]) = wordNext (wordData w) b := by
  simp [wordData, List.foldl_append]

/-- The first fold component is elapsed time, for every initial state. -/
theorem foldl_wordNext_fst (w : List Bool) (t c : ℕ) :
    (w.foldl wordNext (t, c)).1 = t + w.length := by
  induction w generalizing t c with
  | nil => rfl
  | cons b w ih =>
      simp only [List.foldl_cons, wordNext, List.length_cons]
      rw [ih]
      omega

@[simp] theorem wordData_time (w : List Bool) : (wordData w).1 = w.length := by
  change (w.foldl wordNext (0, 0)).1 = w.length
  rw [← Nat.zero_add w.length]
  exact foldl_wordNext_fst w 0 0

theorem wordOdds_snoc (w : List Bool) (b : Bool) :
    wordOdds (w ++ [b]) = wordOdds w + if b = true then 1 else 0 := by
  cases b <;> simp [wordOdds, List.count_append]

theorem wordCorrection_snoc (w : List Bool) (b : Bool) :
    wordCorrection (w ++ [b]) =
      if b = true then 3 * wordCorrection w + 2 ^ w.length else wordCorrection w := by
  simp [wordCorrection, wordData_snoc, wordNext]

/-- The orbit odd count factors through its chronological word. -/
theorem cycleOdds_eq_wordOdds (n k : ℕ) :
    cycleOdds n k = wordOdds (parityWord n k) := by
  exact cycleOdds_eq_count_true n k

/-- The orbit correction likewise factors through its chronological word. -/
theorem cycleCorrection_eq_wordCorrection (n : ℕ) :
    ∀ k : ℕ, cycleCorrection n k = wordCorrection (parityWord n k) := by
  intro k
  induction k with
  | zero => simp [cycleCorrection, wordCorrection, wordData, parityWord]
  | succ k ih =>
      rw [parityWord_succ, wordCorrection_snoc]
      by_cases h : Even (acceleratedOrbit n k)
      · have hn : ¬Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
        have hb : parityVector n k = false := by
          simp [parityVector, parityBit, hn]
        simp [cycleCorrection, h, hb, ih]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        have hb : parityVector n k = true := by
          simp [parityVector, parityBit, ho]
        simp [cycleCorrection, h, hb, ih]

/-- A shared word forces the same odd count. -/
theorem cycleOdds_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) : cycleOdds n k = cycleOdds m k := by
  rw [cycleOdds_eq_wordOdds, cycleOdds_eq_wordOdds, h]

/-- A shared word forces the same natural correction. -/
theorem cycleCorrection_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleCorrection n k = cycleCorrection m k := by
  rw [cycleCorrection_eq_wordCorrection, cycleCorrection_eq_wordCorrection, h]

/-- Both affine parameters are word-only data. -/
theorem cycleOdds_and_cycleCorrection_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleOdds n k = cycleOdds m k ∧ cycleCorrection n k = cycleCorrection m k := by
  exact ⟨cycleOdds_eq_of_parityWord_eq h, cycleCorrection_eq_of_parityWord_eq h⟩

end CollatzNonDescentRigidity

/-! ## Integrated component: `20_Parity` -/

/-!
Two-adic rigidity of chronological accelerated parity words.

The proof descends congruences through an accelerated step and lifts them back
using the common input parity.  No finite enumeration or unproved existence
statement is used.
-/

namespace CollatzNonDescentRigidity

/-- An accelerated step lowers a congruence modulo `2*M` to one modulo `M`. -/
theorem acceleratedStep_modEq_of_modEq_two_mul {n m M : ℕ}
    (h : n ≡ m [MOD 2 * M]) :
    acceleratedStep n ≡ acceleratedStep m [MOD M] := by
  have hpar : n % 2 = m % 2 := h.of_mul_right M
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    have hnEven : Even n := Nat.even_iff.mpr hn
    have hmEven : Even m := Nat.even_iff.mpr hm
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hnEven, hmEven,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnOdd : ¬ Even n := fun he => hn (Nat.even_iff.mp he)
    have hmOdd : ¬ Even m := fun he => hm (Nat.even_iff.mp he)
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hnOdd, hmOdd,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h.mul_left 3 |>.add_right 1

/-- Common input parity and step congruence lift a congruence to the next
power of two. -/
theorem modEq_two_pow_succ_of_acceleratedStep_modEq {n m k : ℕ}
    (hpar : n % 2 = m % 2)
    (h : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k]) :
    n ≡ m [MOD 2 ^ (k + 1)] := by
  have hcop23 : Nat.Coprime 2 3 := by norm_num [Nat.Coprime]
  have hcop : Nat.Coprime (2 * 2 ^ k) 3 :=
    hcop23.mul_left (hcop23.pow_left k)
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    have hnEven : Even n := Nat.even_iff.mpr hn
    have hmEven : Even m := Nat.even_iff.mpr hm
    have h' := h.mul_left' 2
    simpa [acceleratedStep, hnEven, hmEven,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h'
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnOdd : ¬ Even n := fun he => hn (Nat.even_iff.mp he)
    have hmOdd : ¬ Even m := fun he => hm (Nat.even_iff.mp he)
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    have h' := h.mul_left' 2
    have h3 : 3 * n + 1 ≡ 3 * m + 1 [MOD 2 * 2 ^ k] := by
      simpa [acceleratedStep, hnOdd, hmOdd,
        Nat.two_mul_div_two_of_even hnEven,
        Nat.two_mul_div_two_of_even hmEven] using h'
    exact Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 h3)

/-- Congruent inputs have the same chronological parity word. -/
theorem parityWord_eq_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityWord n k = parityWord m k := by
  induction k generalizing n m with
  | zero => simp
  | succ k ih =>
      have hmod : n ≡ m [MOD 2 * 2 ^ k] := by
        simpa [Nat.pow_succ, Nat.mul_comm] using h
      have hstep : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k] :=
        acceleratedStep_modEq_of_modEq_two_mul hmod
      have htail : parityWord (acceleratedStep n) k =
          parityWord (acceleratedStep m) k := ih hstep
      have hpar : n % 2 = m % 2 := hmod.of_mul_right (2 ^ k)
      have hbit : parityBit n = parityBit m := by
        rw [parityBit_eq_decide_mod, parityBit_eq_decide_mod, hpar]
      rw [parityWord_succ_cons, parityWord_succ_cons, htail, hbit]

/-- Conversely, a shared chronological parity word forces congruence modulo
its length's power of two. -/
theorem modEq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) : n ≡ m [MOD 2 ^ k] := by
  induction k generalizing n m with
  | zero =>
      change n % 1 = m % 1
      rw [Nat.mod_one, Nat.mod_one]
  | succ k ih =>
      rw [parityWord_succ_cons, parityWord_succ_cons] at h
      have hbits := List.cons.inj h
      have htail : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k] := ih hbits.2
      have hdec : decide (n % 2 = 1) = decide (m % 2 = 1) := by
        simpa only [parityBit_eq_decide_mod] using hbits.1
      have hprop := decide_eq_decide.mp hdec
      have hn := Nat.mod_two_eq_zero_or_one n
      have hm := Nat.mod_two_eq_zero_or_one m
      have hpar : n % 2 = m % 2 := by omega
      exact modEq_two_pow_succ_of_acceleratedStep_modEq hpar htail

/-- Euler--Gauss rigidity: a complete accelerated parity word is exactly a
residue class modulo the corresponding power of two. -/
theorem parity_word_fixes_residue_mod_pow2 (n m k : ℕ) :
    parityWord n k = parityWord m k ↔ n ≡ m [MOD 2 ^ k] := by
  exact ⟨modEq_of_parityWord_eq, parityWord_eq_of_modEq⟩

/-- Remainder form of the same rigidity theorem. -/
theorem parityWord_eq_iff_mod (n m k : ℕ) :
    parityWord n k = parityWord m k ↔ n % 2 ^ k = m % 2 ^ k := by
  exact parity_word_fixes_residue_mod_pow2 n m k

/-- Two representatives of the same prescribed word lie in one residue class. -/
theorem non_descent_class_uniqueness {n m k : ℕ} {w : List Bool}
    (hn : parityWord n k = w) (hm : parityWord m k = w) :
    n ≡ m [MOD 2 ^ k] := by
  apply modEq_of_parityWord_eq
  exact hn.trans hm.symm

/-- Divisibility of the affine right-hand side is immediate from the exact
identity; it requires no non-descent or positivity hypothesis. -/
theorem two_pow_dvd_three_pow_mul_add_correction (n k : ℕ) :
    2 ^ k ∣ 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  exact ⟨acceleratedOrbit n k, (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k).symm⟩

/-- Shared parity words determine both affine parameters. -/
theorem affine_data_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleOdds n k = cycleOdds m k ∧ cycleCorrection n k = cycleCorrection m k := by
  exact cycleOdds_and_cycleCorrection_eq_of_parityWord_eq h

/-- The non-descent class has at most one residue representative, and every
actual orbit in it satisfies the affine divisibility relation. -/
theorem non_descent_class_uniqueness_and_dvd {n m k : ℕ} {w : List Bool}
    (hn : parityWord n k = w) (hm : parityWord m k = w) :
    n ≡ m [MOD 2 ^ k] ∧ 2 ^ k ∣ 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  exact ⟨non_descent_class_uniqueness hn hm, two_pow_dvd_three_pow_mul_add_correction n k⟩

end CollatzNonDescentRigidity

/-! ## Integrated component: `30_Consequences` -/


/-!
# Non-descent consequences of an affine orbit identity

The arithmetic lemmas in this file are deliberately abstract over the function
being iterated and over the affine coefficients. Instantiating `p` and `q` by
`2 ^ k` and `3 ^ S` gives the accelerated-Collatz statements without depending
on a particular implementation of the correction term.

No strict non-descent inequality is asserted. The rational strict inequality
is proved equivalent to strict growth of the endpoint, and equality is proved
equivalent to periodicity of the endpoint.
-/


namespace CollatzNonDescentRigidity

/-- Multiply an endpoint lower bound by the positive affine scale. -/
theorem affine_mul_le_of_le {p q n x c : ℕ}
    (haff : p * x = q * n + c) (hnx : n ≤ x) :
    p * n ≤ q * n + c := by
  calc
    p * n ≤ p * x := Nat.mul_le_mul_left p hnx
    _ = q * n + c := haff

/-- Natural-subtraction form of the affine lower bound.

No hypothesis `q ≤ p` is needed: if `p < q`, the left side is zero. -/
theorem affine_tsub_mul_le {p q n c : ℕ}
    (h : p * n ≤ q * n + c) :
    (p - q) * n ≤ c := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  simpa [Nat.add_comm] using h

/-- Endpoint non-descent gives the truncated-subtraction lower bound. -/
theorem affine_tsub_mul_le_of_le {p q n x c : ℕ}
    (haff : p * x = q * n + c) (hnx : n ≤ x) :
    (p - q) * n ≤ c :=
  affine_tsub_mul_le (affine_mul_le_of_le haff hnx)

/-- Integer form of the subtraction inequality, with no truncated subtraction. -/
theorem affine_sub_mul_le_int {p q n c : ℕ}
    (h : p * n ≤ q * n + c) :
    ((p : ℤ) - (q : ℤ)) * (n : ℤ) ≤ (c : ℤ) := by
  have hZ : (p : ℤ) * (n : ℤ) ≤ (q : ℤ) * (n : ℤ) + (c : ℤ) := by
    exact_mod_cast h
  calc
    ((p : ℤ) - (q : ℤ)) * (n : ℤ) =
        (p : ℤ) * (n : ℤ) - (q : ℤ) * (n : ℤ) := by ring
    _ ≤ (c : ℤ) := by linarith

/-- The strict affine inequality is exactly strict endpoint growth. -/
theorem affine_mul_lt_iff {p q n x c : ℕ} (hp : 0 < p)
    (haff : p * x = q * n + c) :
    p * n < q * n + c ↔ n < x := by
  rw [← haff]
  exact Nat.mul_lt_mul_left hp

/-- Equality in the affine lower bound is exactly a fixed endpoint. -/
theorem affine_mul_eq_iff {p q n x c : ℕ} (hp : 0 < p)
    (haff : p * x = q * n + c) :
    p * n = q * n + c ↔ x = n := by
  constructor
  · intro h
    have hmul : p * n = p * x := h.trans haff.symm
    exact (Nat.eq_of_mul_eq_mul_left hp hmul).symm
  · intro h
    subst x
    exact haff

/-- A stronger endpoint form of the non-descent criterion. -/
theorem affine_endpoint_lt_of_two_mul_le_of_correction_lt {p q n x c : ℕ}
    (haff : p * x = q * n + c) (hpq : 2 * q ≤ p) (hc : c < q * n) :
    x < n := by
  by_contra hnot
  have hnx : n ≤ x := Nat.le_of_not_gt hnot
  have hle : p * n ≤ q * n + c := affine_mul_le_of_le haff hnx
  have hdouble : q * n + c < 2 * q * n := by
    calc
      q * n + c < q * n + q * n := Nat.add_lt_add_left hc _
      _ = 2 * q * n := by ring
  have hscale : 2 * q * n ≤ p * n := Nat.mul_le_mul_right n hpq
  exact Nat.lt_irrefl _ (hle.trans_lt (hdouble.trans_le hscale))

/-- Exact natural-division replacement for the affine non-strict inequality. -/
theorem affine_le_add_div_iff {p q n c : ℕ} (hn : 0 < n) :
    p ≤ q + c / n ↔ p * n ≤ q * n + c := by
  constructor
  · intro h
    have hd : p - q ≤ c / n := by
      apply Nat.sub_le_iff_le_add.mpr
      simpa [Nat.add_comm] using h
    have hsub : (p - q) * n ≤ c := (Nat.le_div_iff_mul_le hn).mp hd
    rw [Nat.sub_mul] at hsub
    have h' := Nat.sub_le_iff_le_add.mp hsub
    simpa [Nat.add_comm] using h'
  · intro h
    have hsub : (p - q) * n ≤ c := affine_tsub_mul_le h
    have hd : p - q ≤ c / n := (Nat.le_div_iff_mul_le hn).mpr hsub
    have h' := Nat.sub_le_iff_le_add.mp hd
    simpa [Nat.add_comm] using h'

/-- Prefix non-descent implies the fundamental affine lower bound. -/
theorem nonDescent_mul_le {f : ℕ → ℕ} {n k S c : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    2 ^ k * n ≤ 3 ^ S * n + c := by
  apply affine_mul_le_of_le haff
  cases k with
  | zero => exact Nat.le_refl n
  | succ k => exact hnd (k + 1) (Nat.succ_pos _) (Nat.le_refl _)

/-- Prefix non-descent implies the natural-subtraction consequence. -/
theorem nonDescent_tsub_mul_le {f : ℕ → ℕ} {n k S c : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 ^ k - 3 ^ S) * n ≤ c :=
  affine_tsub_mul_le (nonDescent_mul_le hnd haff)

/-- The requested positive-gap corollary; the stronger general lemma above
also covers truncated subtraction when the gap is not positive. -/
theorem nonDescent_tsub_mul_le_of_gap {f : ℕ → ℕ} {n k S c : ℕ}
    (_hgap : 3 ^ S < 2 ^ k)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 ^ k - 3 ^ S) * n ≤ c :=
  nonDescent_tsub_mul_le hnd haff

/-- Prefix non-descent implies the integer subtraction consequence. -/
theorem nonDescent_sub_mul_le_int {f : ℕ → ℕ} {n k S c : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    ((2 : ℤ) ^ k - (3 : ℤ) ^ S) * (n : ℤ) ≤ (c : ℤ) := by
  have h := affine_sub_mul_le_int (nonDescent_mul_le hnd haff)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Prefix non-descent gives the exact natural-division inequality. -/
theorem nonDescent_le_add_div {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    2 ^ k ≤ 3 ^ S + c / n :=
  (affine_le_add_div_iff hn).mpr (nonDescent_mul_le hnd haff)

/-- The descent criterion, with an explicit witness `j = k`. -/
theorem exists_iterate_lt_of_two_mul_le_of_correction_lt {f : ℕ → ℕ} {n k S c : ℕ}
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c)
    (hpow : 2 * 3 ^ S ≤ 2 ^ k) (hc : c < 3 ^ S * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ f^[j] n < n := by
  have hk : 0 < k := by
    by_contra hnot
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hnot
    subst k
    have hq : 0 < 3 ^ S := by positivity
    simp only [pow_zero] at hpow
    omega
  have hdrop : f^[k] n < n :=
    affine_endpoint_lt_of_two_mul_le_of_correction_lt haff hpow hc
  exact ⟨k, hk, Nat.le_refl k, hdrop⟩

/-- A fixed `k`-th iterate makes the orbit `k`-periodic. -/
theorem iterate_add_of_fixed {f : ℕ → ℕ} {n k : ℕ}
    (hfixed : f^[k] n = n) (j : ℕ) :
    f^[j + k] n = f^[j] n := by
  rw [Function.iterate_add_apply, hfixed]

/-- A fixed `k`-th iterate is a periodic point in the standard Mathlib sense. -/
theorem isPeriodicPt_of_fixed {f : ℕ → ℕ} {n k : ℕ}
    (hfixed : f^[k] n = n) :
    Function.IsPeriodicPt f k n :=
  hfixed

/-- Rational normal form of the correction ratio. -/
theorem ratio_normal_form {q n c : ℚ} (hq : q ≠ 0) (hn : n ≠ 0) :
    q * (1 + c / (q * n)) = (q * n + c) / n := by
  field_simp [hq, hn]

/-- Exact rational non-strict correction-ratio inequality. -/
theorem ratio_le_iff {p q n c : ℚ} (hn : 0 < n) (hq : 0 < q) :
    p ≤ q * (1 + c / (q * n)) ↔ p * n ≤ q * n + c := by
  rw [ratio_normal_form hq.ne' hn.ne', le_div_iff₀ hn]

/-- Exact rational strict correction-ratio inequality. -/
theorem ratio_lt_iff {p q n c : ℚ} (hn : 0 < n) (hq : 0 < q) :
    p < q * (1 + c / (q * n)) ↔ p * n < q * n + c := by
  rw [ratio_normal_form hq.ne' hn.ne', lt_div_iff₀ hn]

/-- Under an affine identity, rational non-strictness is endpoint non-descent. -/
theorem ratio_le_iff_le_of_affine {p q n x c : ℚ}
    (hp : 0 < p) (hn : 0 < n) (hq : 0 < q)
    (haff : p * x = q * n + c) :
    p ≤ q * (1 + c / (q * n)) ↔ n ≤ x := by
  rw [ratio_le_iff hn hq, ← haff]
  exact mul_le_mul_iff_right₀ hp

/-- Under an affine identity, rational strictness is strict endpoint growth. -/
theorem ratio_lt_iff_lt_of_affine {p q n x c : ℚ}
    (hp : 0 < p) (hn : 0 < n) (hq : 0 < q)
    (haff : p * x = q * n + c) :
    p < q * (1 + c / (q * n)) ↔ n < x := by
  rw [ratio_lt_iff hn hq, ← haff]
  exact mul_lt_mul_iff_right₀ hp

/-- Under an affine identity, equality of the correction ratio is precisely
`x = n`; no non-descent hypothesis is needed for this equivalence. -/
theorem ratio_eq_iff_eq_of_affine {p q n x c : ℚ}
    (hp : 0 < p) (hn : 0 < n) (hq : 0 < q)
    (haff : p * x = q * n + c) :
    p = q * (1 + c / (q * n)) ↔ x = n := by
  rw [ratio_normal_form hq.ne' hn.ne', eq_div_iff hn.ne']
  constructor
  · intro h
    have hmul : p * n = p * x := h.trans haff.symm
    exact (mul_left_cancel₀ hp.ne' hmul).symm
  · intro h
    subst x
    exact haff

/-- Non-descent gives the non-strict rational correction-ratio bound. -/
theorem nonDescent_ratio_le {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ f^[j] n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 : ℚ) ^ k ≤ (3 : ℚ) ^ S *
      (1 + (c : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) := by
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hq : (0 : ℚ) < (3 : ℚ) ^ S := by positivity
  have hle := nonDescent_mul_le hnd haff
  have hleQ : (2 : ℚ) ^ k * (n : ℚ) ≤
      (3 : ℚ) ^ S * (n : ℚ) + (c : ℚ) := by
    exact_mod_cast hle
  exact (ratio_le_iff hnQ hq).mpr hleQ

/-- The literal strict rational claim is equivalent to strict endpoint growth. -/
theorem nonDescent_ratio_lt_iff {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ S *
      (1 + (c : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) ↔ n < f^[k] n := by
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have haffQ : (2 : ℚ) ^ k * (f^[k] n : ℚ) =
      (3 : ℚ) ^ S * (n : ℚ) + (c : ℚ) := by
    exact_mod_cast haff
  have h := ratio_lt_iff_lt_of_affine
    (p := (2 : ℚ) ^ k) (q := (3 : ℚ) ^ S) (n := (n : ℚ))
    (x := (f^[k] n : ℚ)) (c := (c : ℚ))
    (by positivity) hnQ (by positivity) haffQ
  simpa only [Nat.cast_lt] using h

/-- Equality of the rational correction ratio is equivalent to a fixed
endpoint, hence to a cycle of period dividing `k`. -/
theorem nonDescent_ratio_eq_iff {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ S *
      (1 + (c : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) ↔ f^[k] n = n := by
  have hnQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have haffQ : (2 : ℚ) ^ k * (f^[k] n : ℚ) =
      (3 : ℚ) ^ S * (n : ℚ) + (c : ℚ) := by
    exact_mod_cast haff
  simpa only [Nat.cast_inj] using
    (ratio_eq_iff_eq_of_affine
      (p := (2 : ℚ) ^ k) (q := (3 : ℚ) ^ S) (n := (n : ℚ))
      (x := (f^[k] n : ℚ)) (c := (c : ℚ))
      (by positivity) hnQ (by positivity) haffQ)

/-- A fixed endpoint forces equality, so the strict ratio claim fails. -/
theorem nonDescent_ratio_eq_of_fixed {f : ℕ → ℕ} {n k S c : ℕ} (hn : 0 < n)
    (hfixed : f^[k] n = n)
    (haff : 2 ^ k * f^[k] n = 3 ^ S * n + c) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ S *
      (1 + (c : ℚ) / ((3 : ℚ) ^ S * (n : ℚ))) :=
  (nonDescent_ratio_eq_iff hn haff).mpr hfixed


/-- Non-descent throughout the positive-time prefix. -/
def NonDescentPrefix (n k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j

/-- Canonical accelerated-orbit form of the affine non-descent lower bound. -/
theorem nonDescent_two_pow_mul_le {n k : ℕ} (hnd : NonDescentPrefix n k) :
    2 ^ k * n ≤ 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [NonDescentPrefix, acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  exact nonDescent_mul_le hnd' haff

/-- Requested positive-gap natural-subtraction consequence. -/
theorem nonDescent_gap_mul_le {n k : ℕ}
    (_hgap : 3 ^ (cycleOdds n k) < 2 ^ k) (hnd : NonDescentPrefix n k) :
    (2 ^ k - 3 ^ (cycleOdds n k)) * n ≤ cycleCorrection n k :=
  affine_tsub_mul_le (nonDescent_two_pow_mul_le hnd)

/-- Integer subtraction form of the canonical non-descent lower bound. -/
theorem nonDescent_gap_mul_le_int {n k : ℕ} (hnd : NonDescentPrefix n k) :
    ((2 : ℤ) ^ k - (3 : ℤ) ^ (cycleOdds n k)) * (n : ℤ) ≤
      (cycleCorrection n k : ℤ) := by
  have h := affine_sub_mul_le_int (nonDescent_two_pow_mul_le hnd)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-- Exact natural floor-division form of the canonical lower bound. -/
theorem nonDescent_le_correction_div {n k : ℕ} (hn : 0 < n)
    (hnd : NonDescentPrefix n k) :
    2 ^ k ≤ 3 ^ (cycleOdds n k) + cycleCorrection n k / n :=
  (affine_le_add_div_iff hn).mpr (nonDescent_two_pow_mul_le hnd)

/-- Canonical sufficient descent criterion, with the endpoint as witness. -/
theorem exists_descent_of_two_mul_le_of_correction_lt {n k : ℕ}
    (hpow : 2 * 3 ^ (cycleOdds n k) ≤ 2 ^ k)
    (hc : cycleCorrection n k < 3 ^ (cycleOdds n k) * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ acceleratedOrbit n j < n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  have h := exists_iterate_lt_of_two_mul_le_of_correction_lt
    (f := acceleratedStep) (n := n) (k := k) (S := cycleOdds n k)
    (c := cycleCorrection n k) haff hpow hc
  simpa only [acceleratedOrbit] using h

/-- Canonical non-strict rational correction-ratio bound. -/
theorem nonDescent_correction_ratio_le {n k : ℕ} (hn : 0 < n)
    (hnd : NonDescentPrefix n k) :
    (2 : ℚ) ^ k ≤ (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [NonDescentPrefix, acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  exact nonDescent_ratio_le hn hnd' haff

/-- The strict rational claim is exactly strict endpoint growth. -/
theorem correction_ratio_lt_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) ↔
      n < acceleratedOrbit n k := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_lt_iff (f := acceleratedStep) (n := n) (k := k)
      (S := cycleOdds n k) (c := cycleCorrection n k) hn haff)

/-- A valid conditional strict theorem: strict endpoint growth is an explicit
hypothesis, not derived from non-descent alone. -/
theorem correction_ratio_lt_of_orbit_lt {n k : ℕ} (hn : 0 < n)
    (hgrowth : n < acceleratedOrbit n k) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) :=
  (correction_ratio_lt_iff hn).mpr hgrowth

/-- Under non-descent, non-return is precisely enough to upgrade the
non-strict rational comparison to strictness. -/
theorem correction_ratio_lt_of_nonDescent_ne {n k : ℕ} (hn : 0 < n)
    (hnd : NonDescentPrefix n k) (hne : acceleratedOrbit n k ≠ n) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) := by
  apply correction_ratio_lt_of_orbit_lt hn
  have hle : n ≤ acceleratedOrbit n k := by
    cases k with
    | zero => exact (hne (acceleratedOrbit_zero n)).elim
    | succ k => exact hnd (k + 1) (Nat.succ_pos _) (Nat.le_refl _)
  exact lt_of_le_of_ne hle (Ne.symm hne)

/-- Equality of the rational correction ratio is exactly a return to `n`. -/
theorem correction_ratio_eq_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) ↔
      acceleratedOrbit n k = n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_eq_iff (f := acceleratedStep) (n := n) (k := k)
      (S := cycleOdds n k) (c := cycleCorrection n k) hn haff)

/-- A return forces ratio equality and hence refutes strictness at that prefix. -/
theorem correction_ratio_eq_of_cycle {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ (cycleOdds n k) *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ (cycleOdds n k) * (n : ℚ))) :=
  (correction_ratio_eq_iff hn).mpr hcycle

/-- A fixed accelerated-orbit endpoint is a periodic point. -/
theorem isPeriodicPt_acceleratedStep_of_cycle {n k : ℕ}
    (hcycle : acceleratedOrbit n k = n) :
    Function.IsPeriodicPt acceleratedStep k n := by
  apply isPeriodicPt_of_fixed
  simpa only [acceleratedOrbit] using hcycle

/-- Periodicity in shift form for the canonical accelerated orbit. -/
theorem acceleratedOrbit_add_of_cycle {n k : ℕ}
    (hcycle : acceleratedOrbit n k = n) (j : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit n j := by
  have hfixed : acceleratedStep^[k] n = n := by
    simpa only [acceleratedOrbit] using hcycle
  simpa only [acceleratedOrbit] using iterate_add_of_fixed hfixed j

end CollatzNonDescentRigidity

/-! ## Integrated component: `40_Edges` -/

/-!
# Edge cases and adversarial counterexamples

This fragment follows the canonical orbit/correction definitions. It contains
only closed computations and counterexamples, not the general non-descent API.
-/

namespace CollatzNonDescentRigidity
namespace EdgeCases

/-- Canonical zero-period data at a positive input. -/
theorem zero_period_edge_data :
    acceleratedOrbit 3 0 = 3 ∧ cycleOdds 3 0 = 0 ∧ cycleCorrection 3 0 = 0 := by
  decide

/-- If `k = 0` is allowed, the literal strict rational claim is false even
with `n ≥ 3`: non-descent is vacuous and both sides are one. -/
theorem strict_factored_rat_counterexample_k_zero :
    3 ≤ 3 ∧ (∀ j, 1 ≤ j → j ≤ 0 → 3 ≤ acceleratedOrbit 3 j) ∧
      ¬ ((2 : ℚ) ^ 0 <
        (3 : ℚ) ^ 0 * (1 + (0 : ℚ) / ((3 : ℚ) ^ 0 * (3 : ℚ)))) := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  intro j hj hjk
  omega

/-- Canonical zero-input data after one step. -/
theorem zero_start_edge_data :
    acceleratedOrbit 0 1 = 0 ∧ cycleOdds 0 1 = 0 ∧ cycleCorrection 0 1 = 0 := by
  decide

/-- Positivity of `n` is essential for the divided formula. At `n = 0`,
Lean's total division gives `0 / 0 = 0`, so even non-strictness fails. -/
theorem nonstrict_factored_rat_counterexample_n_zero :
    (∀ j, 1 ≤ j → j ≤ 1 → 0 ≤ acceleratedOrbit 0 j) ∧
      ¬ ((2 : ℚ) ^ 1 ≤
        (3 : ℚ) ^ 0 * (1 + (0 : ℚ) / ((3 : ℚ) ^ 0 * (0 : ℚ)))) := by
  refine ⟨?_, by norm_num⟩
  intro _ _ _
  exact Nat.zero_le _

/-- The trivial accelerated cycle realizes the equality obstruction to
strictness at positive time. -/
theorem trivial_cycle_edge_data :
    acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1 ∧ cycleCorrection 1 2 = 1 := by
  decide

/-- The trivial cycle is a non-descent prefix. -/
theorem trivial_cycle_nonDescent :
    ∀ j, 1 ≤ j → j ≤ 2 → 1 ≤ acceleratedOrbit 1 j := by
  intro j hj hjk
  have hj' : j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl <;> decide

/-- Equality, rather than strict inequality, holds on the trivial cycle. -/
theorem strict_factored_rat_counterexample_trivial_cycle :
    ¬ ((2 : ℚ) ^ 2 <
      (3 : ℚ) ^ 1 * (1 + (1 : ℚ) / ((3 : ℚ) ^ 1 * (1 : ℚ)))) := by
  norm_num

/-- The natural-division reading is not even a valid non-strict replacement:
this evaluates to `¬ 4 ≤ 3` on the trivial-cycle data. -/
theorem nonstrict_factored_nat_div_counterexample :
    ¬ (2 ^ 2 ≤ 3 ^ 1 * (1 + 1 / (3 ^ 1 * 1))) := by
  norm_num

/-- Integer Euclidean division has the same trivial-cycle counterexample. -/
theorem nonstrict_factored_int_div_counterexample :
    ¬ ((2 : ℤ) ^ 2 ≤ (3 : ℤ) ^ 1 * (1 + (1 : ℤ) / ((3 : ℤ) ^ 1 * 1))) := by
  norm_num

/-- The correction inequality in the drop criterion cannot be weakened from
`<` to `≤`. At zero the power hypothesis and non-strict correction hypothesis
hold, but a strict drop below zero is impossible. -/
theorem drop_criterion_needs_strict_correction :
    2 * 3 ^ 0 ≤ 2 ^ 1 ∧ 0 ≤ 3 ^ 0 * 0 ∧
      ¬ ∃ j, 1 ≤ j ∧ j ≤ 1 ∧ acceleratedOrbit 0 j < 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨_, _, _, hdrop⟩
  omega

/-- Odd count alone does not characterize equality in the sharp correction
bound. At time two both inputs have one odd step, but the early-odd word is
strict while the odd-suffix word attains equality. -/
theorem odd_count_alone_does_not_characterize_bound_equality :
    cycleOdds 1 2 = 1 ∧ cycleOdds 2 2 = 1 ∧
      cycleCorrection 1 2 < (3 ^ 1 - 2 ^ 1) * 2 ^ (2 - 1) ∧
      cycleCorrection 2 2 = (3 ^ 1 - 2 ^ 1) * 2 ^ (2 - 1) := by
  decide

/-- A positive-length all-even prefix has zero correction. Thus `k > 0` alone
does not prove correction positivity; the correct hypothesis is `S > 0`. -/
theorem all_even_positive_time_correction_edge_data :
    acceleratedOrbit 2 1 = 1 ∧ cycleOdds 2 1 = 0 ∧ cycleCorrection 2 1 = 0 := by
  decide

/-- The non-descent step `3 ↦ 5` illustrates why the natural truncated-gap
inequality needs no sign hypothesis: its natural left side is zero, while the
exact integer left side is negative. -/
theorem truncated_gap_sign_edge_data :
    acceleratedOrbit 3 1 = 5 ∧ cycleOdds 3 1 = 1 ∧ cycleCorrection 3 1 = 1 ∧
      (2 ^ 1 - 3 ^ 1) * 3 = 0 ∧
      (((2 : ℤ) ^ 1 - (3 : ℤ) ^ 1) * 3 = -3) := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num⟩

end EdgeCases
end CollatzNonDescentRigidity

/-! ## Integrated component: `50_Certificate` -/

namespace CollatzNonDescentRigidity.Finite

/-- Fused search for the first strict descent below the starting value.
The current orbit value is carried along, so each candidate costs one step. -/
def descentSearch (n current elapsed : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
      let next := acceleratedStep current
      if next < n then some (elapsed + 1)
      else descentSearch n next (elapsed + 1) fuel

/-- Search from time zero with the supplied fuel. -/
def firstDescent (n fuel : ℕ) : Option ℕ := descentSearch n n 0 fuel

/-- The local orbit equations keep this component independent of other proof APIs. -/
@[simp] theorem orbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem orbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Soundness and firstness of the fused search. -/
theorem descentSearch_some {n current elapsed fuel k : ℕ}
    (hc : current = acceleratedOrbit n elapsed)
    (h : descentSearch n current elapsed fuel = some k) :
    elapsed < k ∧ k ≤ elapsed + fuel ∧ acceleratedOrbit n k < n ∧
      ∀ j, elapsed < j → j < k → ¬ acceleratedOrbit n j < n := by
  induction fuel generalizing current elapsed with
  | zero => simp [descentSearch] at h
  | succ fuel ih =>
      rw [descentSearch] at h
      by_cases hd : acceleratedStep current < n
      · simp [hd] at h
        subst k
        have hnext : acceleratedOrbit n (elapsed + 1) = acceleratedStep current := by
          rw [orbit_succ, ← hc]
        exact ⟨by omega, by omega, by simpa [hnext] using hd, by omega⟩
      · have hrec : descentSearch n (acceleratedStep current) (elapsed + 1) fuel = some k := by
          simpa [hd] using h
        have hc' : acceleratedStep current = acceleratedOrbit n (elapsed + 1) := by
          rw [orbit_succ, ← hc]
        obtain ⟨hlo, hhi, hk, hfirst⟩ := ih hc' hrec
        refine ⟨by omega, by omega, hk, ?_⟩
        intro j hj hjk
        by_cases hje : j = elapsed + 1
        · subst j
          simpa [← hc'] using hd
        · exact hfirst j (by omega) hjk

/-- A returned time is positive, within fuel, a descent, and earliest. -/
theorem firstDescent_some {n fuel k : ℕ} (h : firstDescent n fuel = some k) :
    1 ≤ k ∧ k ≤ fuel ∧ acceleratedOrbit n k < n ∧
      ∀ j, 1 ≤ j → j < k → ¬ acceleratedOrbit n j < n := by
  obtain ⟨hlo, hhi, hk, hfirst⟩ :=
    descentSearch_some (n := n) (current := n) (elapsed := 0) (fuel := fuel) (k := k)
      (by simp) (by simpa [firstDescent] using h)
  exact ⟨by omega, by omega, hk, fun j hj ↦ hfirst j (by omega)⟩

/-- `IsFirstDescent n k` includes both descent and absence of every earlier descent. -/
def IsFirstDescent (n k : ℕ) : Prop :=
  1 ≤ k ∧ acceleratedOrbit n k < n ∧
    ∀ j, 1 ≤ j → j < k → ¬ acceleratedOrbit n j < n

/-- Per-input Boolean certificate.  Besides the requested size bound, it checks
the sharp maximum 81 and its two maximizers.  In particular, 27 is not maximal. -/
def smallDescentCheck (n : ℕ) : Bool :=
  match firstDescent n (12 * Nat.size n) with
  | none => false
  | some k => decide (k ≤ 81 ∧ (k = 81 → n = 703 ∨ n = 1407))

theorem smallDescentCheck_sound {n : ℕ} (h : smallDescentCheck n = true) :
    ∃ k, IsFirstDescent n k ∧ k ≤ 12 * Nat.size n ∧ k ≤ 81 ∧
      (k = 81 → n = 703 ∨ n = 1407) := by
  cases hk : firstDescent n (12 * Nat.size n) with
  | none => simp [smallDescentCheck, hk] at h
  | some k =>
      have hraw : k ≤ 81 ∧ (¬ k = 81 ∨ n = 703 ∨ n = 1407) := by
        simpa [smallDescentCheck, hk] using h
      have hmax : k ≤ 81 ∧ (k = 81 → n = 703 ∨ n = 1407) := by
        refine ⟨hraw.1, fun hk81 => ?_⟩
        rcases hraw.2 with hne | hn
        · exact (hne hk81).elim
        · exact hn
      obtain ⟨hk1, hkbound, hkdrop, hkfirst⟩ := firstDescent_some hk
      exact ⟨k, ⟨hk1, hkdrop, hkfirst⟩, hkbound, hmax⟩

/-- A Boolean certificate for at most 256 consecutive inputs. -/
def descentChunkCertified (start len : ℕ) : Bool :=
  (List.range len).all fun i ↦ smallDescentCheck (start + i)

/-- The strengthened proposition certified by one Boolean interval check. -/
def DescentCertified (start len : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → n < start + len →
    ∃ k, IsFirstDescent n k ∧ k ≤ 12 * Nat.size n ∧ k ≤ 81 ∧
      (k = 81 → n = 703 ∨ n = 1407)

theorem descentChunkCertified_sound {start len : ℕ}
    (h : descentChunkCertified start len = true) : DescentCertified start len := by
  intro n hlo hhi
  have hmem : n - start ∈ List.range len := List.mem_range.mpr (by omega)
  have hi := List.all_eq_true.mp h (n - start) hmem
  have hn : start + (n - start) = n := by omega
  rw [hn] at hi
  exact smallDescentCheck_sound hi

theorem descentCertified_union {start left right : ℕ}
    (hl : DescentCertified start left)
    (hr : DescentCertified (start + left) right) :
    DescentCertified start (left + right) := by
  intro n hlo hhi
  by_cases hn : n < start + left
  · exact hl n hlo hn
  · exact hr n (by omega) (by omega)

/-- Ordinary `decide` certificate for `3 ≤ n < 259` (256 inputs). -/
theorem descent_chunk_000 : descentChunkCertified 3 256 = true := by decide

/-- Ordinary `decide` certificate for `259 ≤ n < 515` (256 inputs). -/
theorem descent_chunk_001 : descentChunkCertified 259 256 = true := by decide

/-- Ordinary `decide` certificate for `515 ≤ n < 771` (256 inputs). -/
theorem descent_chunk_002 : descentChunkCertified 515 256 = true := by decide

/-- Ordinary `decide` certificate for `771 ≤ n < 1027` (256 inputs). -/
theorem descent_chunk_003 : descentChunkCertified 771 256 = true := by decide

/-- Ordinary `decide` certificate for `1027 ≤ n < 1283` (256 inputs). -/
theorem descent_chunk_004 : descentChunkCertified 1027 256 = true := by decide

/-- Ordinary `decide` certificate for `1283 ≤ n < 1539` (256 inputs). -/
theorem descent_chunk_005 : descentChunkCertified 1283 256 = true := by decide

/-- Ordinary `decide` certificate for `1539 ≤ n < 1795` (256 inputs). -/
theorem descent_chunk_006 : descentChunkCertified 1539 256 = true := by decide

/-- Ordinary `decide` certificate for `1795 ≤ n < 2051` (256 inputs). -/
theorem descent_chunk_007 : descentChunkCertified 1795 256 = true := by decide

/-- Ordinary `decide` certificate for `2051 ≤ n < 2307` (256 inputs). -/
theorem descent_chunk_008 : descentChunkCertified 2051 256 = true := by decide

/-- Ordinary `decide` certificate for `2307 ≤ n < 2563` (256 inputs). -/
theorem descent_chunk_009 : descentChunkCertified 2307 256 = true := by decide

/-- Ordinary `decide` certificate for `2563 ≤ n < 2819` (256 inputs). -/
theorem descent_chunk_010 : descentChunkCertified 2563 256 = true := by decide

/-- Ordinary `decide` certificate for `2819 ≤ n < 3075` (256 inputs). -/
theorem descent_chunk_011 : descentChunkCertified 2819 256 = true := by decide

/-- Ordinary `decide` certificate for `3075 ≤ n < 3331` (256 inputs). -/
theorem descent_chunk_012 : descentChunkCertified 3075 256 = true := by decide

/-- Ordinary `decide` certificate for `3331 ≤ n < 3587` (256 inputs). -/
theorem descent_chunk_013 : descentChunkCertified 3331 256 = true := by decide

/-- Ordinary `decide` certificate for `3587 ≤ n < 3843` (256 inputs). -/
theorem descent_chunk_014 : descentChunkCertified 3587 256 = true := by decide

/-- Ordinary `decide` certificate for `3843 ≤ n < 4096` (253 inputs). -/
theorem descent_chunk_015 : descentChunkCertified 3843 253 = true := by decide

/-- The requested value at 27, computed by the same fused search. -/
theorem firstDescent_27 : firstDescent 27 60 = some 59 := by decide

theorem isFirstDescent_27 : IsFirstDescent 27 59 := by
  obtain ⟨hk1, _hkbound, hkdrop, hkfirst⟩ := firstDescent_some firstDescent_27
  exact ⟨hk1, hkdrop, hkfirst⟩

theorem descent_27_value : acceleratedOrbit 27 59 = 23 := by decide

/-- The actual maximum is attained at both 703 and 1407, not at 27. -/
theorem firstDescent_703 : firstDescent 703 120 = some 81 := by decide

theorem isFirstDescent_703 : IsFirstDescent 703 81 := by
  obtain ⟨hk1, _hkbound, hkdrop, hkfirst⟩ := firstDescent_some firstDescent_703
  exact ⟨hk1, hkdrop, hkfirst⟩

theorem descent_703_value : acceleratedOrbit 703 81 = 628 := by decide

theorem firstDescent_1407 : firstDescent 1407 132 = some 81 := by decide

theorem isFirstDescent_1407 : IsFirstDescent 1407 81 := by
  obtain ⟨hk1, _hkbound, hkdrop, hkfirst⟩ := firstDescent_some firstDescent_1407
  exact ⟨hk1, hkdrop, hkfirst⟩

theorem descent_1407_value : acceleratedOrbit 1407 81 = 1256 := by decide

/-- Balanced logical union of the sixteen small certificates; this is not a
monolithic enumeration.  The length 4093 gives `3 + 4093 = 4096`. -/
theorem descentCertified_3_4093 : DescentCertified 3 4093 :=
  (descentCertified_union
    (descentCertified_union
      (descentCertified_union
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_000)
          (descentChunkCertified_sound descent_chunk_001))
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_002)
          (descentChunkCertified_sound descent_chunk_003)))
      (descentCertified_union
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_004)
          (descentChunkCertified_sound descent_chunk_005))
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_006)
          (descentChunkCertified_sound descent_chunk_007))))
    (descentCertified_union
      (descentCertified_union
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_008)
          (descentChunkCertified_sound descent_chunk_009))
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_010)
          (descentChunkCertified_sound descent_chunk_011)))
      (descentCertified_union
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_012)
          (descentChunkCertified_sound descent_chunk_013))
        (descentCertified_union
          (descentChunkCertified_sound descent_chunk_014)
          (descentChunkCertified_sound descent_chunk_015)))))

/-- Every requested input has an earliest descent within its individual size bound. -/
theorem smallDescent_below_4096 {n : ℕ} (hn3 : 3 ≤ n) (hn : n < 4096) :
    ∃ k, IsFirstDescent n k ∧ k ≤ 12 * Nat.size n ∧ k ≤ 81 ∧
      (k = 81 → n = 703 ∨ n = 1407) := by
  exact descentCertified_3_4093 n hn3 (by omega)

/-- The requested finite drop statement; no convergence or global drift is asserted. -/
theorem exists_descent_below_4096 {n : ℕ} (hn3 : 3 ≤ n) (hn : n < 4096) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 * Nat.size n ∧ acceleratedOrbit n k < n := by
  obtain ⟨k, hkfirst, hkbound, _hk81, _hkmax⟩ := smallDescent_below_4096 hn3 hn
  exact ⟨k, hkfirst.1, hkbound, hkfirst.2.1⟩

/-- The sharp maximum and its complete set of maximizers on the certified range. -/
theorem firstDescent_maximum_81 :
    IsFirstDescent 703 81 ∧ IsFirstDescent 1407 81 ∧
      ∀ n : ℕ, 3 ≤ n → n < 4096 →
        ∃ k, IsFirstDescent n k ∧ k ≤ 81 ∧ (k = 81 → n = 703 ∨ n = 1407) := by
  refine ⟨isFirstDescent_703, isFirstDescent_1407, ?_⟩
  intro n hn3 hn
  obtain ⟨k, hkfirst, _hkbound, hk81, hkmax⟩ := smallDescent_below_4096 hn3 hn
  exact ⟨k, hkfirst, hk81, hkmax⟩

/-- Explicit refutation of the requested claim that 27 is the unique maximum. -/
theorem firstDescent_27_not_unique_maximum :
    ∃ n : ℕ, 3 ≤ n ∧ n < 4096 ∧ n ≠ 27 ∧
      ∃ k, IsFirstDescent n k ∧ 59 < k := by
  exact ⟨703, by decide, by decide, by decide, 81, isFirstDescent_703, by decide⟩

end CollatzNonDescentRigidity.Finite

/-! ## Integrated component: `60_Extremal` -/

/- Optional integration checks.  These use direction A's generic theorems,
so they add no numerical kernel computation beyond the descent chunks. -/
namespace CollatzNonDescentRigidity.Finite

theorem trajectory_27_affine_at_first :
    2 ^ 59 * acceleratedOrbit 27 59 =
      3 ^ (cycleOdds 27 59) * 27 + cycleCorrection 27 59 :=
  two_pow_mul_orbit_eq_three_pow_mul_add_correction 27 59

theorem trajectory_27_correction_bound_at_first :
    cycleCorrection 27 59 ≤
      (3 ^ (cycleOdds 27 59) - 2 ^ (cycleOdds 27 59)) *
        2 ^ (59 - cycleOdds 27 59) :=
  cycleCorrection_bound 27 59

theorem extremal_703_affine_at_first :
    2 ^ 81 * acceleratedOrbit 703 81 =
      3 ^ (cycleOdds 703 81) * 703 + cycleCorrection 703 81 :=
  two_pow_mul_orbit_eq_three_pow_mul_add_correction 703 81

theorem extremal_703_correction_bound_at_first :
    cycleCorrection 703 81 ≤
      (3 ^ (cycleOdds 703 81) - 2 ^ (cycleOdds 703 81)) *
        2 ^ (81 - cycleOdds 703 81) :=
  cycleCorrection_bound 703 81

theorem extremal_1407_affine_at_first :
    2 ^ 81 * acceleratedOrbit 1407 81 =
      3 ^ (cycleOdds 1407 81) * 1407 + cycleCorrection 1407 81 :=
  two_pow_mul_orbit_eq_three_pow_mul_add_correction 1407 81

theorem extremal_1407_correction_bound_at_first :
    cycleCorrection 1407 81 ≤
      (3 ^ (cycleOdds 1407 81) - 2 ^ (cycleOdds 1407 81)) *
        2 ^ (81 - cycleOdds 1407 81) :=
  cycleCorrection_bound 1407 81

end CollatzNonDescentRigidity.Finite

/-! ## Integrated component: `61_ExtremalNumeric` -/

namespace CollatzNonDescentRigidity.Finite

/-- Fully evaluated affine data at the first descent of 27. -/
theorem trajectory_27_affine_numeric :
    cycleOdds 27 59 = 37 ∧ cycleCorrection 27 59 = 1100931843921811423 ∧
      2 ^ 59 * acceleratedOrbit 27 59 = 13258597302978740224 ∧
      3 ^ 37 * 27 + 1100931843921811423 = 13258597302978740224 := by
  decide

/-- Fully evaluated affine data at the first descent of 703. -/
theorem extremal_703_affine_numeric :
    cycleOdds 703 81 = 51 ∧ cycleCorrection 703 81 = 4363973393857133714501915 ∧
      2 ^ 81 * acceleratedOrbit 703 81 = 1518410829435974243430957056 ∧
      3 ^ 51 * 703 + 4363973393857133714501915 = 1518410829435974243430957056 := by
  decide

/-- Fully evaluated affine data at the first descent of 1407. -/
theorem extremal_1407_affine_numeric :
    cycleOdds 1407 81 = 51 ∧ cycleCorrection 1407 81 = 6574252824638709662693083 ∧
      2 ^ 81 * acceleratedOrbit 1407 81 = 3036821658871948486861914112 ∧
      3 ^ 51 * 1407 + 6574252824638709662693083 = 3036821658871948486861914112 := by
  decide

end CollatzNonDescentRigidity.Finite

/-! ## Integrated component: `70_FirstDescent` -/

/-!
# Abstract first-descent specifications and bounded search

The sequence `o : ℕ → ℕ` is arbitrary.  A first descent is a positive time at
which `o j < o 0`, with no strictly earlier positive descent.  The ascending
search inspects times `1, ..., b`; it is proved sound and complete, including
the exact characterization of the `none` case.  No convergence assertion is
made about any sequence.
-/

namespace CollatzNonDescentRigidity.FirstDescent


/-- A positive strict descent with no earlier positive strict descent. -/
def IsFirstDescent (o : ℕ → ℕ) (j : ℕ) : Prop :=
  1 ≤ j ∧ o j < o 0 ∧ ∀ i, 1 ≤ i → i < j → ¬(o i < o 0)

/-- Any two first-descent times for the same sequence coincide. -/
theorem isFirstDescent_unique {o : ℕ → ℕ} {j k : ℕ}
    (hj : IsFirstDescent o j) (hk : IsFirstDescent o k) : j = k := by
  by_cases hjk : j < k
  · have hn := hk.2.2 j hj.1 hjk
    exact (hn hj.2.1).elim
  by_cases hkj : k < j
  · have hn := hj.2.2 k hk.1 hkj
    exact (hn hk.2.1).elim
  omega

/-- A strict positive descent exists exactly when a first descent exists. -/
theorem exists_isFirstDescent_iff (o : ℕ → ℕ) :
    (∃ j, IsFirstDescent o j) ↔ ∃ j, 1 ≤ j ∧ o j < o 0 := by
  classical
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.1, hj.2.1⟩
  · rintro ⟨j, hj, hdrop⟩
    let p : ℕ → Prop := fun t => 1 ≤ t ∧ o t < o 0
    have hex : ∃ t, p t := ⟨j, hj, hdrop⟩
    let m : ℕ := Nat.find hex
    have hm : p m := Nat.find_spec hex
    refine ⟨m, hm.1, hm.2, ?_⟩
    intro i hi him hidrop
    have hip : p i := ⟨hi, hidrop⟩
    have hle : m ≤ i := by
      exact Nat.find_le hip
    omega

/-- The least descent inherits every bound satisfied by one descent witness. -/
theorem exists_isFirstDescent_le_of_descent {o : ℕ → ℕ} {b d : ℕ}
    (hd : 1 ≤ d) (hdb : d ≤ b) (hdrop : o d < o 0) :
    ∃ j, j ≤ b ∧ IsFirstDescent o j := by
  obtain ⟨j, hj⟩ := (exists_isFirstDescent_iff o).mpr ⟨d, hd, hdrop⟩
  refine ⟨j, ?_, hj⟩
  by_contra hjb
  have hbj : b < j := Nat.lt_of_not_ge hjb
  have hdj : d < j := lt_of_le_of_lt hdb hbj
  have hn := hj.2.2 d hd hdj
  exact hn hdrop

/-- Ascending search from `start`, consuming one unit of fuel per candidate. -/
def searchFrom (o : ℕ → ℕ) (start : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
      if o start < o 0 then some start else searchFrom o (start + 1) fuel

/-- Search the positive candidates `1, ..., b` in chronological order. -/
def search (o : ℕ → ℕ) (b : ℕ) : Option ℕ := searchFrom o 1 b

/-- A search result is in the searched interval, is a descent, and has no
skipped descent between `start` and the result. -/
theorem searchFrom_sound {o : ℕ → ℕ} {start fuel j : ℕ}
    (h : searchFrom o start fuel = some j) :
    start ≤ j ∧ j < start + fuel ∧ o j < o 0 ∧
      ∀ i, start ≤ i → i < j → ¬(o i < o 0) := by
  induction fuel generalizing start with
  | zero => simp [searchFrom] at h
  | succ fuel ih =>
      rw [searchFrom] at h
      by_cases hd : o start < o 0
      · rw [if_pos hd] at h
        cases h
        exact ⟨by omega, by omega, hd, by omega⟩
      · rw [if_neg hd] at h
        obtain ⟨hsj, hjf, hjdrop, hfirst⟩ := ih h
        refine ⟨by omega, by omega, hjdrop, ?_⟩
        intro i hi hij
        by_cases his : i = start
        · subst i
          exact hd
        · exact hfirst i (by omega) hij

/-- Any descent in the searched interval makes the search return a result. -/
theorem searchFrom_complete {o : ℕ → ℕ} {start fuel d : ℕ}
    (hsd : start ≤ d) (hdf : d < start + fuel) (hd : o d < o 0) :
    ∃ j, searchFrom o start fuel = some j := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
      by_cases hstart : o start < o 0
      · refine ⟨start, ?_⟩
        rw [searchFrom, if_pos hstart]
      · have hne : d ≠ start := by
          intro hdeq
          subst d
          exact hstart hd
        have hsd' : start + 1 ≤ d := by omega
        have hdf' : d < start + 1 + fuel := by omega
        obtain ⟨j, hj⟩ := ih (start := start + 1) hsd' hdf'
        refine ⟨j, ?_⟩
        rw [searchFrom, if_neg hstart]
        exact hj

/-- Soundness and firstness for the positive bounded search. -/
theorem search_sound {o : ℕ → ℕ} {b j : ℕ}
    (h : search o b = some j) : j ≤ b ∧ IsFirstDescent o j := by
  obtain ⟨h1j, hjb, hjdrop, hfirst⟩ := searchFrom_sound h
  have hjle : j ≤ b := by omega
  refine ⟨hjle, h1j, hjdrop, ?_⟩
  intro i hi hij
  exact hfirst i hi hij

/-- Completeness for the positive bounded search. -/
theorem search_complete {o : ℕ → ℕ} {b d : ℕ}
    (hd : 1 ≤ d) (hdb : d ≤ b) (hdrop : o d < o 0) :
    ∃ j, search o b = some j := by
  exact searchFrom_complete (o := o) (start := 1) (fuel := b) (d := d)
    hd (by omega) hdrop

/-- Exact existence characterization for the bounded search. -/
theorem search_exists_some_iff (o : ℕ → ℕ) (b : ℕ) :
    (∃ j, search o b = some j) ↔ ∃ d, 1 ≤ d ∧ d ≤ b ∧ o d < o 0 := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨hjb, hfirst⟩ := search_sound hj
    exact ⟨j, hfirst.1, hjb, hfirst.2.1⟩
  · rintro ⟨d, hd, hdb, hdrop⟩
    exact search_complete hd hdb hdrop

/-- The search returns `none` exactly when no searched candidate descends. -/
theorem search_eq_none_iff (o : ℕ → ℕ) (b : ℕ) :
    search o b = none ↔ ∀ d, 1 ≤ d → d ≤ b → ¬(o d < o 0) := by
  constructor
  · intro hs d hd hdb hdrop
    obtain ⟨j, hj⟩ := search_complete (o := o) (b := b) (d := d) hd hdb hdrop
    rw [hs] at hj
    contradiction
  · intro hno
    cases hs : search o b with
    | none => rfl
    | some j =>
        obtain ⟨hjb, hfirst⟩ := search_sound hs
        have hn := hno j hfirst.1 hjb
        exact (hn hfirst.2.1).elim

/-- A bounded result agrees with the global first descent, if one is supplied. -/
theorem search_some_eq_of_isFirstDescent {o : ℕ → ℕ} {b j k : ℕ}
    (hj : search o b = some j) (hk : IsFirstDescent o k) : j = k := by
  obtain ⟨_hjb, hfirst⟩ := search_sound hj
  exact isFirstDescent_unique hfirst hk

end CollatzNonDescentRigidity.FirstDescent

/-! ## Integrated component: `71_FirstAccelerated` -/

/-!
Instantiation of the abstract first-descent API for accelerated Collatz.

Prerequisites: canonical `acceleratedOrbit` in `CollatzNonDescentRigidity`, and
`FirstDescentSearch.lean`.  No numeric certificate or global descent claim is
introduced here.  The integration header owns the import and options.
-/

namespace CollatzNonDescentRigidity.FirstDescent

/-- First strict descent below the accelerated-orbit starting value. -/
abbrev IsFirstAcceleratedDescent (n j : ℕ) : Prop :=
  IsFirstDescent (acceleratedOrbit n) j

/-- Bounded chronological search on an accelerated orbit. -/
abbrev firstAcceleratedDescent (n fuel : ℕ) : Option ℕ :=
  search (acceleratedOrbit n) fuel

/-- Unfolded form of the accelerated first-descent predicate. -/
theorem isFirstAcceleratedDescent_iff (n j : ℕ) :
    IsFirstAcceleratedDescent n j ↔
      1 ≤ j ∧ acceleratedOrbit n j < n ∧
        ∀ i, 1 ≤ i → i < j → ¬(acceleratedOrbit n i < n) := Iff.rfl

/-- The abstract uniqueness theorem, specialized to accelerated orbits. -/
theorem isFirstAcceleratedDescent_unique {n j k : ℕ}
    (hj : IsFirstAcceleratedDescent n j) (hk : IsFirstAcceleratedDescent n k) : j = k := by
  exact isFirstDescent_unique hj hk

/-- Soundness and firstness of the accelerated bounded search. -/
theorem firstAcceleratedDescent_sound {n fuel j : ℕ}
    (h : firstAcceleratedDescent n fuel = some j) :
    j ≤ fuel ∧ IsFirstAcceleratedDescent n j := by
  exact search_sound h

/-- Exact existence characterization of the accelerated bounded search. -/
theorem firstAcceleratedDescent_exists_some_iff (n fuel : ℕ) :
    (∃ j, firstAcceleratedDescent n fuel = some j) ↔
      ∃ d, 1 ≤ d ∧ d ≤ fuel ∧ acceleratedOrbit n d < n := by
  exact search_exists_some_iff (acceleratedOrbit n) fuel

/-- Exact `none` characterization of the accelerated bounded search. -/
theorem firstAcceleratedDescent_eq_none_iff (n fuel : ℕ) :
    firstAcceleratedDescent n fuel = none ↔
      ∀ d, 1 ≤ d → d ≤ fuel → ¬(acceleratedOrbit n d < n) := by
  exact search_eq_none_iff (acceleratedOrbit n) fuel

/-- A bounded result is the global first descent whenever the latter exists. -/
theorem firstAcceleratedDescent_some_eq_of_isFirst {n fuel j k : ℕ}
    (hj : firstAcceleratedDescent n fuel = some j)
    (hk : IsFirstAcceleratedDescent n k) : j = k := by
  exact search_some_eq_of_isFirstDescent hj hk

end CollatzNonDescentRigidity.FirstDescent

/-! ## Integrated component: `90_Integration` -/

/-! ## Release-only mathematical glue

These lemmas are deliberately parameterized by the first-drop function. The
finite certificate must discharge the two numerical hypotheses with ordinary
`decide`; this fragment does not hide a finite computation or assert a global
bound. In particular, the requested unique-maximum clause is not retained.
-/

namespace CollatzNonDescentRigidity
namespace Release

/-- If the measured first-drop times at 27 and 703 are 59 and 81, then 27 is
not even a maximum on the requested finite interval, let alone a unique one. -/
theorem n27_not_maximum_of_dropTime
    (dropTime : ℕ → ℕ)
    (h27 : dropTime 27 = 59)
    (h703 : dropTime 703 = 81) :
    ¬ (∀ n : ℕ, 3 ≤ n → n < 4096 → dropTime n ≤ dropTime 27) := by
  intro hmax
  have hle := hmax 703 (by omega) (by omega)
  omega

/-- The same two certified values refute the stronger assertion that every
maximizer of the finite first-drop function is 27. -/
theorem n27_not_unique_maximum_of_dropTime
    (dropTime : ℕ → ℕ)
    (h27 : dropTime 27 = 59)
    (h703 : dropTime 703 = 81) :
    ¬ ((∀ n : ℕ, 3 ≤ n → n < 4096 → dropTime n ≤ dropTime 27) ∧
      (∀ m : ℕ, 3 ≤ m → m < 4096 →
        dropTime 27 ≤ dropTime m → m = 27)) := by
  rintro ⟨hmax, _⟩
  exact n27_not_maximum_of_dropTime dropTime h27 h703 hmax

/-- Concrete affine lower bound for a non-descending accelerated prefix. -/
theorem accelerated_nonDescent_mul_le {n k : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    2 ^ k * n ≤ 3 ^ cycleOdds n k * n + cycleCorrection n k := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_mul_le (f := acceleratedStep) hnd' haff

/-- Positive-gap truncated-subtraction consequence for the canonical orbit. -/
theorem accelerated_nonDescent_tsub_mul_le_of_gap {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_tsub_mul_le_of_gap (f := acceleratedStep) hgap hnd' haff

/-- Integer subtraction form of the canonical non-descent consequence. -/
theorem accelerated_nonDescent_sub_mul_le_int {n k : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    ((2 : ℤ) ^ k - (3 : ℤ) ^ cycleOdds n k) * (n : ℤ) ≤
      (cycleCorrection n k : ℤ) := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_sub_mul_le_int (f := acceleratedStep) hnd' haff

/-- Exact natural-division form of the canonical non-strict inequality. -/
theorem accelerated_nonDescent_le_add_div {n k : ℕ} (hn : 0 < n)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    2 ^ k ≤ 3 ^ cycleOdds n k + cycleCorrection n k / n := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_le_add_div (f := acceleratedStep) hn hnd' haff

/-- The requested sufficient criterion, with an explicit positive-time witness. -/
theorem accelerated_exists_descent_of_two_mul_le_of_correction_lt {n k : ℕ}
    (hpow : 2 * 3 ^ cycleOdds n k ≤ 2 ^ k)
    (hc : cycleCorrection n k < 3 ^ cycleOdds n k * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ acceleratedOrbit n j < n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  obtain ⟨j, hj, hjk, hdrop⟩ :=
    exists_iterate_lt_of_two_mul_le_of_correction_lt
      (f := acceleratedStep) haff hpow hc
  exact ⟨j, hj, hjk, by simpa only [acceleratedOrbit] using hdrop⟩

/-- Non-strict rational correction-ratio form for the canonical orbit. -/
theorem accelerated_nonDescent_ratio_le {n k : ℕ} (hn : 0 < n)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    (2 : ℚ) ^ k ≤ (3 : ℚ) ^ cycleOdds n k *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ cycleOdds n k * (n : ℚ))) := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_ratio_le (f := acceleratedStep) hn hnd' haff

/-- The literal strict ratio is exactly strict endpoint growth, not a
consequence of non-descent alone. -/
theorem accelerated_ratio_lt_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ cycleOdds n k *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ cycleOdds n k * (n : ℚ))) ↔
      n < acceleratedOrbit n k := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_lt_iff (f := acceleratedStep) hn haff)

/-- Equality of the canonical ratio is exactly a return to the starting point. -/
theorem accelerated_ratio_eq_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ cycleOdds n k *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ cycleOdds n k * (n : ℚ))) ↔
      acceleratedOrbit n k = n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_eq_iff (f := acceleratedStep) hn haff)

/-- A returned accelerated iterate is a periodic point in the standard API. -/
theorem accelerated_isPeriodicPt_of_orbit_eq {n k : ℕ}
    (hfixed : acceleratedOrbit n k = n) :
    Function.IsPeriodicPt acceleratedStep k n := by
  apply isPeriodicPt_of_fixed (f := acceleratedStep)
  simpa only [acceleratedOrbit] using hfixed

end Release
end CollatzNonDescentRigidity

#print axioms CollatzNonDescentRigidity.acceleratedStep

#print axioms CollatzNonDescentRigidity.acceleratedOrbit

#print axioms CollatzNonDescentRigidity.acceleratedOrbit_zero

#print axioms CollatzNonDescentRigidity.acceleratedOrbit_succ

#print axioms CollatzNonDescentRigidity.cycleOdds

#print axioms CollatzNonDescentRigidity.cycleCorrection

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

#print axioms CollatzNonDescentRigidity.correctionSummand

#print axioms CollatzNonDescentRigidity.correctionSummand_add_one

#print axioms CollatzNonDescentRigidity.cycleCorrection_eq_sum

#print axioms CollatzNonDescentRigidity.cycleCorrection_scaled_bound

#print axioms CollatzNonDescentRigidity.cycleCorrection_add_two_pow_bound

#print axioms CollatzNonDescentRigidity.cycleCorrection_bound

#print axioms CollatzNonDescentRigidity.OddSuffix

#print axioms CollatzNonDescentRigidity.cycleOdds_eq_zero_of_all_even

#print axioms CollatzNonDescentRigidity.cycleCorrection_scaled_bound_eq_of_oddSuffix

#print axioms CollatzNonDescentRigidity.cycleCorrection_add_two_pow_eq_of_oddSuffix

#print axioms CollatzNonDescentRigidity.cycleCorrection_bound_eq_of_oddSuffix

#print axioms CollatzNonDescentRigidity.parityBit

#print axioms CollatzNonDescentRigidity.parityVector

#print axioms CollatzNonDescentRigidity.parityWord

#print axioms CollatzNonDescentRigidity.parityVector_zero

#print axioms CollatzNonDescentRigidity.parityWord_zero

#print axioms CollatzNonDescentRigidity.parityWord_length

#print axioms CollatzNonDescentRigidity.acceleratedOrbit_succ_apply

#print axioms CollatzNonDescentRigidity.acceleratedOrbit_one

#print axioms CollatzNonDescentRigidity.acceleratedOrbit_add

#print axioms CollatzNonDescentRigidity.parityVector_succ

#print axioms CollatzNonDescentRigidity.parityVector_succ'

#print axioms CollatzNonDescentRigidity.parityBit_of_odd

#print axioms CollatzNonDescentRigidity.parityBit_of_even

#print axioms CollatzNonDescentRigidity.parityBit_eq_true

#print axioms CollatzNonDescentRigidity.parityBit_eq_false

#print axioms CollatzNonDescentRigidity.parityBit_eq_decide_mod

#print axioms CollatzNonDescentRigidity.acceleratedStep_of_even

#print axioms CollatzNonDescentRigidity.acceleratedStep_of_odd

#print axioms CollatzNonDescentRigidity.parityWord_succ

#print axioms CollatzNonDescentRigidity.parityWord_succ_cons

#print axioms CollatzNonDescentRigidity.parityWord_get

#print axioms CollatzNonDescentRigidity.parityWord_eq_iff

#print axioms CollatzNonDescentRigidity.parityWord_add

#print axioms CollatzNonDescentRigidity.cycleOdds_succ

#print axioms CollatzNonDescentRigidity.cycleOdds_eq_count_true

#print axioms CollatzNonDescentRigidity.cycleOdds_add_count_false

#print axioms CollatzNonDescentRigidity.count_false_parityWord

#print axioms CollatzNonDescentRigidity.cycleOdds_add

#print axioms CollatzNonDescentRigidity.cycleOdds_succ_apply

#print axioms CollatzNonDescentRigidity.cycleOdds_pos_iff

#print axioms CollatzNonDescentRigidity.true_mem_parityWord_iff

#print axioms CollatzNonDescentRigidity.cycleOdds_eq_zero_iff

#print axioms CollatzNonDescentRigidity.acceleratedStep_pos

#print axioms CollatzNonDescentRigidity.acceleratedOrbit_pos

#print axioms CollatzNonDescentRigidity.acceleratedOrbit_add_eq_of_cycle

#print axioms CollatzNonDescentRigidity.acceleratedOrbit_add_mul_of_cycle

#print axioms CollatzNonDescentRigidity.acceleratedStep_zero

#print axioms CollatzNonDescentRigidity.acceleratedStep_one

#print axioms CollatzNonDescentRigidity.acceleratedStep_two

#print axioms CollatzNonDescentRigidity.wordNext

#print axioms CollatzNonDescentRigidity.wordData

#print axioms CollatzNonDescentRigidity.wordOdds

#print axioms CollatzNonDescentRigidity.wordCorrection

#print axioms CollatzNonDescentRigidity.wordData_nil

#print axioms CollatzNonDescentRigidity.wordOdds_nil

#print axioms CollatzNonDescentRigidity.wordCorrection_nil

#print axioms CollatzNonDescentRigidity.wordData_snoc

#print axioms CollatzNonDescentRigidity.foldl_wordNext_fst

#print axioms CollatzNonDescentRigidity.wordData_time

#print axioms CollatzNonDescentRigidity.wordOdds_snoc

#print axioms CollatzNonDescentRigidity.wordCorrection_snoc

#print axioms CollatzNonDescentRigidity.cycleOdds_eq_wordOdds

#print axioms CollatzNonDescentRigidity.cycleCorrection_eq_wordCorrection

#print axioms CollatzNonDescentRigidity.cycleOdds_eq_of_parityWord_eq

#print axioms CollatzNonDescentRigidity.cycleCorrection_eq_of_parityWord_eq

#print axioms CollatzNonDescentRigidity.cycleOdds_and_cycleCorrection_eq_of_parityWord_eq

#print axioms CollatzNonDescentRigidity.acceleratedStep_modEq_of_modEq_two_mul

#print axioms CollatzNonDescentRigidity.modEq_two_pow_succ_of_acceleratedStep_modEq

#print axioms CollatzNonDescentRigidity.parityWord_eq_of_modEq

#print axioms CollatzNonDescentRigidity.modEq_of_parityWord_eq

#print axioms CollatzNonDescentRigidity.parity_word_fixes_residue_mod_pow2

#print axioms CollatzNonDescentRigidity.parityWord_eq_iff_mod

#print axioms CollatzNonDescentRigidity.non_descent_class_uniqueness

#print axioms CollatzNonDescentRigidity.two_pow_dvd_three_pow_mul_add_correction

#print axioms CollatzNonDescentRigidity.affine_data_eq_of_parityWord_eq

#print axioms CollatzNonDescentRigidity.non_descent_class_uniqueness_and_dvd

#print axioms CollatzNonDescentRigidity.affine_mul_le_of_le

#print axioms CollatzNonDescentRigidity.affine_tsub_mul_le

#print axioms CollatzNonDescentRigidity.affine_tsub_mul_le_of_le

#print axioms CollatzNonDescentRigidity.affine_sub_mul_le_int

#print axioms CollatzNonDescentRigidity.affine_mul_lt_iff

#print axioms CollatzNonDescentRigidity.affine_mul_eq_iff

#print axioms CollatzNonDescentRigidity.affine_endpoint_lt_of_two_mul_le_of_correction_lt

#print axioms CollatzNonDescentRigidity.affine_le_add_div_iff

#print axioms CollatzNonDescentRigidity.nonDescent_mul_le

#print axioms CollatzNonDescentRigidity.nonDescent_tsub_mul_le

#print axioms CollatzNonDescentRigidity.nonDescent_tsub_mul_le_of_gap

#print axioms CollatzNonDescentRigidity.nonDescent_sub_mul_le_int

#print axioms CollatzNonDescentRigidity.nonDescent_le_add_div

#print axioms CollatzNonDescentRigidity.exists_iterate_lt_of_two_mul_le_of_correction_lt

#print axioms CollatzNonDescentRigidity.iterate_add_of_fixed

#print axioms CollatzNonDescentRigidity.isPeriodicPt_of_fixed

#print axioms CollatzNonDescentRigidity.ratio_normal_form

#print axioms CollatzNonDescentRigidity.ratio_le_iff

#print axioms CollatzNonDescentRigidity.ratio_lt_iff

#print axioms CollatzNonDescentRigidity.ratio_le_iff_le_of_affine

#print axioms CollatzNonDescentRigidity.ratio_lt_iff_lt_of_affine

#print axioms CollatzNonDescentRigidity.ratio_eq_iff_eq_of_affine

#print axioms CollatzNonDescentRigidity.nonDescent_ratio_le

#print axioms CollatzNonDescentRigidity.nonDescent_ratio_lt_iff

#print axioms CollatzNonDescentRigidity.nonDescent_ratio_eq_iff

#print axioms CollatzNonDescentRigidity.nonDescent_ratio_eq_of_fixed

#print axioms CollatzNonDescentRigidity.NonDescentPrefix

#print axioms CollatzNonDescentRigidity.nonDescent_two_pow_mul_le

#print axioms CollatzNonDescentRigidity.nonDescent_gap_mul_le

#print axioms CollatzNonDescentRigidity.nonDescent_gap_mul_le_int

#print axioms CollatzNonDescentRigidity.nonDescent_le_correction_div

#print axioms CollatzNonDescentRigidity.exists_descent_of_two_mul_le_of_correction_lt

#print axioms CollatzNonDescentRigidity.nonDescent_correction_ratio_le

#print axioms CollatzNonDescentRigidity.correction_ratio_lt_iff

#print axioms CollatzNonDescentRigidity.correction_ratio_lt_of_orbit_lt

#print axioms CollatzNonDescentRigidity.correction_ratio_lt_of_nonDescent_ne

#print axioms CollatzNonDescentRigidity.correction_ratio_eq_iff

#print axioms CollatzNonDescentRigidity.correction_ratio_eq_of_cycle

#print axioms CollatzNonDescentRigidity.isPeriodicPt_acceleratedStep_of_cycle

#print axioms CollatzNonDescentRigidity.acceleratedOrbit_add_of_cycle

#print axioms CollatzNonDescentRigidity.EdgeCases.zero_period_edge_data

#print axioms CollatzNonDescentRigidity.EdgeCases.strict_factored_rat_counterexample_k_zero

#print axioms CollatzNonDescentRigidity.EdgeCases.zero_start_edge_data

#print axioms CollatzNonDescentRigidity.EdgeCases.nonstrict_factored_rat_counterexample_n_zero

#print axioms CollatzNonDescentRigidity.EdgeCases.trivial_cycle_edge_data

#print axioms CollatzNonDescentRigidity.EdgeCases.trivial_cycle_nonDescent

#print axioms CollatzNonDescentRigidity.EdgeCases.strict_factored_rat_counterexample_trivial_cycle

#print axioms CollatzNonDescentRigidity.EdgeCases.nonstrict_factored_nat_div_counterexample

#print axioms CollatzNonDescentRigidity.EdgeCases.nonstrict_factored_int_div_counterexample

#print axioms CollatzNonDescentRigidity.EdgeCases.drop_criterion_needs_strict_correction

#print axioms CollatzNonDescentRigidity.EdgeCases.odd_count_alone_does_not_characterize_bound_equality

#print axioms CollatzNonDescentRigidity.EdgeCases.all_even_positive_time_correction_edge_data

#print axioms CollatzNonDescentRigidity.EdgeCases.truncated_gap_sign_edge_data

#print axioms CollatzNonDescentRigidity.Finite.descentSearch

#print axioms CollatzNonDescentRigidity.Finite.firstDescent

#print axioms CollatzNonDescentRigidity.Finite.orbit_zero

#print axioms CollatzNonDescentRigidity.Finite.orbit_succ

#print axioms CollatzNonDescentRigidity.Finite.descentSearch_some

#print axioms CollatzNonDescentRigidity.Finite.firstDescent_some

#print axioms CollatzNonDescentRigidity.Finite.IsFirstDescent

#print axioms CollatzNonDescentRigidity.Finite.smallDescentCheck

#print axioms CollatzNonDescentRigidity.Finite.smallDescentCheck_sound

#print axioms CollatzNonDescentRigidity.Finite.descentChunkCertified

#print axioms CollatzNonDescentRigidity.Finite.DescentCertified

#print axioms CollatzNonDescentRigidity.Finite.descentChunkCertified_sound

#print axioms CollatzNonDescentRigidity.Finite.descentCertified_union

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_000

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_001

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_002

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_003

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_004

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_005

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_006

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_007

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_008

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_009

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_010

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_011

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_012

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_013

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_014

#print axioms CollatzNonDescentRigidity.Finite.descent_chunk_015

#print axioms CollatzNonDescentRigidity.Finite.firstDescent_27

#print axioms CollatzNonDescentRigidity.Finite.isFirstDescent_27

#print axioms CollatzNonDescentRigidity.Finite.descent_27_value

#print axioms CollatzNonDescentRigidity.Finite.firstDescent_703

#print axioms CollatzNonDescentRigidity.Finite.isFirstDescent_703

#print axioms CollatzNonDescentRigidity.Finite.descent_703_value

#print axioms CollatzNonDescentRigidity.Finite.firstDescent_1407

#print axioms CollatzNonDescentRigidity.Finite.isFirstDescent_1407

#print axioms CollatzNonDescentRigidity.Finite.descent_1407_value

#print axioms CollatzNonDescentRigidity.Finite.descentCertified_3_4093

#print axioms CollatzNonDescentRigidity.Finite.smallDescent_below_4096

#print axioms CollatzNonDescentRigidity.Finite.exists_descent_below_4096

#print axioms CollatzNonDescentRigidity.Finite.firstDescent_maximum_81

#print axioms CollatzNonDescentRigidity.Finite.firstDescent_27_not_unique_maximum

#print axioms CollatzNonDescentRigidity.Finite.trajectory_27_affine_at_first

#print axioms CollatzNonDescentRigidity.Finite.trajectory_27_correction_bound_at_first

#print axioms CollatzNonDescentRigidity.Finite.extremal_703_affine_at_first

#print axioms CollatzNonDescentRigidity.Finite.extremal_703_correction_bound_at_first

#print axioms CollatzNonDescentRigidity.Finite.extremal_1407_affine_at_first

#print axioms CollatzNonDescentRigidity.Finite.extremal_1407_correction_bound_at_first

#print axioms CollatzNonDescentRigidity.Finite.trajectory_27_affine_numeric

#print axioms CollatzNonDescentRigidity.Finite.extremal_703_affine_numeric

#print axioms CollatzNonDescentRigidity.Finite.extremal_1407_affine_numeric

#print axioms CollatzNonDescentRigidity.FirstDescent.IsFirstDescent

#print axioms CollatzNonDescentRigidity.FirstDescent.isFirstDescent_unique

#print axioms CollatzNonDescentRigidity.FirstDescent.exists_isFirstDescent_iff

#print axioms CollatzNonDescentRigidity.FirstDescent.exists_isFirstDescent_le_of_descent

#print axioms CollatzNonDescentRigidity.FirstDescent.searchFrom

#print axioms CollatzNonDescentRigidity.FirstDescent.search

#print axioms CollatzNonDescentRigidity.FirstDescent.searchFrom_sound

#print axioms CollatzNonDescentRigidity.FirstDescent.searchFrom_complete

#print axioms CollatzNonDescentRigidity.FirstDescent.search_sound

#print axioms CollatzNonDescentRigidity.FirstDescent.search_complete

#print axioms CollatzNonDescentRigidity.FirstDescent.search_exists_some_iff

#print axioms CollatzNonDescentRigidity.FirstDescent.search_eq_none_iff

#print axioms CollatzNonDescentRigidity.FirstDescent.search_some_eq_of_isFirstDescent

#print axioms CollatzNonDescentRigidity.FirstDescent.IsFirstAcceleratedDescent

#print axioms CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent

#print axioms CollatzNonDescentRigidity.FirstDescent.isFirstAcceleratedDescent_iff

#print axioms CollatzNonDescentRigidity.FirstDescent.isFirstAcceleratedDescent_unique

#print axioms CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent_sound

#print axioms CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent_exists_some_iff

#print axioms CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent_eq_none_iff

#print axioms CollatzNonDescentRigidity.FirstDescent.firstAcceleratedDescent_some_eq_of_isFirst

#print axioms CollatzNonDescentRigidity.Release.n27_not_maximum_of_dropTime

#print axioms CollatzNonDescentRigidity.Release.n27_not_unique_maximum_of_dropTime

#print axioms CollatzNonDescentRigidity.Release.accelerated_nonDescent_mul_le

#print axioms CollatzNonDescentRigidity.Release.accelerated_nonDescent_tsub_mul_le_of_gap

#print axioms CollatzNonDescentRigidity.Release.accelerated_nonDescent_sub_mul_le_int

#print axioms CollatzNonDescentRigidity.Release.accelerated_nonDescent_le_add_div

#print axioms CollatzNonDescentRigidity.Release.accelerated_exists_descent_of_two_mul_le_of_correction_lt

#print axioms CollatzNonDescentRigidity.Release.accelerated_nonDescent_ratio_le

#print axioms CollatzNonDescentRigidity.Release.accelerated_ratio_lt_iff

#print axioms CollatzNonDescentRigidity.Release.accelerated_ratio_eq_iff

#print axioms CollatzNonDescentRigidity.Release.accelerated_isPeriodicPt_of_orbit_eq
