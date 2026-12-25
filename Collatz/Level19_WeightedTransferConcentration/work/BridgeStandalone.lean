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

namespace CollatzWeightedTransfer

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

end CollatzWeightedTransfer

/-! ## Integrated component: `05_OrbitWords` -/


/-!
Reusable definitions and elementary API for accelerated Collatz prefixes.

`parityWord n k` is a chronological list: its entry at zero-based position `j`
is the parity of `acceleratedOrbit n j`.  The `List.ofFn` representation gives
length, lookup and extensionality directly.  Both successor decompositions are
proved: append the last bit for end induction, and split off the first bit for
residue and tail induction.
-/

namespace CollatzWeightedTransfer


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

end CollatzWeightedTransfer

/-! ## Integrated component: `10_WordData` -/

/-!
Word-only odd counts and corrections, plus their orbit bridge.

Integration prerequisites in namespace `CollatzWeightedTransfer`:
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `parityVector`, `parityWord`,
`cycleOdds_eq_count_true`, `parityWord_succ`, and `parityWord_length`.
The header owns the sole Mathlib import and all options.
-/

namespace CollatzWeightedTransfer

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

end CollatzWeightedTransfer

/-! ## Integrated component: `20_Parity` -/

/-!
Two-adic rigidity of chronological accelerated parity words.

The proof descends congruences through an accelerated step and lifts them back
using the common input parity.  No finite enumeration or unproved existence
statement is used.
-/

namespace CollatzWeightedTransfer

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

end CollatzWeightedTransfer

/-!
Direction D: exact affine/residue bridge and adversarial statement audit.

Integration prerequisites in namespace `CollatzWeightedTransfer`:
`acceleratedStep`, `acceleratedOrbit`, `cycleOdds`, `cycleCorrection`,
`parityWord`, `two_pow_mul_orbit_eq_three_pow_mul_add_correction`,
`cycleCorrection_pos_of_cycleOdds_pos`, `parityWord_eq_of_modEq`, and
`affine_data_eq_of_parityWord_eq`.  `BridgeStandalone.lean` contains one
self-contained implementation of every prerequisite.

There are deliberately two different prefix predicates.  `BridgeNonincreasing`
bounds every value by the initial value; `BridgeNonDescent` is the Level 17
positive-time no-drop convention.  Neither is hidden in a typeclass.
-/

namespace CollatzWeightedTransfer

/-- Every value in the length-`k` prefix is at most the initial value.  This is
weaker than pairwise nonincrease, so results using it are stronger. -/
def BridgeNonincreasing (n k : ℕ) : Prop :=
  ∀ j : Fin (k + 1), acceleratedOrbit n j.val ≤ n

/-- Pairwise nonincrease of consecutive values through time `k`. -/
def BridgePairwiseNonincreasing (n k : ℕ) : Prop :=
  ∀ j : Fin k, acceleratedOrbit n (j.val + 1) ≤ acceleratedOrbit n j.val

/-- Pairwise nonincrease implies the weaker initial-value bound. -/
theorem bridge_nonincreasing_of_pairwise {n k : ℕ}
    (hmono : BridgePairwiseNonincreasing n k) : BridgeNonincreasing n k := by
  have hbound : ∀ i, i ≤ k → acceleratedOrbit n i ≤ n := by
    intro i
    induction i with
    | zero =>
        intro _
        exact le_rfl
    | succ i ih =>
        intro hsucc
        have hi : i < k := by omega
        have hstep : acceleratedOrbit n (i + 1) ≤ acceleratedOrbit n i :=
          hmono ⟨i, hi⟩
        exact hstep.trans (ih (by omega))
  intro j
  exact hbound j.val (Nat.le_of_lt_succ j.isLt)

/-- Level 17's no-drop convention, restricted to positive times at most `k`. -/
def BridgeNonDescent (n k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j

/-- The rebel inequality on affine data.  Time zero is rebel. -/
def BridgeRebel (k S : ℕ) : Prop := 2 ^ k ≤ 3 ^ S

/-- Rebel membership of a residue representative. -/
def BridgeRebelResidue (k : ℕ) (r : Fin (2 ^ k)) : Prop :=
  BridgeRebel k (cycleOdds r.val k)

/-- The canonical residue representative of `n` modulo `2 ^ k`. -/
def bridgeResidue (n k : ℕ) : Fin (2 ^ k) :=
  ⟨n % 2 ^ k, Nat.mod_lt _ (by positivity)⟩

/-- Natural-subtraction lower bound for an affine no-drop inequality.  No
order hypothesis on `p` and `q` is needed because truncation is intended. -/
theorem bridge_affine_tsub_mul_le {p q n c : ℕ}
    (h : p * n ≤ q * n + c) : (p - q) * n ≤ c := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  simpa [Nat.add_comm] using h

/-- In the nonnegative-gap regime, a strict endpoint drop is exactly the
strict correction bound.  This is an equivalence, not a vague smallness
condition. -/
theorem bridge_affine_lt_iff {p q n x c : ℕ} (hp : 0 < p) (hqp : q ≤ p)
    (haff : p * x = q * n + c) : x < n ↔ c < (p - q) * n := by
  have hsub : (p - q) * n + q * n = p * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hqp]
  constructor
  · intro hx
    have hlt : p * x < p * n := (Nat.mul_lt_mul_left hp).2 hx
    rw [haff] at hlt
    omega
  · intro hc
    apply (Nat.mul_lt_mul_left hp).1
    rw [haff]
    omega

/-- Non-strict affine no-drop form, with the same explicit correction. -/
theorem bridge_affine_le_iff {p q n x c : ℕ} (hp : 0 < p) (hqp : q ≤ p)
    (haff : p * x = q * n + c) : n ≤ x ↔ (p - q) * n ≤ c := by
  simpa only [not_lt] using not_congr (bridge_affine_lt_iff hp hqp haff)

/-- An endpoint bounded above by `n` gives the opposite correction bound. -/
theorem bridge_affine_upper_tsub {p q n x c : ℕ} (hqp : q ≤ p)
    (haff : p * x = q * n + c) (hxn : x ≤ n) : c ≤ (p - q) * n := by
  have hsub : (p - q) * n + q * n = p * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hqp]
  have hle : p * x ≤ p * n := Nat.mul_le_mul_left p hxn
  rw [haff] at hle
  omega

/-- Integer form of the exact strict equivalence.  It needs no gap hypothesis
and hence makes the sign of `p-q` visible instead of truncating it. -/
theorem bridge_affine_int_lt_iff {p q n x c : ℕ} (hp : 0 < p)
    (haff : p * x = q * n + c) :
    x < n ↔ (c : ℤ) < ((p : ℤ) - (q : ℤ)) * (n : ℤ) := by
  have haffZ : (p : ℤ) * (x : ℤ) = (q : ℤ) * (n : ℤ) + (c : ℤ) := by
    exact_mod_cast haff
  have hid : ((p : ℤ) - (q : ℤ)) * (n : ℤ) =
      (p : ℤ) * (n : ℤ) - (q : ℤ) * (n : ℤ) := by ring
  constructor
  · intro hx
    have hmul : p * x < p * n := (Nat.mul_lt_mul_left hp).2 hx
    have hmulZ : (p : ℤ) * (x : ℤ) < (p : ℤ) * (n : ℤ) := by
      exact_mod_cast hmul
    rw [hid]
    linarith
  · intro hc
    have hmulZ : (p : ℤ) * (x : ℤ) < (p : ℤ) * (n : ℤ) := by
      rw [hid] at hc
      linarith
    have hmul : p * x < p * n := by exact_mod_cast hmulZ
    exact (Nat.mul_lt_mul_left hp).1 hmul

/-- Canonical accelerated-orbit strict equivalence over the integers. -/
theorem bridge_endpoint_lt_iff_correction_lt_int (n k : ℕ) :
    acceleratedOrbit n k < n ↔
      (cycleCorrection n k : ℤ) <
        ((2 : ℤ) ^ k - (3 : ℤ) ^ cycleOdds n k) * (n : ℤ) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (bridge_affine_int_lt_iff
      (p := 2 ^ k) (q := 3 ^ cycleOdds n k) (n := n)
      (x := acceleratedOrbit n k) (c := cycleCorrection n k)
      (by positivity) (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k))

/-- Canonical accelerated-orbit strict equivalence with natural subtraction. -/
theorem bridge_endpoint_lt_iff_correction_lt (n k : ℕ)
    (hgap : 3 ^ cycleOdds n k ≤ 2 ^ k) :
    acceleratedOrbit n k < n ↔
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n := by
  exact bridge_affine_lt_iff (by positivity) hgap
    (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)

/-- Under nonincrease, the correction is at most the explicit gap times `n`. -/
theorem bridge_correction_le_of_nonincreasing {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k ≤ 2 ^ k) (hmono : BridgeNonincreasing n k) :
    cycleCorrection n k ≤ (2 ^ k - 3 ^ cycleOdds n k) * n := by
  apply bridge_affine_upper_tsub hgap
    (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k)
  exact hmono ⟨k, Nat.lt_succ_self k⟩

/-- Under a single no-drop endpoint inequality, the correction has the exact
lower bound needed for the Level 17 non-descent bridge. -/
theorem bridge_correction_lower_bound {n k : ℕ}
    (hnd : n ≤ acceleratedOrbit n k) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  apply bridge_affine_tsub_mul_le
  calc
    2 ^ k * n ≤ 2 ^ k * acceleratedOrbit n k := Nat.mul_le_mul_left _ hnd
    _ = 3 ^ cycleOdds n k * n + cycleCorrection n k :=
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k

/-- Full-prefix Level 17 form of the explicit lower bound.  The `k=0` case is
proved separately rather than by a vacuous positive-time witness. -/
theorem bridge_correction_lower_bound_of_nonDescent {n k : ℕ}
    (hnd : BridgeNonDescent n k) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  apply bridge_correction_lower_bound
  by_cases hk : k = 0
  · subst k
    exact le_rfl
  · exact hnd k (by omega) le_rfl

/-- Positive-gap, strict correction bound: a mathematically sufficient and
necessary condition for descent at time `k`. -/
theorem bridge_descent_at_end_of_correction_lt {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n) :
    acceleratedOrbit n k < n :=
  (bridge_endpoint_lt_iff_correction_lt n k hgap.le).2 hc

/-- The same explicit bound supplies a positive-time descent witness. -/
theorem bridge_exists_descent_of_correction_lt {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ acceleratedOrbit n j < n := by
  have hk : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst k
    simp at hgap
  exact ⟨k, hk, le_rfl, bridge_descent_at_end_of_correction_lt hgap hc⟩

/-- Contrapositive form for the full Level 17 no-drop prefix. -/
theorem bridge_not_nonDescent_of_correction_lt {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n) :
    ¬ BridgeNonDescent n k := by
  intro hnd
  obtain ⟨j, hj, hjk, hdrop⟩ := bridge_exists_descent_of_correction_lt hgap hc
  exact (not_lt_of_ge (hnd j hj hjk)) hdrop

/-- The positive-gap hypothesis is already strictly non-rebel. -/
theorem bridge_not_rebel_of_positive_gap {k S : ℕ} (hgap : 3 ^ S < 2 ^ k) :
    ¬ BridgeRebel k S := by
  intro hrebel
  exact (not_le_of_gt hgap) hrebel

/-- A positive-time nonincreasing prefix cannot be rebel.  The proof uses only
the endpoint bound, so it also applies to pairwise nonincreasing prefixes. -/
theorem bridge_not_rebel_of_nonincreasing {n k : ℕ} (hk : 1 ≤ k)
    (hmono : BridgeNonincreasing n k) :
    ¬ BridgeRebel k (cycleOdds n k) := by
  intro hrebel
  change 2 ^ k ≤ 3 ^ cycleOdds n k at hrebel
  have hS : 0 < cycleOdds n k := by
    by_contra h
    have hS0 : cycleOdds n k = 0 := by omega
    rw [hS0] at hrebel
    have hpow : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
    simp only [pow_zero] at hrebel
    exact (not_le_of_gt hpow) hrebel
  have hC : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hle : acceleratedOrbit n k ≤ n := hmono ⟨k, Nat.lt_succ_self k⟩
  have haff := two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  have hfalse : 2 ^ k * acceleratedOrbit n k < 2 ^ k * acceleratedOrbit n k :=
    calc
      2 ^ k * acceleratedOrbit n k ≤ 2 ^ k * n := Nat.mul_le_mul_left _ hle
      _ ≤ 3 ^ cycleOdds n k * n := Nat.mul_le_mul_right n hrebel
      _ < 3 ^ cycleOdds n k * n + cycleCorrection n k := Nat.lt_add_of_pos_right hC
      _ = 2 ^ k * acceleratedOrbit n k := haff.symm
  exact Nat.lt_irrefl _ hfalse

/-- Pairwise form of the positive-time nonincreasing exclusion. -/
theorem bridge_not_rebel_of_pairwise_nonincreasing {n k : ℕ} (hk : 1 ≤ k)
    (hmono : BridgePairwiseNonincreasing n k) :
    ¬ BridgeRebel k (cycleOdds n k) :=
  bridge_not_rebel_of_nonincreasing hk (bridge_nonincreasing_of_pairwise hmono)

/-- Requested `n ≥ 3` corollary.  The stronger parent theorem needs no lower
bound on `n`; the explicit hypothesis is retained here for API alignment. -/
theorem bridge_not_rebel_of_nonincreasing_three {n k : ℕ} (_hn : 3 ≤ n)
    (hk : 1 ≤ k) (hmono : BridgeNonincreasing n k) :
    ¬ BridgeRebel k (cycleOdds n k) :=
  bridge_not_rebel_of_nonincreasing hk hmono

/-- Time zero is genuinely rebel; excluding it would be false. -/
theorem bridge_rebel_zero (n : ℕ) : BridgeRebel 0 (cycleOdds n 0) := by
  simp [BridgeRebel]

/-- Every length-zero prefix is nonincreasing in the endpoint convention. -/
theorem bridge_nonincreasing_zero (n : ℕ) : BridgeNonincreasing n 0 := by
  intro j
  fin_cases j
  rfl

/-- Parity-word rigidity makes both affine parameters functions of the residue. -/
theorem bridge_parity_data_residue (n k : ℕ) :
    cycleOdds n k = cycleOdds (bridgeResidue n k).val k ∧
      cycleCorrection n k = cycleCorrection (bridgeResidue n k).val k := by
  have hmod : n ≡ n % 2 ^ k [MOD 2 ^ k] := by
    change n % 2 ^ k = (n % 2 ^ k) % 2 ^ k
    simp
  simpa [bridgeResidue] using
    (affine_data_eq_of_parityWord_eq (parityWord_eq_of_modEq hmod))

/-- Actual rebel membership agrees with membership of its canonical residue. -/
theorem bridge_rebel_residue_iff (n k : ℕ) :
    BridgeRebelResidue k (bridgeResidue n k) ↔ BridgeRebel k (cycleOdds n k) := by
  change 2 ^ k ≤ 3 ^ cycleOdds (bridgeResidue n k).val k ↔
    2 ^ k ≤ 3 ^ cycleOdds n k
  rw [← (bridge_parity_data_residue n k).1]

/-- Any representative of the same residue gives the same rebel membership. -/
theorem bridge_mem_rebel_residue_iff {n k : ℕ} {r : Fin (2 ^ k)}
    (hr : n % 2 ^ k = r.val) :
    BridgeRebel k (cycleOdds n k) ↔ BridgeRebelResidue k r := by
  have hres : r = bridgeResidue n k := by
    apply Fin.ext
    exact hr.symm
  subst r
  exact (bridge_rebel_residue_iff n k).symm

/-- Residue-level formulation of the sufficient correction bound.  Both `C`
and `S` belong to the residue; the threshold still depends explicitly on `n`. -/
theorem bridge_descent_at_end_of_residue_correction_lt {n k : ℕ} {r : Fin (2 ^ k)}
    (hr : n % 2 ^ k = r.val)
    (hgap : 3 ^ cycleOdds r.val k < 2 ^ k)
    (hc : cycleCorrection r.val k < (2 ^ k - 3 ^ cycleOdds r.val k) * n) :
    acceleratedOrbit n k < n := by
  have hres : r = bridgeResidue n k := by
    apply Fin.ext
    exact hr.symm
  subst r
  have hd := bridge_parity_data_residue n k
  apply bridge_descent_at_end_of_correction_lt
  · rwa [hd.1]
  · rwa [hd.1, hd.2]

/-- REFUTED: nonincrease plus the suggested positive-gap correction bound does
not imply rebel membership.  The explicit counterexample is `n=4, k=1`, with
orbit `4,2`, `S=C=0`, threshold `4`, and rebel test `2 ≤ 1`. -/
theorem bridge_overstrong_rebel_reading_refuted :
    ¬ (∀ n k : ℕ, 3 ≤ n → BridgeNonincreasing n k →
      3 ^ cycleOdds n k < 2 ^ k →
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n →
      BridgeRebel k (cycleOdds n k)) := by
  intro h
  have hmono : BridgeNonincreasing 4 1 := by
    intro j
    fin_cases j <;> norm_num [acceleratedOrbit, acceleratedStep]
  have hgap : 3 ^ cycleOdds 4 1 < 2 ^ 1 := by
    norm_num [cycleOdds, acceleratedOrbit, acceleratedStep]
  have hc : cycleCorrection 4 1 < (2 ^ 1 - 3 ^ cycleOdds 4 1) * 4 := by
    norm_num [cycleCorrection, cycleOdds, acceleratedOrbit, acceleratedStep]
  have hr := h 4 1 (by norm_num) hmono hgap hc
  have hnr : ¬ BridgeRebel 1 (cycleOdds 4 1) := by
    norm_num [BridgeRebel, cycleOdds, acceleratedOrbit, acceleratedStep]
  exact hnr hr

/-- The same counterexample refutes the statement with the stronger pairwise
nonincrease hypothesis. -/
theorem bridge_overstrong_pairwise_rebel_reading_refuted :
    ¬ (∀ n k : ℕ, 3 ≤ n → BridgePairwiseNonincreasing n k →
      3 ^ cycleOdds n k < 2 ^ k →
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n →
      BridgeRebel k (cycleOdds n k)) := by
  intro h
  have hmono : BridgePairwiseNonincreasing 4 1 := by
    intro j
    fin_cases j
    norm_num [acceleratedOrbit, acceleratedStep]
  have hgap : 3 ^ cycleOdds 4 1 < 2 ^ 1 := by
    norm_num [cycleOdds, acceleratedOrbit, acceleratedStep]
  have hc : cycleCorrection 4 1 < (2 ^ 1 - 3 ^ cycleOdds 4 1) * 4 := by
    norm_num [cycleCorrection, cycleOdds, acceleratedOrbit, acceleratedStep]
  have hr := h 4 1 (by norm_num) hmono hgap hc
  have hnr : ¬ BridgeRebel 1 (cycleOdds 4 1) := by
    norm_num [BridgeRebel, cycleOdds, acceleratedOrbit, acceleratedStep]
  exact hnr hr

/-- REFUTED: replacing the strict correction bound by `≤` does not force a
strict drop.  At `n=1, k=2`, the orbit is `1,2,1` and `C=(4-3)*1=1`. -/
theorem bridge_nonstrict_bound_not_sufficient :
    ¬ (∀ n k : ℕ, 3 ^ cycleOdds n k ≤ 2 ^ k →
      cycleCorrection n k ≤ (2 ^ k - 3 ^ cycleOdds n k) * n →
      acceleratedOrbit n k < n) := by
  intro h
  have hx := h 1 2 (by decide) (by decide)
  exact (by decide : ¬ acceleratedOrbit 1 2 < 1) hx

/-- REFUTED: an absolute small-correction assertion without the positive-gap
hypothesis is insufficient.  At `n=3, k=1`, `C=1 < 6` but the orbit grows. -/
theorem bridge_small_correction_alone_not_sufficient :
    ¬ (∀ n k : ℕ, cycleCorrection n k < 2 ^ k * n → acceleratedOrbit n k < n) := by
  intro h
  have hx := h 3 1 (by decide)
  exact (by decide : ¬ acceleratedOrbit 3 1 < 3) hx

end CollatzWeightedTransfer
