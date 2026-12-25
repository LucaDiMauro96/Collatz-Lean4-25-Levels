import Mathlib

set_option warningAsError true
set_option autoImplicit false

namespace CollatzTransferOperator

/-- The accelerated Terras map: an odd step is followed immediately by a halving. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The number of odd inputs among the first `k` accelerated steps. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

/-- Rational observables on the dyadic residue space. -/
abbrev Obs (K : ℕ) := Fin (2 ^ K) → ℚ

/-- Canonical residue representative. -/
def residue (K : ℕ) (n : ℕ) : Fin (2 ^ K) :=
  ⟨n % 2 ^ K, Nat.mod_lt _ (Nat.two_pow_pos K)⟩

/-- The residue observed after one accelerated step. -/
def stepResidue (K : ℕ) (n : ℕ) : Fin (2 ^ K) :=
  residue K (acceleratedStep n)

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

@[simp] theorem residue_val (K : ℕ) (n : ℕ) :
    (residue K n : ℕ) = n % 2 ^ K := rfl

@[simp] theorem stepResidue_val (K : ℕ) (n : ℕ) :
    (stepResidue K n : ℕ) = acceleratedStep n % 2 ^ K := rfl

end CollatzTransferOperator

/-!
Component D: exact expected odd count under the uniform residue distribution.

Integration prerequisites in namespace `CollatzTransferOperator`:
`acceleratedStep`, `acceleratedOrbit`, `cycleOdds`, and `cycleOdds_zero`,
with the canonical definitions. This component owns `cycleCorrection` and all
other declarations below.
The file header owns the sole `Mathlib` import and `warningAsError`.

No finite enumeration is used.  The proof pairs residues `n` and `2^k+n`.
Their first `k` affine data agree, while their time-`k` orbit values differ by
`3^(cycleOdds n k)`, which is odd.  Hence exactly one member of each pair has
an odd next input.
-/

namespace CollatzTransferOperator

open scoped BigOperators

/-- The natural additive correction in the exact affine orbit equation. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Even (acceleratedOrbit n k) then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

private theorem expectedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

private theorem expectedOrbit_succ_apply (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

/-- Exact doubling equation for an even accelerated step. -/
private theorem expected_two_mul_step_of_even {n : ℕ} (h : Even n) :
    2 * acceleratedStep n = n := by
  have hdiv : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp h)
  simp only [acceleratedStep, h, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- Exact doubling equation for an odd accelerated step. -/
private theorem expected_two_mul_step_of_odd {n : ℕ} (h : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
  have hmod : n % 2 ≠ 0 := fun hm => hn (Nat.even_iff.mpr hm)
  have hdiv : 2 ∣ 3 * n + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    omega
  simp only [acceleratedStep, hn, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- The exact affine equation over the naturals. -/
private theorem expected_affine_orbit (n : ℕ) :
    ∀ k : ℕ, 2 ^ k * acceleratedOrbit n k =
      3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  intro k
  induction k with
  | zero => simp [acceleratedOrbit]
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [expectedOrbit_succ]
        simp only [cycleOdds, cycleCorrection, h, ↓reduceIte, add_zero]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * acceleratedOrbit n k := by
            rw [expected_two_mul_step_of_even h]
          _ = 3 ^ (cycleOdds n k) * n + cycleCorrection n k := ih
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        rw [expectedOrbit_succ]
        simp only [cycleOdds, cycleCorrection, h, ↓reduceIte]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by
            rw [expected_two_mul_step_of_odd ho]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ (cycleOdds n k) * n + cycleCorrection n k) +
              2 ^ k := by rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
              (3 * cycleCorrection n k + 2 ^ k) := by ring

/-- An accelerated step lowers a congruence modulo `2*M` to one modulo `M`. -/
private theorem expected_step_modEq {n m M : ℕ}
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
    have hnOdd : ¬ Even n := fun he => hn (Nat.even_iff.mp he)
    have hmOdd : ¬ Even m := fun he => hm (Nat.even_iff.mp he)
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hnOdd, hmOdd,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h.mul_left 3 |>.add_right 1

/-- Congruence modulo `2^(k+1)` controls the orbit parity at time `k`. -/
private theorem expected_orbit_modEq_two {n m k : ℕ}
    (h : n ≡ m [MOD 2 ^ (k + 1)]) :
    acceleratedOrbit n k ≡ acceleratedOrbit m k [MOD 2] := by
  induction k generalizing n m with
  | zero => simpa [acceleratedOrbit] using h
  | succ k ih =>
      have hmod : n ≡ m [MOD 2 * 2 ^ (k + 1)] := by
        simpa [pow_succ, Nat.mul_comm] using h
      have hstep : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ (k + 1)] :=
        expected_step_modEq hmod
      simpa only [expectedOrbit_succ_apply] using ih hstep

/-- Congruent inputs have the same odd count and correction. -/
private theorem expected_affine_data_eq_of_modEq {n m k : ℕ}
    (h : n ≡ m [MOD 2 ^ k]) :
    cycleOdds n k = cycleOdds m k ∧
      cycleCorrection n k = cycleCorrection m k := by
  induction k generalizing n m with
  | zero => simp
  | succ k ih =>
      have hk : n ≡ m [MOD 2 ^ k] := by
        apply Nat.ModEq.of_mul_right 2
        simpa [pow_succ] using h
      have hdata := ih hk
      have horbit : acceleratedOrbit n k ≡ acceleratedOrbit m k [MOD 2] :=
        expected_orbit_modEq_two h
      have hpar : Even (acceleratedOrbit n k) ↔ Even (acceleratedOrbit m k) := by
        simp only [Nat.even_iff]
        rw [horbit]
      by_cases hn : Even (acceleratedOrbit n k)
      · have hm : Even (acceleratedOrbit m k) := hpar.mp hn
        simp [cycleOdds, cycleCorrection, hn, hm, hdata.1, hdata.2]
      · have hm : ¬ Even (acceleratedOrbit m k) := fun hm => hn (hpar.mpr hm)
        simp [cycleOdds, cycleCorrection, hn, hm, hdata.1, hdata.2]

/-- Adding `2^k` changes the time-`k` orbit by an odd power of three. -/
private theorem expected_orbit_add_pow_two (n k : ℕ) :
    acceleratedOrbit (2 ^ k + n) k =
      acceleratedOrbit n k + 3 ^ (cycleOdds n k) := by
  have hmod : n ≡ 2 ^ k + n [MOD 2 ^ k] := Nat.add_modEq_left.symm
  have hdata := expected_affine_data_eq_of_modEq hmod
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
  rw [Nat.mul_add, expected_affine_orbit, expected_affine_orbit,
    ← hdata.1, ← hdata.2]
  ring

/-- The paired residues contribute exactly one odd input at time `k`. -/
private theorem expected_cycleOdds_pair (n k : ℕ) :
    cycleOdds n (k + 1) + cycleOdds (2 ^ k + n) (k + 1) =
      2 * cycleOdds n k + 1 := by
  have hmod : n ≡ 2 ^ k + n [MOD 2 ^ k] := Nat.add_modEq_left.symm
  have hdata := expected_affine_data_eq_of_modEq hmod
  have hshift := expected_orbit_add_pow_two n k
  have hodd : Odd (3 ^ (cycleOdds n k)) := Odd.pow (by norm_num)
  by_cases hn : Even (acceleratedOrbit n k)
  · have hmOdd : Odd (acceleratedOrbit (2 ^ k + n) k) := by
      rw [hshift]
      exact hn.add_odd hodd
    have hm : ¬ Even (acceleratedOrbit (2 ^ k + n) k) :=
      Nat.not_even_iff_odd.mpr hmOdd
    simp only [cycleOdds, hn, hm, ↓reduceIte, add_zero, hdata.1]
    omega
  · have hnOdd : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp hn
    have hm : Even (acceleratedOrbit (2 ^ k + n) k) := by
      rw [hshift]
      exact hnOdd.add_odd hodd
    simp only [cycleOdds, hn, hm, ↓reduceIte, add_zero, hdata.1]
    omega

/-- Total number of odd inputs over all length-`k` residue classes. -/
def expectedTotalOdds (k : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (2 ^ k), cycleOdds n k

/-- Splitting residues into two halves gives the exact total recurrence. -/
theorem expectedTotalOdds_succ (k : ℕ) :
    expectedTotalOdds (k + 1) = 2 * expectedTotalOdds k + 2 ^ k := by
  unfold expectedTotalOdds
  calc
    (∑ n ∈ Finset.range (2 ^ (k + 1)), cycleOdds n (k + 1)) =
        (∑ n ∈ Finset.range (2 ^ k), cycleOdds n (k + 1)) +
          ∑ n ∈ Finset.range (2 ^ k), cycleOdds (2 ^ k + n) (k + 1) := by
      rw [pow_succ, Nat.mul_two, Finset.sum_range_add]
    _ = ∑ n ∈ Finset.range (2 ^ k),
          (cycleOdds n (k + 1) + cycleOdds (2 ^ k + n) (k + 1)) :=
      Finset.sum_add_distrib.symm
    _ = ∑ n ∈ Finset.range (2 ^ k), (2 * cycleOdds n k + 1) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact expected_cycleOdds_pair n k
    _ = 2 * (∑ n ∈ Finset.range (2 ^ k), cycleOdds n k) + 2 ^ k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp

/-- Exact natural-number form of the uniform first moment. -/
theorem expected_two_mul_totalOdds (k : ℕ) :
    2 * expectedTotalOdds k = k * 2 ^ k := by
  induction k with
  | zero => simp [expectedTotalOdds]
  | succ k ih =>
      rw [expectedTotalOdds_succ]
      calc
        2 * (2 * expectedTotalOdds k + 2 ^ k) =
            2 * (2 * expectedTotalOdds k) + 2 * 2 ^ k := by ring
        _ = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by rw [ih]
        _ = (k + 1) * 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- The same first-moment identity after summing over `Fin (2^k)` in `ℚ`. -/
theorem expected_two_mul_sum_cycleOdds (k : ℕ) :
    2 * (∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ)) =
      (k : ℚ) * 2 ^ k := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => (cycleOdds n k : ℚ)) (2 ^ k)]
  have h := expected_two_mul_totalOdds k
  unfold expectedTotalOdds at h
  exact_mod_cast h

/-- Under uniform `n : Fin (2^k)`, the expected odd count is exactly `k/2`. -/
theorem expected_cycleOdds_eq_half (k : ℕ) :
    (∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ)) / (2 ^ k : ℚ) =
      (k : ℚ) / 2 := by
  apply (div_eq_div_iff (pow_ne_zero k (by norm_num : (2 : ℚ) ≠ 0))
    (by norm_num : (2 : ℚ) ≠ 0)).2
  calc
    (∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ)) * 2 =
        2 * ∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ) := by ring
    _ = (k : ℚ) * 2 ^ k := expected_two_mul_sum_cycleOdds k

/-- Multiplicative form of `expected_cycleOdds_eq_half`. -/
theorem expected_cycleOdds_eq_half_mul (k : ℕ) :
    (1 / (2 ^ k : ℚ)) * ∑ n : Fin (2 ^ k), (cycleOdds n.val k : ℚ) =
      (k : ℚ) / 2 := by
  simpa only [one_div, inv_mul_eq_div] using expected_cycleOdds_eq_half k

end CollatzTransferOperator
