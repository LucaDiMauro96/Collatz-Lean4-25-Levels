import Mathlib

/-!
# Logarithmic form of an accelerated Collatz cycle equation

The main theorem uses the exact integer cycle equation. In particular, it does
not use truncated natural subtraction, an assumption `S ≤ k`, or a case split on
the ratio `2^k / 3^S`.
-/

set_option warningAsError true

namespace CollatzDiophantine

/-- The exact cycle equation implies the strict logarithmic gap stated in the
Level 3 brief. The right-hand side is exactly `2^k / 3^S - 1`, so the standard
strict estimate `log x < x - 1` applies uniformly, including at `x = 2, 3, 4`.
The nonzero-period hypothesis is necessary: `k = S = C = 0` satisfies the cycle
equation but not the conclusion. -/
theorem cycle_log_gap_int {k S n : ℕ} {C : ℤ} (hk : 0 < k) (hn : 0 < n)
    (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 ∧
      (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
        (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hB : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hCR : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hne : (2 : ℕ) ^ k ≠ 3 ^ S := by
    intro h
    have hmod := congrArg (· % 2) h
    simp [Nat.pow_mod, Nat.ne_of_gt hk] at hmod
  have hneR : (2 : ℝ) ^ k ≠ (3 : ℝ) ^ S := by
    exact_mod_cast hne
  have hBA_le : (3 : ℝ) ^ S ≤ (2 : ℝ) ^ k := by
    apply le_of_mul_le_mul_right _ hnR
    rw [hcycleR]
    exact le_add_of_nonneg_right hCR
  have hBA : (3 : ℝ) ^ S < (2 : ℝ) ^ k :=
    lt_of_le_of_ne hBA_le (Ne.symm hneR)
  have hx : (1 : ℝ) < (2 : ℝ) ^ k / (3 : ℝ) ^ S := by
    rw [lt_div_iff₀ hB]
    simpa using hBA
  have hlog := Real.log_lt_sub_one_of_pos
    (div_pos hA hB) (ne_of_gt hx)
  have hratio : (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) =
      (2 : ℝ) ^ k / (3 : ℝ) ^ S - 1 := by
    field_simp
    nlinarith
  have hlogform : Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 := by
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB), Real.log_pow, Real.log_pow]
  rw [hratio, ← hlogform]
  exact ⟨Real.log_pos hx, hlog⟩

/-- Natural-correction interface for the same exact logarithmic reduction. -/
theorem cycle_log_gap {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ)) :
    0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 ∧
      (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
        (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) := by
  exact cycle_log_gap_int hk hn (by positivity) hcycle

/-- The equivalent denominator-free form used when applying a quantitative
linear-forms-in-logarithms lower bound. -/
theorem cycle_scaled_log_gap_int {k S n : ℕ} {C : ℤ} (hk : 0 < k) (hn : 0 < n)
    (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    0 < ((n : ℝ) * (3 : ℝ) ^ S) *
        ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) ∧
      ((n : ℝ) * (3 : ℝ) ^ S) *
        ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) < (C : ℝ) := by
  obtain ⟨hgap0, hgap⟩ := cycle_log_gap_int hk hn hC hcycle
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) * (3 : ℝ) ^ S := mul_pos hnR (by positivity)
  refine ⟨mul_pos hden hgap0, ?_⟩
  calc
    ((n : ℝ) * (3 : ℝ) ^ S) *
        ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) <
        ((n : ℝ) * (3 : ℝ) ^ S) *
          ((C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S)) :=
      mul_lt_mul_of_pos_left hgap hden
    _ = (C : ℝ) := by field_simp

/-- The discarded inequality `log x < x / 3` is already false at `x = 2`. -/
theorem two_div_three_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- It is false at `x = 3` as well. -/
theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  linarith [Real.log_three_gt_d9]

/-- And it is false at `x = 4`. -/
theorem four_div_three_lt_log_four : (4 : ℝ) / 3 < Real.log 4 := by
  rw [Real.log_four_eq]
  linarith [Real.log_two_gt_d9]

/-- A single formal counterexample to the naive universal small-gap argument. -/
theorem naive_log_lt_div_three_false :
    ¬ ∀ x : ℝ, 1 < x → Real.log x < x / 3 := by
  intro h
  have htwo := h 2 (by norm_num)
  linarith [two_div_three_lt_log_two]

/-- The zero-period edge case satisfies the integer equation, while both strict
inequalities in the proposed logarithmic conclusion fail. -/
theorem zero_period_cycle_counterexample :
    ((2 : ℤ) ^ 0 * (1 : ℤ) = (3 : ℤ) ^ 0 * (1 : ℤ) + (0 : ℤ)) ∧
      ¬ (0 < (0 : ℝ) * Real.log 2 - (0 : ℝ) * Real.log 3 ∧
        (0 : ℝ) * Real.log 2 - (0 : ℝ) * Real.log 3 <
          (0 : ℝ) / ((1 : ℝ) * (3 : ℝ) ^ 0)) := by
  norm_num

end CollatzDiophantine

#print axioms CollatzDiophantine.cycle_log_gap_int
#print axioms CollatzDiophantine.cycle_log_gap
#print axioms CollatzDiophantine.cycle_scaled_log_gap_int
#print axioms CollatzDiophantine.two_div_three_lt_log_two
#print axioms CollatzDiophantine.one_lt_log_three
#print axioms CollatzDiophantine.four_div_three_lt_log_four
#print axioms CollatzDiophantine.naive_log_lt_div_three_false
#print axioms CollatzDiophantine.zero_period_cycle_counterexample
