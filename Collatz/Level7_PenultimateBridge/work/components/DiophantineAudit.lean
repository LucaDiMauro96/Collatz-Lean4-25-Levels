import Mathlib

/-!
# Unified cycle logarithm and the exact correction upper bound

The upper bound is genuinely independent of the height after using `n ≥ 3`.
It is not, by itself, small enough to contradict a polynomial Baker lower
bound.  A concrete abstract Diophantine model makes that limitation explicit.
No Collatz cycle is asserted or excluded by the countermodel.
-/

namespace CollatzPenultimateDiophantine

set_option warningAsError true

noncomputable section

/-- The logarithmic linear form attached to exponents `k` and `S`. -/
def cycleLogForm (k S : ℕ) : ℝ := (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The sharp height-free upper endpoint supplied by the conventional
correction bound after using `n ≥ 3`. -/
def unifiedCycleUpper (k S : ℕ) : ℝ :=
  ((3 : ℝ) ^ S * 2 ^ (k - S) - (2 : ℝ) ^ k) / (3 * (3 : ℝ) ^ S)

/-- Expand the cycle form as the logarithm of the exact power ratio. -/
theorem cycleLogForm_eq_log_div (k S : ℕ) :
    cycleLogForm k S = Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rfl

/-- The standard strict logarithmic estimate from an integer cycle equation. -/
theorem cycleLogForm_bounds_int {k S n : ℕ} {C : ℤ} (hk : 0 < k) (hn : 0 < n)
    (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    0 < cycleLogForm k S ∧
      cycleLogForm k S < (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) := by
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
      cycleLogForm k S := by
    symm
    exact cycleLogForm_eq_log_div k S
  rw [hratio, ← hlogform]
  exact ⟨Real.log_pos hx, hlog⟩

/-- **Unified upper bound.**  The correction bound and `n ≥ 3` eliminate the
height from the upper endpoint.  There is no truncated natural subtraction in
the statement or proof. -/
theorem cycleLogForm_lt_unifiedCycleUpper {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 3 ≤ n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hbound : (C : ℝ) + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ S * 2 ^ (k - S)) :
    cycleLogForm k S < unifiedCycleUpper k S := by
  obtain ⟨_, herror⟩ := cycleLogForm_bounds_int hk (by omega) hC hcycle
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h3S : (0 : ℝ) < 3 ^ S := by positivity
  have hdenN : (0 : ℝ) < (n : ℝ) * (3 : ℝ) ^ S := by positivity
  have hden3 : (0 : ℝ) < 3 * (3 : ℝ) ^ S := by positivity
  have hCR : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hnumerator : (C : ℝ) ≤ (3 : ℝ) ^ S * 2 ^ (k - S) - (2 : ℝ) ^ k := by
    linarith
  have hnum_nonneg : 0 ≤ (3 : ℝ) ^ S * 2 ^ (k - S) - (2 : ℝ) ^ k :=
    hCR.trans hnumerator
  have hden_le : 3 * (3 : ℝ) ^ S ≤ (n : ℝ) * (3 : ℝ) ^ S := by
    exact mul_le_mul_of_nonneg_right hnR h3S.le
  apply herror.trans_le
  unfold unifiedCycleUpper
  apply (div_le_div_iff₀ hdenN hden3).2
  exact mul_le_mul hnumerator hden_le (by positivity) hnum_nonneg

/-- Natural-correction form used by the actual accelerated orbit. -/
theorem cycleLogForm_lt_unifiedCycleUpper_nat {k S n C : ℕ}
    (hk : 0 < k) (hn : 3 ≤ n)
    (hcycle : 2 ^ k * n = 3 ^ S * n + C)
    (hbound : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    cycleLogForm k S < unifiedCycleUpper k S := by
  apply cycleLogForm_lt_unifiedCycleUpper (C := (C : ℤ)) hk hn (by omega)
  · exact_mod_cast hcycle
  · exact_mod_cast hbound

/-- A coarser display of the same bound, useful for asymptotic audits. -/
theorem unifiedCycleUpper_le_two_pow_div_three (k S : ℕ) :
    unifiedCycleUpper k S ≤ (2 : ℝ) ^ (k - S) / 3 := by
  have h3S : (0 : ℝ) < 3 ^ S := by positivity
  have heq : unifiedCycleUpper k S =
      (2 : ℝ) ^ (k - S) / 3 - (2 : ℝ) ^ k / (3 * (3 : ℝ) ^ S) := by
    unfold unifiedCycleUpper
    field_simp
  rw [heq]
  have hnonneg : 0 ≤ (2 : ℝ) ^ k / (3 * (3 : ℝ) ^ S) := by positivity
  linarith

/-- Exact arithmetic data for an abstract model with `k > 12`, `n = 3`,
positive gap, the exact equation and the conventional correction bound. -/
theorem abstract_countermodel_data :
    (2 : ℤ) ^ 14 * (3 : ℤ) = (3 : ℤ) ^ 7 * (3 : ℤ) + 42591 ∧
    (42591 : ℤ) + 2 ^ 14 ≤ (3 : ℤ) ^ 7 * 2 ^ (14 - 7) ∧
    (3 : ℕ) ^ 7 < 2 ^ 14 := by
  norm_num

/-- The abstract model satisfies a polynomial Baker-type lower bound with
`K₀ = 12`, `c = κ = 1`. -/
theorem abstract_countermodel_baker_lower :
    (1 : ℝ) / (14 : ℝ) ^ (1 : ℝ) < cycleLogForm 14 7 := by
  rw [Real.rpow_one]
  unfold cycleLogForm
  norm_num
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- It also satisfies the unified upper bound, so the two inequalities do not
contradict one another. -/
theorem abstract_countermodel_unified_upper :
    cycleLogForm 14 7 < unifiedCycleUpper 14 7 := by
  apply cycleLogForm_lt_unifiedCycleUpper (n := 3) (C := (42591 : ℤ))
    (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num

/-- In particular, the additional comparison that would be needed to derive a
contradiction from Baker's lower bound is false for this abstract model. -/
theorem abstract_countermodel_no_comparison :
    ¬ unifiedCycleUpper 14 7 < (1 : ℝ) / (14 : ℝ) ^ (1 : ℝ) := by
  rw [Real.rpow_one]
  unfold unifiedCycleUpper
  norm_num

/-- The concrete model is the `t = 7` member of an infinite family for which
`Δ = t log(4/3)` grows linearly rather than polynomially in `1/k`. -/
theorem abstract_family_log_form (t : ℕ) :
    cycleLogForm (2 * t) t = (t : ℝ) * Real.log (4 / 3 : ℝ) := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [Real.log_div (by norm_num) (by norm_num), h4, Real.log_pow]
  unfold cycleLogForm
  push_cast
  ring

end

end CollatzPenultimateDiophantine

#print axioms CollatzPenultimateDiophantine.cycleLogForm_lt_unifiedCycleUpper
#print axioms CollatzPenultimateDiophantine.cycleLogForm_lt_unifiedCycleUpper_nat
#print axioms CollatzPenultimateDiophantine.abstract_countermodel_data
#print axioms CollatzPenultimateDiophantine.abstract_countermodel_baker_lower
#print axioms CollatzPenultimateDiophantine.abstract_countermodel_unified_upper
#print axioms CollatzPenultimateDiophantine.abstract_countermodel_no_comparison
#print axioms CollatzPenultimateDiophantine.abstract_family_log_form
