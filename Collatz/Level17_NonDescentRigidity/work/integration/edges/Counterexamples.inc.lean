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
