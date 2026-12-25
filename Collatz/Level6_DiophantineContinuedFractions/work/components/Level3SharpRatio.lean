import Collatz.Level3_DiophantineRigidity.CollatzDiophantineRigidity

set_option warningAsError true

/-!
# A sharper use of the Level 3 correction bound

`cycle_le_sharp_correction_ratio` discards the nonnegative summand `2 ^ k`
when it turns `C + 2 ^ k ≤ B` into `C ≤ B`.  The theorems below retain it.
They are conditional on the same actual closed orbit as in Level 3 and do not
assert any new cycle-exclusion result.
-/

namespace CollatzDiophantineRigidity

/-- Sharp closed-orbit ratio with the `2 ^ k` correction term retained. -/
theorem cycle_le_sharp_correction_ratio_sub_two_pow {n k : ℕ} (hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) ≤
      (((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) - 2 ^ k) /
        ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have hcpos : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ cycleOdds n k :=
    sub_pos.mpr ((cycleCorrection_pos_iff_gap_pos hn hcycle).mp hcpos)
  have heq := cycle_eq_sub_real hcycle
  have hcR : (cycleCorrection n k : ℝ) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
    exact_mod_cast cycleCorrection_bound n k
  have hdiv : (n : ℝ) = (cycleCorrection n k : ℝ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  rw [hdiv]
  apply div_le_div_of_nonneg_right _ hgap.le
  linarith

/-- The retained term is an explicit additive improvement over the original
Level 3 sharp ratio bound. -/
theorem cycle_add_two_pow_div_gap_le_original_ratio {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) + (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) /
        ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have h := cycle_le_sharp_correction_ratio_sub_two_pow hn hk hcycle hS
  calc
    (n : ℝ) + (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) ≤
        (((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) - 2 ^ k) /
            ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) +
          (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := add_le_add_left h _
    _ = ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) /
        ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by rw [sub_div]; ring

/-- Division-free sharp form. Positivity is not needed for this algebraic consequence. -/
theorem cycle_mul_gap_add_two_pow_le_sharp {n k : ℕ}
    (hcycle : acceleratedOrbit n k = n) :
    (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
  have heq := cycle_eq_sub_real hcycle
  have hcR : (cycleCorrection n k : ℝ) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
    exact_mod_cast cycleCorrection_bound n k
  nlinarith

/-- The Level 3 bound is attained by an actual orbit prefix, not just an
abstract parity word.  This prefix is not a closed cycle. -/
theorem actual_prefix_correction_bound_attained :
    acceleratedOrbit 12 4 = 8 ∧ cycleOdds 12 4 = 2 ∧ cycleCorrection 12 4 = 20 ∧
      cycleCorrection 12 4 + 2 ^ 4 = 3 ^ cycleOdds 12 4 * 2 ^ (4 - cycleOdds 12 4) ∧
      3 ^ cycleOdds 12 4 < cycleCorrection 12 4 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]

end CollatzDiophantineRigidity

#print axioms CollatzDiophantineRigidity.cycle_le_sharp_correction_ratio_sub_two_pow
#print axioms CollatzDiophantineRigidity.cycle_add_two_pow_div_gap_le_original_ratio
#print axioms CollatzDiophantineRigidity.cycle_mul_gap_add_two_pow_le_sharp
#print axioms CollatzDiophantineRigidity.actual_prefix_correction_bound_attained
