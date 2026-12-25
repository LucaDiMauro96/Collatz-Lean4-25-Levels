import Mathlib

/-! Standalone aggregate of the four independently verified m6 audit modules. -/

/-! ## Source component: `Countermodels.lean` -/


/-!
# Independent Level 6 countermodels

This file is autonomous. It uses the same accelerated map and correction
recursion as Level 3, but in a fresh namespace. The main example is an actual
closed orbit, not merely an abstract Diophantine model.
-/

namespace CollatzL6IndependentAudit

set_option warningAsError true

/-- The Terras accelerated map. -/
def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbit, with time zero equal to the input. -/
def orbit (n : ℕ) (k : ℕ) : ℕ := step^[k] n

/-- Number of odd steps in a prefix. -/
def odds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => odds n k + if orbit n k % 2 = 0 then 0 else 1

/-- Exact additive correction from the Level 3 recursion. -/
def correction (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if orbit n k % 2 = 0 then correction n k
      else 3 * correction n k + 2 ^ k

/-- Positivity is preserved by the accelerated map. -/
theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  split_ifs <;> omega

/-- Every iterate of a positive input is positive. -/
theorem orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [show orbit n (k + 1) = step (orbit n k) by
        exact Function.iterate_succ_apply' step k n]
      exact step_pos ih

/-- The length-four return based at `2`, with its exact parity count and
correction. This is the two-fold traversal of the usual trivial cycle. -/
theorem trivial_orbit_length_four :
    orbit 2 4 = 2 ∧ odds 2 4 = 2 ∧ correction 2 4 = 14 := by
  norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']

/-- Four traversals based at the global positive minimum `1`. Even a
minimal-element hypothesis therefore does not make the correction at most
`3 ^ S`. -/
theorem minimal_trivial_orbit_length_eight :
    orbit 1 8 = 1 ∧ odds 1 8 = 4 ∧ correction 1 8 = 175 ∧
    (∀ j, 1 ≤ orbit 1 j) ∧ ¬ 175 ≤ 3 ^ 4 ∧
    175 + 2 ^ 8 ≤ 3 ^ 4 * 2 ^ (8 - 4) := by
  refine ⟨?_, ?_, ?_, fun j => orbit_pos (by omega) j, by norm_num, by norm_num⟩
  · norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']
  · norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']
  · norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']

/-- All the hypotheses of the exact Level 3 logarithmic reduction and of its
sharp correction bound hold in the counterexample. -/
theorem trivial_orbit_level3_data :
    (2 : ℤ) ^ 4 * (2 : ℤ) = (3 : ℤ) ^ 2 * (2 : ℤ) + (14 : ℤ) ∧
    14 + 2 ^ 4 ≤ 3 ^ 2 * 2 ^ (4 - 2) ∧ (3 : ℕ) ^ 2 < 2 ^ 4 := by
  norm_num

/-- The sharp Level 3 inequality does **not** imply `C ≤ 3 ^ S`. -/
theorem sharp_correction_bound_does_not_bound_numerator_by_one :
    14 + 2 ^ 4 ≤ 3 ^ 2 * 2 ^ (4 - 2) ∧ ¬ 14 ≤ 3 ^ 2 := by
  norm_num

/-- Consequently the proposed numerator-one error estimate is false even for
an actual closed accelerated orbit. Here `S / k = 2 / 4` and `n = 2`. -/
theorem numerator_one_error_bound_false_on_actual_closed_orbit :
    ¬ (Real.log 2 / Real.log 3 - (2 : ℝ) / 4 <
      1 / ((2 : ℝ) * 4 * Real.log 3)) := by
  intro h
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hmul := mul_lt_mul_of_pos_right h h3pos
  have hleft :
      (Real.log 2 / Real.log 3 - (2 : ℝ) / 4) * Real.log 3 =
        Real.log 2 - (2 : ℝ) / 4 * Real.log 3 := by
    field_simp
  have hright :
      (1 / ((2 : ℝ) * 4 * Real.log 3)) * Real.log 3 = (1 : ℝ) / 8 := by
    field_simp
    norm_num
  rw [hleft, hright] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- The unmodified correction numerator does give a valid strict bound for
this orbit; only its replacement by `1` is invalid. -/
theorem corrected_error_bound_on_actual_closed_orbit :
    Real.log 2 / Real.log 3 - (2 : ℝ) / 4 <
      14 / ((2 : ℝ) * 4 * (3 : ℝ) ^ 2 * Real.log 3) := by
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  refine lt_of_mul_lt_mul_right (a := Real.log 3) ?_ h3pos.le
  have hleft :
      (Real.log 2 / Real.log 3 - (2 : ℝ) / 4) * Real.log 3 =
        Real.log 2 - (2 : ℝ) / 4 * Real.log 3 := by
    field_simp
  have hright :
      (14 / ((2 : ℝ) * 4 * (3 : ℝ) ^ 2 * Real.log 3)) * Real.log 3 =
        (14 : ℝ) / 72 := by
    field_simp
    norm_num
  rw [hleft, hright]
  norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

/-- The numerator-one estimate remains false when the base point is required
to be the minimum of its positive closed orbit. -/
theorem numerator_one_error_bound_false_on_minimal_closed_orbit :
    ¬ (Real.log 2 / Real.log 3 - (4 : ℝ) / 8 <
      1 / ((1 : ℝ) * 8 * Real.log 3)) := by
  have h := numerator_one_error_bound_false_on_actual_closed_orbit
  norm_num at h ⊢
  exact h

#print axioms trivial_orbit_length_four
#print axioms minimal_trivial_orbit_length_eight
#print axioms trivial_orbit_level3_data
#print axioms sharp_correction_bound_does_not_bound_numerator_by_one
#print axioms numerator_one_error_bound_false_on_actual_closed_orbit
#print axioms corrected_error_bound_on_actual_closed_orbit
#print axioms numerator_one_error_bound_false_on_minimal_closed_orbit

end CollatzL6IndependentAudit

/-! ## Source component: `Thresholds.lean` -/


/-!
# Exact Legendre thresholds and a threshold countermodel

The main algebra is independent of Collatz: the correction-dependent error
bound yields the Legendre right-hand side under `2*k*C < n*3^S*log 3`.
The final examples are abstract Diophantine correction data, not an assertion
that a new Collatz cycle exists.
-/

namespace CollatzL6IndependentAudit

set_option warningAsError true

/-- Cross-multiplied sufficient condition for the correction-dependent error
bound to imply Legendre's hypothesis. The absolute value is discharged by the
separate strict sign hypothesis. -/
theorem legendre_of_correction_error_of_exact_threshold
    {θ : ℝ} {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < θ - (S : ℝ) / k)
    (herror : θ - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hthreshold : 2 * (k : ℝ) * C < (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    |θ - (S : ℝ) / k| < 1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hden : (0 : ℝ) < (n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3 := by
    positivity
  have hcorrected :
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3) <
        1 / (2 * (k : ℝ) ^ 2) := by
    apply (div_lt_div_iff₀ hden (by positivity)).2
    have hmul := mul_lt_mul_of_pos_right hthreshold hkR
    nlinarith [hmul]
  rw [abs_of_pos hpos]
  exact herror.trans hcorrected

/-- Since the correction error estimate itself is strict, it is enough for the
correction upper bound to be **at most** the Legendre right-hand side. This is
the exact non-strict cross-multiplied condition for that comparison. -/
theorem legendre_of_correction_error_of_threshold_le
    {θ : ℝ} {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < θ - (S : ℝ) / k)
    (herror : θ - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hthreshold : 2 * (k : ℝ) * C ≤ (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    |θ - (S : ℝ) / k| < 1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hden : (0 : ℝ) < (n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3 := by
    positivity
  have hcorrected :
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3) ≤
        1 / (2 * (k : ℝ) ^ 2) := by
    apply (div_le_div_iff₀ hden (by positivity)).2
    have hmul := mul_le_mul_of_nonneg_right hthreshold hkR.le
    nlinarith [hmul]
  rw [abs_of_pos hpos]
  exact herror.trans_le hcorrected

/-- On an exact cycle equation, `C = n * (2^k - 3^S)`. Thus the height `n`
cancels from the non-strict Legendre comparison threshold. -/
theorem correction_threshold_le_of_cycle_equation
    {k S n C : ℕ} (hn : 0 < n)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ))
    (hpower : 2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤
      (3 : ℝ) ^ S * Real.log 3) :
    2 * (k : ℝ) * C ≤ (n : ℝ) * (3 : ℝ) ^ S * Real.log 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hCeq : (C : ℝ) = (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) := by
    nlinarith [hcycleR]
  rw [hCeq]
  have hmul := mul_le_mul_of_nonneg_left hpower hnR.le
  nlinarith [hmul]

/-- Power-only sufficient condition for Legendre, using the exact cycle
equation and the correction-dependent error estimate. No height threshold or
`C ≤ 3^S` hypothesis is needed. -/
theorem legendre_of_correction_error_of_cycle_power_threshold
    {θ : ℝ} {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < θ - (S : ℝ) / k)
    (herror : θ - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ))
    (hpower : 2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤
      (3 : ℝ) ^ S * Real.log 3) :
    |θ - (S : ℝ) / k| < 1 / (2 * (k : ℝ) ^ 2) := by
  exact legendre_of_correction_error_of_threshold_le hk hn hpos herror
    (correction_threshold_le_of_cycle_equation hn hcycle hpower)

/-- The simpler `n > 2*k/log 3` threshold is available after an independent
proof of `C ≤ 3^S`, not from the Level 3 sharp bound alone. -/
theorem exact_threshold_of_correction_le_three_pow
    {k S n C : ℕ} (hk : 0 < k)
    (hC : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hthreshold : 2 * (k : ℝ) < (n : ℝ) * Real.log 3) :
    2 * (k : ℝ) * C < (n : ℝ) * (3 : ℝ) ^ S * Real.log 3 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_left hC (show (0 : ℝ) ≤ 2 * k by positivity)
  have hmul' := mul_lt_mul_of_pos_right hthreshold
    (show (0 : ℝ) < (3 : ℝ) ^ S by positivity)
  nlinarith [hmul, hmul']

/-- Abstract data satisfying the exact integer equation, the sharp Level 3
correction inequality, the power-gap sign, and the proposed C-free threshold.
This is a countermodel to the inference, not a claimed Collatz orbit. -/
theorem abstract_threshold_countermodel_data :
    (2 : ℤ) ^ 5 * (12 : ℤ) = (3 : ℤ) ^ 3 * (12 : ℤ) + (60 : ℤ) ∧
    60 + 2 ^ 5 ≤ 3 ^ 3 * 2 ^ (5 - 3) ∧ (3 : ℕ) ^ 3 < 2 ^ 5 ∧
    2 * (5 : ℝ) < 12 * Real.log 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  linarith [Real.log_three_gt_d9]

/-- The same abstract model satisfies the correct correction-factor error
bound. -/
theorem abstract_threshold_countermodel_correct_error :
    Real.log 2 / Real.log 3 - (3 : ℝ) / 5 <
      60 / ((12 : ℝ) * 5 * (3 : ℝ) ^ 3 * Real.log 3) := by
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  refine lt_of_mul_lt_mul_right (a := Real.log 3) ?_ h3pos.le
  have hleft :
      (Real.log 2 / Real.log 3 - (3 : ℝ) / 5) * Real.log 3 =
        Real.log 2 - (3 : ℝ) / 5 * Real.log 3 := by
    field_simp
  have hright :
      (60 / ((12 : ℝ) * 5 * (3 : ℝ) ^ 3 * Real.log 3)) * Real.log 3 =
        (1 : ℝ) / 27 := by
    field_simp
    norm_num
  rw [hleft, hright]
  norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

/-- Despite the proposed `n > 2*k/log 3` threshold, the actual error in this
model fails Legendre's required inequality. -/
theorem abstract_threshold_countermodel_legendre_fails :
    ¬ (|Real.log 2 / Real.log 3 - (3 : ℝ) / 5| <
      1 / (2 * (5 : ℝ) ^ 2)) := by
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have htheta : (3 : ℝ) / 5 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ h3pos).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [abs_of_pos (sub_pos.mpr htheta)]
  intro h
  have hmul := mul_lt_mul_of_pos_right h h3pos
  have hleft :
      (Real.log 2 / Real.log 3 - (3 : ℝ) / 5) * Real.log 3 =
        Real.log 2 - (3 : ℝ) / 5 * Real.log 3 := by
    field_simp
  rw [hleft] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

#print axioms legendre_of_correction_error_of_exact_threshold
#print axioms exact_threshold_of_correction_le_three_pow
#print axioms legendre_of_correction_error_of_threshold_le
#print axioms correction_threshold_le_of_cycle_equation
#print axioms legendre_of_correction_error_of_cycle_power_threshold
#print axioms abstract_threshold_countermodel_data
#print axioms abstract_threshold_countermodel_correct_error
#print axioms abstract_threshold_countermodel_legendre_fails

end CollatzL6IndependentAudit

/-! ## Source component: `ConvergentAudit.lean` -/


/-!
# Convergent-list API audit

These are exact numerical checks for `θ = log 2 / log 3`. They show that three
of the requested convergents cannot themselves be certified by the converse
Legendre theorem: its sufficient inequality is false there. Direct evaluation
of `GenContFract.of` is therefore required for the list.
-/

namespace CollatzL6IndependentAudit

set_option warningAsError true

private theorem log_three_pos_audit : 0 < Real.log 3 := by
  linarith [Real.log_three_gt_d9]

/-- `0/1` is an initial convergent, but fails the sufficient Legendre test. -/
theorem zero_initial_convergent_fails_legendre_test :
    ¬ (|Real.log 2 / Real.log 3 - (0 : ℝ) / 1| <
      1 / (2 * (1 : ℝ) ^ 2)) := by
  have hθ : (1 : ℝ) / 2 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ log_three_pos_audit).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  norm_num
  rw [abs_of_pos (by linarith [hθ])]
  exact hθ.le

/-- `1/2` is a convergent, but its error is strictly larger than `1/8`. -/
theorem one_half_convergent_fails_legendre_test :
    ¬ (|Real.log 2 / Real.log 3 - (1 : ℝ) / 2| <
      1 / (2 * (2 : ℝ) ^ 2)) := by
  have hθ : (1 : ℝ) / 2 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ log_three_pos_audit).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [abs_of_pos (sub_pos.mpr hθ)]
  intro h
  have hmul := mul_lt_mul_of_pos_right h log_three_pos_audit
  have hleft :
      (Real.log 2 / Real.log 3 - (1 : ℝ) / 2) * Real.log 3 =
        Real.log 2 - (1 : ℝ) / 2 * Real.log 3 := by
    field_simp
  rw [hleft] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- `41/65` is a convergent, but fails the sufficient Legendre test too. -/
theorem forty_one_over_sixty_five_fails_legendre_test :
    ¬ (|Real.log 2 / Real.log 3 - (41 : ℝ) / 65| <
      1 / (2 * (65 : ℝ) ^ 2)) := by
  have hθ : (41 : ℝ) / 65 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ log_three_pos_audit).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [abs_of_pos (sub_pos.mpr hθ)]
  intro h
  have hmul := mul_lt_mul_of_pos_right h log_three_pos_audit
  have hleft :
      (Real.log 2 / Real.log 3 - (41 : ℝ) / 65) * Real.log 3 =
        Real.log 2 - (41 : ℝ) / 65 * Real.log 3 := by
    field_simp
  rw [hleft] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

#print axioms zero_initial_convergent_fails_legendre_test
#print axioms one_half_convergent_fails_legendre_test
#print axioms forty_one_over_sixty_five_fails_legendre_test

end CollatzL6IndependentAudit

/-! ## Source component: `CandidateAudit.lean` -/


/-!
# Exact arithmetic audit of the requested convergent candidates

Above-ratio candidates contradict the positive cycle equation directly. For
below-ratio candidates, `PowerLegendreCondition` is the sufficient condition
proved in `Thresholds.lean`; this file certifies its numerical status without
asserting any cycle existence or full cycle exclusion.
-/

namespace CollatzL6IndependentAudit

set_option warningAsError true
set_option exponentiation.threshold 60000

/-- The power gap sign forced by a nonnegative correction. -/
theorem threePow_le_twoPow_of_cycle_equation {k S n : ℕ} {C : ℤ}
    (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    3 ^ S ≤ 2 ^ k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCR : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hle : (3 : ℝ) ^ S ≤ (2 : ℝ) ^ k := by
    apply le_of_mul_le_mul_right _ hnR
    rw [hcycleR]
    exact le_add_of_nonneg_right hCR
  exact_mod_cast hle

/-- Sufficient power-only comparison used for the correction/Legendre bound. -/
def PowerLegendreCondition (k S : ℕ) : Prop :=
  2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤ (3 : ℝ) ^ S * Real.log 3

/-- The above-ratio convergents have the opposite strict power inequality. -/
theorem above_candidates_power_opposite :
    2 ^ 1 < 3 ^ 1 ∧ 2 ^ 3 < 3 ^ 2 ∧ 2 ^ 19 < 3 ^ 12 ∧
      2 ^ 84 < 3 ^ 53 ∧ 2 ^ 1054 < 3 ^ 665 := by
  decide

/-- No positive cycle equation has `(S,k)=(1,1)`. -/
theorem no_cycle_equation_one_one {n : ℕ} {C : ℤ} (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ 1 * (n : ℤ) = (3 : ℤ) ^ 1 * (n : ℤ) + C) : False := by
  have hle := threePow_le_twoPow_of_cycle_equation hn hC hcycle
  have hopp : 2 ^ 1 < 3 ^ 1 := by decide
  exact (not_le_of_gt hopp) hle

/-- No positive cycle equation has `(S,k)=(665,1054)`. -/
theorem no_cycle_equation_665_1054 {n : ℕ} {C : ℤ} (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ 1054 * (n : ℤ) = (3 : ℤ) ^ 665 * (n : ℤ) + C) : False := by
  have hle := threePow_le_twoPow_of_cycle_equation hn hC hcycle
  have hopp : 2 ^ 1054 < 3 ^ 665 := by decide
  exact (not_le_of_gt hopp) hle

/-- The power-only Legendre comparison succeeds at `5/8`. -/
theorem powerLegendre_5_8 : PowerLegendreCondition 8 5 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_gt_d9]

/-- The power-only Legendre comparison succeeds at `306/485`. -/
theorem powerLegendre_306_485 : PowerLegendreCondition 485 306 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_gt_d9]

/-- The power-only Legendre comparison succeeds at `15601/24727`. -/
theorem powerLegendre_15601_24727 : PowerLegendreCondition 24727 15601 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_gt_d9]

/-- The same sufficient comparison fails at `0/1`. -/
theorem not_powerLegendre_0_1 : ¬ PowerLegendreCondition 1 0 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_lt_d9]

/-- The same sufficient comparison fails at `1/2`. -/
theorem not_powerLegendre_1_2 : ¬ PowerLegendreCondition 2 1 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_lt_d9]

/-- The same sufficient comparison fails at `41/65`. This candidate needs a
separate argument; it cannot be covered by the power-only Legendre test. -/
theorem not_powerLegendre_41_65 : ¬ PowerLegendreCondition 65 41 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_lt_d9]

#print axioms threePow_le_twoPow_of_cycle_equation
#print axioms above_candidates_power_opposite
#print axioms no_cycle_equation_one_one
#print axioms no_cycle_equation_665_1054
#print axioms powerLegendre_5_8
#print axioms powerLegendre_306_485
#print axioms powerLegendre_15601_24727
#print axioms not_powerLegendre_0_1
#print axioms not_powerLegendre_1_2
#print axioms not_powerLegendre_41_65

end CollatzL6IndependentAudit
