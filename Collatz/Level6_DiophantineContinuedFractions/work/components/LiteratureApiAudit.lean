import Mathlib

/-!
# Level 6 literature/API audit

This autonomous file checks the installed Legendre API and formalizes the
fourfold trivial-cycle counterexample to inferring `Δ < 1 / n` from minimality
of the starting value alone.  It makes no assertion about nontrivial cycles.
-/

namespace CollatzLevel6LiteratureAudit

set_option warningAsError true

#check Real.exists_convs_eq_rat
#check Real.convs_eq_convergent
#check Real.log_two_gt_d9
#check Real.log_three_lt_d9

/-- The exact installed Legendre interface, restated as a checked alias. -/
theorem legendre_of_exact_hypothesis {ξ : ℝ} {q : ℚ}
    (h : |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2)) :
    ∃ j, (GenContFract.of ξ).convs j = (q : ℝ) :=
  Real.exists_convs_eq_rat h

/-- Local copy of the Terras accelerated map, used only for the counterexample. -/
def auditStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Local accelerated orbit, with time zero equal to the starting point. -/
def auditOrbit (n : ℕ) (k : ℕ) : ℕ := auditStep^[k] n

/-- Number of odd steps in the audited prefix. -/
def auditOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => auditOdds n k + if auditOrbit n k % 2 = 0 then 0 else 1

/-- Integer-free natural correction, with the same recurrence as Level 3. -/
def auditCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if auditOrbit n k % 2 = 0 then auditCorrection n k
      else 3 * auditCorrection n k + 2 ^ k

theorem auditOrbit_succ (n k : ℕ) :
    auditOrbit n (k + 1) = auditStep (auditOrbit n k) := by
  exact Function.iterate_succ_apply' auditStep k n

/-- The fourfold trivial orbit is closed, has four odd steps and correction 175. -/
theorem fourfold_trivial_cycle_data :
    auditOrbit 1 8 = 1 ∧ auditOdds 1 8 = 4 ∧ auditCorrection 1 8 = 175 := by
  norm_num [auditOrbit_succ, auditOrbit, auditOdds, auditCorrection, auditStep]

/-- The starting value 1 is the minimum of this closed-orbit prefix. -/
theorem one_le_fourfold_trivial_prefix {j : ℕ} (hj : j < 8) :
    1 ≤ auditOrbit 1 j := by
  interval_cases j <;>
    norm_num [auditOrbit_succ, auditOrbit, auditStep]

/-- The unit-numerator estimate fails even at the global minimum: here `1/n = 1`. -/
theorem fourfold_trivial_gap_gt_one :
    1 < (8 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3 := by
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- The same counterexample after dividing by `k * log 3`: the proposed
unit-numerator error estimate is strictly reversed. -/
theorem fourfold_trivial_scaled_error_gt_unit :
    1 / ((1 : ℝ) * 8 * Real.log 3) <
      Real.log 2 / Real.log 3 - (4 : ℝ) / 8 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := div_lt_div_of_pos_right fourfold_trivial_gap_gt_one
    (show 0 < (8 : ℝ) * Real.log 3 by positivity)
  have hid : Real.log 2 / Real.log 3 - (4 : ℝ) / 8 =
      ((8 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3) /
        ((8 : ℝ) * Real.log 3) := by
    field_simp [ne_of_gt hlog3]
  rw [hid]
  simpa using h

/-- The corresponding exact integer cycle equation, `(256 - 81) * 1 = 175`. -/
theorem fourfold_trivial_integer_equation :
    ((2 : ℤ) ^ 8 - 3 ^ 4) * (1 : ℤ) = (175 : ℤ) := by
  norm_num

/-- Sharp correction bound from Level 3, instantiated at the same counterexample. -/
theorem fourfold_trivial_correction_bound :
    auditCorrection 1 8 + 2 ^ 8 ≤ 3 ^ 4 * 2 ^ (8 - 4) := by
  norm_num [auditOrbit_succ, auditOrbit, auditCorrection, auditStep]

#print axioms CollatzLevel6LiteratureAudit.legendre_of_exact_hypothesis
#print axioms CollatzLevel6LiteratureAudit.fourfold_trivial_cycle_data
#print axioms CollatzLevel6LiteratureAudit.one_le_fourfold_trivial_prefix
#print axioms CollatzLevel6LiteratureAudit.fourfold_trivial_gap_gt_one
#print axioms CollatzLevel6LiteratureAudit.fourfold_trivial_scaled_error_gt_unit
#print axioms CollatzLevel6LiteratureAudit.fourfold_trivial_integer_equation
#print axioms CollatzLevel6LiteratureAudit.fourfold_trivial_correction_bound

end CollatzLevel6LiteratureAudit
