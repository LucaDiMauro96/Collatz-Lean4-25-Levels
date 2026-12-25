import Mathlib

/-!
# Abstract correction/Baker audit for Level 7

The data below are abstract Diophantine data. Nothing in this file asserts
that they arise from a Collatz orbit. No Collatz cycle is constructed.
-/

namespace CollatzLevel7Countermodels

/-- The logarithmic numerator in the Level 7 comparison. -/
noncomputable def delta (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The sharp consequence of the correction bound at height at least three.
All subtraction in the conclusion is real subtraction. -/
theorem delta_le_sharp_upper {k S n : ℕ} {C : ℝ}
    (hn : 3 ≤ n)
    (hgap : (3 : ℝ) ^ S < (2 : ℝ) ^ k)
    (hcycle : (n : ℝ) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) = C)
    (hcorrection : C + (2 : ℝ) ^ k ≤
      (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S)) :
    delta k S ≤ Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 := by
  have hA : (0 : ℝ) < 2 ^ k := by positivity
  have hB : (0 : ℝ) < 3 ^ S := by positivity
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD : (0 : ℝ) ≤ (2 : ℝ) ^ k - 3 ^ S := sub_nonneg.mpr hgap.le
  have hcorr : (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) + 2 ^ k ≤
      3 ^ S * 2 ^ (k - S) := by rw [hcycle]; exact hcorrection
  have hthree : 3 * ((2 : ℝ) ^ k - 3 ^ S) ≤
      (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) :=
    mul_le_mul_of_nonneg_right hnR hD
  have hkey : 4 * (2 : ℝ) ^ k ≤ 3 ^ S * (2 ^ (k - S) + 3) := by
    nlinarith
  have hratio : (2 : ℝ) ^ k / 3 ^ S ≤ (2 ^ (k - S) + 3) / 4 := by
    apply (div_le_div_iff₀ hB (by norm_num)).2
    nlinarith
  calc
    delta k S = Real.log ((2 : ℝ) ^ k / 3 ^ S) := by
      rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB), Real.log_pow, Real.log_pow]
      rfl
    _ ≤ Real.log ((2 ^ (k - S) + 3) / 4) :=
      Real.log_le_log (by positivity) hratio
    _ = Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 := by
      rw [Real.log_div (by positivity) (by norm_num : (4 : ℝ) ≠ 0)]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      rw [hlog4]

/-- The same sharp bound directly from the natural/integer formulation used
in the Level 7 request. -/
theorem delta_le_sharp_upper_nat {k S n C : ℕ}
    (hn : 3 ≤ n) (hgap : 3 ^ S < 2 ^ k)
    (hcycle : (n : ℤ) * ((2 : ℤ) ^ k - 3 ^ S) = (C : ℤ))
    (hcorrection : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    delta k S ≤ Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 := by
  have hgapR : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by exact_mod_cast hgap
  have hcycleR : (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) = (C : ℝ) := by
    exact_mod_cast hcycle
  have hcorrectionR : (C : ℝ) + (2 : ℝ) ^ k ≤
      (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
    exact_mod_cast hcorrection
  exact delta_le_sharp_upper hn hgapR hcycleR hcorrectionR

/-- At height exactly three the upper bound is equivalent to the correction
inequality. Thus no stronger general bound can be extracted from these
hypotheses by this comparison alone. -/
theorem correction_iff_sharp_upper_at_three {k S : ℕ} {C : ℝ}
    (hgap : (3 : ℝ) ^ S < (2 : ℝ) ^ k)
    (hcycle : (3 : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) = C) :
    C + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) ↔
      delta k S ≤ Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 := by
  constructor
  · exact delta_le_sharp_upper (n := 3) (by norm_num) hgap hcycle
  · intro hdelta
    have hA : (0 : ℝ) < 2 ^ k := by positivity
    have hB : (0 : ℝ) < 3 ^ S := by positivity
    have hdeltaLog : delta k S = Real.log ((2 : ℝ) ^ k / 3 ^ S) := by
      rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB), Real.log_pow, Real.log_pow]
      rfl
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hupper : Real.log ((2 : ℝ) ^ (k - S) + 3) - 2 * Real.log 2 =
        Real.log (((2 : ℝ) ^ (k - S) + 3) / 4) := by
      rw [Real.log_div (by positivity) (by norm_num : (4 : ℝ) ≠ 0), hlog4]
    rw [hdeltaLog, hupper] at hdelta
    have hratio : (2 : ℝ) ^ k / 3 ^ S ≤ (2 ^ (k - S) + 3) / 4 :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hdelta
    have hkey : 4 * (2 : ℝ) ^ k ≤ 3 ^ S * (2 ^ (k - S) + 3) := by
      have h := (div_le_div_iff₀ hB (by norm_num : (0 : ℝ) < 4)).mp hratio
      nlinarith
    rw [← hcycle]
    nlinarith

/-- The correction data for the family `(n,k,S) = (3,2t,t)`.
Nat subtraction is used only here; `familyC_add` makes its truncation
explicit and harmless. -/
def familyC (t : ℕ) : ℕ := 3 * (4 ^ t - 3 ^ t)

theorem three_pow_le_four_pow (t : ℕ) : 3 ^ t ≤ 4 ^ t := by
  exact Nat.pow_le_pow_left (by norm_num) t

theorem familyC_add (t : ℕ) : familyC t + 3 * 3 ^ t = 3 * 4 ^ t := by
  unfold familyC
  have h := three_pow_le_four_pow t
  omega

theorem family_power_gap {t : ℕ} (ht : 0 < t) : 3 ^ t < 2 ^ (2 * t) := by
  have h : 3 ^ t < 4 ^ t := Nat.pow_lt_pow_left (by norm_num) (Nat.ne_of_gt ht)
  simpa [pow_mul] using h

/-- An auxiliary exponential inequality, proved by ordinary induction. -/
theorem four_mul_four_pow_le_six_pow {t : ℕ} (ht : 4 ≤ t) :
    4 * 4 ^ t ≤ 6 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
      simp only [pow_succ]
      nlinarith [Nat.zero_le (6 ^ t)]

/-- The exact correction inequality for every member with `t ≥ 3`, in a
normal form without products of truncated subtractions. -/
theorem family_correction_key {t : ℕ} (ht : 3 ≤ t) :
    4 * 4 ^ t ≤ 6 ^ t + 3 * 3 ^ t := by
  by_cases h4 : 4 ≤ t
  · have h := four_mul_four_pow_le_six_pow h4
    nlinarith [Nat.zero_le (3 * 3 ^ t)]
  · have ht3 : t = 3 := by omega
    subst t
    norm_num

theorem family_cycle_eq (t : ℕ) :
    (3 : ℤ) * ((2 : ℤ) ^ (2 * t) - 3 ^ t) = (familyC t : ℤ) := by
  have hnorm : (2 : ℤ) ^ (2 * t) = 4 ^ t := by
    rw [pow_mul]
    norm_num
  rw [hnorm]
  have hnat := familyC_add t
  have hint : (familyC t : ℤ) + 3 * 3 ^ t = 3 * 4 ^ t := by
    exact_mod_cast hnat
  linarith

theorem family_correction_bound {t : ℕ} (ht : 3 ≤ t) :
    familyC t + 2 ^ (2 * t) ≤ 3 ^ t * 2 ^ (2 * t - t) := by
  have htime : 2 * t - t = t := by omega
  rw [htime]
  simp only [← mul_pow, Nat.reduceMul]
  have hnorm : 2 ^ (2 * t) = 4 ^ t := by
    rw [pow_mul]
    norm_num
  rw [hnorm]
  have hadd := familyC_add t
  have hkey := family_correction_key ht
  omega

/-- The family has a gap growing linearly in `t`. -/
theorem family_delta (t : ℕ) :
    delta (2 * t) t = (t : ℝ) * Real.log (4 / 3) := by
  rw [delta]
  have hlog : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog]
  push_cast
  ring

theorem one_fifth_lt_log_four_div_three : (1 : ℝ) / 5 < Real.log (4 / 3) := by
  have hlog : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [hlog]
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- A concrete polynomial Baker lower bound holds on the whole infinite
family. Thus the correction inequality cannot refute even this bound by an
order-of-growth argument. -/
theorem family_baker_exponent_one {t : ℕ} (ht : 3 ≤ t) :
    (1 : ℝ) / ((2 * t : ℕ) : ℝ) ^ (1 : ℕ) ≤ delta (2 * t) t := by
  have htR : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have hden : (0 : ℝ) < (((2 * t : ℕ) : ℝ) ^ (1 : ℕ)) := by
    push_cast
    positivity
  apply (div_le_iff₀ hden).2
  rw [family_delta]
  have hlog := one_fifth_lt_log_four_div_three
  push_cast
  nlinarith [mul_nonneg (le_of_lt htpos) (le_of_lt (sub_pos.mpr hlog))]

/-- For every fixed positive numerator and every natural polynomial exponent,
a tail of the abstract family satisfies the proposed Baker lower bound. -/
theorem exists_family_tail_baker (c : ℝ) (hc : 0 < c) (kappa : ℕ) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      c / ((2 * t : ℕ) : ℝ) ^ kappa ≤ delta (2 * t) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (5 * c)
  refine ⟨max 3 N, fun t ht => ?_⟩
  have htN : N ≤ t := (le_max_right 3 N).trans ht
  have htR : 5 * c ≤ (t : ℝ) := by
    have hcast : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast htN
    linarith
  have hbase : (1 : ℝ) ≤ (((2 * t : ℕ) : ℝ)) := by
    exact_mod_cast (show 1 ≤ 2 * t by
      have : 3 ≤ t := (le_max_left 3 N).trans ht
      omega)
  have hden : (1 : ℝ) ≤ (((2 * t : ℕ) : ℝ) ^ kappa) := one_le_pow₀ hbase
  apply (div_le_self hc.le hden).trans
  rw [family_delta]
  have hlog := one_fifth_lt_log_four_div_three
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ t by positivity)
    (le_of_lt (sub_pos.mpr hlog))]

/-- All non-logarithmic hypotheses are simultaneously satisfied by every
member with `t ≥ 3`. -/
theorem family_abstract_data {t : ℕ} (ht : 3 ≤ t) :
    1 ≤ t ∧ t ≤ 2 * t ∧ 3 ^ t < 2 ^ (2 * t) ∧
      (3 : ℤ) * ((2 : ℤ) ^ (2 * t) - 3 ^ t) = (familyC t : ℤ) ∧
      familyC t + 2 ^ (2 * t) ≤ 3 ^ t * 2 ^ (2 * t - t) := by
  exact ⟨by omega, by omega, family_power_gap (by omega), family_cycle_eq t,
    family_correction_bound ht⟩

/-- The integer and natural-number family data cast exactly to the real
interface of the general sharp upper bound. -/
theorem family_delta_le_sharp_upper {t : ℕ} (ht : 3 ≤ t) :
    delta (2 * t) t ≤ Real.log ((2 : ℝ) ^ t + 3) - 2 * Real.log 2 := by
  have hgap : (3 : ℝ) ^ t < (2 : ℝ) ^ (2 * t) := by
    exact_mod_cast family_power_gap (by omega : 0 < t)
  have hcycle : (3 : ℝ) * ((2 : ℝ) ^ (2 * t) - 3 ^ t) = (familyC t : ℝ) := by
    exact_mod_cast family_cycle_eq t
  have hcorrection : (familyC t : ℝ) + (2 : ℝ) ^ (2 * t) ≤
      (3 : ℝ) ^ t * (2 : ℝ) ^ (2 * t - t) := by
    exact_mod_cast family_correction_bound ht
  have h := delta_le_sharp_upper (n := 3) (C := (familyC t : ℝ))
    (by norm_num) hgap hcycle hcorrection
  rw [show 2 * t - t = t by omega] at h
  exact h

end CollatzLevel7Countermodels

#print axioms CollatzLevel7Countermodels.delta_le_sharp_upper
#print axioms CollatzLevel7Countermodels.delta_le_sharp_upper_nat
#print axioms CollatzLevel7Countermodels.correction_iff_sharp_upper_at_three
#print axioms CollatzLevel7Countermodels.family_abstract_data
#print axioms CollatzLevel7Countermodels.family_delta
#print axioms CollatzLevel7Countermodels.family_baker_exponent_one
#print axioms CollatzLevel7Countermodels.exists_family_tail_baker
#print axioms CollatzLevel7Countermodels.family_delta_le_sharp_upper
