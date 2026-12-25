import Mathlib

/-!
# Audit of the Collatz Level 1 brief

This file formalizes two numerical/dynamical corrections. It does not prove or
refute Collatz, and it does not claim that the main conditional descent theorem
is false. In particular, `one_half_lt_log_two_div_log_three` corrects the
erroneous assertion in the accompanying notes that this inequality is false.
-/

namespace CollatzDeltaErgodic.Audit

open Filter Finset Function Topology

/-- The accelerated Collatz map used in the brief. -/
def acc (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The real-valued odd indicator. -/
def oddIndicator (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 0

/-- The critical threshold from the brief. -/
noncomputable def theta : ℝ := Real.log 2 / Real.log 3

/-- Contrary to the accompanying audit note, the displayed strict inequality is true. -/
theorem one_half_lt_log_two_div_log_three : (1 : ℝ) / 2 < Real.log 2 / Real.log 3 := by
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h3]
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- The threshold lies between `1/2` and `1`. -/
theorem one_half_lt_theta : (1 : ℝ) / 2 < theta := one_half_lt_log_two_div_log_three

theorem theta_lt_one : theta < 1 := by
  rw [theta, div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- A rational upper bound for the threshold, obtained from `8 < 9`. -/
theorem theta_lt_two_thirds : theta < (2 : ℝ) / 3 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [theta, div_lt_div_iff₀ h3 (by norm_num : (0 : ℝ) < 3)]
  have h89 : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- Cancellation of the main logarithmic term exactly at the critical threshold. -/
theorem theta_mul_log_three : theta * Real.log 3 = Real.log 2 := by
  rw [theta, div_mul_cancel₀]
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'

/-- At the critical threshold, the naive `N/3` correction leaves a positive bound. -/
theorem naive_bound_positive_at_threshold {N : ℝ} (hN : 0 < N) :
    0 < N * (theta * Real.log 3 - Real.log 2) + N / 3 := by
  rw [theta_mul_log_three]
  simpa using div_pos hN (by norm_num : (0 : ℝ) < 3)

/-- Even at odd frequency `1/2` (which is below `theta`), the naive coefficient is positive. -/
theorem naive_coefficient_positive_at_one_half :
    0 < (1 : ℝ) / 2 * Real.log 3 - Real.log 2 + 1 / 3 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hθ : Real.log 2 < (2 : ℝ) / 3 * Real.log 3 := by
    exact (div_lt_iff₀ h3).mp theta_lt_two_thirds
  have hlog3 : Real.log 3 < 2 := by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (3 : ℝ) ≠ 1)
    norm_num at h ⊢
    exact h
  linarith

/-- The positive two-cycle of the accelerated map. -/
theorem acc_one : acc 1 = 2 := by norm_num [acc]

theorem acc_two : acc 2 = 1 := by norm_num [acc]

theorem acc_iterate_two_one : acc^[2] 1 = 1 := by
  norm_num [Function.iterate_succ_apply, acc]

/-- Exact values on the accelerated cycle: odd-indexed iterates are `2`. -/
theorem acc_iterate_one (k : ℕ) : acc^[k] 1 = if k % 2 = 0 then 1 else 2 := by
  have hper : Function.IsPeriodicPt acc 2 1 := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    exact acc_iterate_two_one
  calc
    acc^[k] 1 = acc^[k % 2] 1 := (hper.iterate_mod_apply k).symm
    _ = if k % 2 = 0 then 1 else 2 := by
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, acc]

/-- On the accelerated cycle, the odd indicator is `(1 + (-1)^k)/2`. -/
theorem oddIndicator_acc_iterate_one (k : ℕ) :
    oddIndicator (acc^[k] 1) = (1 + (-1 : ℝ) ^ k) / 2 := by
  rw [acc_iterate_one, neg_one_pow_eq_ite]
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · have he : Even k := Nat.even_iff.mpr hk
    simp [oddIndicator, hk, he]
  · have he : ¬ Even k := by simpa [Nat.even_iff, hk]
    simp [oddIndicator, hk, he]

/-- Multiplication by `n⁻¹` kills any real sequence whose norm is at most one. -/
theorem tendsto_inv_nat_mul_of_norm_le_one (u : ℕ → ℝ) (hu : ∀ n, ‖u n‖ ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * u n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro n
  rw [norm_mul, norm_inv, norm_natCast]
  calc
    (n : ℝ)⁻¹ * ‖u n‖ ≤ (n : ℝ)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (hu n) (by positivity)
    _ = (n : ℝ)⁻¹ := by simp

/-- The Cesàro frequency of odd steps on the *accelerated* cycle is `1/2`. -/
theorem accelerated_cycle_cesaro_frequency :
    Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ range N, oddIndicator (acc^[k] 1))
      atTop (𝓝 ((1 : ℝ) / 2)) := by
  let u : ℕ → ℝ := fun N => ∑ k ∈ range N, (-1 : ℝ) ^ k
  have hu : ∀ N, ‖u N‖ ≤ 1 := norm_sum_neg_one_pow_le
  have hzero : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * u N) atTop (𝓝 0) :=
    tendsto_inv_nat_mul_of_norm_le_one u hu
  have hhalf : Tendsto (fun N : ℕ => (1 : ℝ) / 2 * ((N : ℝ)⁻¹ * u N)) atTop (𝓝 0) := by
    convert hzero.const_mul ((1 : ℝ) / 2) using 1 <;> norm_num
  have hadd : Tendsto
      (fun N : ℕ => (1 : ℝ) / 2 + (1 : ℝ) / 2 * ((N : ℝ)⁻¹ * u N))
      atTop (𝓝 ((1 : ℝ) / 2 + 0)) := tendsto_const_nhds.add hhalf
  rw [add_zero] at hadd
  apply hadd.congr'
  filter_upwards [Ici_mem_atTop 1] with N hN
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  simp only [oddIndicator_acc_iterate_one]
  rw [← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  dsimp [u]
  field_simp

/-- In particular, the accelerated cycle cannot have asymptotic odd frequency `1/3`. -/
theorem not_accelerated_cycle_cesaro_frequency_one_third :
    ¬ Tendsto
      (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ range N, oddIndicator (acc^[k] 1))
      atTop (𝓝 ((1 : ℝ) / 3)) := by
  intro h
  have heq := tendsto_nhds_unique accelerated_cycle_cesaro_frequency h
  norm_num at heq

#print axioms one_half_lt_log_two_div_log_three
#print axioms theta_lt_one
#print axioms theta_lt_two_thirds
#print axioms theta_mul_log_three
#print axioms naive_bound_positive_at_threshold
#print axioms naive_coefficient_positive_at_one_half
#print axioms accelerated_cycle_cesaro_frequency
#print axioms not_accelerated_cycle_cesaro_frequency_one_third

end CollatzDeltaErgodic.Audit
