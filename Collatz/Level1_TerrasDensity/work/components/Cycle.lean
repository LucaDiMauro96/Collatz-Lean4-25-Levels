import Mathlib

/-!
# Cesàro frequencies of periodic orbits

This file proves a general periodic-prefix average theorem and applies it to the
classical and accelerated trivial Collatz cycles.  The two frequencies are
respectively `1 / 3` and `1 / 2`.
-/

namespace CollatzDeltaErgodic

open Function Filter Finset
open scoped Topology BigOperators

/-- The average of the first `N` values of a real sequence. -/
noncomputable def prefixAverage (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ range N, f k) / N

private lemma sum_range_mul_period (f : ℕ → ℝ) {m : ℕ}
    (hf : Periodic f m) : ∀ q : ℕ,
      (∑ k ∈ range (q * m), f k) = q * (∑ k ∈ range m, f k)
  | 0 => by simp
  | q + 1 => by
      rw [Nat.succ_mul, sum_range_add, sum_range_mul_period f hf q]
      have hshift : (∑ k ∈ range m, f (q * m + k)) = ∑ k ∈ range m, f k := by
        apply sum_congr rfl
        intro k hk
        have hp := hf.nsmul q
        simpa [nsmul_eq_mul, Nat.add_comm] using hp k
      rw [hshift]
      push_cast
      ring

private lemma sum_range_div_mod_period (f : ℕ → ℝ) {m : ℕ}
    (hf : Periodic f m) (N : ℕ) :
    (∑ k ∈ range N, f k) =
      (N / m : ℕ) * (∑ k ∈ range m, f k) + ∑ k ∈ range (N % m), f k := by
  conv_lhs => rw [← Nat.div_add_mod N m]
  rw [Nat.mul_comm m (N / m), sum_range_add, sum_range_mul_period f hf]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hp := hf.nsmul (N / m)
  simpa [nsmul_eq_mul, Nat.mul_comm, Nat.add_comm] using hp k

private lemma tendsto_nat_div_ratio {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / N) atTop (𝓝 (1 / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hmod := tendsto_mod_div_atTop_nhds_zero_nat hm
  have hlim : Tendsto (fun N : ℕ => (1 - ((N % m : ℕ) : ℝ) / N) / m)
      atTop (𝓝 ((1 - 0) / m)) :=
    (tendsto_const_nhds.sub hmod).div_const (m : ℝ)
  simpa only [sub_zero] using hlim.congr' (by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hreal : (m : ℝ) * (N / m : ℕ) + (N % m : ℕ) = N := by
      exact_mod_cast Nat.div_add_mod N m
    have hq : ((N / m : ℕ) : ℝ) = ((N : ℝ) - (N % m : ℕ)) / m := by
      apply (eq_div_iff hm0).2
      nlinarith
    rw [hq]
    field_simp)

/-- A nonnegative periodic sequence has a Cesàro limit, equal to its average
over one period. -/
theorem tendsto_prefixAverage_of_periodic {f : ℕ → ℝ} {m : ℕ}
    (hm : 0 < m) (hf : Periodic f m) (hf0 : ∀ k, 0 ≤ f k) :
    Tendsto (prefixAverage f) atTop
      (𝓝 ((∑ k ∈ range m, f k) / m)) := by
  let S : ℝ := ∑ k ∈ range m, f k
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => hf0 k
  have hrem0 : ∀ᶠ N : ℕ in atTop,
      0 ≤ ∑ k ∈ range (N % m), f k :=
    .of_forall fun N => sum_nonneg fun k _ => hf0 k
  have hremB : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ range (N % m), f k) ≤ S := by
    filter_upwards [] with N
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_range] at hk ⊢
      exact hk.trans (Nat.mod_lt N hm)
    · intro k hk hkm
      exact hf0 k
  have hrem : Tendsto (fun N : ℕ => (∑ k ∈ range (N % m), f k) / N)
      atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hrem0 hremB tendsto_natCast_atTop_atTop
  have hmain := (tendsto_nat_div_ratio hm).const_mul S
  have hadd := hmain.add hrem
  have heq : prefixAverage f = fun N : ℕ =>
      S * (((N / m : ℕ) : ℝ) / N) + (∑ k ∈ range (N % m), f k) / N := by
    funext N
    unfold prefixAverage
    rw [sum_range_div_mod_period f hf N]
    ring
  rw [heq]
  convert hadd using 1
  simp [S, div_eq_mul_inv, mul_comm]

/-- The classical Collatz map on natural numbers. -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The accelerated (odd step divided by two) Collatz map. -/
def acceleratedStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The Boolean oddness observable from the brief. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The same observable as a real number, suitable for finite averages. -/
noncomputable def oddReal (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 0

lemma classical_orbit_one_periodic :
    Periodic (fun k => collatzStep^[k] 1) 3 := by
  intro k
  change collatzStep^[k + 3] 1 = collatzStep^[k] 1
  rw [iterate_add_apply]
  have hcycle : collatzStep^[3] 1 = 1 := by
    norm_num [iterate_succ_apply, collatzStep]
  rw [hcycle]

lemma accelerated_orbit_one_periodic :
    Periodic (fun k => acceleratedStep^[k] 1) 2 := by
  intro k
  change acceleratedStep^[k + 2] 1 = acceleratedStep^[k] 1
  rw [iterate_add_apply]
  have hcycle : acceleratedStep^[2] 1 = 1 := by
    norm_num [iterate_succ_apply, acceleratedStep]
  rw [hcycle]

/-- On the classical cycle `1 ↦ 4 ↦ 2 ↦ 1`, exactly one of three steps is odd. -/
theorem trivial_cycle_cesaro_frequency :
    Tendsto (fun N => prefixAverage (fun k => oddReal (collatzStep^[k] 1)) N)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hp : Periodic (fun k => oddReal (collatzStep^[k] 1)) 3 := by
    intro k
    change oddReal (collatzStep^[k + 3] 1) = oddReal (collatzStep^[k] 1)
    rw [show collatzStep^[k + 3] 1 = collatzStep^[k] 1 from
      classical_orbit_one_periodic k]
  have hnonneg : ∀ k, 0 ≤ oddReal (collatzStep^[k] 1) := by
    intro k
    unfold oddReal
    split <;> norm_num
  convert tendsto_prefixAverage_of_periodic (m := 3) (by norm_num) hp hnonneg using 1
  have hsum : (∑ k ∈ range 3, oddReal (collatzStep^[k] 1)) = 1 := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
    norm_num [oddReal, iterate_succ_apply, collatzStep]
  rw [hsum]
  norm_num

/-- On the accelerated cycle `1 ↦ 2 ↦ 1`, the odd-step frequency is `1 / 2`,
not `1 / 3`. -/
theorem accelerated_trivial_cycle_cesaro_frequency :
    Tendsto (fun N => prefixAverage (fun k => oddReal (acceleratedStep^[k] 1)) N)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hp : Periodic (fun k => oddReal (acceleratedStep^[k] 1)) 2 := by
    intro k
    change oddReal (acceleratedStep^[k + 2] 1) = oddReal (acceleratedStep^[k] 1)
    rw [show acceleratedStep^[k + 2] 1 = acceleratedStep^[k] 1 from
      accelerated_orbit_one_periodic k]
  have hnonneg : ∀ k, 0 ≤ oddReal (acceleratedStep^[k] 1) := by
    intro k
    unfold oddReal
    split <;> norm_num
  convert tendsto_prefixAverage_of_periodic (m := 2) (by norm_num) hp hnonneg using 1
  have hsum : (∑ k ∈ range 2, oddReal (acceleratedStep^[k] 1)) = 1 := by
    simp only [sum_range_succ, sum_range_zero, zero_add]
    norm_num [oddReal, iterate_succ_apply, acceleratedStep]
  rw [hsum]
  norm_num

/-- The two numerical frequencies in the preceding theorems are distinct. -/
theorem accelerated_frequency_ne_classical : (1 / 2 : ℝ) ≠ 1 / 3 := by
  norm_num

/-- Uniqueness of limits rules out assigning the classical frequency `1 / 3`
to the accelerated two-cycle. -/
theorem not_accelerated_trivial_cycle_frequency_one_third :
    ¬ Tendsto (fun N => prefixAverage (fun k => oddReal (acceleratedStep^[k] 1)) N)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  intro h
  have heq := tendsto_nhds_unique accelerated_trivial_cycle_cesaro_frequency h
  norm_num at heq

/-- The classical-cycle frequency lies below the logarithmic threshold. -/
theorem one_third_lt_log_two_div_log_three :
    (1 / 3 : ℝ) < Real.log 2 / Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog : Real.log 3 < 3 * Real.log 2 := by
    have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
      (show (3 : ℝ) < 2 ^ 3 by norm_num)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  apply (lt_div_iff₀ hlog3).2
  nlinarith

/-- A natural-valued orbit is bounded by a single uniform constant. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every periodic sequence of natural numbers is bounded. -/
theorem bounded_natSequence_of_periodic {f : ℕ → ℕ} {m : ℕ}
    (hm : 0 < m) (hf : Periodic f m) : ∃ B : ℕ, ∀ k, f k ≤ B := by
  refine ⟨∑ k ∈ range m, f k, fun k => ?_⟩
  rw [← hf.map_mod_nat k]
  exact single_le_sum (fun i _ => Nat.zero_le (f i))
    (mem_range.mpr (Nat.mod_lt k hm))

/-- A well-founded descent interface.  If positive inputs stay positive, the
orbit of `1` is bounded, and every value greater than `1` has some strictly
smaller iterate, then every positive orbit is bounded.  The descent hypothesis
is explicit: this theorem does not prove it from a Cesàro condition. -/
theorem boundedOrbit_of_descent (T : ℕ → ℕ)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ T n)
    (hone : BoundedOrbit T 1)
    (hdesc : ∀ n, 1 < n → ∃ k, T^[k] n < n) :
    ∀ n, 1 ≤ n → BoundedOrbit T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hk⟩ := hdesc n hnlt
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        subst k
        simp at hk
      have hpos_iter : ∀ j, 1 ≤ T^[j] n := by
        intro j
        induction j with
        | zero => simpa using hn
        | succ j ihj =>
            rw [iterate_succ_apply']
            exact hpos _ ihj
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (hpos_iter k)
      refine ⟨(∑ j ∈ range k, T^[j] n) + B, ?_⟩
      intro j
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ range k, T^[i] n :=
          single_le_sum (fun i _ => Nat.zero_le (T^[i] n)) (mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        have hb := hB (j - k)
        rw [hdecomp, iterate_add_apply]
        omega

lemma acceleratedStep_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

lemma accelerated_orbit_one_bounded : BoundedOrbit acceleratedStep 1 := by
  exact bounded_natSequence_of_periodic (m := 2) (by norm_num)
    accelerated_orbit_one_periodic

/-- Conditional boundedness for accelerated Collatz.  The stopping-time
assumption is precisely an input to this theorem, not a proved consequence of
the (problematic) threshold statement in the brief. -/
theorem collatz_bounded_of_descent
    (hdesc : ∀ n, 1 < n → ∃ k, acceleratedStep^[k] n < n) :
    ∀ n, 1 ≤ n → BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_descent acceleratedStep (fun _ hn => acceleratedStep_pos hn)
    accelerated_orbit_one_bounded hdesc

#print axioms tendsto_prefixAverage_of_periodic
#print axioms classical_orbit_one_periodic
#print axioms accelerated_orbit_one_periodic
#print axioms trivial_cycle_cesaro_frequency
#print axioms accelerated_trivial_cycle_cesaro_frequency
#print axioms accelerated_frequency_ne_classical
#print axioms not_accelerated_trivial_cycle_frequency_one_third
#print axioms one_third_lt_log_two_div_log_three
#print axioms bounded_natSequence_of_periodic
#print axioms boundedOrbit_of_descent
#print axioms acceleratedStep_pos
#print axioms accelerated_orbit_one_bounded
#print axioms collatz_bounded_of_descent

end CollatzDeltaErgodic
