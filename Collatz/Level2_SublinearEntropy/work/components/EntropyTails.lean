import Mathlib

/-!
# Binary entropy and binomial tails

This standalone file uses Mathlib's natural-logarithm binary entropy
`Real.binEntropy`.  The normalized tail estimates below therefore use the
natural-logarithm gap `Real.log 2 - Real.binEntropy c`.

The rare *lower* tail is indexed by `j ≤ c k` when `c ≤ 1/2`; the rare
*upper* tail is indexed by `c k ≤ j` when `1/2 ≤ c`.  These two regimes must
not be interchanged.
-/

namespace CollatzSublinearEntropy

open scoped BigOperators
open Finset

/-- The natural-logarithm entropy defect at `c`. -/
noncomputable def entropyGap (c : ℝ) : ℝ := Real.log 2 - Real.binEntropy c

lemma entropyGap_pos_of_ne_half {c : ℝ} (hc : c ≠ (2 : ℝ)⁻¹) :
    0 < entropyGap c := by
  exact sub_pos.mpr (Real.binEntropy_lt_log_two.mpr hc)

lemma entropyGap_pos_of_lt_half {c : ℝ} (hc : c < (2 : ℝ)⁻¹) :
    0 < entropyGap c := by
  exact entropyGap_pos_of_ne_half (ne_of_lt hc)

lemma binEntropy_le_of_le_of_le_half {p c : ℝ}
    (hp0 : 0 ≤ p) (hpc : p ≤ c) (hc : c ≤ (2 : ℝ)⁻¹) :
    Real.binEntropy p ≤ Real.binEntropy c := by
  exact Real.binEntropy_strictMonoOn.monotoneOn
    ⟨hp0, hpc.trans hc⟩ ⟨hp0.trans hpc, hc⟩ hpc

lemma binEntropy_le_of_ge_of_half_le {p c : ℝ}
    (hc : (2 : ℝ)⁻¹ ≤ c) (hcp : c ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p ≤ Real.binEntropy c := by
  exact Real.binEntropy_strictAntiOn.antitoneOn
    ⟨hc, hcp.trans hp1⟩ ⟨hc.trans hcp, hp1⟩ hcp

/-- One term of the binomial expansion of `(p + (1-p))^k` is at most one. -/
lemma choose_mul_pow_mul_one_sub_pow_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k j : ℕ} (hjk : j ≤ k) :
    (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) ≤ 1 := by
  have hmem : j ∈ Finset.range (k + 1) := by simp; omega
  have hterm : p ^ j * (1 - p) ^ (k - j) * (Nat.choose k j : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1),
        p ^ i * (1 - p) ^ (k - i) * (Nat.choose k i : ℝ) := by
    apply Finset.single_le_sum (fun i _ => ?_) hmem
    positivity
  have hsum := add_pow p (1 - p) k
  rw [add_sub_cancel, one_pow] at hsum
  calc
    (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) =
        p ^ j * (1 - p) ^ (k - j) * (Nat.choose k j : ℝ) := by ring
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        p ^ i * (1 - p) ^ (k - i) * (Nat.choose k i : ℝ) := hterm
    _ = 1 := hsum.symm

/-- The exact entropy upper bound for a binomial coefficient, including both
endpoints `j = 0` and `j = k`. -/
lemma choose_le_exp_mul_binEntropy {k j : ℕ} (hjk : j ≤ k) :
    (Nat.choose k j : ℝ) ≤
      Real.exp ((k : ℝ) * Real.binEntropy ((j : ℝ) / (k : ℝ))) := by
  by_cases hj0 : j = 0
  · subst j
    simp
  by_cases hjek : j = k
  · subst j
    simp [hj0]
  have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
  have hjlt : j < k := lt_of_le_of_ne hjk hjek
  have hkpos : 0 < k := hjpos.trans hjlt
  set p : ℝ := (j : ℝ) / (k : ℝ) with hpdef
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hp0 : 0 < p := div_pos (by exact_mod_cast hjpos) hkR
  have hp1 : p < 1 := by
    rw [hpdef, div_lt_one hkR]
    exact_mod_cast hjlt
  have hterm := choose_mul_pow_mul_one_sub_pow_le_one hp0.le hp1.le hjk
  have hc : 0 < (Nat.choose k j : ℝ) := by
    exact_mod_cast Nat.choose_pos hjk
  have hpos : 0 < (Nat.choose k j : ℝ) * p ^ j * (1 - p) ^ (k - j) := by
    positivity
  have hlog := Real.log_le_log hpos hterm
  have hC : (Nat.choose k j : ℝ) ≠ 0 := ne_of_gt hc
  have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp0.ne'
  have hqpow : (1 - p) ^ (k - j) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hp1.ne')
  rw [Real.log_mul (mul_ne_zero hC hpj) hqpow,
    Real.log_mul hC hpj, Real.log_pow, Real.log_pow, Real.log_one] at hlog
  have hpk : p * (k : ℝ) = (j : ℝ) := by
    rw [hpdef]
    field_simp
  have hqk : (1 - p) * (k : ℝ) = ((k - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjk]
    rw [show ((k : ℝ) - (j : ℝ)) = (k : ℝ) - p * (k : ℝ) by rw [hpk]]
    ring
  have hH : (k : ℝ) * Real.binEntropy p =
      -((j : ℝ) * Real.log p + ((k - j : ℕ) : ℝ) * Real.log (1 - p)) := by
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]
    calc
      (k : ℝ) * (p * -Real.log p + (1 - p) * -Real.log (1 - p)) =
          -(p * (k : ℝ)) * Real.log p -
            ((1 - p) * (k : ℝ)) * Real.log (1 - p) := by ring
      _ = -((j : ℝ) * Real.log p + ((k - j : ℕ) : ℝ) * Real.log (1 - p)) := by
        rw [hpk, hqk]
        ring
  apply Real.le_exp_of_log_le
  rw [hH]
  linarith

/-- On the lower half, a binomial coefficient below `c k` is bounded by the
entropy at `c`, not by the generally larger entropy at `1/2`. -/
lemma choose_le_exp_lower {c : ℝ} (_hc0 : 0 ≤ c) (hc : c ≤ (2 : ℝ)⁻¹)
    {k j : ℕ} (hjk : j ≤ k) (hjc : (j : ℝ) ≤ c * (k : ℝ)) :
    (Nat.choose k j : ℝ) ≤ Real.exp ((k : ℝ) * Real.binEntropy c) := by
  by_cases hk : k = 0
  · subst k
    have hj : j = 0 := by omega
    subst j
    simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hp0 : 0 ≤ (j : ℝ) / (k : ℝ) := by positivity
  have hpc : (j : ℝ) / (k : ℝ) ≤ c := (div_le_iff₀ hkR).2 hjc
  have hH := binEntropy_le_of_le_of_le_half hp0 hpc hc
  exact (choose_le_exp_mul_binEntropy hjk).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg k)))

/-- On the upper half, a binomial coefficient above `c k` is bounded by the
entropy at `c`. -/
lemma choose_le_exp_upper {c : ℝ} (hc : (2 : ℝ)⁻¹ ≤ c) (_hc1 : c ≤ 1)
    {k j : ℕ} (hjk : j ≤ k) (hcj : c * (k : ℝ) ≤ (j : ℝ)) :
    (Nat.choose k j : ℝ) ≤ Real.exp ((k : ℝ) * Real.binEntropy c) := by
  by_cases hk : k = 0
  · subst k
    have hj : j = 0 := by omega
    subst j
    simp
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hcp : c ≤ (j : ℝ) / (k : ℝ) := (le_div_iff₀ hkR).2 hcj
  have hp1 : (j : ℝ) / (k : ℝ) ≤ 1 := by
    rw [div_le_one₀ hkR]
    exact_mod_cast hjk
  have hH := binEntropy_le_of_ge_of_half_le hc hcp hp1
  exact (choose_le_exp_mul_binEntropy hjk).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg k)))

/-- Indices in `0, …, k` lying below the real threshold `c k`. -/
noncomputable def lowerTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (k + 1)).filter fun j => (j : ℝ) ≤ c * (k : ℝ)

/-- Indices in `0, …, k` lying above the real threshold `c k`. -/
noncomputable def upperTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (k + 1)).filter fun j => c * (k : ℝ) ≤ (j : ℝ)

@[simp] lemma mem_lowerTail {k j : ℕ} {c : ℝ} :
    j ∈ lowerTail k c ↔ j < k + 1 ∧ (j : ℝ) ≤ c * (k : ℝ) := by
  classical
  simp [lowerTail]

@[simp] lemma mem_upperTail {k j : ℕ} {c : ℝ} :
    j ∈ upperTail k c ↔ j < k + 1 ∧ c * (k : ℝ) ≤ (j : ℝ) := by
  classical
  simp [upperTail]

lemma lowerTail_card_le (k : ℕ) (c : ℝ) : (lowerTail k c).card ≤ k + 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

lemma upperTail_card_le (k : ℕ) (c : ℝ) : (upperTail k c).card ≤ k + 1 := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- Unnormalized lower-tail sum, with no floor or ceiling in the threshold. -/
lemma sum_lowerTail_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (2 : ℝ)⁻¹) (k : ℕ) :
    (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) ≤
      ((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
  classical
  calc
    (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) ≤
        ∑ _j ∈ lowerTail k c, Real.exp ((k : ℝ) * Real.binEntropy c) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mem_lowerTail] at hj
      exact choose_le_exp_lower hc0 hc (by omega) hj.2
    _ = ((lowerTail k c).card : ℝ) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
      simp [nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast lowerTail_card_le k c

/-- Unnormalized upper-tail sum, with no floor or ceiling in the threshold. -/
lemma sum_upperTail_le {c : ℝ} (hc : (2 : ℝ)⁻¹ ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) ≤
      ((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
  classical
  calc
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) ≤
        ∑ _j ∈ upperTail k c, Real.exp ((k : ℝ) * Real.binEntropy c) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mem_upperTail] at hj
      exact choose_le_exp_upper hc hc1 (by omega) hj.2
    _ = ((upperTail k c).card : ℝ) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
      simp [nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact_mod_cast upperTail_card_le k c

lemma two_pow_eq_exp_mul_log_two (k : ℕ) :
    (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- Exponential lower-tail estimate after division by `2^k`. -/
lemma normalized_lowerTail_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ (2 : ℝ)⁻¹) (k : ℕ) :
    (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
      ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap c) := by
  have hden : (0 : ℝ) < 2 ^ k := by positivity
  calc
    (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
        (((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c)) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right (sum_lowerTail_le hc0 hc k) hden.le
    _ = ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap c) := by
      rw [two_pow_eq_exp_mul_log_two, mul_div_assoc, ← Real.exp_sub]
      congr 2
      simp only [entropyGap]
      ring

/-- Exponential upper-tail estimate after division by `2^k`. -/
lemma normalized_upperTail_le {c : ℝ} (hc : (2 : ℝ)⁻¹ ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
      ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap c) := by
  have hden : (0 : ℝ) < 2 ^ k := by positivity
  calc
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
        (((k : ℝ) + 1) * Real.exp ((k : ℝ) * Real.binEntropy c)) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right (sum_upperTail_le hc hc1 k) hden.le
    _ = ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap c) := by
      rw [two_pow_eq_exp_mul_log_two, mul_div_assoc, ← Real.exp_sub]
      congr 2
      simp only [entropyGap]
      ring

open Filter Topology

/-- The polynomial factor in the tail estimates does not spoil exponential
convergence to zero. -/
lemma tendsto_succ_mul_exp_neg_mul (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * δ))
      atTop (𝓝 0) := by
  have h₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₀ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 δ hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [mul_comm, add_mul] using h₁.add h₀

/-- A lower tail strictly below `1/2` has fraction tending to zero. -/
lemma tendsto_normalized_lowerTail {c : ℝ} (hc0 : 0 ≤ c) (hc : c < (2 : ℝ)⁻¹) :
    Tendsto (fun k : ℕ =>
      (∑ j ∈ lowerTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k)
      atTop (𝓝 0) := by
  have hgap : 0 < entropyGap c := entropyGap_pos_of_lt_half hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_succ_mul_exp_neg_mul (entropyGap c) hgap) ?_ ?_
  · exact Eventually.of_forall fun k => by positivity
  · exact Eventually.of_forall fun k => normalized_lowerTail_le hc0 hc.le k

/-- An upper tail strictly above `1/2` has fraction tending to zero. -/
lemma tendsto_normalized_upperTail {c : ℝ} (hc : (2 : ℝ)⁻¹ < c) (hc1 : c ≤ 1) :
    Tendsto (fun k : ℕ =>
      (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k)
      atTop (𝓝 0) := by
  have hgap : 0 < entropyGap c := entropyGap_pos_of_ne_half (ne_of_gt hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_succ_mul_exp_neg_mul (entropyGap c) hgap) ?_ ?_
  · exact Eventually.of_forall fun k => by positivity
  · exact Eventually.of_forall fun k => normalized_upperTail_le hc.le hc1 k

/-- The upper half of an odd row of Pascal's triangle has exactly half of
all subsets. -/
lemma sum_choose_upperHalf_odd (m : ℕ) :
    (∑ j ∈ Finset.Ico (m + 1) (2 * m + 2), Nat.choose (2 * m + 1) j) = 4 ^ m := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : 2 * m + 2 - (m + 1) = m + 1 := by omega
  rw [hlen]
  calc
    (∑ i ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) (m + 1 + i)) =
        ∑ i ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) (m - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← Nat.choose_symm (show m + 1 + i ≤ 2 * m + 1 by omega)]
      congr 1
      omega
    _ = ∑ i ∈ Finset.range (m + 1), Nat.choose (2 * m + 1) i := by
      simpa using Finset.sum_range_reflect (fun j => Nat.choose (2 * m + 1) j) (m + 1)
    _ = 4 ^ m := Nat.sum_range_choose_halfway m

/-- For an odd row, the threshold `1/2` selects precisely its upper half. -/
lemma upperTail_half_odd (m : ℕ) :
    upperTail (2 * m + 1) (2 : ℝ)⁻¹ = Finset.Ico (m + 1) (2 * m + 2) := by
  classical
  ext j
  simp only [mem_upperTail, Finset.mem_Ico]
  have hthr : (2 : ℝ)⁻¹ * ((2 * m + 1 : ℕ) : ℝ) ≤ (j : ℝ) ↔ m + 1 ≤ j := by
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    push_cast
    constructor
    · intro h
      by_contra hn
      have hj : j ≤ m := by omega
      have hjR : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj
      nlinarith
    · intro h
      have hjR : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
      push_cast at hjR
      nlinarith
  rw [hthr]
  omega

@[simp] lemma normalized_upperTail_half_odd (m : ℕ) :
    (∑ j ∈ upperTail (2 * m + 1) (2 : ℝ)⁻¹,
      (Nat.choose (2 * m + 1) j : ℝ)) / (2 : ℝ) ^ (2 * m + 1) = 1 / 2 := by
  rw [upperTail_half_odd]
  have hreal : (∑ j ∈ Finset.Ico (m + 1) (2 * m + 2),
      (Nat.choose (2 * m + 1) j : ℝ)) = (4 : ℝ) ^ m := by
    exact_mod_cast sum_choose_upperHalf_odd m
  rw [hreal, pow_succ, pow_mul]
  norm_num
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

/-- Any upper tail with `c < 1/2` contains an odd row's upper half, and
consequently has normalized mass at least `1/2`. -/
lemma half_le_normalized_upperTail_of_lt_half {c : ℝ} (hc : c < (2 : ℝ)⁻¹) (m : ℕ) :
    1 / 2 ≤ (∑ j ∈ upperTail (2 * m + 1) c,
      (Nat.choose (2 * m + 1) j : ℝ)) / (2 : ℝ) ^ (2 * m + 1) := by
  classical
  have hsub : upperTail (2 * m + 1) (2 : ℝ)⁻¹ ⊆ upperTail (2 * m + 1) c := by
    intro j hj
    rw [mem_upperTail] at hj ⊢
    refine ⟨hj.1, ?_⟩
    exact (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _)).trans hj.2
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => by positivity :
      ∀ j ∈ upperTail (2 * m + 1) c, j ∉ upperTail (2 * m + 1) (2 : ℝ)⁻¹ →
        (0 : ℝ) ≤ (Nat.choose (2 * m + 1) j : ℝ))
  have hden : (0 : ℝ) < 2 ^ (2 * m + 1) := by positivity
  have hdiv := div_le_div_of_nonneg_right hsum hden.le
  rwa [normalized_upperTail_half_odd] at hdiv

/-- **No exponentially small upper-tail bound is possible below `1/2`.**
Along odd rows the proposed right-hand side tends to zero, whereas the actual
upper-tail fraction remains at least `1/2`. -/
lemma exists_normalized_upperTail_exp_violation {c δ : ℝ}
    (hc : c < (2 : ℝ)⁻¹) (hδ : 0 < δ) :
    ∃ k : ℕ, ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * δ) <
      (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k := by
  have hodd : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr ?_
    intro b
    exact ⟨b, fun a ha => by omega⟩
  have ht := (tendsto_succ_mul_exp_neg_mul δ hδ).comp hodd
  have hev : ∀ᶠ m : ℕ in atTop,
      (((2 * m + 1 : ℕ) : ℝ) + 1) * Real.exp (-((2 * m + 1 : ℕ) : ℝ) * δ) < 1 / 2 :=
    ht.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨m, hm⟩ := hev.exists
  exact ⟨2 * m + 1, hm.trans_le (half_le_normalized_upperTail_of_lt_half hc m)⟩

lemma not_normalized_upperTail_exp_bound_of_lt_half {c δ : ℝ}
    (hc : c < (2 : ℝ)⁻¹) (hδ : 0 < δ) :
    ¬ ∀ k : ℕ, (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k ≤
      ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * δ) := by
  intro h
  obtain ⟨k, hk⟩ := exists_normalized_upperTail_exp_violation hc hδ
  exact (not_lt_of_ge (h k)) hk

end CollatzSublinearEntropy
