import Mathlib

/-!
# Sublinear Korec contraction, binary entropy and dyadic modal operators

This autonomous module works in `CollatzSublinearEntropy` and imports only
Mathlib.  It proves the binomial entropy bounds, exact dyadic parity counts,
the requested sublinear logarithmic estimate, exponential Korec decay with an
explicit entropy gap, and the asymptotic dyadic box semantics.  No global
Collatz assertion and no custom foundational assumption is made.

The finite-residue and Chernoff arguments are adapted from
`azadveersingh/korec-lean`, commit
`b3ebb745f4d2380c095a05e54d73d9b38e415c64`, licensed Apache-2.0.
The entropy tails, sublinear estimate, explicit entropy-gap packaging and the
requested modal interface are assembled and newly verified in this module.

For `θ > thetaKorec`, the failed-descent estimate forces a *high* odd-step
frequency: `β(θ) = θ log 2 / log 3 > 1/2`.  The rare upper binomial tail is
therefore taken at `c` strictly between `1/2` and `β(θ)`.  The auxiliary
`(1-θ) log 2 / log 3` cutoff is not used as a substitute for this threshold.
-/

namespace CollatzSublinearEntropy

attribute [local instance] Classical.propDecidable


/-!
# Binary entropy and binomial tails

This standalone file uses Mathlib's natural-logarithm binary entropy
`Real.binEntropy`.  The normalized tail estimates below therefore use the
natural-logarithm gap `Real.log 2 - Real.binEntropy c`.

The rare *lower* tail is indexed by `j ≤ c k` when `c ≤ 1/2`; the rare
*upper* tail is indexed by `c k ≤ j` when `1/2 ≤ c`.  These two regimes must
not be interchanged.
-/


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

/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The first `k` bits of the accelerated parity vector. -/
def parityPrefix (k n : ℕ) : Fin k → Bool :=
  fun j => oddBit (acceleratedStep^[j.val] n)

/-- Number of odd entries among the first `k` accelerated iterates. -/
def oddCount (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if oddBit (acceleratedStep^[i] n) = true then 1 else 0

/-- The positions of odd entries in a finite accelerated parity prefix. -/
def prefixSupport (k n : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => parityPrefix k n i = true)

/-- The dyadic block used in the Korec estimate. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

@[simp] lemma oddCount_zero (n : ℕ) : oddCount n 0 = 0 := by
  simp [oddCount]

lemma oddCount_succ (n k : ℕ) :
    oddCount n (k + 1) = oddCount n k +
      (if oddBit (acceleratedStep^[k] n) = true then 1 else 0) := by
  unfold oddCount
  rw [Finset.sum_range_succ]

@[simp] lemma oddBit_eq_decide (n : ℕ) :
    oddBit n = decide (n % 2 = 1) := rfl

@[simp] lemma parityPrefix_zero (n : ℕ) :
    parityPrefix 0 n = Fin.elim0 := by
  funext j
  exact Fin.elim0 j

lemma parityPrefix_apply_zero (k n : ℕ) :
    parityPrefix (k + 1) n 0 = oddBit n := by
  simp [parityPrefix]

lemma parityPrefix_apply_succ (k n : ℕ) (j : Fin k) :
    parityPrefix (k + 1) n j.succ = parityPrefix k (acceleratedStep n) j := by
  simp [parityPrefix, Function.iterate_succ_apply]

lemma parityPrefix_succ (k n : ℕ) :
    parityPrefix (k + 1) n =
      Fin.cons (oddBit n) (parityPrefix k (acceleratedStep n)) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [parityPrefix_apply_zero]
  · simp [parityPrefix_apply_succ]

/-- The accelerated step descends a congruence modulo `2*M` to one modulo `M`. -/
lemma acceleratedStep_modEq_of_modEq_two_mul {n m M : ℕ}
    (h : n ≡ m [MOD 2 * M]) :
    acceleratedStep n ≡ acceleratedStep m [MOD M] := by
  have hpar : n % 2 = m % 2 := h.of_mul_right M
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hn),
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hm)] using h
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h.mul_left 3 |>.add_right 1

/-- Equality of the input parity and of the accelerated steps modulo `2^k`
lifts to equality of the inputs modulo `2^(k+1)`. -/
lemma modEq_two_pow_succ_of_acceleratedStep_modEq {n m k : ℕ}
    (hpar : n % 2 = m % 2)
    (h : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k]) :
    n ≡ m [MOD 2 ^ (k + 1)] := by
  have hcop23 : Nat.Coprime 2 3 := by norm_num [Nat.Coprime]
  have hcop : Nat.Coprime (2 * 2 ^ k) 3 :=
    hcop23.mul_left (hcop23.pow_left k)
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    have h' := h.mul_left' 2
    simpa [acceleratedStep, hn, hm,
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hn),
      Nat.two_mul_div_two_of_even (Nat.even_iff.mpr hm)] using h'
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    have h' := h.mul_left' 2
    have h3 : 3 * n + 1 ≡ 3 * m + 1 [MOD 2 * 2 ^ k] := by
      simpa [acceleratedStep, hn, hm,
        Nat.two_mul_div_two_of_even hnEven,
        Nat.two_mul_div_two_of_even hmEven] using h'
    exact Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 h3)

/-- Reducing modulo `2^k` does not change the first `k` parity bits. -/
lemma parityPrefix_mod (k n : ℕ) :
    parityPrefix k (n % 2 ^ k) = parityPrefix k n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      have hmod : n % 2 ^ (k + 1) ≡ n [MOD 2 ^ (k + 1)] :=
        Nat.mod_modEq n (2 ^ (k + 1))
      have hmod' : n % 2 ^ (k + 1) ≡ n [MOD 2 * 2 ^ k] := by
        simpa [Nat.pow_succ, Nat.mul_comm] using hmod
      have hstep : acceleratedStep (n % 2 ^ (k + 1)) ≡
          acceleratedStep n [MOD 2 ^ k] :=
        acceleratedStep_modEq_of_modEq_two_mul hmod'
      have htail : parityPrefix k (acceleratedStep (n % 2 ^ (k + 1))) =
          parityPrefix k (acceleratedStep n) := by
        rw [← ih (acceleratedStep (n % 2 ^ (k + 1))),
          ← ih (acceleratedStep n)]
        exact congrArg (parityPrefix k) hstep
      have hpar : (n % 2 ^ (k + 1)) % 2 = n % 2 :=
        hmod'.of_mul_right (2 ^ k)
      rw [parityPrefix_succ, parityPrefix_succ, htail]
      simp [oddBit, hpar]

lemma parityPrefix_eq_of_modEq {k n m : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityPrefix k n = parityPrefix k m := by
  rw [← parityPrefix_mod k n, ← parityPrefix_mod k m]
  exact congrArg (parityPrefix k) h

/-- On `0, ..., 2^k-1`, the accelerated parity prefix is injective. -/
lemma parityPrefix_fin_injective (k : ℕ) :
    Function.Injective (fun n : Fin (2 ^ k) => parityPrefix k n.val) := by
  induction k with
  | zero =>
      intro a b _
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      simp only [Nat.pow_zero] at ha hb
      omega
  | succ k ih =>
      intro a b hab
      apply Fin.ext
      have hheadBool : oddBit a.val = oddBit b.val := by
        have h := congrFun hab 0
        simpa [parityPrefix_apply_zero] using h
      have hpar : a.val % 2 = b.val % 2 := by
        have h := decide_eq_decide.mp hheadBool
        have ha := Nat.mod_two_eq_zero_or_one a.val
        have hb := Nat.mod_two_eq_zero_or_one b.val
        omega
      have htail : parityPrefix k (acceleratedStep a.val) =
          parityPrefix k (acceleratedStep b.val) := by
        funext j
        have h := congrFun hab j.succ
        simpa [parityPrefix_apply_succ] using h
      have htailMod : parityPrefix k (acceleratedStep a.val % 2 ^ k) =
          parityPrefix k (acceleratedStep b.val % 2 ^ k) := by
        simpa only [parityPrefix_mod] using htail
      let a' : Fin (2 ^ k) :=
        ⟨acceleratedStep a.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      let b' : Fin (2 ^ k) :=
        ⟨acceleratedStep b.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
      have ha'b' : a' = b' := ih htailMod
      have hstep : acceleratedStep a.val ≡ acceleratedStep b.val [MOD 2 ^ k] :=
        congrArg Fin.val ha'b'
      have hmod : a.val ≡ b.val [MOD 2 ^ (k + 1)] :=
        modEq_two_pow_succ_of_acceleratedStep_modEq hpar hstep
      exact hmod.eq_of_lt_of_lt a.isLt b.isLt

/-- Equality of length-`k` parity prefixes is congruence modulo `2^k`. -/
lemma parityPrefix_eq_iff_modEq {k n m : ℕ} :
    parityPrefix k n = parityPrefix k m ↔ n ≡ m [MOD 2 ^ k] := by
  constructor
  · intro h
    let a : Fin (2 ^ k) := ⟨n % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    let b : Fin (2 ^ k) := ⟨m % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩
    have hab : a = b := by
      apply parityPrefix_fin_injective k
      simpa only [a, b, parityPrefix_mod] using h
    exact congrArg Fin.val hab
  · exact parityPrefix_eq_of_modEq

lemma parityPrefix_fin_bijective (k : ℕ) :
    Function.Bijective (fun n : Fin (2 ^ k) => parityPrefix k n.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨parityPrefix_fin_injective k, ?_⟩
  simp

/-- The finite Terras equivalence between residues and binary words. -/
noncomputable def parityPrefixFinEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (parityPrefix_fin_bijective k)

@[simp] lemma parityPrefixFinEquiv_apply (k : ℕ) (n : Fin (2 ^ k)) :
    parityPrefixFinEquiv k n = parityPrefix k n.val := rfl

/-- Every binary word has a unique representative modulo `2^k`. -/
lemma exists_unique_parityPrefix (k : ℕ) (w : Fin k → Bool) :
    ∃! n : Fin (2 ^ k), parityPrefix k n.val = w := by
  exact (parityPrefixFinEquiv k).bijective.existsUnique w

/-- Powers of two are nonzero moduli; this local instance also covers `k = 0`. -/
local instance neZeroTwoPow (k : ℕ) : NeZero (2 ^ k) :=
  ⟨pow_ne_zero k (by norm_num : (2 : ℕ) ≠ 0)⟩

/-- The accelerated parity prefix read on a residue modulo `2^k`. -/
def zmodPrefix (k : ℕ) (x : ZMod (2 ^ k)) : Fin k → Bool :=
  parityPrefix k x.val

@[simp] lemma zmodPrefix_natCast (k n : ℕ) :
    zmodPrefix k (n : ZMod (2 ^ k)) = parityPrefix k n := by
  unfold zmodPrefix
  rw [ZMod.val_natCast, parityPrefix_mod]

lemma zmodPrefix_injective (k : ℕ) : Function.Injective (zmodPrefix k) := by
  intro x y hxy
  apply ZMod.val_injective (2 ^ k)
  let x' : Fin (2 ^ k) := ⟨x.val, ZMod.val_lt x⟩
  let y' : Fin (2 ^ k) := ⟨y.val, ZMod.val_lt y⟩
  have hfin : x' = y' := parityPrefix_fin_injective k hxy
  exact congrArg Fin.val hfin

lemma zmodPrefix_bijective (k : ℕ) : Function.Bijective (zmodPrefix k) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨zmodPrefix_injective k, ?_⟩
  simp [ZMod.card]

/-- Gauss's modular form of the finite Terras encoding. -/
noncomputable def parityPrefixZModEquiv (k : ℕ) :
    ZMod (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective _ (zmodPrefix_bijective k)

@[simp] lemma parityPrefixZModEquiv_apply (k : ℕ) (x : ZMod (2 ^ k)) :
    parityPrefixZModEquiv k x = zmodPrefix k x := rfl

lemma zmodPrefix_eq_iff {k : ℕ} {x y : ZMod (2 ^ k)} :
    zmodPrefix k x = zmodPrefix k y ↔ x = y := by
  constructor
  · intro h
    exact zmodPrefix_injective k h
  · intro h
    rw [h]

/-- The support of a word determines the word. -/
lemma prefix_eq_of_support_eq {k n m : ℕ}
    (h : prefixSupport k n = prefixSupport k m) :
    parityPrefix k n = parityPrefix k m := by
  funext i
  have hi := Finset.ext_iff.mp h i
  simp only [prefixSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact Bool.eq_iff_iff.mpr hi

/-- The odd count is the cardinality of the prefix support. -/
lemma oddCount_eq_card_prefixSupport (n k : ℕ) :
    oddCount n k = (prefixSupport k n).card := by
  unfold oddCount prefixSupport parityPrefix
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_boole _ _

/-- Exactly `choose k j` residues below `2^k` have `j` odd prefix entries. -/
theorem card_range_oddCount_eq (k j : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun n => oddCount n k = j)).card =
      Nat.choose k j := by
  classical
  have hcard := Finset.card_nbij
    (s := (Finset.range (2 ^ k)).filter (fun n => oddCount n k = j))
    (t := Finset.univ.powersetCard j)
    (fun n => prefixSupport k n) ?_ ?_ ?_
  · rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [← oddCount_eq_card_prefixSupport]
    exact hn.2
  · intro n hn m hm hnm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn hm
    have hp : parityPrefix k n = parityPrefix k m := prefix_eq_of_support_eq hnm
    exact (parityPrefix_eq_iff_modEq.mp hp).eq_of_lt_of_lt hn.1 hm.1
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    let w : Fin k → Bool := fun i => decide (i ∈ s)
    obtain ⟨n, hn, _⟩ := exists_unique_parityPrefix k w
    have hsupp : prefixSupport k n.val = s := by
      ext i
      simp [prefixSupport, hn, w]
    refine ⟨n.val, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨n.isLt, by rw [oddCount_eq_card_prefixSupport, hsupp, hs]⟩
    · exact hsupp

/-- Adding the modulus leaves the length-`k` parity prefix unchanged. -/
lemma parityPrefix_add_two_pow (k r : ℕ) :
    parityPrefix k (2 ^ k + r) = parityPrefix k r := by
  apply parityPrefix_eq_of_modEq
  simp [Nat.ModEq]

lemma oddCount_add_two_pow (k r : ℕ) :
    oddCount (2 ^ k + r) k = oddCount r k := by
  rw [oddCount_eq_card_prefixSupport, oddCount_eq_card_prefixSupport,
    prefixSupport, prefixSupport, parityPrefix_add_two_pow]

/-- The dyadic block is the translate of `range (2^k)` by `2^k`. -/
lemma dyadicBlock_eq_image (k : ℕ) :
    dyadicBlock k = (Finset.range (2 ^ k)).image (fun r => 2 ^ k + r) := by
  ext n
  simp only [dyadicBlock, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨n - 2 ^ k, by omega, by omega⟩
  · rintro ⟨r, hr, rfl⟩
    rw [Nat.pow_succ]
    omega

/-- The cardinality of the length-`k` dyadic block is `2^k`. -/
@[simp] theorem card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = 2 ^ k := by
  rw [dyadicBlock_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

/-- **Exact dyadic-block count.** Exactly `Nat.choose k j` integers in
`Ico (2^k) (2^(k+1))` have `j` odd entries among their first `k` accelerated
parities.  No side condition on `k` or `j` is needed. -/
theorem card_dyadicBlock_oddCount_eq (k j : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k = j)).card =
      Nat.choose k j := by
  classical
  rw [dyadicBlock_eq_image, Finset.filter_image,
    Finset.card_image_of_injective]
  · simpa only [oddCount_add_two_pow] using card_range_oddCount_eq k j
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

/-- The exact weighted count over all residues in `ZMod (2^k)`. -/
theorem card_zmod_oddCount_eq (k j : ℕ) :
    ((Finset.univ : Finset (ZMod (2 ^ k))).filter
      (fun x => oddCount x.val k = j)).card = Nat.choose k j := by
  classical
  have hcard := Finset.card_nbij
    (s := (Finset.univ : Finset (ZMod (2 ^ k))).filter
      (fun x => oddCount x.val k = j))
    (t := Finset.univ.powersetCard j)
    (fun x => prefixSupport k x.val) ?_ ?_ ?_
  · rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rwa [← oddCount_eq_card_prefixSupport]
  · intro x hx y hy hxy
    apply zmodPrefix_injective k
    exact prefix_eq_of_support_eq hxy
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    let w : Fin k → Bool := fun i => decide (i ∈ s)
    obtain ⟨n, hn, _⟩ := exists_unique_parityPrefix k w
    have hsupp : prefixSupport k n.val = s := by
      ext i
      simp [prefixSupport, hn, w]
    have hval : ((n.val : ZMod (2 ^ k)).val) = n.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt n.isLt]
    refine ⟨(n.val : ZMod (2 ^ k)), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hval, oddCount_eq_card_prefixSupport, hsupp, hs]
    · change prefixSupport k ((n.val : ZMod (2 ^ k)).val) = s
      rw [hval]
      exact hsupp

/-- The number of odd entries never exceeds the prefix length. -/
lemma oddCount_le_length (n k : ℕ) : oddCount n k ≤ k := by
  rw [oddCount_eq_card_prefixSupport]
  calc
    (prefixSupport k n).card ≤ Finset.univ.card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = k := by simp

/-- Exact lower-tail count, with no truncation or side condition on `j`. -/
theorem card_dyadicBlock_oddCount_lt (k j : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k < j)).card =
      ∑ l ∈ Finset.range j, Nat.choose k l := by
  classical
  let s := dyadicBlock k
  let g : ℕ → ℕ := fun n => oddCount n k
  have h := Finset.sum_card_fiberwise_eq_card_filter s (Finset.range j) g
  have hfiber : ∀ l : ℕ,
      (s.filter (fun n => g n = l)).card = Nat.choose k l := by
    intro l
    exact card_dyadicBlock_oddCount_eq k l
  simp_rw [hfiber] at h
  calc
    ((dyadicBlock k).filter (fun n => oddCount n k < j)).card =
        {i ∈ s | g i ∈ Finset.range j}.card := by
      congr 1
      ext n
      simp [s, g]
    _ = _ := h.symm

/-- Exact upper-tail count.  The sum stops at `k`, so it is empty when `j > k`. -/
theorem card_dyadicBlock_le_oddCount (k j : ℕ) :
    ((dyadicBlock k).filter (fun n => j ≤ oddCount n k)).card =
      ∑ l ∈ Finset.Ico j (k + 1), Nat.choose k l := by
  classical
  let s := dyadicBlock k
  let g : ℕ → ℕ := fun n => oddCount n k
  have h := Finset.sum_card_fiberwise_eq_card_filter s (Finset.Ico j (k + 1)) g
  have hfiber : ∀ l : ℕ,
      (s.filter (fun n => g n = l)).card = Nat.choose k l := by
    intro l
    exact card_dyadicBlock_oddCount_eq k l
  simp_rw [hfiber] at h
  calc
    ((dyadicBlock k).filter (fun n => j ≤ oddCount n k)).card =
        {i ∈ s | g i ∈ Finset.Ico j (k + 1)}.card := by
      congr 1
      ext n
      simp only [s, g, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hn, hlo⟩
        exact ⟨hn, hlo, by have := oddCount_le_length n k; omega⟩
      · rintro ⟨hn, hlo, hhi⟩
        exact ⟨hn, hlo⟩
    _ = _ := h.symm

/-- The strict lower tail below a real multiple of the prefix length. -/
noncomputable def realLowerOddTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (dyadicBlock k).filter (fun n => (oddCount n k : ℝ) < c * (k : ℝ))

/-- The upper tail above a real multiple of the prefix length. -/
noncomputable def realUpperOddTail (k : ℕ) (c : ℝ) : Finset ℕ := by
  classical
  exact (dyadicBlock k).filter (fun n => c * (k : ℝ) ≤ (oddCount n k : ℝ))

lemma realLowerOddTail_eq_ceil (k : ℕ) (c : ℝ) :
    realLowerOddTail k c =
      (dyadicBlock k).filter (fun n => oddCount n k < Nat.ceil (c * (k : ℝ))) := by
  classical
  ext n
  simp [realLowerOddTail, Nat.lt_ceil]

lemma realUpperOddTail_eq_ceil (k : ℕ) (c : ℝ) :
    realUpperOddTail k c =
      (dyadicBlock k).filter (fun n => Nat.ceil (c * (k : ℝ)) ≤ oddCount n k) := by
  classical
  ext n
  simp [realUpperOddTail, Nat.ceil_le]

/-- Exact strict lower-tail count at a real threshold. -/
theorem card_realLowerOddTail (k : ℕ) (c : ℝ) :
    (realLowerOddTail k c).card =
      ∑ l ∈ Finset.range (Nat.ceil (c * (k : ℝ))), Nat.choose k l := by
  rw [realLowerOddTail_eq_ceil, card_dyadicBlock_oddCount_lt]

/-- Exact upper-tail count at a real threshold, with the ceiling conversion
made explicit.  This is the tail used for the corrected `c_theta < 1/2` case. -/
theorem card_realUpperOddTail (k : ℕ) (c : ℝ) :
    (realUpperOddTail k c).card =
      ∑ l ∈ Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1), Nat.choose k l := by
  rw [realUpperOddTail_eq_ceil, card_dyadicBlock_le_oddCount]

/-- The exact normalized upper-tail mass in the uniform dyadic block. -/
theorem realUpperOddTail_fraction (k : ℕ) (c : ℝ) :
    ((realUpperOddTail k c).card : ℝ) / (2 ^ k : ℕ) =
      ((∑ l ∈ Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1),
        Nat.choose k l : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  rw [card_realUpperOddTail]
  norm_num

/-- The same exact count on the literal interval notation. -/
theorem card_Ico_two_pow_oddCount_eq (k j : ℕ) :
    ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
      (fun n => oddCount n k = j)).card = Nat.choose k j := by
  exact card_dyadicBlock_oddCount_eq k j

/-- The binomial-count formula is valid in particular for `j = 0` and `j = k`. -/
theorem card_dyadicBlock_oddCount_zero (k : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k = 0)).card = 1 := by
  simp [card_dyadicBlock_oddCount_eq]

theorem card_dyadicBlock_oddCount_self (k : ℕ) :
    ((dyadicBlock k).filter (fun n => oddCount n k = k)).card = 1 := by
  simp [card_dyadicBlock_oddCount_eq]

/-- Counts beyond the prefix length vanish by the same unrestricted formula. -/
theorem card_dyadicBlock_oddCount_eq_zero_of_lt {k j : ℕ} (h : k < j) :
    ((dyadicBlock k).filter (fun n => oddCount n k = j)).card = 0 := by
  rw [card_dyadicBlock_oddCount_eq, Nat.choose_eq_zero_of_lt h]


/-- Binary Shannon entropy in natural-logarithm units, with zero values outside
of the open unit interval exactly as requested by the specification. -/
noncomputable def binaryShannonEntropy (p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then -p * Real.log p - (1 - p) * Real.log (1 - p) else 0

/-- On the closed unit interval the requested definition is Mathlib's entropy. -/
lemma binaryShannonEntropy_eq_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryShannonEntropy p = Real.binEntropy p := by
  by_cases hp0' : p = 0
  · subst p
    simp [binaryShannonEntropy]
  by_cases hp1' : p = 1
  · subst p
    simp [binaryShannonEntropy]
  have hp : 0 < p ∧ p < 1 := ⟨lt_of_le_of_ne hp0 (Ne.symm hp0'),
    lt_of_le_of_ne hp1 hp1'⟩
  rw [binaryShannonEntropy, if_pos hp, Real.binEntropy]
  simp only [Real.log_inv]
  ring

lemma binaryShannonEntropy_nonneg (p : ℝ) : 0 ≤ binaryShannonEntropy p := by
  by_cases hp : 0 < p ∧ p < 1
  · rw [binaryShannonEntropy_eq_binEntropy hp.1.le hp.2.le]
    exact Real.binEntropy_nonneg hp.1.le hp.2.le
  · rw [binaryShannonEntropy, if_neg hp]

lemma binaryShannonEntropy_le_logTwo (p : ℝ) :
    binaryShannonEntropy p ≤ Real.log 2 := by
  by_cases hp : 0 < p ∧ p < 1
  · rw [binaryShannonEntropy_eq_binEntropy hp.1.le hp.2.le]
    exact Real.binEntropy_le_log_two
  · rw [binaryShannonEntropy, if_neg hp]
    exact (Real.log_pos (by norm_num)).le

@[simp] lemma binaryShannonEntropy_half :
    binaryShannonEntropy (1 / 2) = Real.log 2 := by
  rw [binaryShannonEntropy_eq_binEntropy (by norm_num) (by norm_num)]
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]

/-- The binomial coefficient estimate using the requested entropy definition. -/
lemma choose_le_exp_mul_binaryShannonEntropy {k j : ℕ} (hjk : j ≤ k) :
    (Nat.choose k j : ℝ) ≤
      Real.exp ((k : ℝ) * binaryShannonEntropy ((j : ℝ) / (k : ℝ))) := by
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hp0 : 0 ≤ (j : ℝ) / (k : ℝ) := by positivity
  have hp1 : (j : ℝ) / (k : ℝ) ≤ 1 := by
    by_cases hk : k = 0
    · subst k
      simp
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      rw [div_le_one₀ hkpos]
      exact_mod_cast hjk
  rw [binaryShannonEntropy_eq_binEntropy hp0 hp1]
  exact choose_le_exp_mul_binEntropy hjk

/-- The requested upper-tail bound in unnormalized form. -/
lemma sum_upperTail_le_binaryShannonEntropy {c : ℝ}
    (hc : (2 : ℝ)⁻¹ < c) (hc1 : c < 1) (k : ℕ) :
    (∑ j ∈ upperTail k c, (Nat.choose k j : ℝ)) ≤
      ((k : ℝ) + 1) * Real.exp ((k : ℝ) * binaryShannonEntropy c) := by
  rw [binaryShannonEntropy_eq_binEntropy (by linarith) (by linarith)]
  exact sum_upperTail_le hc.le hc1.le k

/-- The entropy gap attached to the requested entropy definition. -/
noncomputable def binaryEntropyGap (c : ℝ) : ℝ :=
  Real.log 2 - binaryShannonEntropy c

lemma binaryEntropyGap_pos {c : ℝ} (hc : c ≠ (2 : ℝ)⁻¹) :
    0 < binaryEntropyGap c := by
  by_cases hc0 : 0 ≤ c
  · by_cases hc1 : c ≤ 1
    · rw [binaryEntropyGap, binaryShannonEntropy_eq_binEntropy hc0 hc1]
      exact entropyGap_pos_of_ne_half hc
    · have hnot : ¬ (0 < c ∧ c < 1) := by push Not; intro h; linarith
      rw [binaryEntropyGap, binaryShannonEntropy, if_neg hnot]
      simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  · have hnot : ¬ (0 < c ∧ c < 1) := by push Not; intro h; linarith
    rw [binaryEntropyGap, binaryShannonEntropy, if_neg hnot]
    simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- The accelerated orbit, with time zero equal to its starting point. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] lemma acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

lemma acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n


/-- Number of odd values among `n, acceleratedStep n, …, acceleratedStep^[k-1] n`. -/
def oddCountRecursive (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCountRecursive n k + acceleratedStep^[k] n % 2

/-- Adding an even number does not change the first-step parity. -/
theorem T_two_mul_add (a x : ℕ) :
    acceleratedStep (2 * a + x) = 3 ^ (x % 2) * a + acceleratedStep x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h, pow_zero, one_mul]
    unfold acceleratedStep
    split_ifs <;> omega
  · rw [h, pow_one]
    unfold acceleratedStep
    split_ifs <;> omega

/-- Terras' affine formula for a residue class modulo `2^k`. -/
theorem T_iterate_affine (r m k : ℕ) :
    ∀ i, i ≤ k →
      acceleratedStep^[i] (r + 2 ^ k * m) =
        3 ^ oddCountRecursive r i * 2 ^ (k - i) * m + acceleratedStep^[i] r := by
  intro i
  induction i with
  | zero => intro _; simp [oddCountRecursive, add_comm]
  | succ i ih =>
    intro hi
    obtain ⟨d, hd⟩ : ∃ d, k - i = d + 1 := ⟨k - i - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      show k - (i + 1) = d by omega, hd, pow_succ,
      show 3 ^ oddCountRecursive r i * (2 ^ d * 2) * m =
        2 * (3 ^ oddCountRecursive r i * 2 ^ d * m) by ring,
      T_two_mul_add, oddCountRecursive, pow_add]
    ring

/-- The first `k` parities of `r + 2^k*m` agree with those of `r`. -/
theorem oddCountRecursive_add_two_pow_mul (r m k : ℕ) :
    ∀ i, i ≤ k → oddCountRecursive (r + 2 ^ k * m) i = oddCountRecursive r i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    obtain ⟨d, hd⟩ : ∃ d, k - i = d + 1 := ⟨k - i - 1, by omega⟩
    rw [oddCountRecursive, oddCountRecursive, ih (by omega), T_iterate_affine r m k i (by omega),
      hd, pow_succ,
      show 3 ^ oddCountRecursive r i * (2 ^ d * 2) * m =
        2 * (3 ^ oddCountRecursive r i * 2 ^ d * m) by ring]
    generalize 3 ^ oddCountRecursive r i * 2 ^ d * m = c
    omega

/-- Exact orbit upper bound, with `e = oddCountRecursive x i`. -/
theorem two_pow_mul_T_iterate_add_le (x : ℕ) :
    ∀ i, 2 ^ i * acceleratedStep^[i] x + 2 ^ i ≤
      3 ^ oddCountRecursive x i * (x + 2 ^ i)
  | 0 => by simp [oddCountRecursive]
  | i + 1 => by
    have ih := two_pow_mul_T_iterate_add_le x i
    rw [Function.iterate_succ_apply', oddCountRecursive, pow_succ 2 i, pow_add]
    generalize acceleratedStep^[i] x = y at ih ⊢
    generalize 2 ^ i = P at ih ⊢
    have hE : 1 ≤ 3 ^ oddCountRecursive x i := Nat.one_le_pow _ _ (by norm_num)
    generalize 3 ^ oddCountRecursive x i = E at ih hE ⊢
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · obtain ⟨z, rfl⟩ : ∃ z, y = 2 * z := ⟨y / 2, by omega⟩
      rw [show acceleratedStep (2 * z) = z by unfold acceleratedStep; split_ifs; omega, h, pow_zero, mul_one]
      nlinarith [Nat.mul_le_mul_right P hE]
    · obtain ⟨z, rfl⟩ : ∃ z, y = 2 * z + 1 := ⟨y / 2, by omega⟩
      rw [show acceleratedStep (2 * z + 1) = 3 * z + 2 by unfold acceleratedStep; split_ifs <;> omega,
        h, pow_one]
      nlinarith [Nat.zero_le (E * P)]

/-- On `[0,2^(k+1))`, `k` steps give `acceleratedStep^[k] n < 3^(e+1)`. -/
theorem T_iterate_lt_three_pow {n k : ℕ} (hn : n < 2 ^ (k + 1)) :
    acceleratedStep^[k] n < 3 ^ (oddCountRecursive n k + 1) := by
  have h4 := two_pow_mul_T_iterate_add_le n k
  have hP : 0 < 2 ^ k := by positivity
  have hE : 0 < 3 ^ oddCountRecursive n k := by positivity
  rw [pow_succ] at hn ⊢
  have h3 : 3 ^ oddCountRecursive n k * (n + 2 ^ k) <
      3 ^ oddCountRecursive n k * (3 * 2 ^ k) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hE
  have h : 2 ^ k * acceleratedStep^[k] n < 2 ^ k * (3 ^ oddCountRecursive n k * 3) := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left h

/-- Exact generating function of odd counts over a complete residue system. -/
theorem sum_pow_oddCountRecursive {R : Type*} [CommSemiring R] (t : R) :
    ∀ k, ∑ r ∈ Finset.range (2 ^ k), t ^ oddCountRecursive r k = (1 + t) ^ k
  | 0 => by simp [oddCountRecursive]
  | k + 1 => by
    rw [pow_succ 2 k, mul_two, Finset.sum_range_add, pow_succ,
      ← sum_pow_oddCountRecursive t k, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 := oddCountRecursive_add_two_pow_mul r 1 k k le_rfl
    have h2 := T_iterate_affine r 1 k k le_rfl
    simp only [Nat.sub_self, pow_zero, mul_one] at h2
    rw [mul_one] at h1
    rw [add_comm (2 ^ k) r, oddCountRecursive, oddCountRecursive, h1, h2]
    have h3 : 3 ^ oddCountRecursive r k % 2 = 1 := Nat.pow_mod 3 _ 2 ▸ by simp
    rcases Nat.mod_two_eq_zero_or_one (acceleratedStep^[k] r) with h | h
    · rw [h, show (3 ^ oddCountRecursive r k + acceleratedStep^[k] r) % 2 = 1 by omega]
      ring
    · rw [h, show (3 ^ oddCountRecursive r k + acceleratedStep^[k] r) % 2 = 0 by omega]
      ring

/-- Korec's exponent threshold, `log 3 / log 4`. -/
noncomputable def thetaKorec : ℝ := Real.log 3 / (2 * Real.log 2)

/-- The odd-step fraction actually occurring in the failed-descent estimate. -/
noncomputable def beta (θ : ℝ) : ℝ := θ * Real.log 2 / Real.log 3

/-- The auxiliary cutoff from the brief; it is below `1/2`, not above it. -/
noncomputable def cTheta (θ : ℝ) : ℝ := (1 - θ) * Real.log 2 / Real.log 3

lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

lemma thetaKorec_pos : 0 < thetaKorec := by
  exact div_pos log_three_pos (mul_pos (by norm_num) log_two_pos)

lemma thetaKorec_lt_one : thetaKorec < 1 := by
  rw [thetaKorec, div_lt_one (mul_pos (by norm_num) log_two_pos)]
  have h := Real.log_lt_log (show (0 : ℝ) < 3 by norm_num)
    (show (3 : ℝ) < 2 ^ 2 by norm_num)
  rw [Real.log_pow] at h
  norm_num at h ⊢
  linarith

lemma beta_gt_half {θ : ℝ} (hθ : thetaKorec < θ) : 1 / 2 < beta θ := by
  rw [thetaKorec, div_lt_iff₀ (mul_pos (by norm_num) log_two_pos)] at hθ
  rw [beta, lt_div_iff₀ log_three_pos]
  nlinarith

lemma theta_pos_of_korec_lt {θ : ℝ} (hθ : thetaKorec < θ) : 0 < θ :=
  thetaKorec_pos.trans hθ

/-- At the critical exponent the odd-step cutoff is exactly one half, so the
strict Chernoff gap used below is not available. -/
lemma beta_thetaKorec : beta thetaKorec = 1 / 2 := by
  unfold beta thetaKorec
  field_simp [ne_of_gt log_two_pos, ne_of_gt log_three_pos]

lemma cTheta_pos {θ : ℝ} (hθ : θ < 1) : 0 < cTheta θ := by
  exact div_pos (mul_pos (sub_pos.mpr hθ) log_two_pos) log_three_pos

/-- Explicitly preserves the corrected auxiliary cutoff `cTheta < 1/2`. -/
lemma cTheta_lt_half {θ : ℝ} (hθ : thetaKorec < θ) : cTheta θ < 1 / 2 := by
  rw [thetaKorec, div_lt_iff₀ (mul_pos (by norm_num) log_two_pos)] at hθ
  rw [cTheta, div_lt_iff₀ log_three_pos]
  have h23 : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  nlinarith

lemma cTheta_mem_Ioo {θ : ℝ} (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    cTheta θ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨cTheta_pos hθ1, cTheta_lt_half hθ⟩

/-- For `β > 1/2`, an explicit Chernoff tilt has `1+t < 2*t^β`. -/
theorem exists_tilt {b : ℝ} (hb : 1 / 2 < b) :
    ∃ t : ℝ, 1 < t ∧ 1 + t < 2 * t ^ b := by
  set a := min b (3 / 4)
  have ha1 : 1 / 2 < a := lt_min hb (by norm_num)
  have ha2 : a ≤ 3 / 4 := min_le_right _ _
  set s := (2 * a - 1) / (2 * (1 - a))
  have hs : 0 < s := div_pos (by linarith) (by linarith)
  have ha3 : (1 : ℝ) - a ≠ 0 := by linarith
  have hs' : (1 - a) * s = (2 * a - 1) / 2 := by
    simp only [s]
    field_simp
  have ht : 1 < 1 + s := by linarith
  refine ⟨1 + s, ht, ?_⟩
  have hB : (1 + s) ^ (1 - a) ≤ 1 + (1 - a) * s :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
  have hsplit : (1 + s) ^ a * (1 + s) ^ (1 - a) = 1 + s := by
    rw [← Real.rpow_add (by linarith), add_sub_cancel, Real.rpow_one]
  have hpos : 0 < (1 + s) ^ a := Real.rpow_pos_of_pos (by linarith) _
  have hbase : 1 + (1 + s) < 2 * (1 + s) ^ a := by
    have hD : 0 < 1 + (1 - a) * s := by nlinarith
    have hle : 1 + s ≤ (1 + s) ^ a * (1 + (1 - a) * s) := by
      calc
        1 + s = (1 + s) ^ a * (1 + s) ^ (1 - a) := hsplit.symm
        _ ≤ (1 + s) ^ a * (1 + (1 - a) * s) :=
          mul_le_mul_of_nonneg_left hB hpos.le
    have hlt : (1 + (1 + s)) * (1 + (1 - a) * s) < 2 * (1 + s) := by
      nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul_of_nonneg_right hcon hD.le]
  calc
    1 + (1 + s) < 2 * (1 + s) ^ a := hbase
    _ ≤ 2 * (1 + s) ^ b := by
      gcongr
      · exact ht.le
      · exact min_le_left _ _

/-- Bad residue prefixes: their last-step upper bound is too large to force
`n^θ` descent. -/
noncomputable def badRes (θ : ℝ) (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter fun r =>
    (2 : ℝ) ^ (θ * k) < 3 ^ (oddCountRecursive r k + 1)

/-- Chernoff's inequality for the bad residue prefixes. -/
theorem card_badRes_mul_le {θ t : ℝ} (ht : 1 ≤ t) (k : ℕ) :
    (badRes θ k).card * t ^ (beta θ * k) ≤ t * (1 + t) ^ k := by
  have hl3 : 0 < Real.log 3 := log_three_pos
  have key : ∀ r ∈ badRes θ k,
      t ^ (beta θ * k) ≤ t ^ (oddCountRecursive r k + 1) := by
    intro r hr
    rw [badRes, Finset.mem_filter] at hr
    have hlog := Real.log_lt_log (by positivity) hr.2
    rw [Real.log_rpow (by norm_num), Real.log_pow] at hlog
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le ht ?_
    rw [beta, div_mul_eq_mul_div, div_le_iff₀ hl3]
    push_cast at hlog ⊢
    linarith
  calc
    (badRes θ k).card * t ^ (beta θ * k) =
        ∑ _r ∈ badRes θ k, t ^ (beta θ * k) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ badRes θ k, t ^ (oddCountRecursive r k + 1) := Finset.sum_le_sum key
    _ ≤ ∑ r ∈ Finset.range (2 ^ k), t ^ (oddCountRecursive r k + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    _ = t * (1 + t) ^ k := by
      simp_rw [pow_succ]
      rw [← Finset.sum_mul, sum_pow_oddCountRecursive]
      ring

/-- A good residue forces descent at exactly time `k`. -/
theorem iterate_lt_rpow_of_good {θ : ℝ} (hθ : 0 ≤ θ) {k r : ℕ}
    (hr : r < 2 ^ k)
    (hgood : ¬ (2 : ℝ) ^ (θ * k) < 3 ^ (oddCountRecursive r k + 1)) :
    (acceleratedStep^[k] (2 ^ k + r) : ℝ) < ((2 ^ k + r : ℕ) : ℝ) ^ θ := by
  have h1 := oddCountRecursive_add_two_pow_mul r 1 k k le_rfl
  rw [mul_one, add_comm] at h1
  have h5 := T_iterate_lt_three_pow (n := 2 ^ k + r) (k := k) (by rw [pow_succ]; omega)
  rw [h1] at h5
  push Not at hgood
  calc
    (acceleratedStep^[k] (2 ^ k + r) : ℝ) < ((3 ^ (oddCountRecursive r k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h5
    _ = (3 : ℝ) ^ (oddCountRecursive r k + 1) := by push_cast; rfl
    _ ≤ 2 ^ (θ * k) := hgood
    _ = ((2 : ℝ) ^ k) ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ ((2 ^ k + r : ℕ) : ℝ) ^ θ :=
      Real.rpow_le_rpow (by positivity)
        (by push_cast; linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]) hθ

/-- Failure of the requested sublinear descent at every positive time at most `k`. -/
def NoSublinearDescent (θ : ℝ) (n k : ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 1 k, ¬ ((acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ)

/-- The exceptional integers in the dyadic box `[2^k,2^(k+1))`. -/
noncomputable def badBlock (θ : ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (NoSublinearDescent θ · k)

/-- The exceptional fraction, normalized by the exact box size `2^k`. -/
noncomputable def badBlockFraction (θ : ℝ) (k : ℕ) : ℝ :=
  (badBlock θ k).card / ((2 : ℝ) ^ k)

@[simp] lemma card_dyadicBox (k : ℕ) :
    (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
  rw [Nat.card_Ico, pow_succ]
  omega

lemma badBlockFraction_eq_card_div_card (θ : ℝ) (k : ℕ) :
    badBlockFraction θ k =
      (badBlock θ k).card / ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) := by
  rw [badBlockFraction, card_dyadicBox, Nat.cast_pow]
  norm_num

lemma badBlockFraction_nonneg (θ : ℝ) (k : ℕ) : 0 ≤ badBlockFraction θ k := by
  unfold badBlockFraction
  positivity

lemma badBlockFraction_le_one (θ : ℝ) (k : ℕ) : badBlockFraction θ k ≤ 1 := by
  classical
  have hc : (badBlock θ k).card ≤ 2 ^ k := by
    calc
      (badBlock θ k).card ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := by
        apply Finset.card_le_card
        exact Finset.filter_subset _ _
      _ = 2 ^ k := card_dyadicBox k
  have hcR : ((badBlock θ k).card : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast hc
  unfold badBlockFraction
  exact (div_le_one (by positivity)).2 hcR

/-- At `k = 0`, `Icc 1 0` is empty, so the unique integer `1` in the box is
bad and the exceptional fraction is exactly one. -/
@[simp] lemma badBlockFraction_zero (θ : ℝ) : badBlockFraction θ 0 = 1 := by
  classical
  simp [badBlockFraction, badBlock, NoSublinearDescent]

/-- A bad integer in a positive-length box has a bad residue prefix. -/
lemma mem_badRes_of_mem_badBlock {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ} (hk : 1 ≤ k)
    {n : ℕ} (hn : n ∈ badBlock θ k) : n - 2 ^ k ∈ badRes θ k := by
  classical
  simp only [badBlock, Finset.mem_filter, Finset.mem_Ico] at hn
  rcases hn with ⟨⟨hkn, hnk⟩, hbad⟩
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  rw [hpow] at hnk
  have hr : n - 2 ^ k < 2 ^ k := by omega
  have heq : 2 ^ k + (n - 2 ^ k) = n := Nat.add_sub_of_le hkn
  rw [badRes, Finset.mem_filter]
  refine ⟨Finset.mem_range.mpr hr, ?_⟩
  by_contra hgood
  have hdesc := iterate_lt_rpow_of_good hθ hr hgood
  rw [heq] at hdesc
  exact hbad k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) hdesc

lemma badBlock_subset_image {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ} (hk : 1 ≤ k) :
    badBlock θ k ⊆ (badRes θ k).image (fun r => 2 ^ k + r) := by
  classical
  intro n hn
  have hr := mem_badRes_of_mem_badBlock hθ hk hn
  simp only [badBlock, Finset.mem_filter, Finset.mem_Ico] at hn
  exact Finset.mem_image.mpr ⟨n - 2 ^ k, hr, Nat.add_sub_of_le hn.1.1⟩

lemma card_badBlock_le {θ : ℝ} (hθ : 0 ≤ θ) {k : ℕ} (hk : 1 ≤ k) :
    (badBlock θ k).card ≤ (badRes θ k).card := by
  classical
  exact (Finset.card_le_card (badBlock_subset_image hθ hk)).trans Finset.card_image_le

/-- The explicit Chernoff tilt selected from the strict threshold inequality. -/
noncomputable def tilt (θ : ℝ) (hθ : thetaKorec < θ) : ℝ :=
  Classical.choose (exists_tilt (beta_gt_half hθ))

lemma one_lt_tilt (θ : ℝ) (hθ : thetaKorec < θ) : 1 < tilt θ hθ :=
  (Classical.choose_spec (exists_tilt (beta_gt_half hθ))).1

lemma tilt_pos (θ : ℝ) (hθ : thetaKorec < θ) : 0 < tilt θ hθ :=
  zero_lt_one.trans (one_lt_tilt θ hθ)

lemma tilt_estimate (θ : ℝ) (hθ : thetaKorec < θ) :
    1 + tilt θ hθ < 2 * tilt θ hθ ^ beta θ :=
  (Classical.choose_spec (exists_tilt (beta_gt_half hθ))).2

/-- Base of the exponential decay of the residue fraction. -/
noncomputable def decayRatio (θ : ℝ) (hθ : thetaKorec < θ) : ℝ :=
  (1 + tilt θ hθ) / (2 * tilt θ hθ ^ beta θ)

lemma decayRatio_pos (θ : ℝ) (hθ : thetaKorec < θ) : 0 < decayRatio θ hθ := by
  unfold decayRatio
  have ht := tilt_pos θ hθ
  have hp := Real.rpow_pos_of_pos ht (beta θ)
  positivity

lemma decayRatio_lt_one (θ : ℝ) (hθ : thetaKorec < θ) : decayRatio θ hθ < 1 := by
  unfold decayRatio
  have hp := Real.rpow_pos_of_pos (tilt_pos θ hθ) (beta θ)
  exact (div_lt_one (mul_pos (by norm_num) hp)).2 (tilt_estimate θ hθ)

/-- A non-entropy Chernoff bound for the exceptional fraction in each box. -/
lemma badBlockFraction_le_tilt (θ : ℝ) (hθ : thetaKorec < θ)
    {k : ℕ} (hk : 1 ≤ k) :
    badBlockFraction θ k ≤ tilt θ hθ * decayRatio θ hθ ^ k := by
  let t := tilt θ hθ
  set q := (1 + t) / t ^ beta θ with hqdef
  have ht : 1 < t := one_lt_tilt θ hθ
  have htp : 0 < t ^ beta θ := Real.rpow_pos_of_pos (by linarith) _
  have hbad : ((badRes θ k).card : ℝ) ≤ t * q ^ k := by
    have h := card_badRes_mul_le (θ := θ) ht.le k
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast] at h
    have hpos : 0 < (t ^ beta θ) ^ k := pow_pos htp k
    calc
      ((badRes θ k).card : ℝ) ≤ t * (1 + t) ^ k / (t ^ beta θ) ^ k := by
        rw [le_div_iff₀ hpos]
        simpa [mul_comm] using h
      _ = t * q ^ k := by rw [hqdef, div_pow]; ring
  have hc : ((badBlock θ k).card : ℝ) ≤ (badRes θ k).card := by
    exact_mod_cast card_badBlock_le (theta_pos_of_korec_lt hθ).le hk
  calc
    badBlockFraction θ k ≤ t * q ^ k / (2 : ℝ) ^ k := by
      unfold badBlockFraction
      exact div_le_div_of_nonneg_right (hc.trans hbad) (by positivity)
    _ = t * decayRatio θ hθ ^ k := by
      have hdecay : decayRatio θ hθ = q / 2 := by
        rw [decayRatio, hqdef]
        ring
      rw [hdecay]
      calc
        t * q ^ k / (2 : ℝ) ^ k = t * (q ^ k / (2 : ℝ) ^ k) := by ring
        _ = t * (q / 2) ^ k :=
          congrArg (fun x : ℝ => t * x) (div_pow q 2 k).symm

/-- Unabsorbed exponential rate `-log q`, which is strictly positive. -/
noncomputable def chernoffDelta0 (θ : ℝ) (hθ : thetaKorec < θ) : ℝ :=
  -Real.log (decayRatio θ hθ)

lemma chernoffDelta0_pos (θ : ℝ) (hθ : thetaKorec < θ) :
    0 < chernoffDelta0 θ hθ := by
  exact neg_pos.mpr (Real.log_neg (decayRatio_pos θ hθ) (decayRatio_lt_one θ hθ))

/-- Explicit positive rate after absorbing the tilt constant. -/
noncomputable def korecDelta (θ : ℝ) (hθ : thetaKorec < θ) : ℝ :=
  min (chernoffDelta0 θ hθ) (Real.log 2 / tilt θ hθ)

/-- Explicit time scale at which the tilt constant is absorbed by `k+1`. -/
noncomputable def korecK0 (θ : ℝ) (hθ : thetaKorec < θ) : ℕ := Nat.ceil (tilt θ hθ)

lemma korecDelta_pos (θ : ℝ) (hθ : thetaKorec < θ) : 0 < korecDelta θ hθ := by
  exact lt_min (chernoffDelta0_pos θ hθ)
    (div_pos log_two_pos (tilt_pos θ hθ))

lemma tilt_le_korecK0 (θ : ℝ) (hθ : thetaKorec < θ) :
    tilt θ hθ ≤ (korecK0 θ hθ : ℝ) := by
  exact Nat.le_ceil _

lemma exp_neg_chernoffDelta0 (θ : ℝ) (hθ : thetaKorec < θ) (k : ℕ) :
    Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) = decayRatio θ hθ ^ k := by
  rw [chernoffDelta0, neg_neg, mul_comm, Real.exp_nat_mul,
    Real.exp_log (decayRatio_pos θ hθ)]

/-- **Quantitative sublinear Korec contraction on a dyadic box.**  The
exceptional fraction is at most `(k+1) * exp (-δ*k)` for every `k`, including
`k = 0`; `δ = korecDelta θ hθ` is explicit and strictly positive. -/
theorem badBlockFraction_le_exp (θ : ℝ) (hθ : thetaKorec < θ) (_hθ1 : θ < 1) (k : ℕ) :
    badBlockFraction θ k ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) := by
  have ht : 1 < tilt θ hθ := one_lt_tilt θ hθ
  have ht0 : 0 < tilt θ hθ := by linarith
  have hδ0 : 0 ≤ korecDelta θ hθ := (korecDelta_pos θ hθ).le
  by_cases hk0 : k = 0
  · subst k
    simp
  have hk : 1 ≤ k := by omega
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hsmall : (k : ℝ) < tilt θ hθ
  · refine (badBlockFraction_le_one θ k).trans ?_
    have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have hk2nat : 2 ≤ k + 1 := by omega
      exact_mod_cast hk2nat
    have hcoef : korecDelta θ hθ * (k : ℝ) ≤ Real.log 2 := by
      calc
        korecDelta θ hθ * (k : ℝ) ≤
            (Real.log 2 / tilt θ hθ) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hkR
        _ = (Real.log 2 * (k : ℝ)) / tilt θ hθ := by ring
        _ ≤ Real.log 2 := by
          apply (div_le_iff₀ ht0).2
          nlinarith [mul_le_mul_of_nonneg_left hsmall.le log_two_pos.le]
    have hexp : Real.exp (korecDelta θ hθ * (k : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
      calc
        Real.exp (korecDelta θ hθ * (k : ℝ)) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr hcoef
        _ = 2 := Real.exp_log (by norm_num)
        _ ≤ ((k + 1 : ℕ) : ℝ) := hk2
    calc
      (1 : ℝ) = Real.exp (-korecDelta θ hθ * (k : ℝ)) *
          Real.exp (korecDelta θ hθ * (k : ℝ)) := by
        rw [← Real.exp_add]
        simp
      _ ≤ Real.exp (-korecDelta θ hθ * (k : ℝ)) * ((k + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) := by ring
  · have htk1 : tilt θ hθ ≤ ((k + 1 : ℕ) : ℝ) := by
      have htk : tilt θ hθ ≤ (k : ℝ) := le_of_not_gt hsmall
      push_cast
      linarith
    have hexp : Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) ≤
        Real.exp (-korecDelta θ hθ * (k : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have hδle : korecDelta θ hθ ≤ chernoffDelta0 θ hθ := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_right hδle hkR]
    refine (badBlockFraction_le_tilt θ hθ hk).trans ?_
    calc
      tilt θ hθ * decayRatio θ hθ ^ k =
          tilt θ hθ * Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) := by
        rw [exp_neg_chernoffDelta0]
      _ ≤ tilt θ hθ * Real.exp (-korecDelta θ hθ * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp ht0.le
      _ ≤ ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right htk1 (Real.exp_nonneg _)

/-- After the explicit scale `korecK0`, the tilt constant is absorbed without
reducing the original Chernoff rate. -/
theorem badBlockFraction_le_chernoff_exp_of_k0_le (θ : ℝ) (hθ : thetaKorec < θ)
    (_hθ1 : θ < 1) {k : ℕ} (hk : korecK0 θ hθ ≤ k) :
    badBlockFraction θ k ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) := by
  have hk0pos : 0 < korecK0 θ hθ := Nat.ceil_pos.mpr (tilt_pos θ hθ)
  have hk1 : 1 ≤ k := by omega
  have htk : tilt θ hθ ≤ (k : ℝ) := by
    refine (tilt_le_korecK0 θ hθ).trans ?_
    exact_mod_cast hk
  have htk1 : tilt θ hθ ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  refine (badBlockFraction_le_tilt θ hθ hk1).trans ?_
  calc
    tilt θ hθ * decayRatio θ hθ ^ k =
        tilt θ hθ * Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) := by
      rw [exp_neg_chernoffDelta0]
    _ ≤ ((k + 1 : ℕ) : ℝ) * Real.exp (-chernoffDelta0 θ hθ * (k : ℝ)) :=
      mul_le_mul_of_nonneg_right htk1 (Real.exp_nonneg _)

/-- The same quantitative estimate in the brief's restricted range. -/
theorem korec_box_quantitative (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    (k : ℕ) :
    badBlockFraction θ k ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) :=
  badBlockFraction_le_exp θ hθ hθ1 k

/-- The dyadic-box statement with the actual box cardinality in the
denominator.  `badBlock` is definitionally the requested filter using times
precisely in `Icc 1 k`. -/
theorem korec_dyadic_exp (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) (k : ℕ) :
    ((badBlock θ k).card : ℝ) /
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)) := by
  rw [card_dyadicBox, Nat.cast_pow]
  norm_num
  simpa only [badBlockFraction, Nat.cast_add, Nat.cast_one, neg_mul] using
    badBlockFraction_le_exp θ hθ hθ1 k

/-- Named proposition form of the quantitative dyadic-box bound. -/
def BoxQuantBadDyadic (θ δ : ℝ) (k : ℕ) : Prop :=
  badBlockFraction θ k ≤
    ((k + 1 : ℕ) : ℝ) * Real.exp (-δ * (k : ℝ))

/-- Named proposition form of asymptotic disappearance of dyadic bad fractions. -/
def BoxAsBadDyadic (θ : ℝ) : Prop :=
  Tendsto (badBlockFraction θ) atTop (𝓝 0)

theorem boxQuantBadDyadic (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) (k : ℕ) :
    BoxQuantBadDyadic θ (korecDelta θ hθ) k :=
  badBlockFraction_le_exp θ hθ hθ1 k

lemma tendsto_korec_majorant (θ : ℝ) (hθ : thetaKorec < θ) :
    Tendsto (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ)))
      atTop (𝓝 0) := by
  let r := Real.exp (-korecDelta θ hθ)
  have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (korecDelta_pos θ hθ))
  have hnat : Tendsto (fun k : ℕ => (k : ℝ) * r ^ k) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have hpow : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hsum := hnat.add hpow
  have heq : (fun k : ℕ =>
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecDelta θ hθ * (k : ℝ))) =
      (fun k : ℕ => (k : ℝ) * r ^ k + r ^ k) := by
    funext k
    have he : Real.exp (-korecDelta θ hθ * (k : ℝ)) = r ^ k := by
      rw [mul_comm (-korecDelta θ hθ) (k : ℝ), Real.exp_nat_mul]
    rw [he]
    push_cast
    ring
  rw [heq]
  simpa using hsum

/-- The exceptional dyadic-box fractions tend to zero. -/
theorem tendsto_badBlockFraction (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    Tendsto (badBlockFraction θ) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_korec_majorant θ hθ)
    (Eventually.of_forall (badBlockFraction_nonneg θ))
    (Eventually.of_forall (badBlockFraction_le_exp θ hθ hθ1))

theorem boxAsBadDyadic (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    BoxAsBadDyadic θ :=
  tendsto_badBlockFraction θ hθ hθ1

/-- Numbers in a box having the requested descent at a time in `Icc 1 k`. -/
noncomputable def goodBlock (θ : ℝ) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun n => ¬ NoSublinearDescent θ n k)

noncomputable def goodBlockFraction (θ : ℝ) (k : ℕ) : ℝ :=
  (goodBlock θ k).card / ((2 : ℝ) ^ k)

lemma card_goodBlock_add_badBlock (θ : ℝ) (k : ℕ) :
    (goodBlock θ k).card + (badBlock θ k).card = 2 ^ k := by
  classical
  unfold goodBlock badBlock
  rw [Nat.add_comm]
  exact (Finset.card_filter_add_card_filter_not
    (s := Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    (fun n => NoSublinearDescent θ n k)).trans (card_dyadicBox k)

lemma goodBlockFraction_eq_one_sub (θ : ℝ) (k : ℕ) :
    goodBlockFraction θ k = 1 - badBlockFraction θ k := by
  have hc : ((goodBlock θ k).card : ℝ) + ((badBlock θ k).card : ℝ) =
      (2 : ℝ) ^ k := by
    exact_mod_cast card_goodBlock_add_badBlock θ k
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  unfold goodBlockFraction badBlockFraction
  field_simp
  linarith

/-- Membership in the good block is precisely the existential (“modal”)
descent statement, not a global Collatz assertion. -/
lemma mem_goodBlock_iff {θ : ℝ} {k n : ℕ} :
    n ∈ goodBlock θ k ↔
      n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)) ∧
        ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ := by
  classical
  simp only [goodBlock, Finset.mem_filter]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    unfold NoSublinearDescent at h
    push Not at h
    exact h
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    unfold NoSublinearDescent
    push Not
    exact h

/-- The complementary, positive-descent dyadic fractions tend to one. -/
theorem tendsto_goodBlockFraction (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    Tendsto (goodBlockFraction θ) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_badBlockFraction θ hθ hθ1)
  rw [sub_zero] at h
  exact h.congr (fun k => (goodBlockFraction_eq_one_sub θ k).symm)

/-- Expanded density-one corollary for the existential descent predicate. -/
theorem korec_dyadic_density_one (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    Tendsto (fun k : ℕ => ((goodBlock θ k).card : ℝ) /
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ)) atTop (𝓝 1) := by
  have heq : (fun k : ℕ => ((goodBlock θ k).card : ℝ) /
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ)) = goodBlockFraction θ := by
    funext k
    rw [card_dyadicBox, Nat.cast_pow]
    norm_num [goodBlockFraction]
  rw [heq]
  exact tendsto_goodBlockFraction θ hθ hθ1


/-- The real-valued odd indicator. -/
noncomputable def oddReal (n : ℕ) : ℝ := if n % 2 = 1 then 1 else 0

lemma acceleratedStep_cast_even {n : ℕ} (h : n % 2 = 0) :
    (acceleratedStep n : ℝ) = (n : ℝ) / 2 := by
  rw [acceleratedStep, if_pos h, Nat.cast_div_charZero (show 2 ∣ n by omega)]
  norm_num

lemma acceleratedStep_cast_odd {n : ℕ} (h : n % 2 = 1) :
    (acceleratedStep n : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
  have hne : ¬ n % 2 = 0 := by omega
  rw [acceleratedStep, if_neg hne,
    Nat.cast_div_charZero (show 2 ∣ 3 * n + 1 by omega)]
  push_cast
  ring

lemma log_acceleratedStep_even {n : ℕ} (hn : 1 ≤ n) (h : n % 2 = 0) :
    Real.log (acceleratedStep n : ℝ) - Real.log n = -Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [acceleratedStep_cast_even h, Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- One-step logarithmic estimate with a lower `rpow` bound on the input. -/
lemma log_acceleratedStep_sub_log_le_sublinear {θ : ℝ} {n x : ℕ} (hn : 2 ≤ n) (hx : 1 ≤ x)
    (hxbound : (n : ℝ) ^ θ ≤ (x : ℝ)) :
    Real.log (acceleratedStep x : ℝ) - Real.log x ≤
      oddReal x * Real.log 3 - Real.log 2 +
        oddReal x * Real.log (1 + 1 / (3 * (n : ℝ) ^ θ)) := by
  by_cases h : x % 2 = 0
  · have hodd : ¬ x % 2 = 1 := by omega
    rw [log_acceleratedStep_even hx h]
    simp [oddReal, hodd]
  · have hodd : x % 2 = 1 := by omega
    have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hfactorPos : (0 : ℝ) < 1 + 1 / (3 * (x : ℝ)) := by positivity
    have hfactor : (3 * (x : ℝ) + 1) / 2 =
        ((x : ℝ) * (3 / 2)) * (1 + 1 / (3 * (x : ℝ))) := by
      field_simp
    rw [acceleratedStep_cast_odd hodd, hfactor]
    rw [Real.log_mul (mul_ne_zero (ne_of_gt hxR) (by norm_num))
      (ne_of_gt hfactorPos)]
    rw [Real.log_mul (ne_of_gt hxR) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    have hθpos : (0 : ℝ) < (n : ℝ) ^ θ :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
    have hle : 1 + 1 / (3 * (x : ℝ)) ≤ 1 + 1 / (3 * (n : ℝ) ^ θ) := by
      gcongr
    have hlog := Real.log_le_log hfactorPos hle
    simp [oddReal, hodd]
    ring_nf at hlog ⊢
    linarith

/-- The requested sublinear logarithmic trajectory estimate. -/
theorem log_acceleratedOrbit_sub_log_le_sublinear {θ : ℝ} (hθ1 : θ ≤ 1)
    {n k : ℕ} (hn : 2 ≤ n)
    (hbad : ∀ m ∈ Finset.Icc 1 k, (n : ℝ) ^ θ ≤ (acceleratedOrbit n m : ℝ)) :
    Real.log (acceleratedOrbit n k : ℝ) - Real.log n ≤
      (oddCountRecursive n k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 +
        (oddCountRecursive n k : ℝ) * Real.log (1 + 1 / (3 * (n : ℝ) ^ θ)) := by
  induction k with
  | zero => simp [oddCountRecursive]
  | succ k ih =>
      have hbadK : ∀ m ∈ Finset.Icc 1 k,
          (n : ℝ) ^ θ ≤ (acceleratedOrbit n m : ℝ) := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        exact hbad m (Finset.mem_Icc.mpr
          ⟨hm'.1, hm'.2.trans (Nat.le_succ k)⟩)
      have hxbound : (n : ℝ) ^ θ ≤ (acceleratedOrbit n k : ℝ) := by
        by_cases hk : k = 0
        · subst k
          simp only [acceleratedOrbit_zero]
          exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ n by omega)) hθ1
        · have hk1 : 1 ≤ k := by omega
          exact hbad k (Finset.mem_Icc.mpr ⟨hk1, Nat.le_succ k⟩)
      have hx : 1 ≤ acceleratedOrbit n k := by
        have hpos : 0 < (n : ℝ) ^ θ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
        have hle : 0 < (acceleratedOrbit n k : ℝ) := hpos.trans_le hxbound
        exact_mod_cast (show 0 < acceleratedOrbit n k by exact_mod_cast hle)
      have hstep := log_acceleratedStep_sub_log_le_sublinear (θ := θ) hn hx hxbound
      have hbound := ih hbadK
      have hoddcast : oddReal (acceleratedOrbit n k) =
          ((acceleratedStep^[k] n % 2 : ℕ) : ℝ) := by
        by_cases h : (acceleratedStep^[k] n) % 2 = 1
        · simp [oddReal, acceleratedOrbit, h]
        · have h0 : (acceleratedStep^[k] n) % 2 = 0 := by omega
          simp [oddReal, acceleratedOrbit, h0]
      rw [hoddcast] at hstep
      rw [acceleratedOrbit_succ]
      simp only [oddCountRecursive, Nat.cast_add]
      ring_nf at hstep hbound ⊢
      linarith



/-- The recursive odd count used by the orbit estimates agrees with the Boolean
sum used by the parity-prefix counting component. -/
lemma oddCountRecursive_eq_oddCount (n k : ℕ) :
    oddCountRecursive n k = oddCount n k := by
  induction k with
  | zero => simp [oddCountRecursive, oddCount]
  | succ k ih =>
      rw [oddCountRecursive, oddCount_succ, ih]
      rcases Nat.mod_two_eq_zero_or_one (acceleratedStep^[k] n) with h | h <;>
        simp [oddBit, h]

/-- `1 - beta(theta)` is positive in the exponent range considered by Korec. -/
lemma beta_lt_one {θ : ℝ} (hθ1 : θ < 1) : beta θ < 1 := by
  have hlog : Real.log 2 < Real.log 3 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have hpos : 0 < Real.log 2 := log_two_pos
  rw [beta, div_lt_one log_three_pos]
  nlinarith [mul_lt_mul_of_pos_right hθ1 hpos]

/-- Entropic threshold halfway between `1/2` and the failed-descent threshold. -/
noncomputable def korecEntropyC (θ : ℝ) : ℝ := (1 / 2 + beta θ) / 2

/-- Positive entropy gap at `korecEntropyC`. -/
noncomputable def korecEntropyGap (θ : ℝ) : ℝ :=
  entropyGap (korecEntropyC θ)

/-- Explicit scale after which the additive `+1` in the finite orbit estimate is
absorbed by the gap between `korecEntropyC` and `beta`. -/
noncomputable def korecEntropyK0 (θ : ℝ) (_hθ : thetaKorec < θ) : ℕ :=
  Nat.ceil ((beta θ - korecEntropyC θ)⁻¹)

lemma half_lt_korecEntropyC {θ : ℝ} (hθ : thetaKorec < θ) :
    (2 : ℝ)⁻¹ < korecEntropyC θ := by
  have h := beta_gt_half hθ
  unfold korecEntropyC
  linarith

lemma korecEntropyC_lt_beta {θ : ℝ} (hθ : thetaKorec < θ) :
    korecEntropyC θ < beta θ := by
  have h := beta_gt_half hθ
  unfold korecEntropyC
  linarith

lemma korecEntropyC_lt_one {θ : ℝ} (hθ1 : θ < 1) : korecEntropyC θ < 1 := by
  have h := beta_lt_one hθ1
  have h0 : (2 : ℝ)⁻¹ < 1 := by norm_num
  unfold korecEntropyC
  linarith

lemma korecEntropyGap_pos (θ : ℝ) (hθ : thetaKorec < θ) :
    0 < korecEntropyGap θ := by
  apply entropyGap_pos_of_ne_half
  exact ne_of_gt (half_lt_korecEntropyC hθ)

lemma korecEntropyK0_pos (θ : ℝ) (hθ : thetaKorec < θ) :
    0 < korecEntropyK0 θ hθ := by
  apply Nat.ceil_pos.mpr
  exact inv_pos.mpr (sub_pos.mpr (korecEntropyC_lt_beta hθ))

lemma one_div_le_beta_sub_korecEntropyC (θ : ℝ) (hθ : thetaKorec < θ)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    1 / (k : ℝ) ≤ beta θ - korecEntropyC θ := by
  have hkpos : 0 < k := (korecEntropyK0_pos θ hθ).trans_le hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hbase : (beta θ - korecEntropyC θ)⁻¹ ≤ (k : ℝ) := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hpos : 0 < beta θ - korecEntropyC θ := sub_pos.mpr (korecEntropyC_lt_beta hθ)
  have hmul := mul_le_mul_of_nonneg_left hbase hpos.le
  rw [mul_inv_cancel₀ (ne_of_gt hpos)] at hmul
  exact (div_le_iff₀ hkR).2 (by nlinarith)

/-- A bad residue has odd count strictly above the entropic threshold. -/
lemma korecEntropyC_mul_lt_oddCountRecursive {θ : ℝ} (hθ : thetaKorec < θ)
    {k r : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) (hr : r ∈ badRes θ k) :
    korecEntropyC θ * (k : ℝ) < (oddCountRecursive r k : ℝ) := by
  have hkpos : 0 < k := (korecEntropyK0_pos θ hθ).trans_le hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hrcond := (Finset.mem_filter.mp hr).2
  have hlog := Real.log_lt_log (by positivity) hrcond
  rw [Real.log_rpow (by norm_num), Real.log_pow] at hlog
  have hbeta : beta θ * (k : ℝ) < (oddCountRecursive r k : ℝ) + 1 := by
    rw [beta, div_mul_eq_mul_div, div_lt_iff₀ log_three_pos]
    push_cast at hlog ⊢
    nlinarith
  have hsmall := one_div_le_beta_sub_korecEntropyC θ hθ hk
  have hmul := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg k)
  have hdiff : 1 ≤ (beta θ - korecEntropyC θ) * (k : ℝ) := by
    have hone : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp
    nlinarith
  nlinarith

/-- The bad block is dominated by the exact upper odd-count tail. -/
lemma card_badBlock_le_realUpperOddTail (θ : ℝ) (hθ : thetaKorec < θ)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    (badBlock θ k).card ≤ (realUpperOddTail k (korecEntropyC θ)).card := by
  classical
  have hkpos : 0 < k := (korecEntropyK0_pos θ hθ).trans_le hk
  have hk1 : 1 ≤ k := hkpos
  have hsub : (badRes θ k).image (fun r => 2 ^ k + r) ⊆
      realUpperOddTail k (korecEntropyC θ) := by
    intro n hn
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn
    have hrcond := korecEntropyC_mul_lt_oddCountRecursive hθ hk hr
    rw [realUpperOddTail, Finset.mem_filter]
    constructor
    · rw [dyadicBlock_eq_image]
      exact Finset.mem_image.mpr ⟨r, (Finset.mem_filter.mp hr).1, rfl⟩
    · rw [oddCount_add_two_pow, ← oddCountRecursive_eq_oddCount]
      exact hrcond.le
  calc
    (badBlock θ k).card ≤ ((badRes θ k).image (fun r => 2 ^ k + r)).card :=
      Finset.card_le_card (badBlock_subset_image (theta_pos_of_korec_lt hθ).le hk1)
    _ ≤ (realUpperOddTail k (korecEntropyC θ)).card := Finset.card_le_card hsub

/-- Convert the exact ceiling-indexed tail to the entropy component's real tail. -/
lemma sum_realUpperOddTail_eq_upperTail (k : ℕ) (c : ℝ) :
    (∑ l ∈ Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1),
      (Nat.choose k l : ℝ)) = ∑ j ∈ upperTail k c, (Nat.choose k j : ℝ) := by
  have hset : Finset.Ico (Nat.ceil (c * (k : ℝ))) (k + 1) = upperTail k c := by
    ext j
    simp [upperTail, Nat.ceil_le, and_comm]
  rw [hset]

/-- **Exponential Korec estimate with the explicit entropy gap.** -/
theorem badBlockFraction_le_entropyGap_exp (θ : ℝ) (hθ : thetaKorec < θ)
    (hθ1 : θ < 1) {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    badBlockFraction θ k ≤
      ((k + 1 : ℕ) : ℝ) * Real.exp (-korecEntropyGap θ * (k : ℝ)) := by
  have hcard := card_badBlock_le_realUpperOddTail θ hθ hk
  have hfrac : badBlockFraction θ k ≤
      ((realUpperOddTail k (korecEntropyC θ)).card : ℝ) / (2 : ℝ) ^ k := by
    unfold badBlockFraction
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  calc
    badBlockFraction θ k ≤
        ((realUpperOddTail k (korecEntropyC θ)).card : ℝ) / (2 : ℝ) ^ k := hfrac
    _ = (∑ j ∈ upperTail k (korecEntropyC θ), (Nat.choose k j : ℝ)) /
        (2 : ℝ) ^ k := by
      rw [card_realUpperOddTail]
      push_cast
      rw [sum_realUpperOddTail_eq_upperTail]
    _ ≤ ((k : ℝ) + 1) * Real.exp (-(k : ℝ) * entropyGap (korecEntropyC θ)) :=
      normalized_upperTail_le (half_lt_korecEntropyC hθ).le
        (korecEntropyC_lt_one hθ1).le k
    _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-korecEntropyGap θ * (k : ℝ)) := by
      simp only [korecEntropyGap, Nat.cast_add, Nat.cast_one]
      congr 2
      ring

/-- The gap used by the entropy-tail proof agrees with the requested
`binaryShannonEntropy` gap on the relevant interval. -/
lemma korecEntropyGap_eq_binaryEntropyGap {θ : ℝ}
    (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    korecEntropyGap θ = binaryEntropyGap (korecEntropyC θ) := by
  unfold korecEntropyGap binaryEntropyGap entropyGap
  rw [binaryShannonEntropy_eq_binEntropy
    (by have := half_lt_korecEntropyC hθ; positivity)
    (korecEntropyC_lt_one hθ1).le]

/-- The same estimate with the literal `binaryShannonEntropy` gap. -/
theorem badBlockFraction_le_requestedEntropyGap_exp
    (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    badBlockFraction θ k ≤ ((k + 1 : ℕ) : ℝ) *
      Real.exp (-binaryEntropyGap (korecEntropyC θ) * (k : ℝ)) := by
  rw [← korecEntropyGap_eq_binaryEntropyGap hθ hθ1]
  exact badBlockFraction_le_entropyGap_exp θ hθ hθ1 hk

/-- Literal dyadic-box denominator with the requested entropy gap. -/
theorem korec_dyadic_entropy_exp (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    {k : ℕ} (hk : korecEntropyK0 θ hθ ≤ k) :
    ((badBlock θ k).card : ℝ) /
      ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) *
        Real.exp (-binaryEntropyGap (korecEntropyC θ) * (k : ℝ)) := by
  rw [card_dyadicBox, Nat.cast_pow]
  norm_num
  simpa only [badBlockFraction, Nat.cast_add, Nat.cast_one, neg_mul] using
    badBlockFraction_le_requestedEntropyGap_exp θ hθ hθ1 hk

/-- The brief's existential `k₀`, `δ` package, with `δ` an actual entropy gap. -/
theorem exists_korecEntropyDecay (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    ∃ k₀ : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ k ≥ k₀,
      badBlockFraction θ k ≤
        ((k + 1 : ℕ) : ℝ) * Real.exp (-δ * (k : ℝ)) := by
  refine ⟨korecEntropyK0 θ hθ, binaryEntropyGap (korecEntropyC θ), ?_, ?_⟩
  · rw [← korecEntropyGap_eq_binaryEntropyGap hθ hθ1]
    exact korecEntropyGap_pos θ hθ
  · exact fun k hk => badBlockFraction_le_requestedEntropyGap_exp θ hθ hθ1 hk

/-- Quantitative dyadic box: at least proportion `p` of the block satisfies `P`. -/
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop := by
  classical
  exact p ≤ ((dyadicBlock k).filter P).card / (2 ^ k : ℝ)

/-- Asymptotic dyadic necessity for a fixed predicate, exactly as requested. -/
def BoxAsDyadic (P : ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p P

/-- Family version needed for predicates whose time interval depends on `k`. -/
def BoxAsDyadicFamily (P : ℕ → ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p (P k)

lemma goodBlock_eq_filter (θ : ℝ) (k : ℕ) :
    goodBlock θ k = (dyadicBlock k).filter
      (fun n => ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  classical
  ext n
  simp only [dyadicBlock, Finset.mem_filter, mem_goodBlock_iff]

/-- Direct modal corollary of density one for the finite-horizon good blocks. -/
theorem exists_boxQuantDyadic_korec (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1)
    {p : ℝ} (hp : p < 1) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p
      (fun n => ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  have hev : ∀ᶠ k : ℕ in atTop, p < goodBlockFraction θ k :=
    (tendsto_goodBlockFraction θ hθ hθ1).eventually (Ioi_mem_nhds hp)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hev
  refine ⟨k₀, fun k hk => ?_⟩
  have h := hk₀ k hk
  rw [BoxQuantDyadic, ← goodBlock_eq_filter]
  exact h.le

/-- Asymptotic necessity for the literal finite-horizon family. -/
theorem boxAsDyadicFamily_korec (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    BoxAsDyadicFamily (fun k n =>
      ∃ m ∈ Finset.Icc 1 k, (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  intro p hp
  exact exists_boxQuantDyadic_korec θ hθ hθ1 hp

/-- Asymptotic necessity for the fixed positive-time sublinear descent predicate.
Both restrictions are essential: `θ < 1` excludes the trivial superlinear regime,
and `0 < m` prevents the time-zero witness from trivializing the conclusion. -/
theorem boxAsDyadic_korec (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    BoxAsDyadic (fun n => ∃ m : ℕ, 0 < m ∧
      (acceleratedStep^[m] n : ℝ) < (n : ℝ) ^ θ) := by
  intro p hp
  obtain ⟨k₀, hk₀⟩ := exists_boxQuantDyadic_korec θ hθ hθ1 hp
  refine ⟨k₀, fun k hk => ?_⟩
  have h := hk₀ k hk
  rw [BoxQuantDyadic] at h ⊢
  apply h.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card (by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨m, hm, hdesc⟩ := hn.2
    exact ⟨m, (Finset.mem_Icc.mp hm).1, hdesc⟩))


end CollatzSublinearEntropy

-- Mechanical dependency audit of every public named theorem/lemma.
#print axioms CollatzSublinearEntropy.entropyGap_pos_of_ne_half
#print axioms CollatzSublinearEntropy.entropyGap_pos_of_lt_half
#print axioms CollatzSublinearEntropy.binEntropy_le_of_le_of_le_half
#print axioms CollatzSublinearEntropy.binEntropy_le_of_ge_of_half_le
#print axioms CollatzSublinearEntropy.choose_mul_pow_mul_one_sub_pow_le_one
#print axioms CollatzSublinearEntropy.choose_le_exp_mul_binEntropy
#print axioms CollatzSublinearEntropy.choose_le_exp_lower
#print axioms CollatzSublinearEntropy.choose_le_exp_upper
#print axioms CollatzSublinearEntropy.mem_lowerTail
#print axioms CollatzSublinearEntropy.mem_upperTail
#print axioms CollatzSublinearEntropy.lowerTail_card_le
#print axioms CollatzSublinearEntropy.upperTail_card_le
#print axioms CollatzSublinearEntropy.sum_lowerTail_le
#print axioms CollatzSublinearEntropy.sum_upperTail_le
#print axioms CollatzSublinearEntropy.two_pow_eq_exp_mul_log_two
#print axioms CollatzSublinearEntropy.normalized_lowerTail_le
#print axioms CollatzSublinearEntropy.normalized_upperTail_le
#print axioms CollatzSublinearEntropy.tendsto_succ_mul_exp_neg_mul
#print axioms CollatzSublinearEntropy.tendsto_normalized_lowerTail
#print axioms CollatzSublinearEntropy.tendsto_normalized_upperTail
#print axioms CollatzSublinearEntropy.sum_choose_upperHalf_odd
#print axioms CollatzSublinearEntropy.upperTail_half_odd
#print axioms CollatzSublinearEntropy.normalized_upperTail_half_odd
#print axioms CollatzSublinearEntropy.half_le_normalized_upperTail_of_lt_half
#print axioms CollatzSublinearEntropy.exists_normalized_upperTail_exp_violation
#print axioms CollatzSublinearEntropy.not_normalized_upperTail_exp_bound_of_lt_half
#print axioms CollatzSublinearEntropy.oddCount_zero
#print axioms CollatzSublinearEntropy.oddCount_succ
#print axioms CollatzSublinearEntropy.oddBit_eq_decide
#print axioms CollatzSublinearEntropy.parityPrefix_zero
#print axioms CollatzSublinearEntropy.parityPrefix_apply_zero
#print axioms CollatzSublinearEntropy.parityPrefix_apply_succ
#print axioms CollatzSublinearEntropy.parityPrefix_succ
#print axioms CollatzSublinearEntropy.acceleratedStep_modEq_of_modEq_two_mul
#print axioms CollatzSublinearEntropy.modEq_two_pow_succ_of_acceleratedStep_modEq
#print axioms CollatzSublinearEntropy.parityPrefix_mod
#print axioms CollatzSublinearEntropy.parityPrefix_eq_of_modEq
#print axioms CollatzSublinearEntropy.parityPrefix_fin_injective
#print axioms CollatzSublinearEntropy.parityPrefix_eq_iff_modEq
#print axioms CollatzSublinearEntropy.parityPrefix_fin_bijective
#print axioms CollatzSublinearEntropy.parityPrefixFinEquiv_apply
#print axioms CollatzSublinearEntropy.exists_unique_parityPrefix
#print axioms CollatzSublinearEntropy.zmodPrefix_natCast
#print axioms CollatzSublinearEntropy.zmodPrefix_injective
#print axioms CollatzSublinearEntropy.zmodPrefix_bijective
#print axioms CollatzSublinearEntropy.parityPrefixZModEquiv_apply
#print axioms CollatzSublinearEntropy.zmodPrefix_eq_iff
#print axioms CollatzSublinearEntropy.prefix_eq_of_support_eq
#print axioms CollatzSublinearEntropy.oddCount_eq_card_prefixSupport
#print axioms CollatzSublinearEntropy.card_range_oddCount_eq
#print axioms CollatzSublinearEntropy.parityPrefix_add_two_pow
#print axioms CollatzSublinearEntropy.oddCount_add_two_pow
#print axioms CollatzSublinearEntropy.dyadicBlock_eq_image
#print axioms CollatzSublinearEntropy.card_dyadicBlock
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_eq
#print axioms CollatzSublinearEntropy.card_zmod_oddCount_eq
#print axioms CollatzSublinearEntropy.oddCount_le_length
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_lt
#print axioms CollatzSublinearEntropy.card_dyadicBlock_le_oddCount
#print axioms CollatzSublinearEntropy.realLowerOddTail_eq_ceil
#print axioms CollatzSublinearEntropy.realUpperOddTail_eq_ceil
#print axioms CollatzSublinearEntropy.card_realLowerOddTail
#print axioms CollatzSublinearEntropy.card_realUpperOddTail
#print axioms CollatzSublinearEntropy.realUpperOddTail_fraction
#print axioms CollatzSublinearEntropy.card_Ico_two_pow_oddCount_eq
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_zero
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_self
#print axioms CollatzSublinearEntropy.card_dyadicBlock_oddCount_eq_zero_of_lt
#print axioms CollatzSublinearEntropy.binaryShannonEntropy_eq_binEntropy
#print axioms CollatzSublinearEntropy.binaryShannonEntropy_nonneg
#print axioms CollatzSublinearEntropy.binaryShannonEntropy_le_logTwo
#print axioms CollatzSublinearEntropy.binaryShannonEntropy_half
#print axioms CollatzSublinearEntropy.choose_le_exp_mul_binaryShannonEntropy
#print axioms CollatzSublinearEntropy.sum_upperTail_le_binaryShannonEntropy
#print axioms CollatzSublinearEntropy.binaryEntropyGap_pos
#print axioms CollatzSublinearEntropy.acceleratedOrbit_zero
#print axioms CollatzSublinearEntropy.acceleratedOrbit_succ
#print axioms CollatzSublinearEntropy.T_two_mul_add
#print axioms CollatzSublinearEntropy.T_iterate_affine
#print axioms CollatzSublinearEntropy.oddCountRecursive_add_two_pow_mul
#print axioms CollatzSublinearEntropy.two_pow_mul_T_iterate_add_le
#print axioms CollatzSublinearEntropy.T_iterate_lt_three_pow
#print axioms CollatzSublinearEntropy.sum_pow_oddCountRecursive
#print axioms CollatzSublinearEntropy.log_two_pos
#print axioms CollatzSublinearEntropy.log_three_pos
#print axioms CollatzSublinearEntropy.thetaKorec_pos
#print axioms CollatzSublinearEntropy.thetaKorec_lt_one
#print axioms CollatzSublinearEntropy.beta_gt_half
#print axioms CollatzSublinearEntropy.theta_pos_of_korec_lt
#print axioms CollatzSublinearEntropy.beta_thetaKorec
#print axioms CollatzSublinearEntropy.cTheta_pos
#print axioms CollatzSublinearEntropy.cTheta_lt_half
#print axioms CollatzSublinearEntropy.cTheta_mem_Ioo
#print axioms CollatzSublinearEntropy.exists_tilt
#print axioms CollatzSublinearEntropy.card_badRes_mul_le
#print axioms CollatzSublinearEntropy.iterate_lt_rpow_of_good
#print axioms CollatzSublinearEntropy.card_dyadicBox
#print axioms CollatzSublinearEntropy.badBlockFraction_eq_card_div_card
#print axioms CollatzSublinearEntropy.badBlockFraction_nonneg
#print axioms CollatzSublinearEntropy.badBlockFraction_le_one
#print axioms CollatzSublinearEntropy.badBlockFraction_zero
#print axioms CollatzSublinearEntropy.mem_badRes_of_mem_badBlock
#print axioms CollatzSublinearEntropy.badBlock_subset_image
#print axioms CollatzSublinearEntropy.card_badBlock_le
#print axioms CollatzSublinearEntropy.one_lt_tilt
#print axioms CollatzSublinearEntropy.tilt_pos
#print axioms CollatzSublinearEntropy.tilt_estimate
#print axioms CollatzSublinearEntropy.decayRatio_pos
#print axioms CollatzSublinearEntropy.decayRatio_lt_one
#print axioms CollatzSublinearEntropy.badBlockFraction_le_tilt
#print axioms CollatzSublinearEntropy.chernoffDelta0_pos
#print axioms CollatzSublinearEntropy.korecDelta_pos
#print axioms CollatzSublinearEntropy.tilt_le_korecK0
#print axioms CollatzSublinearEntropy.exp_neg_chernoffDelta0
#print axioms CollatzSublinearEntropy.badBlockFraction_le_exp
#print axioms CollatzSublinearEntropy.badBlockFraction_le_chernoff_exp_of_k0_le
#print axioms CollatzSublinearEntropy.korec_box_quantitative
#print axioms CollatzSublinearEntropy.korec_dyadic_exp
#print axioms CollatzSublinearEntropy.boxQuantBadDyadic
#print axioms CollatzSublinearEntropy.tendsto_korec_majorant
#print axioms CollatzSublinearEntropy.tendsto_badBlockFraction
#print axioms CollatzSublinearEntropy.boxAsBadDyadic
#print axioms CollatzSublinearEntropy.card_goodBlock_add_badBlock
#print axioms CollatzSublinearEntropy.goodBlockFraction_eq_one_sub
#print axioms CollatzSublinearEntropy.mem_goodBlock_iff
#print axioms CollatzSublinearEntropy.tendsto_goodBlockFraction
#print axioms CollatzSublinearEntropy.korec_dyadic_density_one
#print axioms CollatzSublinearEntropy.acceleratedStep_cast_even
#print axioms CollatzSublinearEntropy.acceleratedStep_cast_odd
#print axioms CollatzSublinearEntropy.log_acceleratedStep_even
#print axioms CollatzSublinearEntropy.log_acceleratedStep_sub_log_le_sublinear
#print axioms CollatzSublinearEntropy.log_acceleratedOrbit_sub_log_le_sublinear
#print axioms CollatzSublinearEntropy.oddCountRecursive_eq_oddCount
#print axioms CollatzSublinearEntropy.beta_lt_one
#print axioms CollatzSublinearEntropy.half_lt_korecEntropyC
#print axioms CollatzSublinearEntropy.korecEntropyC_lt_beta
#print axioms CollatzSublinearEntropy.korecEntropyC_lt_one
#print axioms CollatzSublinearEntropy.korecEntropyGap_pos
#print axioms CollatzSublinearEntropy.korecEntropyK0_pos
#print axioms CollatzSublinearEntropy.one_div_le_beta_sub_korecEntropyC
#print axioms CollatzSublinearEntropy.korecEntropyC_mul_lt_oddCountRecursive
#print axioms CollatzSublinearEntropy.card_badBlock_le_realUpperOddTail
#print axioms CollatzSublinearEntropy.sum_realUpperOddTail_eq_upperTail
#print axioms CollatzSublinearEntropy.badBlockFraction_le_entropyGap_exp
#print axioms CollatzSublinearEntropy.korecEntropyGap_eq_binaryEntropyGap
#print axioms CollatzSublinearEntropy.badBlockFraction_le_requestedEntropyGap_exp
#print axioms CollatzSublinearEntropy.korec_dyadic_entropy_exp
#print axioms CollatzSublinearEntropy.exists_korecEntropyDecay
#print axioms CollatzSublinearEntropy.goodBlock_eq_filter
#print axioms CollatzSublinearEntropy.exists_boxQuantDyadic_korec
#print axioms CollatzSublinearEntropy.boxAsDyadicFamily_korec
#print axioms CollatzSublinearEntropy.boxAsDyadic_korec
#print axioms CollatzSublinearEntropy.tilt
#print axioms CollatzSublinearEntropy.korecDelta
#print axioms CollatzSublinearEntropy.korecK0
#print axioms CollatzSublinearEntropy.korecEntropyK0
