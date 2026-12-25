import Mathlib

set_option warningAsError true
set_option autoImplicit false

namespace CollatzWeightedTransfer

open scoped BigOperators
open Filter Topology

/-- A witness for the least-growth search. -/
theorem growthWitness (k : ℕ) : ∃ s : ℕ, 2 ^ k ≤ 3 ^ s :=
  ⟨k, Nat.pow_le_pow_left (by norm_num) k⟩

/-- The computable least number of odd steps that can witness growth over `k` bits. -/
def minOddsForGrowth (k : ℕ) : ℕ :=
  Nat.find (growthWitness k)

@[simp] theorem minOddsForGrowth_spec (k : ℕ) :
    2 ^ k ≤ 3 ^ minOddsForGrowth k :=
  Nat.find_spec (growthWitness k)

theorem minOddsForGrowth_le {k s : ℕ} (h : 2 ^ k ≤ 3 ^ s) :
    minOddsForGrowth k ≤ s :=
  Nat.find_min' (growthWitness k) h

theorem minOddsForGrowth_le_k (k : ℕ) : minOddsForGrowth k ≤ k :=
  minOddsForGrowth_le (Nat.pow_le_pow_left (by norm_num) k)

theorem growth_iff_minOdds_le (k j : ℕ) :
    2 ^ k ≤ 3 ^ j ↔ minOddsForGrowth k ≤ j := by
  constructor
  · exact minOddsForGrowth_le
  · intro h
    exact (minOddsForGrowth_spec k).trans (Nat.pow_le_pow_right (by norm_num) h)

@[simp] theorem minOddsForGrowth_zero : minOddsForGrowth 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply minOddsForGrowth_le
  norm_num

/-- A one-step certificate that the least growth exponent is exactly `s + 1`. -/
theorem minOddsForGrowth_eq_succ {k s : ℕ}
    (hlo : 3 ^ s < 2 ^ k) (hhi : 2 ^ k ≤ 3 ^ (s + 1)) :
    minOddsForGrowth k = s + 1 := by
  unfold minOddsForGrowth
  apply (Nat.find_eq_iff (growthWitness k)).2
  refine ⟨hhi, ?_⟩
  intro t ht
  have hts : t ≤ s := by omega
  have hpow : 3 ^ t ≤ 3 ^ s := Nat.pow_le_pow_right (by norm_num) hts
  exact not_le_of_gt (lt_of_le_of_lt hpow hlo)

theorem minOddsForGrowth_one : minOddsForGrowth 1 = 1 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_two : minOddsForGrowth 2 = 2 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_three : minOddsForGrowth 3 = 2 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_four : minOddsForGrowth 4 = 3 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_five : minOddsForGrowth 5 = 4 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

theorem minOddsForGrowth_six : minOddsForGrowth 6 = 4 :=
  minOddsForGrowth_eq_succ (by norm_num) (by norm_num)

/-- The elementary rational-exponent comparison `5/8 < log 2 / log 3`.

For positive `k`, minimality upgrades `3^5 < 2^8` to `5*k+1 ≤ 8*S`.
The `+1` and the positive-`k` hypothesis are both necessary. -/
theorem minOddsForGrowth_linear_lower {k : ℕ} (hk : 0 < k) :
    5 * k + 1 ≤ 8 * minOddsForGrowth k := by
  by_contra hbound
  have hSk : 8 * minOddsForGrowth k ≤ 5 * k := by omega
  have h₁ : 3 ^ (8 * minOddsForGrowth k) ≤ 3 ^ (5 * k) :=
    Nat.pow_le_pow_right (by norm_num) hSk
  have h₂ : 3 ^ (5 * k) < 2 ^ (8 * k) := by
    calc
      3 ^ (5 * k) = (3 ^ 5) ^ k := pow_mul 3 5 k
      _ < (2 ^ 8) ^ k := Nat.pow_lt_pow_left (by norm_num) hk.ne'
      _ = 2 ^ (8 * k) := (pow_mul 2 8 k).symm
  have h₈ : (3 ^ minOddsForGrowth k) ^ 8 < (2 ^ k) ^ 8 := by
    calc
      (3 ^ minOddsForGrowth k) ^ 8 = 3 ^ (minOddsForGrowth k * 8) :=
        (pow_mul 3 (minOddsForGrowth k) 8).symm
      _ = 3 ^ (8 * minOddsForGrowth k) := by rw [Nat.mul_comm]
      _ ≤ 3 ^ (5 * k) := h₁
      _ < 2 ^ (8 * k) := h₂
      _ = (2 ^ k) ^ 8 := by
        simpa [Nat.mul_comm] using pow_mul 2 k 8
  have hlt : 3 ^ minOddsForGrowth k < 2 ^ k :=
    (Nat.pow_lt_pow_iff_left (by norm_num : 8 ≠ 0)).1 h₈
  exact (not_lt_of_ge (minOddsForGrowth_spec k)) hlt

/-- Number of words in a `k`-bit row whose odd count lies in `[S,k]`. -/
def binomialTail (k S : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc S k, k.choose j

@[simp] theorem binomialTail_zero_left (k : ℕ) : binomialTail k 0 = 2 ^ k := by
  unfold binomialTail
  rw [← Nat.range_succ_eq_Icc_zero]
  exact Nat.sum_range_choose k

theorem binomialTail_of_lt {k S : ℕ} (h : k < S) : binomialTail k S = 0 := by
  unfold binomialTail
  rw [Finset.Icc_eq_empty_of_lt h]
  simp

/-- Exact tail formula, parameterized by an arbitrary finite type and odd-count map.

To instantiate it to Collatz, direction A must supply precisely the two hypotheses
`hc` and `hfiber`; neither hypothesis is the desired tail formula itself. -/
theorem card_rebels_eq_binomialTail
    {α : Type*} [Fintype α] (c : α → ℕ) (k : ℕ)
    (hc : ∀ a, c a ≤ k)
    (hfiber : ∀ j, (Finset.univ.filter fun a => c a = j).card = k.choose j) :
    (Finset.univ.filter fun a => 2 ^ k ≤ 3 ^ c a).card =
      binomialTail k (minOddsForGrowth k) := by
  classical
  have hset :
      (Finset.univ.filter fun a => 2 ^ k ≤ 3 ^ c a) =
        (Finset.univ.filter fun a => c a ∈ Finset.Icc (minOddsForGrowth k) k) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · intro ha
      exact ⟨minOddsForGrowth_le ha, hc a⟩
    · rintro ⟨hlo, _hhi⟩
      exact (minOddsForGrowth_spec k).trans
        (Nat.pow_le_pow_right (by norm_num) hlo)
  unfold binomialTail
  calc
    (Finset.univ.filter fun a => 2 ^ k ≤ 3 ^ c a).card =
        (Finset.univ.filter fun a =>
          c a ∈ Finset.Icc (minOddsForGrowth k) k).card :=
      congrArg (fun s : Finset α => s.card) hset
    _ = ∑ j ∈ Finset.Icc (minOddsForGrowth k) k,
          (Finset.univ.filter fun a => c a = j).card := by
      symm
      exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ
        (Finset.Icc (minOddsForGrowth k) k) c
    _ = ∑ j ∈ Finset.Icc (minOddsForGrowth k) k, k.choose j := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact hfiber j

@[simp] theorem binomialTail_certificate_zero :
    binomialTail 0 (minOddsForGrowth 0) = 1 := by
  rw [minOddsForGrowth_zero]
  decide

@[simp] theorem binomialTail_certificate_one :
    binomialTail 1 (minOddsForGrowth 1) = 1 := by
  rw [minOddsForGrowth_one]
  decide

@[simp] theorem binomialTail_certificate_two :
    binomialTail 2 (minOddsForGrowth 2) = 1 := by
  rw [minOddsForGrowth_two]
  decide

@[simp] theorem binomialTail_certificate_three :
    binomialTail 3 (minOddsForGrowth 3) = 4 := by
  rw [minOddsForGrowth_three]
  decide

@[simp] theorem binomialTail_certificate_four :
    binomialTail 4 (minOddsForGrowth 4) = 5 := by
  rw [minOddsForGrowth_four]
  decide

@[simp] theorem binomialTail_certificate_five :
    binomialTail 5 (minOddsForGrowth 5) = 6 := by
  rw [minOddsForGrowth_five]
  decide

@[simp] theorem binomialTail_certificate_six :
    binomialTail 6 (minOddsForGrowth 6) = 22 := by
  rw [minOddsForGrowth_six]
  decide

/-- Ceiling of `(5*r+1)/8`, used only at the eight residues modulo `8`. -/
def tailLift (r : ℕ) : ℕ := (5 * r + 8) / 8

/-- Geometric factor for an eight-word block. -/
def blockRatio (lambda : ℚ) : ℚ := (1 + lambda) ^ 8 / (2 ^ 8 * lambda ^ 5)

/-- The bounded factor attached to the remainder `r = k % 8`. -/
def blockPrefactor (lambda : ℚ) (r : ℕ) : ℚ :=
  (1 + lambda) ^ r / (2 ^ r * lambda ^ tailLift r)

/-- A convenient uniform bound for all eight remainder factors. -/
def blockConstant (lambda : ℚ) : ℚ :=
  ∑ r ∈ Finset.range 8, blockPrefactor lambda r

theorem blockRatio_nonneg {lambda : ℚ} (hlambda : 1 ≤ lambda) :
    0 ≤ blockRatio lambda := by
  unfold blockRatio
  positivity

theorem blockPrefactor_nonneg {lambda : ℚ} (hlambda : 1 ≤ lambda) (r : ℕ) :
    0 ≤ blockPrefactor lambda r := by
  unfold blockPrefactor
  positivity

theorem blockPrefactor_le_blockConstant {lambda : ℚ} (hlambda : 1 ≤ lambda)
    {r : ℕ} (hr : r < 8) : blockPrefactor lambda r ≤ blockConstant lambda := by
  unfold blockConstant
  exact Finset.single_le_sum (fun i _ => blockPrefactor_nonneg hlambda i)
    (Finset.mem_range.mpr hr)

/-- Elementary block refinement of the weighted rebel bound.

The hypotheses `hS` and `hR` are exactly the threshold comparison and the B-direction
Chernoff bound. The conclusion has no logarithms, real powers, or asymptotic constants. -/
theorem rebelDensity_le_block (R S k : ℕ) (lambda : ℚ)
    (hlambda : 1 ≤ lambda) (hS : 5 * k + 1 ≤ 8 * S)
    (hR : (R : ℚ) * lambda ^ S ≤ (1 + lambda) ^ k) :
    (R : ℚ) / 2 ^ k ≤
      blockPrefactor lambda (k % 8) * blockRatio lambda ^ (k / 8) := by
  have hlambda0 : 0 < lambda := by linarith
  let q := k / 8
  let r := k % 8
  have hk : k = 8 * q + r := by
    dsimp [q, r]
    omega
  have hr : r < 8 := by
    dsimp [r]
    exact Nat.mod_lt k (by norm_num)
  have hb : 5 * q + tailLift r ≤ S := by
    interval_cases r <;> norm_num [tailLift] <;> omega
  have hp : lambda ^ (5 * q + tailLift r) ≤ lambda ^ S :=
    pow_le_pow_right₀ hlambda hb
  have hcross : (R : ℚ) * lambda ^ (5 * q + tailLift r) ≤ (1 + lambda) ^ k :=
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg R)).trans hR
  have hdiv : (R : ℚ) / 2 ^ k ≤
      (1 + lambda) ^ k / (2 ^ k * lambda ^ (5 * q + tailLift r)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    calc
      (R : ℚ) * (2 ^ k * lambda ^ (5 * q + tailLift r)) =
          2 ^ k * ((R : ℚ) * lambda ^ (5 * q + tailLift r)) := by ring
      _ ≤ 2 ^ k * (1 + lambda) ^ k :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
      _ = (1 + lambda) ^ k * 2 ^ k := mul_comm _ _
  change (R : ℚ) / 2 ^ k ≤ blockPrefactor lambda r * blockRatio lambda ^ q
  calc
    (R : ℚ) / 2 ^ k ≤
        (1 + lambda) ^ k / (2 ^ k * lambda ^ (5 * q + tailLift r)) := hdiv
    _ = blockPrefactor lambda r * blockRatio lambda ^ q := by
      rw [hk]
      simp only [blockPrefactor, blockRatio, div_pow, mul_pow, pow_add, pow_mul]
      field_simp [hlambda0.ne']

theorem rebelDensity_le_uniform (R S k : ℕ) (lambda : ℚ)
    (hlambda : 1 ≤ lambda) (hS : 5 * k + 1 ≤ 8 * S)
    (hR : (R : ℚ) * lambda ^ S ≤ (1 + lambda) ^ k) :
    (R : ℚ) / 2 ^ k ≤ blockConstant lambda * blockRatio lambda ^ (k / 8) := by
  calc
    (R : ℚ) / 2 ^ k ≤
        blockPrefactor lambda (k % 8) * blockRatio lambda ^ (k / 8) :=
      rebelDensity_le_block R S k lambda hlambda hS hR
    _ ≤ blockConstant lambda * blockRatio lambda ^ (k / 8) :=
      mul_le_mul_of_nonneg_right
        (blockPrefactor_le_blockConstant hlambda (Nat.mod_lt k (by norm_num)))
        (pow_nonneg (blockRatio_nonneg hlambda) _)

/-- Unconditional rational convergence once the exact A/B estimates are supplied. -/
theorem tendsto_rebelDensity_of_block (R S : ℕ → ℕ) (lambda : ℚ)
    (hlambda : 1 ≤ lambda)
    (hS : ∀ k, 0 < k → 5 * k + 1 ≤ 8 * S k)
    (hR : ∀ k, (R k : ℚ) * lambda ^ S k ≤ (1 + lambda) ^ k)
    (hratio : blockRatio lambda < 1) :
    Tendsto (fun k => (R k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  have hp : Tendsto (fun k : ℕ => blockRatio lambda ^ (k / 8)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (blockRatio_nonneg hlambda) hratio).comp
      (Nat.tendsto_div_const_atTop (by norm_num))
  have htop : Tendsto
      (fun k : ℕ => blockConstant lambda * blockRatio lambda ^ (k / 8)) atTop (𝓝 0) := by
    simpa using hp.const_mul (blockConstant lambda)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
  · exact Eventually.of_forall fun k => by positivity
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact rebelDensity_le_uniform (R k) (S k) k lambda hlambda
      (hS k (by omega)) (hR k)

theorem tendsto_rebelDensity_two (R S : ℕ → ℕ)
    (hS : ∀ k, 0 < k → 5 * k + 1 ≤ 8 * S k)
    (hR : ∀ k, (R k : ℚ) * 2 ^ S k ≤ 3 ^ k) :
    Tendsto (fun k => (R k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  refine tendsto_rebelDensity_of_block R S 2 (by norm_num) hS ?_
    (by norm_num [blockRatio])
  have hbase : (1 + (2 : ℚ)) = 3 := by norm_num
  intro k
  simpa only [hbase] using hR k

theorem tendsto_rebelDensity_three_halves (R S : ℕ → ℕ)
    (hS : ∀ k, 0 < k → 5 * k + 1 ≤ 8 * S k)
    (hR : ∀ k, (R k : ℚ) * (3 / 2) ^ S k ≤ (5 / 2) ^ k) :
    Tendsto (fun k => (R k : ℚ) / 2 ^ k) atTop (𝓝 0) := by
  refine tendsto_rebelDensity_of_block R S (3 / 2) (by norm_num) hS ?_
    (by norm_num [blockRatio])
  have hbase : (1 + (3 / 2 : ℚ)) = 5 / 2 := by norm_num
  intro k
  simpa only [hbase] using hR k

@[simp] theorem blockRatio_two : blockRatio 2 = 6561 / 8192 := by
  norm_num [blockRatio]

@[simp] theorem blockRatio_three_halves : blockRatio (3 / 2) = 390625 / 497664 := by
  norm_num [blockRatio]

@[simp] theorem blockConstant_one : blockConstant 1 = 8 := by
  norm_num [blockConstant, blockPrefactor, tailLift, Finset.sum_range_succ]

@[simp] theorem blockConstant_two : blockConstant 2 = 20519 / 4096 := by
  norm_num [blockConstant, blockPrefactor, tailLift, Finset.sum_range_succ]

@[simp] theorem blockConstant_three_halves :
    blockConstant (3 / 2) = 717899 / 124416 := by
  norm_num [blockConstant, blockPrefactor, tailLift, Finset.sum_range_succ]

end CollatzWeightedTransfer
