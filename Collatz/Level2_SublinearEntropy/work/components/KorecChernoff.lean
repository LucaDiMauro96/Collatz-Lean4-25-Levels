import Mathlib

/-!
# Sublinear Korec contraction on dyadic boxes

This autonomous file proves a quantitative dyadic-box form of Korec's 1994
density estimate for the accelerated Collatz map.  It makes no global Collatz
claim.  The finite residue argument and Chernoff tilt are adapted from the
Apache-2.0 `azadveersingh/korec-lean` development (commit
`b3ebb745f4d2380c095a05e54d73d9b38e415c64`), and have been checked here
against Lean 4.33.1/Mathlib.

There are two thresholds which should not be confused.  The odd-step threshold
actually forced by a failed `n^θ` descent is
`β(θ) = θ log 2 / log 3 > 1/2`.  The auxiliary cutoff requested in the brief,
`c_theta = (1-θ) log 2 / log 3`, is proved below to lie in `(0,1/2)`.  A fair
binomial *upper* tail above the latter cutoff is not rare; the rare lower tail
there is the one handled by the entropy development.  The Korec proof in this
file therefore uses the valid upper tail at `β(θ)`.
-/

open Filter Topology
open scoped BigOperators

namespace CollatzSublinearEntropy

/-- The accelerated Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd values among `n, T n, …, T^[k-1] n`. -/
def oddCount (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount n k + T^[k] n % 2

/-- Adding an even number does not change the first-step parity. -/
theorem T_two_mul_add (a x : ℕ) :
    T (2 * a + x) = 3 ^ (x % 2) * a + T x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [h, pow_zero, one_mul]
    unfold T
    split_ifs <;> omega
  · rw [h, pow_one]
    unfold T
    split_ifs <;> omega

/-- Terras' affine formula for a residue class modulo `2^k`. -/
theorem T_iterate_affine (r m k : ℕ) :
    ∀ i, i ≤ k →
      T^[i] (r + 2 ^ k * m) =
        3 ^ oddCount r i * 2 ^ (k - i) * m + T^[i] r := by
  intro i
  induction i with
  | zero => intro _; simp [oddCount, add_comm]
  | succ i ih =>
    intro hi
    obtain ⟨d, hd⟩ : ∃ d, k - i = d + 1 := ⟨k - i - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
      show k - (i + 1) = d by omega, hd, pow_succ,
      show 3 ^ oddCount r i * (2 ^ d * 2) * m =
        2 * (3 ^ oddCount r i * 2 ^ d * m) by ring,
      T_two_mul_add, oddCount, pow_add]
    ring

/-- The first `k` parities of `r + 2^k*m` agree with those of `r`. -/
theorem oddCount_add_two_pow_mul (r m k : ℕ) :
    ∀ i, i ≤ k → oddCount (r + 2 ^ k * m) i = oddCount r i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    obtain ⟨d, hd⟩ : ∃ d, k - i = d + 1 := ⟨k - i - 1, by omega⟩
    rw [oddCount, oddCount, ih (by omega), T_iterate_affine r m k i (by omega),
      hd, pow_succ,
      show 3 ^ oddCount r i * (2 ^ d * 2) * m =
        2 * (3 ^ oddCount r i * 2 ^ d * m) by ring]
    generalize 3 ^ oddCount r i * 2 ^ d * m = c
    omega

/-- Exact orbit upper bound, with `e = oddCount x i`. -/
theorem two_pow_mul_T_iterate_add_le (x : ℕ) :
    ∀ i, 2 ^ i * T^[i] x + 2 ^ i ≤
      3 ^ oddCount x i * (x + 2 ^ i)
  | 0 => by simp [oddCount]
  | i + 1 => by
    have ih := two_pow_mul_T_iterate_add_le x i
    rw [Function.iterate_succ_apply', oddCount, pow_succ 2 i, pow_add]
    generalize T^[i] x = y at ih ⊢
    generalize 2 ^ i = P at ih ⊢
    have hE : 1 ≤ 3 ^ oddCount x i := Nat.one_le_pow _ _ (by norm_num)
    generalize 3 ^ oddCount x i = E at ih hE ⊢
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · obtain ⟨z, rfl⟩ : ∃ z, y = 2 * z := ⟨y / 2, by omega⟩
      rw [show T (2 * z) = z by unfold T; split_ifs; omega, h, pow_zero, mul_one]
      nlinarith [Nat.mul_le_mul_right P hE]
    · obtain ⟨z, rfl⟩ : ∃ z, y = 2 * z + 1 := ⟨y / 2, by omega⟩
      rw [show T (2 * z + 1) = 3 * z + 2 by unfold T; split_ifs <;> omega,
        h, pow_one]
      nlinarith [Nat.zero_le (E * P)]

/-- On `[0,2^(k+1))`, `k` steps give `T^[k] n < 3^(e+1)`. -/
theorem T_iterate_lt_three_pow {n k : ℕ} (hn : n < 2 ^ (k + 1)) :
    T^[k] n < 3 ^ (oddCount n k + 1) := by
  have h4 := two_pow_mul_T_iterate_add_le n k
  have hP : 0 < 2 ^ k := by positivity
  have hE : 0 < 3 ^ oddCount n k := by positivity
  rw [pow_succ] at hn ⊢
  have h3 : 3 ^ oddCount n k * (n + 2 ^ k) <
      3 ^ oddCount n k * (3 * 2 ^ k) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hE
  have h : 2 ^ k * T^[k] n < 2 ^ k * (3 ^ oddCount n k * 3) := by
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left h

/-- Exact generating function of odd counts over a complete residue system. -/
theorem sum_pow_oddCount {R : Type*} [CommSemiring R] (t : R) :
    ∀ k, ∑ r ∈ Finset.range (2 ^ k), t ^ oddCount r k = (1 + t) ^ k
  | 0 => by simp [oddCount]
  | k + 1 => by
    rw [pow_succ 2 k, mul_two, Finset.sum_range_add, pow_succ,
      ← sum_pow_oddCount t k, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 := oddCount_add_two_pow_mul r 1 k k le_rfl
    have h2 := T_iterate_affine r 1 k k le_rfl
    simp only [Nat.sub_self, pow_zero, mul_one] at h2
    rw [mul_one] at h1
    rw [add_comm (2 ^ k) r, oddCount, oddCount, h1, h2]
    have h3 : 3 ^ oddCount r k % 2 = 1 := Nat.pow_mod 3 _ 2 ▸ by simp
    rcases Nat.mod_two_eq_zero_or_one (T^[k] r) with h | h
    · rw [h, show (3 ^ oddCount r k + T^[k] r) % 2 = 1 by omega]
      ring
    · rw [h, show (3 ^ oddCount r k + T^[k] r) % 2 = 0 by omega]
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
    (2 : ℝ) ^ (θ * k) < 3 ^ (oddCount r k + 1)

/-- Chernoff's inequality for the bad residue prefixes. -/
theorem card_badRes_mul_le {θ t : ℝ} (ht : 1 ≤ t) (k : ℕ) :
    (badRes θ k).card * t ^ (beta θ * k) ≤ t * (1 + t) ^ k := by
  have hl3 : 0 < Real.log 3 := log_three_pos
  have key : ∀ r ∈ badRes θ k,
      t ^ (beta θ * k) ≤ t ^ (oddCount r k + 1) := by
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
    _ ≤ ∑ r ∈ badRes θ k, t ^ (oddCount r k + 1) := Finset.sum_le_sum key
    _ ≤ ∑ r ∈ Finset.range (2 ^ k), t ^ (oddCount r k + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by positivity
    _ = t * (1 + t) ^ k := by
      simp_rw [pow_succ]
      rw [← Finset.sum_mul, sum_pow_oddCount]
      ring

/-- A good residue forces descent at exactly time `k`. -/
theorem iterate_lt_rpow_of_good {θ : ℝ} (hθ : 0 ≤ θ) {k r : ℕ}
    (hr : r < 2 ^ k)
    (hgood : ¬ (2 : ℝ) ^ (θ * k) < 3 ^ (oddCount r k + 1)) :
    (T^[k] (2 ^ k + r) : ℝ) < ((2 ^ k + r : ℕ) : ℝ) ^ θ := by
  have h1 := oddCount_add_two_pow_mul r 1 k k le_rfl
  rw [mul_one, add_comm] at h1
  have h5 := T_iterate_lt_three_pow (n := 2 ^ k + r) (k := k) (by rw [pow_succ]; omega)
  rw [h1] at h5
  push Not at hgood
  calc
    (T^[k] (2 ^ k + r) : ℝ) < ((3 ^ (oddCount r k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h5
    _ = (3 : ℝ) ^ (oddCount r k + 1) := by push_cast; rfl
    _ ≤ 2 ^ (θ * k) := hgood
    _ = ((2 : ℝ) ^ k) ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ ((2 ^ k + r : ℕ) : ℝ) ^ θ :=
      Real.rpow_le_rpow (by positivity)
        (by push_cast; linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]) hθ

/-- Failure of the requested sublinear descent at every positive time at most `k`. -/
def NoSublinearDescent (θ : ℝ) (n k : ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 1 k, ¬ ((T^[m] n : ℝ) < (n : ℝ) ^ θ)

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
def BoxQuantDyadic (θ δ : ℝ) (k : ℕ) : Prop :=
  badBlockFraction θ k ≤
    ((k + 1 : ℕ) : ℝ) * Real.exp (-δ * (k : ℝ))

/-- Named proposition form of asymptotic disappearance of dyadic bad fractions. -/
def BoxAsDyadic (θ : ℝ) : Prop :=
  Tendsto (badBlockFraction θ) atTop (𝓝 0)

theorem boxQuantDyadic (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) (k : ℕ) :
    BoxQuantDyadic θ (korecDelta θ hθ) k :=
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

theorem boxAsDyadic (θ : ℝ) (hθ : thetaKorec < θ) (hθ1 : θ < 1) :
    BoxAsDyadic θ :=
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
        ∃ m ∈ Finset.Icc 1 k, (T^[m] n : ℝ) < (n : ℝ) ^ θ := by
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

end CollatzSublinearEntropy

-- Mechanical dependency audit of every public theorem and lemma.
#print axioms CollatzSublinearEntropy.T_two_mul_add
#print axioms CollatzSublinearEntropy.T_iterate_affine
#print axioms CollatzSublinearEntropy.oddCount_add_two_pow_mul
#print axioms CollatzSublinearEntropy.two_pow_mul_T_iterate_add_le
#print axioms CollatzSublinearEntropy.T_iterate_lt_three_pow
#print axioms CollatzSublinearEntropy.sum_pow_oddCount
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
#print axioms CollatzSublinearEntropy.boxQuantDyadic
#print axioms CollatzSublinearEntropy.tendsto_korec_majorant
#print axioms CollatzSublinearEntropy.tendsto_badBlockFraction
#print axioms CollatzSublinearEntropy.boxAsDyadic
#print axioms CollatzSublinearEntropy.card_goodBlock_add_badBlock
#print axioms CollatzSublinearEntropy.goodBlockFraction_eq_one_sub
#print axioms CollatzSublinearEntropy.mem_goodBlock_iff
#print axioms CollatzSublinearEntropy.tendsto_goodBlockFraction
#print axioms CollatzSublinearEntropy.korec_dyadic_density_one
#print axioms CollatzSublinearEntropy.tilt
#print axioms CollatzSublinearEntropy.korecDelta
#print axioms CollatzSublinearEntropy.korecK0
