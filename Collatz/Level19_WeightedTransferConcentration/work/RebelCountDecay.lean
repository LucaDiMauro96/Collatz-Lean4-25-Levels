import Mathlib

set_option warningAsError true

open scoped BigOperators

namespace CollatzWeightedTransfer

/-- A witness used to define the least odd count that can give growth. -/
theorem growthWitness (k : ℕ) : ∃ s : ℕ, 2 ^ k ≤ 3 ^ s :=
  ⟨k, Nat.pow_le_pow_left (by omega) k⟩

/-- The least `s` satisfying `2^k ≤ 3^s`; no real logarithms are needed. -/
def minOddsForGrowth (k : ℕ) : ℕ :=
  Nat.find (growthWitness k)

lemma minOddsForGrowth_spec (k : ℕ) :
    2 ^ k ≤ 3 ^ minOddsForGrowth k :=
  Nat.find_spec (growthWitness k)

lemma minOddsForGrowth_le {k s : ℕ} (hs : 2 ^ k ≤ 3 ^ s) :
    minOddsForGrowth k ≤ s :=
  Nat.find_min' (growthWitness k) hs

lemma minOddsForGrowth_eq {k s : ℕ} (hs : 2 ^ k ≤ 3 ^ s)
    (hleast : ∀ t : ℕ, 2 ^ k ≤ 3 ^ t → s ≤ t) :
    minOddsForGrowth k = s := by
  exact le_antisymm (minOddsForGrowth_le hs) (hleast _ (minOddsForGrowth_spec k))

@[simp] lemma minOddsForGrowth_zero : minOddsForGrowth 0 = 0 := by
  exact le_antisymm (minOddsForGrowth_le (by norm_num)) (Nat.zero_le _)

/-- The residues whose odd count reaches the growth threshold. -/
def rebelResidues (oddCount : ℕ → ℕ → ℕ) (k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun n => 2 ^ k ≤ 3 ^ (oddCount n.val k)

def rebelCount (oddCount : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (rebelResidues oddCount k).card

@[simp] lemma rebelCount_zero (oddCount : ℕ → ℕ → ℕ) : rebelCount oddCount 0 = 1 := by
  have h : (Finset.univ.filter fun n : Fin (2 ^ 0) =>
      2 ^ 0 ≤ 3 ^ (oddCount n.val 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro n _hn
    exact Nat.one_le_pow _ _ (by norm_num)
  unfold rebelCount rebelResidues
  rw [h]
  simp

/-- Elementary rational replacement for `5/8 < log 2 / log 3`. -/
lemma five_mul_le_eight_of_growth {k s : ℕ} (hs : 2 ^ k ≤ 3 ^ s) :
    5 * k ≤ 8 * s := by
  by_contra h
  have hlt : 8 * s < 5 * k := by omega
  have hpow : (3 ^ 5) ^ s ≤ (2 ^ 8) ^ s :=
    Nat.pow_le_pow_left (by norm_num) s
  have hpow' : 3 ^ (5 * s) ≤ 2 ^ (8 * s) := by
    simpa only [pow_mul] using hpow
  have hflat : 3 ^ (5 * s) < 2 ^ (5 * k) :=
    hpow'.trans_lt (Nat.pow_lt_pow_right (by norm_num) hlt)
  have hfifth : (3 ^ s) ^ 5 < (2 ^ k) ^ 5 := by
    rw [← pow_mul, ← pow_mul]
    simpa only [Nat.mul_comm] using hflat
  have hslt : 3 ^ s < 2 ^ k :=
    (Nat.pow_lt_pow_iff_left (by norm_num : (5 : ℕ) ≠ 0)).mp hfifth
  omega

lemma five_mul_le_eight_minOdds (k : ℕ) :
    5 * k ≤ 8 * minOddsForGrowth k :=
  five_mul_le_eight_of_growth (minOddsForGrowth_spec k)

/-- Chernoff domination, obtained directly from the parity-word binomial sum. -/
theorem rebelCount_chernoff (oddCount : ℕ → ℕ → ℕ)
    (hbin : ∀ (j : ℕ) (x : ℚ),
      (∑ n : Fin (2 ^ j), x ^ (oddCount n.val j)) = (1 + x) ^ j)
    (k : ℕ) (x : ℚ) (hx : 1 ≤ x) :
    (rebelCount oddCount k : ℚ) * x ^ (minOddsForGrowth k) ≤ (1 + x) ^ k := by
  calc
    (rebelCount oddCount k : ℚ) * x ^ (minOddsForGrowth k) =
        ∑ n ∈ rebelResidues oddCount k, x ^ (minOddsForGrowth k) := by
      simp [rebelCount]
    _ = ∑ n : Fin (2 ^ k),
        if n ∈ rebelResidues oddCount k then x ^ (minOddsForGrowth k) else 0 := by
      simp
    _ ≤ ∑ n : Fin (2 ^ k), x ^ (oddCount n.val k) := by
      apply Finset.sum_le_sum
      intro n _hn
      split_ifs with hn
      · apply pow_le_pow_right₀ hx
        apply minOddsForGrowth_le
        simpa only [rebelResidues, Finset.mem_filter, Finset.mem_univ, true_and] using hn
      · exact pow_nonneg (zero_le_one.trans hx) _
    _ = (1 + x) ^ k := hbin k x

/-- Raise Chernoff to the eighth power and use `5*k ≤ 8*m`. -/
lemma chernoff_eighth {R x : ℚ} {k m : ℕ}
    (hR : 0 ≤ R) (hx : 1 ≤ x)
    (h : R * x ^ m ≤ (1 + x) ^ k) (hkm : 5 * k ≤ 8 * m) :
    R ^ 8 * x ^ (5 * k) ≤ (1 + x) ^ (8 * k) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hpow := pow_le_pow_left₀ (mul_nonneg hR (pow_nonneg hx0 m)) h 8
  simp only [mul_pow, ← pow_mul] at hpow
  have hmono : x ^ (5 * k) ≤ x ^ (8 * m) := pow_le_pow_right₀ hx hkm
  have hmul := mul_le_mul_of_nonneg_left hmono (pow_nonneg hR 8)
  exact hmul.trans (by simpa only [Nat.mul_comm] using hpow)

/-- Extract a geometric density bound from an exact rational eighth-power certificate. -/
lemma density_le_of_eighth {R a b c : ℚ} (k : ℕ)
    (_hR : 0 ≤ R) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : R ^ 8 * a ^ (5 * k) ≤ b ^ (8 * k))
    (hcert : b ^ 8 ≤ c ^ 8 * 2 ^ 8 * a ^ 5) :
    R / (2 : ℚ) ^ k ≤ c ^ k := by
  have hcertk := pow_le_pow_left₀ (pow_nonneg hb.le 8) hcert k
  simp only [mul_pow, ← pow_mul] at hcertk
  have hupper : b ^ (8 * k) ≤ (c ^ (8 * k) * 2 ^ (8 * k)) * a ^ (5 * k) := by
    simpa only [mul_assoc] using hcertk
  have hcancel : R ^ 8 ≤ c ^ (8 * k) * 2 ^ (8 * k) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos ha (5 * k))
    exact h.trans hupper
  have hpow8 : R ^ 8 ≤ (c ^ k * 2 ^ k) ^ 8 := by
    calc
      R ^ 8 ≤ c ^ (8 * k) * 2 ^ (8 * k) := hcancel
      _ = (c ^ k * 2 ^ k) ^ 8 := by
        simp only [mul_pow, ← pow_mul, Nat.mul_comm]
  have hle : R ≤ c ^ k * 2 ^ k :=
    le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0)
      (mul_nonneg (pow_nonneg hc k) (pow_nonneg (by norm_num) k)) hpow8
  exact (div_le_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) k)).2 hle

/-- A reusable geometric bound: one small rational certificate replaces all logarithms. -/
theorem rebelDensity_le_of_certificate (oddCount : ℕ → ℕ → ℕ)
    (hbin : ∀ (j : ℕ) (x : ℚ),
      (∑ n : Fin (2 ^ j), x ^ (oddCount n.val j)) = (1 + x) ^ j)
    {x c : ℚ} (hx : 1 ≤ x) (hc : 0 ≤ c)
    (hcert : (1 + x) ^ 8 ≤ c ^ 8 * 2 ^ 8 * x ^ 5) (k : ℕ) :
    (rebelCount oddCount k : ℚ) / (2 : ℚ) ^ k ≤ c ^ k := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hb : 0 < 1 + x := by linarith
  refine density_le_of_eighth (R := (rebelCount oddCount k : ℚ))
    (a := x) (b := 1 + x) (c := c) k (Nat.cast_nonneg _) hx0 hb hc ?_ hcert
  exact chernoff_eighth (Nat.cast_nonneg _) hx
    (rebelCount_chernoff oddCount hbin k x hx) (five_mul_le_eight_minOdds k)

/-- Concrete decay at `λ = 2`; the rate is explicit and independent of computations at `k`. -/
theorem rebelDensity_two_le (oddCount : ℕ → ℕ → ℕ)
    (hbin : ∀ (j : ℕ) (x : ℚ),
      (∑ n : Fin (2 ^ j), x ^ (oddCount n.val j)) = (1 + x) ^ j) (k : ℕ) :
    (rebelCount oddCount k : ℚ) / (2 : ℚ) ^ k ≤ (39 / 40 : ℚ) ^ k :=
  rebelDensity_le_of_certificate oddCount hbin (x := 2) (c := 39 / 40)
    (by norm_num) (by norm_num) (by norm_num) k

/-- Concrete decay at `λ = 3/2`, using the same threshold comparison. -/
theorem rebelDensity_threeHalves_le (oddCount : ℕ → ℕ → ℕ)
    (hbin : ∀ (j : ℕ) (x : ℚ),
      (∑ n : Fin (2 ^ j), x ^ (oddCount n.val j)) = (1 + x) ^ j) (k : ℕ) :
    (rebelCount oddCount k : ℚ) / (2 : ℚ) ^ k ≤ (39 / 40 : ℚ) ^ k :=
  rebelDensity_le_of_certificate oddCount hbin (x := 3 / 2) (c := 39 / 40)
    (by norm_num) (by norm_num) (by norm_num) k

/-- At `λ = 1`, this eighth-power method cannot certify any rate `c < 1`. -/
lemma lambda_one_no_small_certificate {c : ℚ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ¬ (1 + (1 : ℚ)) ^ 8 ≤ c ^ 8 * 2 ^ 8 * (1 : ℚ) ^ 5 := by
  intro h
  have hc : c ^ 8 < 1 := pow_lt_one₀ hc0 hc1 (n := 8) (by norm_num)
  have hmul : c ^ 8 * (2 : ℚ) ^ 8 < 1 * (2 : ℚ) ^ 8 :=
    mul_lt_mul_of_pos_right hc (by positivity)
  norm_num at h hmul
  linarith

/-- The honest non-strict bound at `λ = 1`; no binomial identity is needed. -/
theorem rebelDensity_le_one (oddCount : ℕ → ℕ → ℕ) (k : ℕ) :
    (rebelCount oddCount k : ℚ) / (2 : ℚ) ^ k ≤ 1 := by
  have hcard : rebelCount oddCount k ≤ 2 ^ k := by
    simpa [rebelCount, rebelResidues] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin (2 ^ k)))
        (fun n => 2 ^ k ≤ 3 ^ (oddCount n.val k)))
  have hcast : (rebelCount oddCount k : ℚ) ≤ (2 : ℚ) ^ k := by
    exact_mod_cast hcard
  exact (div_le_iff₀ (pow_pos (by norm_num : (0 : ℚ) < 2) k)).2 (by simpa using hcast)

end CollatzWeightedTransfer
