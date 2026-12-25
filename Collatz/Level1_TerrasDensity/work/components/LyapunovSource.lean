import Mathlib

/-!
# Finite Lyapunov estimates for accelerated Collatz

This file proves finite, unconditional estimates.  It does not assert the
Collatz conjecture, and it does not infer a finite cycle from a finite
`liminf`.  The correction sum in `log_iterate_sub_log_le` is the one in the
brief (over every time index).  The sharper `log_iterate_le_two_count` uses
only the odd-step correction and yields a fully checked finite descent test.
-/

namespace CollatzDeltaErgodic

open Function Finset
open scoped BigOperators

/-- The Terras map: divide even numbers by two, and odd numbers apply
`n ↦ (3*n+1)/2`. -/
def collatzAcc (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The natural-number odd indicator used in the finite odd count. -/
def oddIndicator (n : ℕ) : ℕ := if n % 2 = 1 then 1 else 0

/-- Number of odd entries among the first `N` accelerated iterates. -/
def oddCount (n N : ℕ) : ℕ :=
  ∑ k ∈ range N, oddIndicator (collatzAcc^[k] n)

/-- The correction sum from the brief, including its (nonnegative) terms at
even time indices as well as odd ones. -/
noncomputable def correctionSum (n N : ℕ) : ℝ :=
  ∑ k ∈ range N, 1 / (3 * (collatzAcc^[k] n : ℝ))

/-- Multiplicative correction at one step: `1` for an even step and
`1 + 1/(3*n)` for an odd step. -/
noncomputable def correctionFactor (n : ℕ) : ℝ :=
  if n % 2 = 1 then 1 + 1 / (3 * (n : ℝ)) else 1

/-- Product of the one-step multiplicative corrections over a finite prefix. -/
noncomputable def correctionProduct (n N : ℕ) : ℝ :=
  ∏ k ∈ range N, correctionFactor (collatzAcc^[k] n)

/-- Only the correction terms which actually arise from odd steps. -/
noncomputable def oddCorrectionSum (n N : ℕ) : ℝ :=
  ∑ k ∈ range N, if (collatzAcc^[k] n) % 2 = 1 then
    1 / (3 * (collatzAcc^[k] n : ℝ)) else 0

@[simp] lemma collatzAcc_zero : collatzAcc 0 = 0 := by
  simp [collatzAcc]

lemma collatzAcc_pos {n : ℕ} (hn : 0 < n) : 0 < collatzAcc n := by
  unfold collatzAcc
  split_ifs <;> omega

lemma collatzAcc_one_le {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatzAcc n :=
  collatzAcc_pos hn

lemma collatzAcc_iterate_pos {n : ℕ} (hn : 0 < n) (N : ℕ) :
    0 < collatzAcc^[N] n := by
  induction N generalizing n with
  | zero => simpa
  | succ N ih =>
      rw [iterate_succ_apply]
      exact ih (collatzAcc_pos hn)

lemma collatzAcc_iterate_one_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    1 ≤ collatzAcc^[N] n := collatzAcc_iterate_pos hn N

lemma collatzAcc_cast_even {n : ℕ} (h : n % 2 = 0) :
    (collatzAcc n : ℝ) = (n : ℝ) / 2 := by
  rw [collatzAcc, if_pos h, Nat.cast_div_charZero (show 2 ∣ n by omega)]
  norm_num

lemma collatzAcc_cast_odd {n : ℕ} (h : n % 2 = 1) :
    (collatzAcc n : ℝ) = (3 * (n : ℝ) + 1) / 2 := by
  have hne : ¬ n % 2 = 0 := by omega
  rw [collatzAcc, if_neg hne,
    Nat.cast_div_charZero (show 2 ∣ 3 * n + 1 by omega)]
  push_cast
  ring

lemma collatzAcc_even {n : ℕ} (h : n % 2 = 0) :
    collatzAcc n = n / 2 := by simp [collatzAcc, h]

lemma collatzAcc_odd {n : ℕ} (h : n % 2 = 1) :
    collatzAcc n = (3 * n + 1) / 2 := by
  simp [collatzAcc, show ¬ n % 2 = 0 by omega]

lemma collatzAcc_odd_le_two_mul {n : ℕ} (hn : 1 ≤ n) (h : n % 2 = 1) :
    collatzAcc n ≤ 2 * n := by
  rw [collatzAcc_odd h]
  omega

/-- Exact real form of one accelerated step, with its power of three and its
multiplicative correction. -/
lemma collatzAcc_cast_eq_factor {n : ℕ} (hn : 1 ≤ n) :
    (collatzAcc n : ℝ) =
      (n : ℝ) * (3 : ℝ) ^ oddIndicator n / 2 * correctionFactor n := by
  by_cases h : n % 2 = 0
  · have hodd : ¬ n % 2 = 1 := by omega
    rw [collatzAcc_cast_even h]
    simp [oddIndicator, correctionFactor, hodd]
  · have hodd : n % 2 = 1 := by omega
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [collatzAcc_cast_odd hodd]
    simp [oddIndicator, correctionFactor, hodd]
    field_simp

/-- Exact finite trajectory representation.  In particular, the inequality in
the brief holds with the product restricted to its odd indices, since all even
factors are definitionally `1`. -/
theorem collatzAcc_iterate_eq_factorProduct {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    (collatzAcc^[N] n : ℝ) =
      (n : ℝ) * (3 : ℝ) ^ oddCount n N / (2 : ℝ) ^ N *
        correctionProduct n N := by
  induction N with
  | zero => simp [oddCount, correctionProduct]
  | succ N ih =>
      have hN : 1 ≤ collatzAcc^[N] n := collatzAcc_iterate_one_le hn N
      rw [iterate_succ_apply', collatzAcc_cast_eq_factor hN]
      simp only [oddCount, correctionProduct, sum_range_succ, prod_range_succ,
        pow_add, pow_succ] at ih ⊢
      rw [ih]
      field_simp

/-- Exact logarithmic formula for an even accelerated step. -/
lemma log_collatzAcc_even {n : ℕ} (hn : 1 ≤ n) (h : n % 2 = 0) :
    Real.log (collatzAcc n : ℝ) - Real.log n = -Real.log 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [collatzAcc_cast_even h, Real.log_div hn0 (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- The one-step logarithmic estimate, with the correction present at every
index on the right (so it is valid, although not optimal, at even steps). -/
lemma log_collatzAcc_sub_log_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (collatzAcc n : ℝ) - Real.log n ≤
      (oddIndicator n : ℝ) * Real.log 3 - Real.log 2 +
        1 / (3 * (n : ℝ)) := by
  by_cases h : n % 2 = 0
  · have hodd : ¬ n % 2 = 1 := by omega
    rw [log_collatzAcc_even hn h]
    simp [oddIndicator, hodd]
  · have hodd : n % 2 = 1 := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfactorPos : (0 : ℝ) < 1 + 1 / (3 * (n : ℝ)) := by positivity
    have hfactor : (3 * (n : ℝ) + 1) / 2 =
        ((n : ℝ) * (3 / 2)) * (1 + 1 / (3 * (n : ℝ))) := by
      field_simp
    rw [collatzAcc_cast_odd hodd, hfactor]
    rw [Real.log_mul (mul_ne_zero (ne_of_gt hnR) (by norm_num))
      (ne_of_gt hfactorPos)]
    rw [Real.log_mul (ne_of_gt hnR) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    rw [Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    have hlog := Real.log_le_sub_one_of_pos hfactorPos
    simp [oddIndicator, hodd]
    ring_nf at hlog ⊢
    linarith

/-- The sharper one-step bound: even steps subtract `log 2`, odd steps add at
most `log 2`. -/
lemma log_collatzAcc_sub_log_le_two {n : ℕ} (hn : 1 ≤ n) :
    Real.log (collatzAcc n : ℝ) - Real.log n ≤
      (2 * (oddIndicator n : ℝ) - 1) * Real.log 2 := by
  by_cases h : n % 2 = 0
  · have hodd : ¬ n % 2 = 1 := by omega
    rw [log_collatzAcc_even hn h]
    simp [oddIndicator, hodd]
  · have hodd : n % 2 = 1 := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hacc := collatzAcc_cast_odd hodd
    have hle : (collatzAcc n : ℝ) ≤ 2 * n := by
      rw [hacc]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have haccPos : (0 : ℝ) < collatzAcc n := by
      exact_mod_cast collatzAcc_pos (show 0 < n by omega)
    have hlog := Real.log_le_log haccPos hle
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hnR)] at hlog
    simp [oddIndicator, hodd]
    linarith


lemma oddCount_cast (n N : ℕ) :
    (oddCount n N : ℝ) =
      ∑ k ∈ range N, (oddIndicator (collatzAcc^[k] n) : ℝ) := by
  simp [oddCount]

/-- The odd-only correction is dominated by the all-index correction sum. -/
lemma oddCorrectionSum_le_correctionSum (n N : ℕ) :
    oddCorrectionSum n N ≤ correctionSum n N := by
  unfold oddCorrectionSum correctionSum
  apply sum_le_sum
  intro k hk
  by_cases h : (collatzAcc^[k] n) % 2 = 1
  · simp [h]
  · simp [h]

/-- The naive all-index correction is at most `N/3`; this is the estimate whose
size prevents the unaugmented `log 2 / log 3` threshold argument. -/
lemma correctionSum_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    correctionSum n N ≤ (N : ℝ) / 3 := by
  calc
    correctionSum n N ≤ ∑ _k ∈ range N, (1 / 3 : ℝ) := by
      unfold correctionSum
      apply sum_le_sum
      intro k hk
      have hk1 : (1 : ℝ) ≤ collatzAcc^[k] n := by
        exact_mod_cast collatzAcc_iterate_one_le hn k
      calc
        1 / (3 * (collatzAcc^[k] n : ℝ)) ≤ 1 / (3 * (1 : ℝ)) := by gcongr
        _ = 1 / 3 := by norm_num
    _ = (N : ℝ) / 3 := by simp; ring

/-- Euler's finite logarithmic trajectory estimate, including exactly the
correction sum over all indices requested in the brief. -/
theorem log_iterate_sub_log_le {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    Real.log (collatzAcc^[N] n : ℝ) - Real.log n ≤
      (oddCount n N : ℝ) * Real.log 3 - (N : ℝ) * Real.log 2 +
        correctionSum n N := by
  induction N with
  | zero => simp [oddCount, correctionSum]
  | succ N ih =>
      have hN : 1 ≤ collatzAcc^[N] n := collatzAcc_iterate_one_le hn N
      have hstep := log_collatzAcc_sub_log_le hN
      rw [iterate_succ_apply']
      simp only [oddCount_cast, correctionSum, sum_range_succ, Nat.cast_add,
        Nat.cast_one] at ih ⊢
      ring_nf at ih hstep ⊢
      linarith


/-- The same estimate in the literal Cesàro form of the brief. -/
theorem log_iterate_sub_log_le_cesaro {n N : ℕ} (hn : 1 ≤ n) (hN : 0 < N) :
    Real.log (collatzAcc^[N] n : ℝ) - Real.log n ≤
      (N : ℝ) * (((oddCount n N : ℝ) / (N : ℝ)) * Real.log 3 - Real.log 2) +
        correctionSum n N := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  calc
    Real.log (collatzAcc^[N] n : ℝ) - Real.log n ≤
        (oddCount n N : ℝ) * Real.log 3 - (N : ℝ) * Real.log 2 +
          correctionSum n N := log_iterate_sub_log_le hn N
    _ = (N : ℝ) * (((oddCount n N : ℝ) / (N : ℝ)) * Real.log 3 - Real.log 2) +
          correctionSum n N := by field_simp

/-- The direct consequence of the brief's all-index estimate and the naive
`N/3` correction bound. -/
theorem log_iterate_sub_log_le_coarse {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    Real.log (collatzAcc^[N] n : ℝ) - Real.log n ≤
      (oddCount n N : ℝ) * Real.log 3 +
        (N : ℝ) * (1 / 3 - Real.log 2) := by
  calc
    Real.log (collatzAcc^[N] n : ℝ) - Real.log n ≤
        (oddCount n N : ℝ) * Real.log 3 - (N : ℝ) * Real.log 2 +
          correctionSum n N := log_iterate_sub_log_le hn N
    _ ≤ (oddCount n N : ℝ) * Real.log 3 - (N : ℝ) * Real.log 2 +
          (N : ℝ) / 3 := by linarith [correctionSum_le hn N]
    _ = (oddCount n N : ℝ) * Real.log 3 +
          (N : ℝ) * (1 / 3 - Real.log 2) := by ring

/-- A sufficient descent condition obtained using only the brief's coarse
correction estimate.  The strict negativity is essential; no claim is made at
the unaugmented threshold `log 2 / log 3`. -/
theorem collatzAcc_iterate_lt_of_oddCount_le_of_negative_coarse_slope
    {n N : ℕ} (hn : 1 ≤ n) {c : ℝ} (hN : 0 < N)
    (hc : c * Real.log 3 - Real.log 2 + 1 / 3 < 0)
    (hcount : (oddCount n N : ℝ) ≤ c * (N : ℝ)) :
    collatzAcc^[N] n < n := by
  have hlog3 : 0 ≤ Real.log 3 := (Real.log_pos (by norm_num)).le
  have hmul := mul_le_mul_of_nonneg_right hcount hlog3
  have hbound := log_iterate_sub_log_le_coarse hn N
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hneg : (c * Real.log 3 - Real.log 2 + 1 / 3) * (N : ℝ) < 0 :=
    mul_neg_of_neg_of_pos hc hNR
  have hmain : Real.log (collatzAcc^[N] n : ℝ) - Real.log n ≤
      (c * Real.log 3 - Real.log 2 + 1 / 3) * (N : ℝ) := by
    calc
      Real.log (collatzAcc^[N] n : ℝ) - Real.log n ≤
          (oddCount n N : ℝ) * Real.log 3 +
            (N : ℝ) * (1 / 3 - Real.log 2) := hbound
      _ ≤ (c * (N : ℝ)) * Real.log 3 +
            (N : ℝ) * (1 / 3 - Real.log 2) := by linarith
      _ = (c * Real.log 3 - Real.log 2 + 1 / 3) * (N : ℝ) := by ring
  have hlog : Real.log (collatzAcc^[N] n : ℝ) < Real.log n := by linarith
  have hiterR : (0 : ℝ) < collatzAcc^[N] n := by
    exact_mod_cast collatzAcc_iterate_pos (show 0 < n by omega) N
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hltR : (collatzAcc^[N] n : ℝ) < n :=
    (Real.log_lt_log_iff hiterR hnR).mp hlog
  exact_mod_cast hltR

/-- Sharper finite logarithmic estimate.  Its coefficient is negative exactly
when odd steps form strictly less than half of the prefix. -/
theorem log_iterate_le_two_count {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    Real.log (collatzAcc^[N] n : ℝ) - Real.log n ≤
      (2 * (oddCount n N : ℝ) - (N : ℝ)) * Real.log 2 := by
  induction N with
  | zero => simp [oddCount]
  | succ N ih =>
      have hN : 1 ≤ collatzAcc^[N] n := collatzAcc_iterate_one_le hn N
      have hstep := log_collatzAcc_sub_log_le_two hN
      rw [iterate_succ_apply']
      simp only [oddCount_cast, sum_range_succ, Nat.cast_add, Nat.cast_one] at ih ⊢
      ring_nf at ih hstep ⊢
      linarith

/-- A finite, unconditional Terras descent test. -/
theorem collatzAcc_iterate_lt_of_two_oddCount_lt {n N : ℕ} (hn : 1 ≤ n)
    (hN : 2 * oddCount n N < N) : collatzAcc^[N] n < n := by
  have hNr : 2 * (oddCount n N : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbound := log_iterate_le_two_count hn N
  have hneg : (2 * (oddCount n N : ℝ) - (N : ℝ)) * Real.log 2 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hNr) hlog2
  have hlog : Real.log (collatzAcc^[N] n : ℝ) < Real.log n := by linarith
  have hiterR : (0 : ℝ) < collatzAcc^[N] n := by
    exact_mod_cast collatzAcc_iterate_pos (show 0 < n by omega) N
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hltR : (collatzAcc^[N] n : ℝ) < n :=
    (Real.log_lt_log_iff hiterR hnR).mp hlog
  exact_mod_cast hltR

/-- The non-strict form also covers prefixes with exactly half odd steps. -/
theorem collatzAcc_iterate_le_of_two_oddCount_le {n N : ℕ} (hn : 1 ≤ n)
    (hN : 2 * oddCount n N ≤ N) : collatzAcc^[N] n ≤ n := by
  have hNr : 2 * (oddCount n N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hbound := log_iterate_le_two_count hn N
  have hnonpos : (2 * (oddCount n N : ℝ) - (N : ℝ)) * Real.log 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hNr) hlog2
  have hlog : Real.log (collatzAcc^[N] n : ℝ) ≤ Real.log n := by linarith
  have hiterR : (0 : ℝ) < collatzAcc^[N] n := by
    exact_mod_cast collatzAcc_iterate_pos (show 0 < n by omega) N
  have hleR : (collatzAcc^[N] n : ℝ) ≤ n :=
    (Real.log_le_log_iff hiterR (by positivity : (0 : ℝ) < n)).mp hlog
  exact_mod_cast hleR

/-- If eventually the Cesàro odd count is bounded by `c*N`, with `c < 1/2`,
then some positive iterate is strictly below its starting value. -/
theorem exists_collatzAcc_iterate_lt_of_eventually_oddCount_le {n : ℕ} (hn : 1 ≤ n)
    {c : ℝ} (hc : 2 * c < 1) {N₀ : ℕ}
    (hcount : ∀ N ≥ N₀, (oddCount n N : ℝ) ≤ c * (N : ℝ)) :
    ∃ N ≥ 1, collatzAcc^[N] n < n := by
  let N := max 1 N₀
  have hN₁ : 1 ≤ N := le_max_left _ _
  have hN₀ : N₀ ≤ N := le_max_right _ _
  have hcountN := hcount N hN₀
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hreal : 2 * (oddCount n N : ℝ) < (N : ℝ) := by
    calc
      2 * (oddCount n N : ℝ) ≤ 2 * (c * (N : ℝ)) := by linarith
      _ < (N : ℝ) := by nlinarith
  have hnat : 2 * oddCount n N < N := by exact_mod_cast hreal
  exact ⟨N, hN₁, collatzAcc_iterate_lt_of_two_oddCount_lt hn hnat⟩

/-- Kernel computation sanity check: the prefix of `3` has two odd entries, so
`2*2 < 5` and the general descent theorem applies. -/
example : collatzAcc^[5] 3 < 3 :=
  collatzAcc_iterate_lt_of_two_oddCount_lt (by omega) (by decide)

/-- Equality at `1` after two steps shows why the strict descent test needs
`2*S_N < N`, not merely `2*S_N ≤ N`. -/
example : oddCount 1 2 = 1 ∧ collatzAcc^[2] 1 = 1 := by decide

end CollatzDeltaErgodic

-- Audit every named result in this standalone module.
#print axioms CollatzDeltaErgodic.collatzAcc_zero
#print axioms CollatzDeltaErgodic.collatzAcc_pos
#print axioms CollatzDeltaErgodic.collatzAcc_one_le
#print axioms CollatzDeltaErgodic.collatzAcc_iterate_pos
#print axioms CollatzDeltaErgodic.collatzAcc_iterate_one_le
#print axioms CollatzDeltaErgodic.collatzAcc_cast_even
#print axioms CollatzDeltaErgodic.collatzAcc_cast_odd
#print axioms CollatzDeltaErgodic.collatzAcc_even
#print axioms CollatzDeltaErgodic.collatzAcc_odd
#print axioms CollatzDeltaErgodic.collatzAcc_odd_le_two_mul
#print axioms CollatzDeltaErgodic.collatzAcc_cast_eq_factor
#print axioms CollatzDeltaErgodic.collatzAcc_iterate_eq_factorProduct
#print axioms CollatzDeltaErgodic.log_collatzAcc_even
#print axioms CollatzDeltaErgodic.log_collatzAcc_sub_log_le
#print axioms CollatzDeltaErgodic.log_collatzAcc_sub_log_le_two
#print axioms CollatzDeltaErgodic.oddCount_cast
#print axioms CollatzDeltaErgodic.oddCorrectionSum_le_correctionSum
#print axioms CollatzDeltaErgodic.correctionSum_le
#print axioms CollatzDeltaErgodic.log_iterate_sub_log_le
#print axioms CollatzDeltaErgodic.log_iterate_sub_log_le_cesaro
#print axioms CollatzDeltaErgodic.log_iterate_sub_log_le_coarse
#print axioms CollatzDeltaErgodic.collatzAcc_iterate_lt_of_oddCount_le_of_negative_coarse_slope
#print axioms CollatzDeltaErgodic.log_iterate_le_two_count
#print axioms CollatzDeltaErgodic.collatzAcc_iterate_lt_of_two_oddCount_lt
#print axioms CollatzDeltaErgodic.collatzAcc_iterate_le_of_two_oddCount_le
#print axioms CollatzDeltaErgodic.exists_collatzAcc_iterate_lt_of_eventually_oddCount_le
