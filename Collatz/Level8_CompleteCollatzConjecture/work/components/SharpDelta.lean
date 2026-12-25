import Mathlib

/-!
# Sharp correction-controlled bounds for the logarithmic gap

This autonomous Level 7 component proves only arithmetic consequences of an
integer cycle equation and the sharp correction inequality. It does not
assert either a Baker lower bound or the Collatz conjecture.
-/

set_option warningAsError true

namespace CollatzLevel7SharpDelta

/-- The signed logarithmic gap associated with exponents `k` and `S`. -/
noncomputable def logDelta (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- A strict power comparison forces the exponent comparison needed to cast
`k - S` without truncation. -/
theorem exponent_lt_of_three_pow_lt_two_pow {k S : ℕ}
    (hpow : 3 ^ S < 2 ^ k) : S < k := by
  by_contra! hks
  have hbase : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
  have hexponent : 3 ^ k ≤ 3 ^ S := Nat.pow_le_pow_right (by omega) hks
  omega

/-- Exact real cast of the Nat-subtraction cycle equation. -/
theorem cycle_equation_real {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C) :
    (n : ℝ) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) = (C : ℝ) := by
  have heqR : (n : ℝ) * (((2 ^ k - 3 ^ S : ℕ) : ℝ)) = (C : ℝ) := by
    exact_mod_cast heq
  rw [Nat.cast_sub hpow.le] at heqR
  norm_num at heqR ⊢
  exact heqR

/-- Exact real cast of the sharp correction bound. -/
theorem correction_bound_real {k S C : ℕ}
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    (C : ℝ) + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
  have hcorrR : ((C + 2 ^ k : ℕ) : ℝ) ≤
      ((3 ^ S * 2 ^ (k - S) : ℕ) : ℝ) := by exact_mod_cast hcorr
  norm_num at hcorrR ⊢
  exact hcorrR

/-- The sharp correction inequality gives a subtraction-free bound on the
positive exponential gap. -/
theorem scaled_gap_bound {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((n : ℝ) + 1) * ((2 : ℝ) ^ k - (3 : ℝ) ^ S) ≤
      (3 : ℝ) ^ S * ((2 : ℝ) ^ (k - S) - 1) := by
  have heqR := cycle_equation_real hpow heq
  have hcorrR := correction_bound_real hcorr
  nlinarith

/-- Dividing `scaled_gap_bound` by the positive quantities `3 ^ S` and `n+1`
gives the exact normalized-gap estimate. -/
theorem normalized_gap_le {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ h3 hn1]
  simpa [mul_comm] using scaled_gap_bound hpow heq hcorr

/-- For `n ≥ 3`, the normalized gap is at most `(2 ^ (k-S) - 1) / 4`. -/
theorem normalized_gap_le_quarter {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / 4 := by
  have hQ : (1 : ℝ) < (2 : ℝ) ^ (k - S) := by
    have hSk : S < k := exponent_lt_of_three_pow_lt_two_pow hpow
    have hpos : 0 < k - S := Nat.sub_pos_iff_lt.mpr hSk
    exact one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hpos)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply (normalized_gap_le hpow heq hcorr).trans
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by norm_num : (0 : ℝ) < 4)]
  nlinarith

/-- The normalized estimate is not weaker than the real correction bound:
it is exactly equivalent to it after the cycle equation is used. -/
theorem normalized_gap_le_iff_correction_real {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) ↔
    (C : ℝ) + (2 : ℝ) ^ k ≤ (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have heqR := cycle_equation_real hpow heq
  rw [div_le_div_iff₀ h3 hn1]
  constructor <;> intro h <;> nlinarith

/-- Consequently, the normalized estimate also implies the original Nat
correction bound. -/
theorem correction_bound_of_normalized_gap_le {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (h : ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≤
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1)) :
    C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S) := by
  have hR := (normalized_gap_le_iff_correction_real hpow heq).mp h
  exact_mod_cast hR

/-- Equality in the normalized estimate is likewise equivalent to equality
in the correction bound. -/
theorem normalized_gap_eq_iff_correction_real {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C) :
    ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S =
      ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) ↔
    (C : ℝ) + (2 : ℝ) ^ k = (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have heqR := cycle_equation_real hpow heq
  rw [div_eq_div_iff h3.ne' hn1.ne']
  constructor <;> intro h <;> nlinarith

/-- The logarithmic gap is exactly the logarithm of the power ratio. -/
theorem logDelta_eq_log_ratio (k S : ℕ) :
    logDelta k S = Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rfl

/-- Sharp logarithmic consequence of the correction bound, retaining `n`. -/
theorem logDelta_le_log_one_add {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S ≤ Real.log
      (1 + ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1)) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  rw [logDelta_eq_log_ratio]
  apply Real.log_le_log (by positivity)
  rw [hratio]
  nlinarith [normalized_gap_le hpow heq hcorr]

/-- The same sharp bound using only `k,S` after applying `n ≥ 3`. -/
theorem logDelta_le_log_quarter {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S ≤ Real.log
      (1 + ((2 : ℝ) ^ (k - S) - 1) / 4) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  rw [logDelta_eq_log_ratio]
  apply Real.log_le_log (by positivity)
  rw [hratio]
  nlinarith [normalized_gap_le_quarter hn hpow heq hcorr]

/-- The `n ≥ 3` logarithmic estimate in closed rational form. -/
theorem logDelta_le_log_two_pow_add_three_div_four {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S ≤ Real.log (((2 : ℝ) ^ (k - S) + 3) / 4) := by
  have hr : 1 + ((2 : ℝ) ^ (k - S) - 1) / 4 =
      ((2 : ℝ) ^ (k - S) + 3) / 4 := by ring
  rw [← hr]
  exact logDelta_le_log_quarter hn hpow heq hcorr

/-- If the correction inequality is an equality, then so is the sharp
logarithmic estimate retaining `n`. No Diophantine attainment is asserted. -/
theorem logDelta_eq_log_one_add_of_correction_eq {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k = 3 ^ S * 2 ^ (k - S)) :
    logDelta k S = Real.log
      (1 + ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1)) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  have hcorrR : (C : ℝ) + (2 : ℝ) ^ k =
      (3 : ℝ) ^ S * (2 : ℝ) ^ (k - S) := by exact_mod_cast hcorr
  have hnorm := (normalized_gap_eq_iff_correction_real hpow heq).mpr hcorrR
  rw [logDelta_eq_log_ratio, hratio, hnorm]

/-- The strict power comparison also makes the logarithmic gap positive. -/
theorem logDelta_pos_of_three_pow_lt_two_pow {k S : ℕ}
    (hpow : 3 ^ S < 2 ^ k) : 0 < logDelta k S := by
  have hpowR : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by exact_mod_cast hpow
  rw [logDelta_eq_log_ratio]
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ S)]
  simpa using hpowR

/-- Weaker linear bound, strict because `log(1+x) < x` for positive `x`. -/
theorem logDelta_lt_linear {k S n C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S < ((2 : ℝ) ^ (k - S) - 1) / ((n : ℝ) + 1) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hpowR : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by exact_mod_cast hpow
  have hgap : (0 : ℝ) < ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S :=
    div_pos (sub_pos.mpr hpowR) h3
  have hne : 1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S ≠ 1 := by
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (by linarith :
    (0 : ℝ) < 1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) hne
  have hratio : ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    field_simp [ne_of_gt h3]
    ring
  have hdelta : logDelta k S =
      Real.log (1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) := by
    rw [logDelta_eq_log_ratio, hratio]
  have hloglt : Real.log (1 + ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S) <
      ((2 : ℝ) ^ k - (3 : ℝ) ^ S) / (3 : ℝ) ^ S := by
    convert hlog using 1
    ring
  rw [hdelta]
  exact hloglt.trans_le (normalized_gap_le hpow heq hcorr)

/-- The requested explicit upper bound depending only on `k,S`. -/
theorem logDelta_lt_two_pow_sub_one_div_four {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S < ((2 : ℝ) ^ (k - S) - 1) / 4 := by
  have hQ : (1 : ℝ) < (2 : ℝ) ^ (k - S) := by
    have hSk : S < k := exponent_lt_of_three_pow_lt_two_pow hpow
    have hpos : 0 < k - S := Nat.sub_pos_iff_lt.mpr hSk
    exact one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hpos)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  apply (logDelta_lt_linear hpow heq hcorr).trans_le
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by norm_num : (0 : ℝ) < 4)]
  nlinarith

/-- A convenient weaker form with no subtraction in the numerator. -/
theorem logDelta_lt_two_pow_div_four {k S n C : ℕ} (hn : 3 ≤ n)
    (hpow : 3 ^ S < 2 ^ k)
    (heq : n * (2 ^ k - 3 ^ S) = C)
    (hcorr : C + 2 ^ k ≤ 3 ^ S * 2 ^ (k - S)) :
    logDelta k S < (2 : ℝ) ^ (k - S) / 4 := by
  have h := logDelta_lt_two_pow_sub_one_div_four hn hpow heq hcorr
  have hQ : (0 : ℝ) ≤ (2 : ℝ) ^ (k - S) := by positivity
  linarith

/-- Degenerate data show why the strict power comparison is indispensable:
all the other Nat hypotheses hold at `k=S=C=0`, but the strict bound would
assert `0 < 0`. -/
theorem degenerate_zero_data :
    3 ≤ (3 : ℕ) ∧
    3 * (2 ^ 0 - 3 ^ 0) = 0 ∧
    0 + 2 ^ 0 ≤ 3 ^ 0 * 2 ^ (0 - 0) ∧
    logDelta 0 0 = 0 ∧
    ((2 : ℝ) ^ (0 - 0) - 1) / 4 = 0 := by
  norm_num [logDelta]

end CollatzLevel7SharpDelta
