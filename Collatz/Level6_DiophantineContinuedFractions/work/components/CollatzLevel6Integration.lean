import Mathlib

/-!
# Level 6 integration helpers: rational slopes and logarithmic cycle errors

This autonomous component uses only Mathlib. It proves reductions from an
integer cycle equation; it does not assert the Collatz conjecture. The
numerator-one estimate is explicitly conditional on `C ≤ 3^S`.
-/

namespace CollatzLevel6Integration

set_option warningAsError true

noncomputable section

/-- The real ratio usually denoted `log 2 / log 3`. -/
def logTwoOverLogThree : ℝ := Real.log 2 / Real.log 3

/-- The signed logarithmic gap associated with exponents `k` and `S`. -/
def cycleLogGap (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The rational slope `S / k`, before casting it to a real number. -/
def rationalSlope (S k : ℕ) : ℚ := (S : ℚ) / (k : ℚ)

@[simp] theorem ratCast_rationalSlope (S k : ℕ) :
    ((rationalSlope S k : ℚ) : ℝ) = (S : ℝ) / (k : ℝ) := by
  norm_num [rationalSlope]

/-- Reduction can only decrease the denominator of the presentation `S / k`. -/
theorem rationalSlope_den_dvd (S k : ℕ) : (rationalSlope S k).den ∣ k := by
  have h := Rat.den_dvd (S : ℤ) (k : ℤ)
  rw [Rat.divInt_eq_div] at h
  apply Int.ofNat_dvd.mp
  simpa only [Int.cast_natCast, rationalSlope] using h

theorem rationalSlope_den_le (S k : ℕ) (hk : 0 < k) :
    (rationalSlope S k).den ≤ k :=
  Nat.le_of_dvd hk (rationalSlope_den_dvd S k)

/-- For a coprime presentation, the reduced denominator is exactly `k`. -/
theorem rationalSlope_den_eq_of_coprime {S k : ℕ} (hk : 0 < k)
    (hcoprime : Nat.Coprime S k) : (rationalSlope S k).den = k := by
  have h := Rat.den_div_eq_of_coprime (a := (S : ℤ)) (b := (k : ℤ))
    (by exact_mod_cast hk) (by simpa using hcoprime)
  apply Nat.cast_injective (R := ℤ)
  simpa only [Int.cast_natCast, rationalSlope] using h

/-- Positivity of the denominator logarithm, in a reusable form. -/
theorem logThree_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem logThree_ne_zero : Real.log 3 ≠ 0 := ne_of_gt logThree_pos

/-- Expand the gap as the logarithm of the exact power ratio. -/
theorem cycleLogGap_eq_log_div (k S : ℕ) :
    cycleLogGap k S = Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rfl

/-- Exact rational-slope error formula; no correction bound is needed. -/
theorem logRatio_sub_slope (k S : ℕ) (hk : 0 < k) :
    logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ) =
      cycleLogGap k S / ((k : ℝ) * Real.log 3) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [ratCast_rationalSlope]
  unfold logTwoOverLogThree cycleLogGap
  field_simp [ne_of_gt hkR, logThree_ne_zero]

/-- A strict power inequality is exactly the sign input for the logarithmic
gap. -/
theorem cycleLogGap_pos_of_power_lt {k S : ℕ}
    (hpow : (3 : ℝ) ^ S < (2 : ℝ) ^ k) : 0 < cycleLogGap k S := by
  rw [cycleLogGap_eq_log_div]
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ S)]
  simpa using hpow

/-- From `3^S < 2^k`, the rational slope is strictly below `log 2 / log 3`. -/
theorem slope_lt_logRatio_of_power_lt {k S : ℕ} (hk : 0 < k)
    (hpow : (3 : ℝ) ^ S < (2 : ℝ) ^ k) :
    ((rationalSlope S k : ℚ) : ℝ) < logTwoOverLogThree := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have heq := logRatio_sub_slope k S hk
  have hpos : 0 < cycleLogGap k S / ((k : ℝ) * Real.log 3) :=
    div_pos (cycleLogGap_pos_of_power_lt hpow) (mul_pos hkR logThree_pos)
  linarith

/-- The Level 3 logarithmic consequence of the integer cycle equation,
restated with the local gap definition. -/
theorem cycleLogGap_bounds_int {k S n : ℕ} {C : ℤ} (hk : 0 < k) (hn : 0 < n)
    (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    0 < cycleLogGap k S ∧
      cycleLogGap k S < (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hB : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hCR : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hne : (2 : ℕ) ^ k ≠ 3 ^ S := by
    intro h
    have hmod := congrArg (· % 2) h
    simp [Nat.pow_mod, Nat.ne_of_gt hk] at hmod
  have hneR : (2 : ℝ) ^ k ≠ (3 : ℝ) ^ S := by
    exact_mod_cast hne
  have hBA_le : (3 : ℝ) ^ S ≤ (2 : ℝ) ^ k := by
    apply le_of_mul_le_mul_right _ hnR
    rw [hcycleR]
    exact le_add_of_nonneg_right hCR
  have hBA : (3 : ℝ) ^ S < (2 : ℝ) ^ k :=
    lt_of_le_of_ne hBA_le (Ne.symm hneR)
  have hx : (1 : ℝ) < (2 : ℝ) ^ k / (3 : ℝ) ^ S := by
    rw [lt_div_iff₀ hB]
    simpa using hBA
  have hlog := Real.log_lt_sub_one_of_pos
    (div_pos hA hB) (ne_of_gt hx)
  have hratio : (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) =
      (2 : ℝ) ^ k / (3 : ℝ) ^ S - 1 := by
    field_simp
    nlinarith
  have hlogform : Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      cycleLogGap k S := by
    symm
    exact cycleLogGap_eq_log_div k S
  rw [hratio, ← hlogform]
  exact ⟨Real.log_pos hx, hlog⟩

/-- The integer cycle equation puts the rational slope strictly below
`log 2 / log 3`. -/
theorem cycle_slope_lt_logRatio_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    ((rationalSlope S k : ℚ) : ℝ) < logTwoOverLogThree := by
  obtain ⟨hgap, _⟩ := cycleLogGap_bounds_int hk hn hC hcycle
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < cycleLogGap k S / ((k : ℝ) * Real.log 3) :=
    div_pos hgap (mul_pos hkR logThree_pos)
  have heq := logRatio_sub_slope k S hk
  linarith

/-- Exact absolute-error formula, including its sign. -/
theorem cycle_abs_logRatio_sub_slope_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| =
      cycleLogGap k S / ((k : ℝ) * Real.log 3) := by
  obtain ⟨hgap, _⟩ := cycleLogGap_bounds_int hk hn hC hcycle
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [logRatio_sub_slope k S hk,
    abs_of_pos (div_pos hgap (mul_pos hkR logThree_pos))]

/-- The valid correction-dependent error estimate. -/
theorem cycle_logRatio_error_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      (C : ℝ) / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3)) := by
  obtain ⟨hgap, hbound⟩ := cycleLogGap_bounds_int hk hn hC hcycle
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [cycle_abs_logRatio_sub_slope_int hk hn hC hcycle]
  calc
    cycleLogGap k S / ((k : ℝ) * Real.log 3) <
        ((C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S)) /
          ((k : ℝ) * Real.log 3) :=
      div_lt_div_of_pos_right hbound (mul_pos hkR logThree_pos)
    _ = (C : ℝ) / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3)) := by
      rw [div_div]

/-- A denominator-free sufficient condition for the Legendre target. It keeps
the correction factor and is equivalent, after positive cross multiplication,
to `n > 2*k*C / (3^S*log 3)`. -/
theorem logRatio_error_lt_legendre_of_threshold {k S n : ℕ} {C : ℝ}
    (hk : 0 < k) (hn : 0 < n)
    (hthreshold : 2 * (k : ℝ) * C <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3)
    (herror : |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      C / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3))) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hleft : 0 < ((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3) := by
    positivity
  have hright : 0 < 2 * (k : ℝ) ^ 2 := by positivity
  apply herror.trans
  rw [div_lt_div_iff₀ hleft hright]
  have hmul := mul_lt_mul_of_pos_left hthreshold hkR
  nlinarith

/-- The general correction-dependent Legendre error reduction. -/
theorem cycle_legendre_error_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hthreshold : 2 * (k : ℝ) * (C : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
  exact logRatio_error_lt_legendre_of_threshold hk hn hthreshold
    (cycle_logRatio_error_int hk hn hC hcycle)

/-- Conditional numerator-one estimate. The extra hypothesis `C ≤ 3^S` is
not derived from the sharp Level 3 correction bound. -/
theorem cycle_logRatio_error_lt_one_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / ((n : ℝ) * (k : ℝ) * Real.log 3) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (cycle_logRatio_error_int hk hn hC hcycle).trans_le
  have hleft : 0 < ((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3) := by
    positivity
  have hright : 0 < (n : ℝ) * (k : ℝ) * Real.log 3 := by positivity
  rw [div_le_div_iff₀ hleft hright]
  have hmul := mul_le_mul_of_nonneg_left hsmall hright.le
  nlinarith

/-- Under `C ≤ 3^S`, the familiar threshold `n > 2*k/log 3` is sufficient for
Legendre's approximation hypothesis. -/
theorem cycle_legendre_error_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hnlarge : 2 * (k : ℝ) / Real.log 3 < (n : ℝ)) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
  apply cycle_legendre_error_int hk hn hC hcycle
  have hbase : 2 * (k : ℝ) < (n : ℝ) * Real.log 3 :=
    (div_lt_iff₀ logThree_pos).mp hnlarge
  have hmul := mul_lt_mul_of_pos_right hbase (show (0 : ℝ) < 3 ^ S by positivity)
  have hsmallmul := mul_le_mul_of_nonneg_left hsmall
    (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
  nlinarith

/-- Pass from the natural presentation denominator `k` to the denominator of
the reduced rational. No coprimality hypothesis is needed. -/
theorem logRatio_legendre_error_reduced_denominator {k S : ℕ} (hk : 0 < k)
    (herror : |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2)) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * ((rationalSlope S k).den : ℝ) ^ 2) := by
  apply herror.trans_le
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hdR : (0 : ℝ) < (rationalSlope S k).den := by
    exact_mod_cast (rationalSlope S k).den_pos
  have hdk : ((rationalSlope S k).den : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast rationalSlope_den_le S k hk
  have hsquares : 2 * ((rationalSlope S k).den : ℝ) ^ 2 ≤
      2 * (k : ℝ) ^ 2 := by
    gcongr
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ) ^ 2)
    (by positivity : 0 < 2 * ((rationalSlope S k).den : ℝ) ^ 2)]
  nlinarith

/-- Direct application of the installed `Real.exists_convs_eq_rat` API, with
the fully correction-dependent threshold. -/
theorem cycle_exists_convs_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hthreshold : 2 * (k : ℝ) * (C : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of logTwoOverLogThree).convs j =
      ((rationalSlope S k : ℚ) : ℝ) := by
  apply Real.exists_convs_eq_rat
  exact logRatio_legendre_error_reduced_denominator hk
    (cycle_legendre_error_int hk hn hC hcycle hthreshold)

/-- Numerator-one special case of the same convergent reduction. -/
theorem cycle_exists_convs_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hnlarge : 2 * (k : ℝ) / Real.log 3 < (n : ℝ)) :
    ∃ j, (GenContFract.of logTwoOverLogThree).convs j =
      ((rationalSlope S k : ℚ) : ℝ) := by
  apply Real.exists_convs_eq_rat
  exact logRatio_legendre_error_reduced_denominator hk
    (cycle_legendre_error_of_correction_le hk hn hC hcycle hsmall hnlarge)

end

end CollatzLevel6Integration

#print axioms CollatzLevel6Integration.rationalSlope_den_dvd
#print axioms CollatzLevel6Integration.rationalSlope_den_le
#print axioms CollatzLevel6Integration.rationalSlope_den_eq_of_coprime
#print axioms CollatzLevel6Integration.logRatio_sub_slope
#print axioms CollatzLevel6Integration.cycleLogGap_pos_of_power_lt
#print axioms CollatzLevel6Integration.slope_lt_logRatio_of_power_lt
#print axioms CollatzLevel6Integration.cycleLogGap_bounds_int
#print axioms CollatzLevel6Integration.cycle_slope_lt_logRatio_int
#print axioms CollatzLevel6Integration.cycle_abs_logRatio_sub_slope_int
#print axioms CollatzLevel6Integration.cycle_logRatio_error_int
#print axioms CollatzLevel6Integration.logRatio_error_lt_legendre_of_threshold
#print axioms CollatzLevel6Integration.cycle_legendre_error_int
#print axioms CollatzLevel6Integration.cycle_logRatio_error_lt_one_of_correction_le
#print axioms CollatzLevel6Integration.cycle_legendre_error_of_correction_le
#print axioms CollatzLevel6Integration.logRatio_legendre_error_reduced_denominator
#print axioms CollatzLevel6Integration.cycle_exists_convs_int
#print axioms CollatzLevel6Integration.cycle_exists_convs_of_correction_le
