import Mathlib

/-!
Autonomous continued-fraction certificates for `log 2 / log 3`.
No Collatz cycle exclusion is asserted here.
-/

set_option warningAsError true
set_option exponentiation.threshold 60000
set_option maxRecDepth 1000000

namespace CollatzLevel6

/-- The logarithmic ratio occurring in the cycle equation. -/
noncomputable def logRatio : ℝ := Real.log 2 / Real.log 3

/-- A finite certified prefix of the regular continued-fraction algorithm.
The integer at each stage is the floor; the next stage is the reciprocal of
the fractional part. -/
inductive CFPrefix : ℝ → List ℤ → Prop
  | nil (x : ℝ) : CFPrefix x []
  | cons {x : ℝ} {a : ℤ} {l : List ℤ} :
      ⌊x⌋ = a → CFPrefix (Int.fract x)⁻¹ l → CFPrefix x (a :: l)

/-- Evaluate a finite regular continued fraction, with empty tail equal to zero. -/
def cfValue : List ℤ → ℚ
  | [] => 0
  | a :: l => (a : ℚ) + (cfValue l)⁻¹

namespace CFPrefix

theorem head_floor {x : ℝ} {a : ℤ} {l : List ℤ} (h : CFPrefix x (a :: l)) :
    ⌊x⌋ = a := by
  cases h with
  | cons ha _ => exact ha

theorem tail {x : ℝ} {a : ℤ} {l : List ℤ} (h : CFPrefix x (a :: l)) :
    CFPrefix (Int.fract x)⁻¹ l := by
  cases h with
  | cons _ htail => exact htail

theorem take {x : ℝ} {l : List ℤ} (h : CFPrefix x l) (n : ℕ) :
    CFPrefix x (l.take n) := by
  induction h generalizing n with
  | nil x => simpa using nil x
  | cons ha htail ih =>
      cases n with
      | zero => exact nil _
      | succ n => exact cons ha (ih n)

end CFPrefix

/-- A certified `(n+1)`-term prefix determines the `n`th rational convergent. -/
theorem convergent_eq_cfValue {x : ℝ} {a : ℤ} {l : List ℤ}
    (h : CFPrefix x (a :: l)) : x.convergent l.length = cfValue (a :: l) := by
  induction l generalizing x a with
  | nil =>
      cases h with
      | cons ha _ => simp [cfValue, ha]
  | cons b l ih =>
      cases h with
      | cons ha htail =>
          rw [List.length_cons, Real.convergent_succ, ha]
          have hnext := ih htail
          rw [hnext]
          rfl

/-- Positive coefficients after the head. This excludes artificial zero
continuations after a rational number has terminated. -/
def PositiveTail : List ℤ → Prop
  | [] => True
  | _ :: l => ∀ a ∈ l, 1 ≤ a

/-- Two real numbers with the same positive continued-fraction prefix transfer
that prefix to every intermediate real number. -/
theorem cfPrefix_of_between : ∀ {l : List ℤ}, PositiveTail l →
    ∀ {x y z : ℝ}, x ≤ y → y ≤ z → CFPrefix x l → CFPrefix z l → CFPrefix y l := by
  intro l
  induction l with
  | nil =>
      intro _ x y z _ _ _ _
      exact CFPrefix.nil y
  | cons a l ih =>
      intro hpos x y z hxy hyz hx hz
      have hax := hx.head_floor
      have haz := hz.head_floor
      have hlow : (a : ℝ) ≤ y := by
        calc
          (a : ℝ) ≤ x := by simpa [hax] using Int.floor_le x
          _ ≤ y := hxy
      have hupp : y < (a : ℝ) + 1 := by
        calc
          y ≤ z := hyz
          _ < (a : ℝ) + 1 := by simpa [haz] using Int.lt_floor_add_one z
      refine CFPrefix.cons (Int.floor_eq_iff.mpr ⟨hlow, hupp⟩) ?_
      cases l with
      | nil => exact CFPrefix.nil _
      | cons b m =>
          have hb : 1 ≤ b := hpos b (by simp)
          have hxb := hx.tail.head_floor
          have hzb := hz.tail.head_floor
          have hbx : (b : ℝ) ≤ (Int.fract x)⁻¹ := by
            simpa [hxb] using Int.floor_le (Int.fract x)⁻¹
          have hbz : (b : ℝ) ≤ (Int.fract z)⁻¹ := by
            simpa [hzb] using Int.floor_le (Int.fract z)⁻¹
          have hbR : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one hb)
          have htx : 0 < (Int.fract x)⁻¹ := lt_of_lt_of_le hbR hbx
          have htz : 0 < (Int.fract z)⁻¹ := lt_of_lt_of_le hbR hbz
          have hfx : 0 < Int.fract x := inv_pos.mp htx
          have hfz : 0 < Int.fract z := inv_pos.mp htz
          have hfxy : Int.fract x ≤ Int.fract y := by
            simp only [Int.fract, hax, Int.floor_eq_iff.mpr ⟨hlow, hupp⟩]
            exact sub_le_sub_right hxy _
          have hfyz : Int.fract y ≤ Int.fract z := by
            simp only [Int.fract, Int.floor_eq_iff.mpr ⟨hlow, hupp⟩, haz]
            exact sub_le_sub_right hyz _
          have hfy : 0 < Int.fract y := lt_of_lt_of_le hfx hfxy
          have hzy : (Int.fract z)⁻¹ ≤ (Int.fract y)⁻¹ :=
            inv_le_inv₀ hfz hfy |>.mpr hfyz
          have hyx : (Int.fract y)⁻¹ ≤ (Int.fract x)⁻¹ :=
            inv_le_inv₀ hfy hfx |>.mpr hfxy
          exact ih (fun c hc => hpos c (by simp [hc])) hzy hyx hz.tail hx.tail

/-- The first eleven partial quotients of `log 2 / log 3`. -/
def logPrefix : List ℤ := [0, 1, 1, 1, 2, 2, 3, 1, 5, 2, 23]

/-- The lower bracket has the desired finite continued-fraction prefix. -/
theorem cfPrefix_lower : CFPrefix (15601 / 24727 : ℝ) logPrefix := by
  unfold logPrefix
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  exact CFPrefix.nil _

/-- The upper rational bracket has the same certified finite prefix. -/
theorem cfPrefix_upper : CFPrefix (31867 / 50508 : ℝ) logPrefix := by
  unfold logPrefix
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  exact CFPrefix.nil _

/-- Exact integer power comparisons imply lower rational bounds on the logarithmic ratio. -/
theorem logRatio_gt_of_threePow_lt_twoPow {p q : ℕ} (hq : 0 < q)
    (h : 3 ^ p < 2 ^ q) : (p : ℝ) / q < logRatio := by
  have hR : (3 : ℝ) ^ p < (2 : ℝ) ^ q := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ p) hR
  rw [Real.log_pow, Real.log_pow] at hl
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  unfold logRatio
  rw [div_lt_div_iff₀ hqR hlog3]
  nlinarith

/-- Exact integer power comparisons imply upper rational bounds on the logarithmic ratio. -/
theorem logRatio_lt_of_twoPow_lt_threePow {p q : ℕ} (hq : 0 < q)
    (h : 2 ^ q < 3 ^ p) : logRatio < (p : ℝ) / q := by
  have hR : (2 : ℝ) ^ q < (3 : ℝ) ^ p := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ q) hR
  rw [Real.log_pow, Real.log_pow] at hl
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  unfold logRatio
  rw [div_lt_div_iff₀ hlog3 hqR]
  nlinarith

theorem logRatio_lower_bracket : (15601 : ℝ) / 24727 < logRatio := by
  apply logRatio_gt_of_threePow_lt_twoPow (by norm_num)
  decide

theorem logRatio_upper_bracket : logRatio < (31867 : ℝ) / 50508 := by
  apply logRatio_lt_of_twoPow_lt_threePow (by norm_num)
  decide

/-- The eleven requested partial quotients are certified for `GenContFract.of`. -/
theorem cfPrefix_logRatio : CFPrefix logRatio logPrefix := by
  exact cfPrefix_of_between (l := logPrefix) (x := (15601 : ℝ) / 24727)
    (y := logRatio) (z := (31867 : ℝ) / 50508)
    (by norm_num [PositiveTail, logPrefix])
    logRatio_lower_bracket.le logRatio_upper_bracket.le cfPrefix_lower cfPrefix_upper

/-- Transfer a certified prefix to Mathlib's `GenContFract.of` convergents. -/
theorem convs_eq_cfValue {x : ℝ} {a : ℤ} {l : List ℤ}
    (h : CFPrefix x (a :: l)) :
    (GenContFract.of x).convs l.length = (cfValue (a :: l) : ℝ) := by
  rw [Real.convs_eq_convergent, convergent_eq_cfValue h]

/-- The requested convergents, in Mathlib's indexing (the head has index zero). -/
theorem convs_logRatio_0 :
    (GenContFract.of logRatio).convs 0 = ((0 / 1 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 1) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_1 :
    (GenContFract.of logRatio).convs 1 = ((1 / 1 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 2) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_2 :
    (GenContFract.of logRatio).convs 2 = ((1 / 2 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 3) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_3 :
    (GenContFract.of logRatio).convs 3 = ((2 / 3 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 4) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_4 :
    (GenContFract.of logRatio).convs 4 = ((5 / 8 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 5) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_5 :
    (GenContFract.of logRatio).convs 5 = ((12 / 19 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 6) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_6 :
    (GenContFract.of logRatio).convs 6 = ((41 / 65 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 7) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_7 :
    (GenContFract.of logRatio).convs 7 = ((53 / 84 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 8) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_8 :
    (GenContFract.of logRatio).convs 8 = ((306 / 485 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 9) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_9 :
    (GenContFract.of logRatio).convs 9 = ((665 / 1054 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 10) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_10 :
    (GenContFract.of logRatio).convs 10 = ((15601 / 24727 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 11) using 1 <;>
    norm_num [logPrefix, cfValue]

/-- The reduced denominator of a natural-number quotient divides the original
positive denominator; no coprimality assumption is needed. -/
theorem den_natCast_div_dvd (S k : ℕ) : ((S : ℚ) / (k : ℚ)).den ∣ k := by
  have h : ((Rat.divInt (S : ℤ) (k : ℤ)).den : ℤ) ∣ (k : ℤ) := Rat.den_dvd _ _
  have hn : (Rat.divInt (S : ℤ) (k : ℤ)).den ∣ k := by exact_mod_cast h
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hn

/-- Legendre's theorem for an unreduced natural-number quotient. A bound using
`k` is stronger than the installed theorem's bound using `q.den`. -/
theorem exists_convs_eq_natCast_div {ξ : ℝ} (S k : ℕ) (hk : 0 < k)
    (h : |ξ - (((S : ℚ) / (k : ℚ)) : ℝ)| < 1 / (2 * (k : ℝ) ^ 2)) :
    ∃ n, (GenContFract.of ξ).convs n = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  have h' : |ξ - ((((S : ℚ) / (k : ℚ)) : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using h
  have hd : ((S : ℚ) / (k : ℚ)).den ∣ k := den_natCast_div_dvd S k
  have hdle : ((S : ℚ) / (k : ℚ)).den ≤ k := Nat.le_of_dvd hk hd
  have hdpos : (0 : ℝ) < ((S : ℚ) / (k : ℚ)).den := by
    exact_mod_cast ((S : ℚ) / (k : ℚ)).den_pos
  have hdleR : (((S : ℚ) / (k : ℚ)).den : ℝ) ≤ k := by exact_mod_cast hdle
  have hsq : 2 * (((S : ℚ) / (k : ℚ)).den : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by
    nlinarith
  have hfrac : 1 / (2 * (k : ℝ) ^ 2) ≤
      1 / (2 * (((S : ℚ) / (k : ℚ)).den : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hsq
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat (ξ := ξ)
    (q := (S : ℚ) / (k : ℚ)) (lt_of_lt_of_le h' hfrac)
  refine ⟨n, ?_⟩
  simpa only [Rat.cast_div, Rat.cast_natCast] using hn

/-- Exact division identity for the logarithmic error. -/
theorem logRatio_sub_natCast_div {S k : ℕ} (hk : 0 < k) :
    logRatio - (S : ℝ) / (k : ℝ) =
      ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) /
        ((k : ℝ) * Real.log 3) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hlog3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold logRatio
  field_simp

/-- Conditional Legendre reduction from the exact Level 3 logarithmic gap.
The scale hypothesis is equivalent to comparing the correction-factor error
with `1 / (2*k^2)`; it deliberately retains `C` and `3^S`. -/
theorem exists_convs_of_log_gap_of_scale {S k n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n)
    (hgap0 : 0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3)
    (hgap : (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
      (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S))
    (hscale : 2 * (C : ℝ) * (k : ℝ) ≤
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of logRatio).convs j = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  apply exists_convs_eq_natCast_div S k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < (k : ℝ) * Real.log 3 := mul_pos hkR hlog3
  rw [show (((S : ℚ) / (k : ℚ)) : ℝ) = (S : ℝ) / (k : ℝ) by
    simp only [Rat.cast_natCast]]
  rw [logRatio_sub_natCast_div hk, abs_of_pos (div_pos hgap0 hden)]
  calc
    ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) /
          ((k : ℝ) * Real.log 3) <
        ((C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S)) /
          ((k : ℝ) * Real.log 3) :=
      div_lt_div_of_pos_right hgap hden
    _ = (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S * ((k : ℝ) * Real.log 3)) :=
      div_div _ _ _
    _ ≤ 1 / (2 * (k : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hs := mul_le_mul_of_nonneg_right hscale hkR.le
      nlinarith

/-- The simplified threshold is valid only with an independent correction
comparison `C ≤ 3^S`. The weaker, commonly quoted `n*log 3 > 2*k` implies the
non-strict scale hypothesis used here. -/
theorem exists_convs_of_log_gap_of_correction_le {S k n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n)
    (hgap0 : 0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3)
    (hgap : (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
      (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S))
    (hC : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hthreshold : 2 * (k : ℝ) ≤ (n : ℝ) * Real.log 3) :
    ∃ j, (GenContFract.of logRatio).convs j = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  apply exists_convs_of_log_gap_of_scale hk hn hgap0 hgap
  have h₁ := mul_le_mul_of_nonneg_right hC
    (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hthreshold
    (show (0 : ℝ) ≤ (3 : ℝ) ^ S by positivity)
  nlinarith

end CollatzLevel6

#print axioms CollatzLevel6.cfPrefix_logRatio
#print axioms CollatzLevel6.convs_logRatio_0
#print axioms CollatzLevel6.convs_logRatio_1
#print axioms CollatzLevel6.convs_logRatio_2
#print axioms CollatzLevel6.convs_logRatio_3
#print axioms CollatzLevel6.convs_logRatio_4
#print axioms CollatzLevel6.convs_logRatio_5
#print axioms CollatzLevel6.convs_logRatio_6
#print axioms CollatzLevel6.convs_logRatio_7
#print axioms CollatzLevel6.convs_logRatio_8
#print axioms CollatzLevel6.convs_logRatio_9
#print axioms CollatzLevel6.convs_logRatio_10
#print axioms CollatzLevel6.exists_convs_eq_natCast_div
#print axioms CollatzLevel6.exists_convs_of_log_gap_of_scale
#print axioms CollatzLevel6.exists_convs_of_log_gap_of_correction_le
