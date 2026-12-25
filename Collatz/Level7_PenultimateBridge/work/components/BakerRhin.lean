import Mathlib

/-!
# Level 7: elementary Baker/Rhin interface audit

This autonomous component proves only algebraic normalizations and the exact
same-witness comparison needed for a conditional cycle exclusion. The two
propositions `ExponentialTwoLogBound` and `OddCountPolynomialBound` are input
shapes, not theorems asserted here. In particular, this file does not claim to
formalize Matveev's, Baker's, or Rhin's theorem, and it proves nothing
unconditional about Collatz cycles.
-/

set_option warningAsError true

namespace CollatzLevel7BakerRhinAudit

noncomputable section

/-- The two-term logarithmic form attached to exponents `k` and `S`. -/
def logGap (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The requested polynomial lower-bound tail, with no finite-cycle exclusion
silently included. The power is `Real.rpow`, since `κ : ℝ`. -/
def EffectiveBakerLogLinearTail (c κ : ℝ) (K0 : ℕ) : Prop :=
  0 < c ∧ 0 < κ ∧
    ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k → 3 ^ S < 2 ^ k →
      c / (k : ℝ) ^ κ ≤ logGap k S

/-- Input shape of an explicit exponential lower bound with coefficient height
`max k S`. This is a hypothesis interface, not a proved theorem. -/
def ExponentialTwoLogBound (A : ℝ) : Prop :=
  ∀ k S : ℕ, 0 < k → 0 < S → logGap k S ≠ 0 →
    Real.exp (-A * (1 + Real.log (max k S : ℕ))) < |logGap k S|

/-- Input shape normalized using the odd count `S`. Any application to actual
cycle data must separately justify that this input is available on that data. -/
def OddCountPolynomialBound (a κ : ℝ) : Prop :=
  0 < a ∧ 0 < κ ∧
    ∀ k S : ℕ, 0 < k → 0 < S → logGap k S ≠ 0 →
      a / (S : ℝ) ^ κ < |logGap k S|

/-- Exact conversion of the Matveev-shaped exponential expression to a
polynomial denominator. -/
theorem exp_neg_mul_one_add_log (A B : ℝ) (hB : 0 < B) :
    Real.exp (-A * (1 + Real.log B)) = Real.exp (-A) / B ^ A := by
  rw [Real.rpow_def_of_pos hB, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-- The strict power inequality implies both positivity and nonvanishing of the
logarithmic form. -/
theorem logGap_pos_of_pow {k S : ℕ} (hpow : 3 ^ S < 2 ^ k) : 0 < logGap k S := by
  have hpowR : ((3 ^ S : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hpow
  have hlog := Real.log_lt_log (by positivity) hpowR
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  exact sub_pos.mpr hlog

/-- If `r * S ≤ k`, an `S^-κ` lower bound yields an `k^-κ` lower bound with
constant multiplied by `r^κ`. -/
theorem renormalize_oddCount {a κ r k S g : ℝ}
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hk : 0 < k) (hS : 0 < S)
    (hratio : r * S ≤ k) (hg : a / S ^ κ ≤ g) :
    a * r ^ κ / k ^ κ ≤ g := by
  have hrk : r ≤ k / S := (le_div_iff₀ hS).2 hratio
  have hp := Real.rpow_le_rpow hr hrk hκ
  rw [Real.div_rpow hk.le hS.le] at hp
  have hkpow : 0 < k ^ κ := Real.rpow_pos_of_pos hk κ
  have hSpow : 0 < S ^ κ := Real.rpow_pos_of_pos hS κ
  calc
    a * r ^ κ / k ^ κ = (a / k ^ κ) * r ^ κ := by ring
    _ ≤ (a / k ^ κ) * (k ^ κ / S ^ κ) := by
      exact mul_le_mul_of_nonneg_left hp (by positivity)
    _ = a / S ^ κ := by
      field_simp [ne_of_gt hkpow, ne_of_gt hSpow]
    _ ≤ g := hg

/-- An exponential lower bound with parameter `A` gives exactly the requested
polynomial tail with `c = exp (-A)` and `κ = A`. No finite exceptional set is
handled by this theorem. -/
theorem effectiveTail_of_exponential {A : ℝ} (hA : 0 < A)
    (h : ExponentialTwoLogBound A) (K0 : ℕ) :
    EffectiveBakerLogLinearTail (Real.exp (-A)) A K0 := by
  refine ⟨Real.exp_pos _, hA, ?_⟩
  intro k S _hk0 hS hSk hpow
  have hk : 0 < k := by omega
  have hSpos : 0 < S := by omega
  have hgap : 0 < logGap k S := logGap_pos_of_pow hpow
  have hlow := h k S hk hSpos (ne_of_gt hgap)
  rw [abs_of_pos hgap, max_eq_left hSk] at hlow
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [exp_neg_mul_one_add_log A (k : ℝ) hkR] at hlow
  exact hlow.le

/-- The explicit two-logarithm specialization recorded in the current Tau Ceti
roadmap has `A = 800000000`. The argument `h` remains an external input. -/
theorem effectiveTail_of_matveev_eight_eight
    (h : ExponentialTwoLogBound 800000000) (K0 : ℕ) :
    EffectiveBakerLogLinearTail (Real.exp (-800000000)) 800000000 K0 :=
  effectiveTail_of_exponential (by norm_num) h K0

/-- An odd-count lower bound also gives a `k`-normalized tail. The sign
`3^S < 2^k` supplies the necessary lower ratio `k/S > log 3 / log 2`. -/
theorem effectiveTail_of_oddCount {a κ : ℝ}
    (h : OddCountPolynomialBound a κ) (K0 : ℕ) :
    EffectiveBakerLogLinearTail
      (a * (Real.log 3 / Real.log 2) ^ κ) κ K0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hratio_pos : 0 < Real.log 3 / Real.log 2 := div_pos hlog3 hlog2
  refine ⟨mul_pos h.1 (Real.rpow_pos_of_pos hratio_pos κ), h.2.1, ?_⟩
  intro k S _hk0 hS hSk hpow
  have hk : 0 < k := by omega
  have hSpos : 0 < S := by omega
  have hgap : 0 < logGap k S := logGap_pos_of_pow hpow
  have hlow := h.2.2 k S hk hSpos (ne_of_gt hgap)
  rw [abs_of_pos hgap] at hlow
  have hratio : (Real.log 3 / Real.log 2) * (S : ℝ) ≤ (k : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog2]
    have hgap' : (S : ℝ) * Real.log 3 < (k : ℝ) * Real.log 2 :=
      sub_pos.mp hgap
    nlinarith
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hSpos
  exact renormalize_oddCount h.1.le h.2.1.le hratio_pos.le hkR hSR
    hratio hlow.le

/-- The constants in Simons--de Weger's application of Rhin obey the exact
normalization identity `exp (-κρ) * (exp ρ)^κ = 1`. -/
theorem rhin_normalizing_constant :
    Real.exp (-(133 / 10 : ℝ) * (46057 / 100000 : ℝ)) *
      (Real.exp (46057 / 100000 : ℝ)) ^ (133 / 10 : ℝ) = 1 := by
  rw [← Real.exp_mul, ← Real.exp_add]
  have hz : -(133 / 10 : ℝ) * (46057 / 100000 : ℝ) +
      (46057 / 100000 : ℝ) * (133 / 10 : ℝ) = 0 := by ring
  rw [hz, Real.exp_zero]

/-- The additional same-witness comparison which is not supplied by a lower
bound for a linear form. `Admissible` should be actual nontrivial cycle data;
`Upper` must bound the logarithmic gap of that same data from above. -/
def SameWitnessComparison (c κ : ℝ)
    (Admissible : ℕ → ℕ → ℕ → Prop) (Upper : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ n k S, Admissible n k S → Upper n k S ≤ c / (k : ℝ) ^ κ

/-- The strict linear upper envelope derived from the sharp correction bound
for `n ≥ 3`. The unused starting-point argument is intentional: this envelope
depends only on `k,S`. -/
def SharpLinearUpper (_n k S : ℕ) : ℝ :=
  ((2 : ℝ) ^ (k - S) - 1) / 4

/-- Minimal sufficient additional comparison when the sharp correction bound
is used in its strict linear form. It must be restricted to, and proved for,
the same actual cycle data as the lower and upper gap estimates. -/
def SharpCorrectionComparison (c κ : ℝ)
    (Admissible : ℕ → ℕ → ℕ → Prop) : Prop :=
  SameWitnessComparison c κ Admissible SharpLinearUpper

/-- A polynomial lower bound and a strict upper bound exclude an admissible
witness only after the explicit reverse comparison is supplied. -/
theorem no_gap_of_sameWitnessComparison {c κ : ℝ}
    {Admissible : ℕ → ℕ → ℕ → Prop} {Upper : ℕ → ℕ → ℕ → ℝ}
    (hlower : ∀ n k S, Admissible n k S → c / (k : ℝ) ^ κ ≤ logGap k S)
    (hupper : ∀ n k S, Admissible n k S → logGap k S < Upper n k S)
    (hcompare : SameWitnessComparison c κ Admissible Upper)
    {n k S : ℕ} (hadmissible : Admissible n k S) : False := by
  have hlo := hlower n k S hadmissible
  have hup := hupper n k S hadmissible
  have hcmp := hcompare n k S hadmissible
  linarith

#print axioms exp_neg_mul_one_add_log
#print axioms logGap_pos_of_pow
#print axioms renormalize_oddCount
#print axioms effectiveTail_of_exponential
#print axioms effectiveTail_of_matveev_eight_eight
#print axioms effectiveTail_of_oddCount
#print axioms rhin_normalizing_constant
#print axioms no_gap_of_sameWitnessComparison

end

end CollatzLevel7BakerRhinAudit
