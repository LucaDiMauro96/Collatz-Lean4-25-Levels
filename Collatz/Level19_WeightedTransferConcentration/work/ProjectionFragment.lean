import Mathlib

set_option warningAsError true

open scoped BigOperators

namespace CollatzWeightedTransfer

/-- The constant-one vector, kept separate from the transfer development. -/
def constantOne (ι : Type*) : ι → ℚ := fun _ => 1

/-- A rank-one operator with right factor `constantOne` and left factor `w`. -/
def probabilityProjection {ι : Type*} [Fintype ι] (w μ : ι → ℚ) : ι → ℚ :=
  fun _ => ∑ i, w i * μ i

lemma probabilityProjection_constantOne {ι : Type*} [Fintype ι] (w : ι → ℚ)
    (hw : ∑ i, w i = 1) :
    probabilityProjection w (constantOne ι) = constantOne ι := by
  funext r
  change (∑ i, w i * 1) = 1
  simpa using hw

lemma probabilityProjection_idempotent {ι : Type*} [Fintype ι] (w : ι → ℚ)
    (hw : ∑ i, w i = 1) (μ : ι → ℚ) :
    probabilityProjection w (probabilityProjection w μ) = probabilityProjection w μ := by
  funext r
  change (∑ i, w i * (∑ j, w j * μ j)) = ∑ j, w j * μ j
  rw [← Finset.sum_mul, hw, one_mul]

lemma probabilityProjection_eq_zero_of_weighted_sum_eq_zero {ι : Type*} [Fintype ι]
    (w μ : ι → ℚ) (hμ : ∑ i, w i * μ i = 0) :
    probabilityProjection w μ = 0 := by
  funext r
  change (∑ i, w i * μ i) = 0
  exact hμ

/-- Scalar used to normalize a transfer with right eigenvalue `(1 + lambda) / 2`. -/
def normalizedFactor (lambda : ℚ) : ℚ := 2 / (1 + lambda)

lemma normalizedFactor_pos {lambda : ℚ} (hlambda : 0 < lambda) : 0 < normalizedFactor lambda := by
  unfold normalizedFactor
  exact div_pos (by norm_num) (by linarith)

lemma normalizedFactor_lt_one_iff {lambda : ℚ} (hlambda : 0 < lambda) :
    normalizedFactor lambda < 1 ↔ 1 < lambda := by
  constructor
  · intro h
    have h' := (div_lt_one (by linarith : (0 : ℚ) < 1 + lambda)).mp h
    linarith
  · intro h
    apply (div_lt_one (by linarith : (0 : ℚ) < 1 + lambda)).mpr
    linarith

lemma one_lt_normalizedFactor_iff {lambda : ℚ} (hlambda : 0 < lambda) :
    1 < normalizedFactor lambda ↔ lambda < 1 := by
  constructor
  · intro h
    have h' := (one_lt_div (by linarith : (0 : ℚ) < 1 + lambda)).mp h
    linarith
  · intro h
    apply (one_lt_div (by linarith : (0 : ℚ) < 1 + lambda)).mpr
    linarith

lemma normalizedFactor_one : normalizedFactor 1 = 1 := by
  norm_num [normalizedFactor]

lemma normalizedFactor_three_halves : normalizedFactor (3 / 2) = 4 / 5 := by
  norm_num [normalizedFactor]

lemma normalizedFactor_two : normalizedFactor 2 = 2 / 3 := by
  norm_num [normalizedFactor]

/-- Small integer certificates for the elementary Chernoff estimates. -/
lemma chernoff_integer_certificates :
    3 ^ 3 < 2 ^ 5 ∧ 3 ^ 5 < 2 ^ (5 + 3) ∧ 5 ^ 5 < 2 ^ (10 - 3) * 3 ^ 3 := by
  norm_num

end CollatzWeightedTransfer

namespace CollatzWeightedTransfer

lemma chernoff_rate_two_certificate :
    (1 + 2 : ℚ) ^ 8 ≤ (39 / 40 : ℚ) ^ 8 * 2 ^ 8 * 2 ^ 5 := by
  norm_num

lemma chernoff_rate_threeHalves_certificate :
    (1 + 3 / 2 : ℚ) ^ 8 ≤ (39 / 40 : ℚ) ^ 8 * 2 ^ 8 * (3 / 2 : ℚ) ^ 5 := by
  norm_num

end CollatzWeightedTransfer
