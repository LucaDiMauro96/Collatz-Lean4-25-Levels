/- Fixed spectral consequences and the additional one-half normalization.
   Append after GeneralCollapse.inc.lean and RankOne.inc.lean. -/

namespace CollatzWeightedTransfer

open scoped BigOperators
open scoped Matrix

/-- The dominant right-eigenvector identity, with every premise discharged. -/
theorem weightedMatrix_pow_mulVec_ones_general (K : ℕ) (lambda : ℚ) :
    weightedMatrix K lambda ^ K *ᵥ ones K = ((1 + lambda) / 2) ^ K • ones K :=
  weightedMatrix_pow_mulVec_ones K lambda (weightedMatrix_power_rankOne K lambda)
    (sum_cycleOdds_pow lambda K)

/-- The matching left-eigenvector identity. -/
theorem oddWeight_vecMul_weightedMatrix_pow_general (K : ℕ) (lambda : ℚ) :
    oddWeight K lambda ᵥ* (weightedMatrix K lambda ^ K) =
      ((1 + lambda) / 2) ^ K • oddWeight K lambda :=
  oddWeight_vecMul_weightedMatrix_pow K lambda (weightedMatrix_power_rankOne K lambda)
    (sum_cycleOdds_pow lambda K)

/-- The normalized time-`K` projection fixes the all-ones vector. -/
theorem normalizedTransfer_K_ones (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0) :
    (normalizedTransfer K lambda)^[K] (ones K) = ones K := by
  rw [normalizedTransfer_K_projection K lambda hlambda,
    weightedProjectionMatrix_mulVec_ones K lambda hlambda (sum_cycleOdds_pow lambda K)]

/-- Explicit eigenvalue at `K = 4`, `lambda = 3/2`. -/
theorem weightedMatrix_four_threeHalves_eigen :
    weightedMatrix 4 (3 / 2 : ℚ) ^ 4 *ᵥ ones 4 = (625 / 256 : ℚ) • ones 4 := by
  simpa only [show ((1 + (3 / 2 : ℚ)) / 2) ^ 4 = (625 / 256 : ℚ) by norm_num] using
    weightedMatrix_pow_mulVec_ones_general 4 (3 / 2 : ℚ)

/-- Explicit eigenvalue at `K = 4`, `lambda = 2`. -/
theorem weightedMatrix_four_two_eigen :
    weightedMatrix 4 (2 : ℚ) ^ 4 *ᵥ ones 4 = (81 / 16 : ℚ) • ones 4 := by
  simpa only [show ((1 + (2 : ℚ)) / 2) ^ 4 = (81 / 16 : ℚ) by norm_num] using
    weightedMatrix_pow_mulVec_ones_general 4 (2 : ℚ)

/-- Explicit eigenvalue at `K = 6`, `lambda = 3/2`. -/
theorem weightedMatrix_six_threeHalves_eigen :
    weightedMatrix 6 (3 / 2 : ℚ) ^ 6 *ᵥ ones 6 = (15625 / 4096 : ℚ) • ones 6 := by
  simpa only [show ((1 + (3 / 2 : ℚ)) / 2) ^ 6 = (15625 / 4096 : ℚ) by norm_num] using
    weightedMatrix_pow_mulVec_ones_general 6 (3 / 2 : ℚ)

/-- Explicit eigenvalue at `K = 6`, `lambda = 2`. -/
theorem weightedMatrix_six_two_eigen :
    weightedMatrix 6 (2 : ℚ) ^ 6 *ᵥ ones 6 = (729 / 64 : ℚ) • ones 6 := by
  simpa only [show ((1 + (2 : ℚ)) / 2) ^ 6 = (729 / 64 : ℚ) by norm_num] using
    weightedMatrix_pow_mulVec_ones_general 6 (2 : ℚ)

/-- Required normalized projection at `K = 4`, `lambda = 3/2`. -/
theorem normalizedTransfer_four_threeHalves_projection (μ : Obs 4) :
    (normalizedTransfer 4 (3 / 2 : ℚ))^[4] μ = weightedProjectionMatrix 4 (3 / 2 : ℚ) *ᵥ μ :=
  normalizedTransfer_K_projection 4 (3 / 2 : ℚ) (by norm_num) μ

/-- Required normalized projection at `K = 4`, `lambda = 2`. -/
theorem normalizedTransfer_four_two_projection (μ : Obs 4) :
    (normalizedTransfer 4 (2 : ℚ))^[4] μ = weightedProjectionMatrix 4 (2 : ℚ) *ᵥ μ :=
  normalizedTransfer_K_projection 4 (2 : ℚ) (by norm_num) μ

/-- Required normalized projection at `K = 6`, `lambda = 3/2`. -/
theorem normalizedTransfer_six_threeHalves_projection (μ : Obs 6) :
    (normalizedTransfer 6 (3 / 2 : ℚ))^[6] μ = weightedProjectionMatrix 6 (3 / 2 : ℚ) *ᵥ μ :=
  normalizedTransfer_K_projection 6 (3 / 2 : ℚ) (by norm_num) μ

/-- Required normalized projection at `K = 6`, `lambda = 2`. -/
theorem normalizedTransfer_six_two_projection (μ : Obs 6) :
    (normalizedTransfer 6 (2 : ℚ))^[6] μ = weightedProjectionMatrix 6 (2 : ℚ) *ᵥ μ :=
  normalizedTransfer_K_projection 6 (2 : ℚ) (by norm_num) μ

/-- Half of the normalized operator; equivalently, scalar `1/(1+lambda)` times
the original weighted transfer. -/
def contractiveTransfer (K : ℕ) (lambda : ℚ) (μ : Obs K) : Obs K :=
  (1 / 2 : ℚ) • normalizedTransfer K lambda μ

/-- Matrix form of `contractiveTransfer`. -/
def contractiveMatrix (K : ℕ) (lambda : ℚ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  (1 / 2 : ℚ) • normalizedMatrix K lambda

/-- The additional normalization is exactly scalar `1/(1+lambda)`. -/
theorem contractiveTransfer_eq_one_div_smul (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    contractiveTransfer K lambda μ = (1 / (1 + lambda)) • weightedTransfer K lambda μ := by
  simp only [contractiveTransfer, normalizedTransfer, smul_smul]
  congr 1
  ring

/-- Matrix action of the additionally normalized operator. -/
theorem contractiveTransfer_eq_mulVec (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    contractiveTransfer K lambda μ = contractiveMatrix K lambda *ᵥ μ := by
  simp only [contractiveTransfer, contractiveMatrix, normalizedTransfer_eq_mulVec,
    Matrix.smul_mulVec]

/-- Iterating the additional normalization in matrix form. -/
theorem contractiveTransfer_iterate_matrix (K : ℕ) (lambda : ℚ) (m : ℕ) (μ : Obs K) :
    (contractiveTransfer K lambda)^[m] μ = (contractiveMatrix K lambda ^ m) *ᵥ μ := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, contractiveTransfer_eq_mulVec]
      change (contractiveMatrix K lambda) *ᵥ ((contractiveMatrix K lambda ^ m) *ᵥ μ) =
        (contractiveMatrix K lambda ^ (m + 1)) *ᵥ μ
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := contractiveMatrix K lambda)
        (N := contractiveMatrix K lambda ^ m) (v := μ)

/-- The additionally normalized matrix power is `2^(-K)` times the projection. -/
theorem contractiveMatrix_power_projection (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0) :
    contractiveMatrix K lambda ^ K = (1 / 2 : ℚ) ^ K • weightedProjectionMatrix K lambda := by
  rw [contractiveMatrix, weightedMatrix_smul_pow, normalizedMatrix_power_projection K lambda hlambda]

/-- Operator form of the additionally normalized time-`K` projection. -/
theorem contractiveTransfer_K_projection (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0)
    (μ : Obs K) :
    (contractiveTransfer K lambda)^[K] μ =
      ((1 / 2 : ℚ) ^ K) • (weightedProjectionMatrix K lambda *ᵥ μ) := by
  rw [contractiveTransfer_iterate_matrix, contractiveMatrix_power_projection K lambda hlambda,
    Matrix.smul_mulVec]

/-- A probability-row projection is nonexpansive in the finite sup norm. -/
theorem weightedProjectionMatrix_mulVec_norm_le (K : ℕ) (lambda : ℚ)
    (hlambda : 0 < lambda) (μ : Obs K) :
    ‖weightedProjectionMatrix K lambda *ᵥ μ‖ ≤ ‖μ‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg μ)).mpr
  intro r
  calc
    ‖(weightedProjectionMatrix K lambda *ᵥ μ) r‖ ≤
        ∑ x, ‖weightedProjectionMatrix K lambda r x * μ x‖ := by
      simp only [Matrix.mulVec_apply_eq_sum]
      exact norm_sum_le _ _
    _ = ∑ x, weightedProjectionMatrix K lambda r x * ‖μ x‖ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [norm_mul, norm_of_nonneg (weightedProjectionMatrix_entry_nonneg hlambda r x)]
    _ ≤ ∑ x, weightedProjectionMatrix K lambda r x * ‖μ‖ := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm μ x)
        (weightedProjectionMatrix_entry_nonneg hlambda r x)
    _ = ‖μ‖ := by
      rw [← Finset.sum_mul, weightedProjectionMatrix_row_sum K lambda
        (by positivity) (sum_cycleOdds_pow lambda K) r, one_mul]

/-- The extra normalization contracts every nonzero observable at positive time `K`. -/
theorem contractiveTransfer_K_norm_lt {K : ℕ} (hK : 0 < K) (lambda : ℚ)
    (hlambda : 0 < lambda) (μ : Obs K) (hμ : μ ≠ 0) :
    ‖(contractiveTransfer K lambda)^[K] μ‖ < ‖μ‖ := by
  have hnormpos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
  have hpow_lt_one : (1 / 2 : ℝ) ^ K < 1 := by
    exact pow_lt_one₀ (by norm_num) (by norm_num) hK
  have hproj := weightedProjectionMatrix_mulVec_norm_le K lambda hlambda μ
  have hcast : ‖(1 / (2 : ℚ) ^ K)‖ = (1 / 2 : ℝ) ^ K := by
    change ‖((1 / (2 : ℚ) ^ K : ℚ) : ℝ)‖ = (1 / 2 : ℝ) ^ K
    norm_num
  rw [contractiveTransfer_K_projection K lambda (by positivity) μ, norm_smul, hcast]
  calc
    (1 / 2 : ℝ) ^ K * ‖weightedProjectionMatrix K lambda *ᵥ μ‖ ≤
        (1 / 2 : ℝ) ^ K * ‖μ‖ := mul_le_mul_of_nonneg_left hproj hpow_nonneg
    _ < 1 * ‖μ‖ := mul_lt_mul_of_pos_right hpow_lt_one hnormpos
    _ = ‖μ‖ := one_mul _

end CollatzWeightedTransfer
