/-
Integration fragment C.  Place after `WeightedApi.inc.lean`, inside namespace
`CollatzWeightedTransfer`.  The sole import and warning options are owned by
the integration header.  No declaration in this fragment is an axiom.

The only external mathematical input is the basis-collapse certificate passed
to `weightedMatrix_pow_of_basis_collapse`; `SparseCertificates.inc.lean`
discharges it in all four requested cases.  Probability/idempotence statements
also take the exact binomial identity from component A as an explicit argument.
-/

open scoped BigOperators
open scoped Matrix

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The left rank-one factor: the weight of the residue's length-`K` word. -/
def oddWeight (K : ℕ) (lambda : ℚ) (x : Fin (2 ^ K)) : ℚ :=
  lambda ^ cycleOdds x.val K

/-- Structural rank-one matrix `2^(-K) • ones ⊗ oddWeight`. -/
def weightedRankOneMatrix (K : ℕ) (lambda : ℚ) :
    Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  fun _ x ↦ (1 / (2 : ℚ) ^ K) * oddWeight K lambda x

/-- The normalized sparse operator. -/
def normalizedTransfer (K : ℕ) (lambda : ℚ) (μ : Obs K) : Obs K :=
  (2 / (1 + lambda)) • weightedTransfer K lambda μ

/-- Matrix form of the normalized sparse operator. -/
def normalizedMatrix (K : ℕ) (lambda : ℚ) :
    Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  (2 / (1 + lambda)) • weightedMatrix K lambda

/-- Pairing with the left rank-one factor. -/
def weightedPairing (K : ℕ) (lambda : ℚ) (μ : Obs K) : ℚ :=
  ∑ x, oddWeight K lambda x * μ x

/-- `ones ⊗ oddWeight / (1+lambda)^K`; for `lambda > 0` its rows are probabilities. -/
def weightedProjectionMatrix (K : ℕ) (lambda : ℚ) :
    Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  fun _ x ↦ oddWeight K lambda x / (1 + lambda) ^ K

/-- Iteration of sparse transfer is matrix multiplication, with no dense
expansion in the proof. -/
theorem weightedTransfer_iterate_matrix (K : ℕ) (lambda : ℚ) (m : ℕ) (μ : Obs K) :
    (weightedTransfer K lambda)^[m] μ = (weightedMatrix K lambda ^ m) *ᵥ μ := by
  induction m with
  | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, weightedTransfer_eq_mulVec]
      change (weightedMatrix K lambda) *ᵥ ((weightedMatrix K lambda ^ m) *ᵥ μ) =
        (weightedMatrix K lambda ^ (m + 1)) *ᵥ μ
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := weightedMatrix K lambda)
        (N := weightedMatrix K lambda ^ m) (v := μ)

/-- Scalar factors pass through matrix powers. -/
theorem weightedMatrix_smul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℚ) (M : Matrix ι ι ℚ) (m : ℕ) :
    (c • M) ^ m = c ^ m • M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [pow_succ, ih, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [mul_comm c (c ^ m)]

/-- A sparse basis certificate yields the structural rank-one factorization. -/
theorem weightedMatrix_pow_of_basis_collapse (K : ℕ) (lambda : ℚ)
    (h : ∀ x r : Fin (2 ^ K),
      (weightedTransfer K lambda)^[K] (Pi.single x (1 : ℚ)) r =
        (1 / (2 : ℚ) ^ K) * lambda ^ cycleOdds x.val K) :
    weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda := by
  apply Matrix.ext_of_mulVec_single
  intro x
  rw [← weightedTransfer_iterate_matrix]
  ext r
  simpa only [weightedRankOneMatrix, oddWeight] using h x r

/-- Unconditional general rank-one power, using the general sparse collapse
proved in `GeneralCollapse.inc.lean`. -/
theorem weightedMatrix_power_rankOne (K : ℕ) (lambda : ℚ) :
    weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda :=
  weightedMatrix_pow_of_basis_collapse K lambda (weightedTransfer_basis_collapse K lambda)

/-- Pointwise form of the rank-one power formula. -/
theorem weightedTransfer_apply_of_matrix_pow (K : ℕ) (lambda : ℚ)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda) (μ : Obs K) :
    (weightedTransfer K lambda)^[K] μ =
      fun _ ↦ (1 / (2 : ℚ) ^ K) * weightedPairing K lambda μ := by
  rw [weightedTransfer_iterate_matrix, hpow]
  funext r
  simp only [weightedRankOneMatrix, Matrix.mulVec_apply_eq_sum,
    weightedPairing, oddWeight]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  ring

/-- Normalization is scalar multiplication of the matrix. -/
theorem normalizedTransfer_eq_mulVec (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    normalizedTransfer K lambda μ = normalizedMatrix K lambda *ᵥ μ := by
  simp only [normalizedTransfer, normalizedMatrix, weightedTransfer_eq_mulVec,
    Matrix.smul_mulVec]

/-- Iteration of the normalized operator in matrix form. -/
theorem normalizedTransfer_iterate_matrix (K : ℕ) (lambda : ℚ) (m : ℕ) (μ : Obs K) :
    (normalizedTransfer K lambda)^[m] μ = (normalizedMatrix K lambda ^ m) *ᵥ μ := by
  induction m with
  | zero =>
      simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, normalizedTransfer_eq_mulVec]
      change (normalizedMatrix K lambda) *ᵥ ((normalizedMatrix K lambda ^ m) *ᵥ μ) =
        (normalizedMatrix K lambda ^ (m + 1)) *ᵥ μ
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := normalizedMatrix K lambda)
        (N := normalizedMatrix K lambda ^ m) (v := μ)

/-- At time `K`, normalization turns the rank-one power into the stated
mass/probability projection. -/
theorem normalizedMatrix_pow_of_basis_collapse (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda) :
    normalizedMatrix K lambda ^ K = weightedProjectionMatrix K lambda := by
  rw [normalizedMatrix, weightedMatrix_smul_pow, hpow]
  ext r x
  simp only [Matrix.smul_apply, smul_eq_mul, weightedRankOneMatrix,
    weightedProjectionMatrix, oddWeight]
  rw [div_pow]
  have h2 : (2 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
  have hA : (1 + lambda) ^ K ≠ 0 := pow_ne_zero _ hlambda
  field_simp [h2, hA]
  <;> ring

/-- Operator form of the normalized time-`K` projection identity. -/
theorem normalizedTransfer_K_apply_of_basis_collapse (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda) (μ : Obs K) :
    (normalizedTransfer K lambda)^[K] μ = weightedProjectionMatrix K lambda *ᵥ μ := by
  rw [normalizedTransfer_iterate_matrix,
    normalizedMatrix_pow_of_basis_collapse K lambda hlambda hpow]

/-- Unconditional normalized matrix projection for every `K` and every
`lambda ≠ -1`. -/
theorem normalizedMatrix_power_projection (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0) :
    normalizedMatrix K lambda ^ K = weightedProjectionMatrix K lambda :=
  normalizedMatrix_pow_of_basis_collapse K lambda hlambda (weightedMatrix_power_rankOne K lambda)

/-- Unconditional normalized sparse-operator projection. -/
theorem normalizedTransfer_K_projection (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0)
    (μ : Obs K) :
    (normalizedTransfer K lambda)^[K] μ = weightedProjectionMatrix K lambda *ᵥ μ :=
  normalizedTransfer_K_apply_of_basis_collapse K lambda hlambda
    (weightedMatrix_power_rankOne K lambda) μ

/-- The pairing of the left factor with the right factor is `(1+lambda)^K`.
The hypothesis is exactly component A's binomial identity at `(K,lambda)`. -/
theorem weightedPairing_ones (K : ℕ) (lambda : ℚ)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K) :
    weightedPairing K lambda (ones K) = (1 + lambda) ^ K := by
  simpa only [weightedPairing, oddWeight, ones_apply, mul_one] using hbinomial

/-- The projection sends an observable to its constant weighted mean. -/
theorem weightedProjectionMatrix_mulVec (K : ℕ) (lambda : ℚ) (μ : Obs K) :
    weightedProjectionMatrix K lambda *ᵥ μ =
      (weightedPairing K lambda μ / (1 + lambda) ^ K) • ones K := by
  funext r
  simp only [weightedProjectionMatrix, Matrix.mulVec_apply_eq_sum,
    Pi.smul_apply, ones_apply, smul_eq_mul, mul_one, weightedPairing]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]

/-- The right factor is fixed by the projection. -/
theorem weightedProjectionMatrix_mulVec_ones (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K) :
    weightedProjectionMatrix K lambda *ᵥ ones K = ones K := by
  rw [weightedProjectionMatrix_mulVec, weightedPairing_ones K lambda hbinomial,
    div_self (pow_ne_zero K hlambda), one_smul]

/-- Idempotence, stated as the exact action on every observable. -/
theorem weightedProjectionMatrix_idempotent_action (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K)
    (μ : Obs K) :
    weightedProjectionMatrix K lambda *ᵥ (weightedProjectionMatrix K lambda *ᵥ μ) =
      weightedProjectionMatrix K lambda *ᵥ μ := by
  calc
    weightedProjectionMatrix K lambda *ᵥ (weightedProjectionMatrix K lambda *ᵥ μ) =
        weightedProjectionMatrix K lambda *ᵥ
          ((weightedPairing K lambda μ / (1 + lambda) ^ K) • ones K) := by
      rw [weightedProjectionMatrix_mulVec]
    _ = (weightedPairing K lambda μ / (1 + lambda) ^ K) •
        (weightedProjectionMatrix K lambda *ᵥ ones K) := by
      exact Matrix.mulVec_smul _ _ _
    _ = (weightedPairing K lambda μ / (1 + lambda) ^ K) • ones K := by
      rw [weightedProjectionMatrix_mulVec_ones K lambda hlambda hbinomial]
    _ = weightedProjectionMatrix K lambda *ᵥ μ := by
      rw [weightedProjectionMatrix_mulVec]

/-- Every row of the projection is a probability row for positive `lambda`. -/
theorem weightedProjectionMatrix_row_sum (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K)
    (r : Fin (2 ^ K)) :
    ∑ x, weightedProjectionMatrix K lambda r x = 1 := by
  simp only [weightedProjectionMatrix, oddWeight, ← Finset.sum_div]
  rw [hbinomial, div_self (pow_ne_zero K hlambda)]

theorem weightedProjectionMatrix_entry_nonneg {K : ℕ} {lambda : ℚ}
    (hlambda : 0 < lambda) (r x : Fin (2 ^ K)) :
    0 ≤ weightedProjectionMatrix K lambda r x := by
  simp only [weightedProjectionMatrix, oddWeight]
  positivity

@[simp] theorem weightedProjectionMatrix_one_entry (K : ℕ)
    (r x : Fin (2 ^ K)) :
    weightedProjectionMatrix K 1 r x = 1 / (2 : ℚ) ^ K := by
  norm_num [weightedProjectionMatrix, oddWeight]

/-- Right eigenvector and the dominant eigenvalue of the rank-one power. -/
theorem weightedMatrix_pow_mulVec_ones (K : ℕ) (lambda : ℚ)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K) :
    weightedMatrix K lambda ^ K *ᵥ ones K = ((1 + lambda) / 2) ^ K • ones K := by
  rw [hpow]
  funext r
  simp only [weightedRankOneMatrix, Matrix.mulVec_apply_eq_sum, oddWeight,
    ones_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [← Finset.mul_sum, hbinomial, div_pow]
  ring

/-- Left eigenvector with the same eigenvalue. -/
theorem oddWeight_vecMul_weightedMatrix_pow (K : ℕ) (lambda : ℚ)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda)
    (hbinomial : ∑ x : Fin (2 ^ K), lambda ^ cycleOdds x.val K = (1 + lambda) ^ K) :
    oddWeight K lambda ᵥ* (weightedMatrix K lambda ^ K) =
      ((1 + lambda) / 2) ^ K • oddWeight K lambda := by
  rw [hpow]
  funext x
  simp only [Matrix.vecMul, dotProduct, weightedRankOneMatrix, oddWeight,
    Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, hbinomial, div_pow]
  ring

/-- General right eigenvector, with component A's binomial identity discharged. -/
theorem weightedMatrix_power_eigen_ones (K : ℕ) (lambda : ℚ) :
    weightedMatrix K lambda ^ K *ᵥ ones K = ((1 + lambda) / 2) ^ K • ones K :=
  weightedMatrix_pow_mulVec_ones K lambda (weightedMatrix_power_rankOne K lambda)
    (sum_cycleOdds_pow lambda K)

/-- General left eigenvector, with component A's binomial identity discharged. -/
theorem oddWeight_vecMul_weightedMatrix_power (K : ℕ) (lambda : ℚ) :
    oddWeight K lambda ᵥ* (weightedMatrix K lambda ^ K) =
      ((1 + lambda) / 2) ^ K • oddWeight K lambda :=
  oddWeight_vecMul_weightedMatrix_pow K lambda (weightedMatrix_power_rankOne K lambda)
    (sum_cycleOdds_pow lambda K)

/-- Exact contraction statement: the zero-weighted-pairing subspace is killed
at time `K`.  No false global strict contraction of constant vectors is used. -/
theorem weightedProjectionMatrix_mulVec_zero_of_pairing_zero (K : ℕ) (lambda : ℚ)
    (μ : Obs K) (hμ : weightedPairing K lambda μ = 0) :
    weightedProjectionMatrix K lambda *ᵥ μ = 0 := by
  rw [weightedProjectionMatrix_mulVec, hμ]
  simp

/-- Normalized time-`K` contraction on the correct invariant subspace. -/
theorem normalizedTransfer_K_eq_zero_of_pairing_zero (K : ℕ) (lambda : ℚ)
    (hlambda : 1 + lambda ≠ 0)
    (hpow : weightedMatrix K lambda ^ K = weightedRankOneMatrix K lambda)
    (μ : Obs K) (hμ : weightedPairing K lambda μ = 0) :
    (normalizedTransfer K lambda)^[K] μ = 0 := by
  rw [normalizedTransfer_iterate_matrix,
    normalizedMatrix_pow_of_basis_collapse K lambda hlambda hpow,
    weightedProjectionMatrix_mulVec_zero_of_pairing_zero K lambda μ hμ]

/-- Unconditional exact time-`K` contraction on the weighted-zero-mean kernel. -/
theorem normalizedTransfer_K_zero (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0)
    (μ : Obs K) (hμ : weightedPairing K lambda μ = 0) :
    (normalizedTransfer K lambda)^[K] μ = 0 :=
  normalizedTransfer_K_eq_zero_of_pairing_zero K lambda hlambda
    (weightedMatrix_power_rankOne K lambda) μ hμ

/-- Constant vectors rule out global strict contraction of the normalized map. -/
theorem normalizedTransfer_ones (K : ℕ) (lambda : ℚ) (hlambda : 1 + lambda ≠ 0) :
    normalizedTransfer K lambda (ones K) = ones K := by
  rw [normalizedTransfer, weightedTransfer_ones, smul_smul]
  have hc : (2 / (1 + lambda)) * ((1 + lambda) / 2) = (1 : ℚ) := by
    field_simp [hlambda]
  rw [hc, one_smul]

/-- At `lambda = 1`, normalization is the identity and the pairing is ordinary mass. -/
theorem normalizedTransfer_one_operator (K : ℕ) :
    normalizedTransfer K 1 = weightedTransfer K 1 := by
  funext μ
  norm_num [normalizedTransfer]

theorem weightedPairing_one (K : ℕ) (μ : Obs K) :
    weightedPairing K 1 μ = mass μ := by
  simp only [weightedPairing, oddWeight, one_pow, one_mul, mass]

/-- Honest `lambda = 1` statement: constants are fixed (non-strict globally), while
ordinary mass-zero vectors are killed at time `K`. -/
theorem weightedTransfer_K_one_eq_zero_of_mass_zero (K : ℕ)
    (μ : Obs K) (hμ : mass μ = 0) :
    (weightedTransfer K 1)^[K] μ = 0 := by
  have hzero : weightedPairing K 1 μ = 0 := by
    rw [weightedPairing_one, hμ]
  have h := normalizedTransfer_K_eq_zero_of_pairing_zero K 1 (by norm_num)
    (weightedMatrix_power_rankOne K 1) μ hzero
  rw [normalizedTransfer_one_operator] at h
  exact h

/-- The numerical normalization factor is contractive exactly for `lambda > 1`
within the positive range. -/
theorem normalization_factor_pos_lt_one {lambda : ℚ} (hlambda : 1 < lambda) :
    0 < 2 / (1 + lambda) ∧ 2 / (1 + lambda) < 1 := by
  have hpos : 0 < 1 + lambda := by linarith
  constructor
  · positivity
  · exact (div_lt_one hpos).mpr (by linarith)

theorem normalization_factor_gt_one {lambda : ℚ} (h0 : 0 < lambda) (h1 : lambda < 1) :
    1 < 2 / (1 + lambda) := by
  have hpos : 0 < 1 + lambda := by linarith
  exact (one_lt_div hpos).mpr (by linarith)

@[simp] theorem normalization_factor_one : 2 / (1 + (1 : ℚ)) = 1 := by
  norm_num

@[simp] theorem normalization_factor_threeHalves :
    2 / (1 + (3 / 2 : ℚ)) = 4 / 5 := by
  norm_num

@[simp] theorem normalization_factor_two : 2 / (1 + (2 : ℚ)) = 2 / 3 := by
  norm_num
