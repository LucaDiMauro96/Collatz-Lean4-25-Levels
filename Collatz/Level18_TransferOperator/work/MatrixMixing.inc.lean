namespace CollatzTransferOperator

open scoped BigOperators
open scoped Matrix

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Periodic extension of an observable to the next dyadic level. -/
def periodicExtend (K : ℕ) (μ : Obs K) : Obs (K + 1) :=
  fun x => μ (residue K x.val)

/-- Rational matrix of the truncated transfer operator. -/
def truncMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  fun r x =>
    (if (evenPreimage K r).val % 2 ^ K = x.val then (1 / 2 : ℚ) else 0) +
    (if (oddPreimage K r).val % 2 ^ K = x.val then (1 / 2 : ℚ) else 0)

/-- Truncated transfer as exact matrix-vector action. -/
def truncTransfer (K : ℕ) (μ : Obs K) : Obs K :=
  (truncMatrix K) *ᵥ μ

/-- The matrix action is literally transfer after periodic extension. -/
theorem truncTransfer_eq_transfer_periodic (K : ℕ) (μ : Obs K) :
    truncTransfer K μ = transferOp K (periodicExtend K μ) := by
  funext r
  have he (x : Fin (2 ^ K)) :
      (evenPreimage K r).val % 2 ^ K = x.val ↔
        residue K (evenPreimage K r).val = x := by
    rw [Fin.ext_iff]
    rfl
  have ho (x : Fin (2 ^ K)) :
      (oddPreimage K r).val % 2 ^ K = x.val ↔
        residue K (oddPreimage K r).val = x := by
    rw [Fin.ext_iff]
    rfl
  simp only [truncTransfer, truncMatrix, Matrix.mulVec_apply_eq_sum,
    transferOp, periodicExtend, add_mul, Finset.sum_add_distrib, he, ho,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- Iterating the operator is multiplication by the corresponding matrix power. -/
theorem truncTransfer_iterate (K : ℕ) (m : ℕ) (μ : Obs K) :
    (truncTransfer K)^[m] μ = (truncMatrix K ^ m) *ᵥ μ := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      change (truncMatrix K) *ᵥ ((truncMatrix K ^ m) *ᵥ μ) =
        (truncMatrix K ^ (m + 1)) *ᵥ μ
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := truncMatrix K) (N := truncMatrix K ^ m) (v := μ)

/-- The rank-one matrix of the uniform projection. -/
def uniformMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  fun _ _ => (1 / (2 ^ K : ℚ))

/-- Total mass of a finite rational observable. -/
def mass {K : ℕ} (μ : Obs K) : ℚ := ∑ r, μ r

/-- Uniform probability density. -/
def uniformProb (K : ℕ) : Obs K := fun _ => (1 / (2 ^ K : ℚ))

/-- Action of the uniform projection on an arbitrary observable. -/
theorem uniformMatrix_mulVec (K : ℕ) (μ : Obs K) (r : Fin (2 ^ K)) :
    (uniformMatrix K *ᵥ μ) r = (mass μ) / (2 ^ K : ℚ) := by
  simp only [uniformMatrix, Matrix.mulVec_apply_eq_sum, mass]
  rw [← Finset.mul_sum]
  ring

/-- Every iterate of a stationary observable is stationary. -/
theorem iterate_stationary {α : Type*} (T : α → α) {μ : α}
    (h : T μ = μ) (m : ℕ) : T^[m] μ = μ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, h]

/-- Natural adjacency counts of the two residue preimages. -/
def truncNatMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℕ :=
  fun r x =>
    (if (evenPreimage K r).val % 2 ^ K = x.val then 1 else 0) +
    (if (oddPreimage K r).val % 2 ^ K = x.val then 1 else 0)

/-- The all-ones natural matrix. -/
def natOnesMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℕ :=
  fun _ _ => 1

/-- Sparse natural transfer: sum over the two residue preimages. -/
def natTruncTransfer (K : ℕ) (μ : Fin (2 ^ K) → ℕ) : Fin (2 ^ K) → ℕ :=
  fun r => μ (residue K (evenPreimage K r).val) +
    μ (residue K (oddPreimage K r).val)

/-- The sparse action agrees with the natural adjacency matrix. -/
theorem natTruncTransfer_eq_mulVec (K : ℕ) (μ : Fin (2 ^ K) → ℕ) :
    natTruncTransfer K μ = (truncNatMatrix K) *ᵥ μ := by
  funext r
  have he (x : Fin (2 ^ K)) :
      (evenPreimage K r).val % 2 ^ K = x.val ↔
        residue K (evenPreimage K r).val = x := by
    rw [Fin.ext_iff]
    rfl
  have ho (x : Fin (2 ^ K)) :
      (oddPreimage K r).val % 2 ^ K = x.val ↔
        residue K (oddPreimage K r).val = x := by
    rw [Fin.ext_iff]
    rfl
  simp only [natTruncTransfer, truncNatMatrix, Matrix.mulVec_apply_eq_sum,
    add_mul, Finset.sum_add_distrib, he, ho, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Iterating sparse transfer is multiplication by the adjacency-matrix power. -/
theorem natTruncTransfer_iterate (K : ℕ) (m : ℕ) (μ : Fin (2 ^ K) → ℕ) :
    (natTruncTransfer K)^[m] μ = (truncNatMatrix K ^ m) *ᵥ μ := by
  induction m with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, Matrix.one_mulVec]
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, natTruncTransfer_eq_mulVec]
      rw [pow_succ']
      exact Matrix.mulVec_mulVec (M := truncNatMatrix K) (N := truncNatMatrix K ^ m) (v := μ)

/-- Sparse kernel certificate: after four steps every initial basis vector
has one path to every output state. -/
theorem natTruncTransfer_basis_four (x : Fin (2 ^ 4)) :
    (natTruncTransfer 4)^[4] (Pi.single x 1) = (fun _ => 1) := by
  funext r
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x r
  set_option maxRecDepth 10000 in
    decide


/-- Basis vectors determine every matrix entry. -/
theorem truncNatMatrix_pow_of_basis {K m : ℕ}
    (h : ∀ x : Fin (2 ^ K),
      (natTruncTransfer K)^[m] (Pi.single x 1) = (fun _ => 1)) :
    truncNatMatrix K ^ m = natOnesMatrix K := by
  apply Matrix.ext_of_mulVec_single
  intro x
  rw [← natTruncTransfer_iterate, h]
  ext r
  simp [natOnesMatrix]

/-- The natural adjacency matrix embedded in the rationals. -/
def ratNatMatrix (K : ℕ) : Matrix (Fin (2 ^ K)) (Fin (2 ^ K)) ℚ :=
  (truncNatMatrix K).map (Nat.castRingHom ℚ)

/-- Halving both preimage contributions is scalar multiplication by one half. -/
theorem truncMatrix_eq_smul_ratNat (K : ℕ) :
    truncMatrix K = (1 / 2 : ℚ) • ratNatMatrix K := by
  ext r x
  simp only [truncMatrix, ratNatMatrix, truncNatMatrix, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- Scalar factors pass through matrix powers. -/
theorem matrix_smul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℚ) (M : Matrix ι ι ℚ) (m : ℕ) :
    (c • M) ^ m = c ^ m • M ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [pow_succ, ih, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [mul_comm c (c ^ m)]

/-- The natural power certificate at K=4. -/
theorem truncNatMatrix_pow_four : truncNatMatrix 4 ^ 4 = natOnesMatrix 4 :=
  truncNatMatrix_pow_of_basis natTruncTransfer_basis_four

/-- The rational uniform projection certificate at K=4. -/
theorem truncMatrix_pow_four : truncMatrix 4 ^ 4 = uniformMatrix 4 := by
  rw [truncMatrix_eq_smul_ratNat, matrix_smul_pow]
  rw [ratNatMatrix, ← Matrix.map_pow (truncNatMatrix 4) (Nat.castRingHom ℚ) 4]
  rw [truncNatMatrix_pow_four]
  ext r x
  simp [natOnesMatrix, uniformMatrix]

/-- Row 0 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_0 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (0 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 1 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_1 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (1 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 2 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_2 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (2 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 3 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_3 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (3 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 4 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_4 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (4 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 5 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_5 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (5 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 6 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_6 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (6 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 7 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_7 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (7 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 8 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_8 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (8 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 9 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_9 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (9 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 10 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_10 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (10 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 11 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_11 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (11 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 12 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_12 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (12 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 13 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_13 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (13 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 14 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_14 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (14 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 15 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_15 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (15 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 16 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_16 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (16 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 17 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_17 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (17 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 18 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_18 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (18 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 19 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_19 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (19 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 20 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_20 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (20 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 21 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_21 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (21 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 22 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_22 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (22 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 23 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_23 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (23 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 24 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_24 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (24 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 25 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_25 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (25 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 26 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_26 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (26 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 27 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_27 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (27 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 28 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_28 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (28 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 29 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_29 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (29 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 30 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_30 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (30 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 31 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_31 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (31 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 32 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_32 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (32 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 33 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_33 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (33 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 34 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_34 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (34 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 35 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_35 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (35 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 36 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_36 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (36 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 37 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_37 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (37 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 38 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_38 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (38 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 39 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_39 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (39 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 40 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_40 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (40 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 41 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_41 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (41 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 42 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_42 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (42 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 43 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_43 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (43 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 44 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_44 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (44 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 45 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_45 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (45 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 46 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_46 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (46 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 47 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_47 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (47 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 48 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_48 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (48 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 49 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_49 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (49 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 50 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_50 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (50 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 51 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_51 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (51 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 52 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_52 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (52 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 53 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_53 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (53 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 54 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_54 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (54 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 55 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_55 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (55 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 56 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_56 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (56 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 57 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_57 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (57 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 58 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_58 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (58 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 59 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_59 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (59 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 60 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_60 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (60 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 61 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_61 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (61 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 62 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_62 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (62 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- Row 63 of the six-step sparse certificate. -/
theorem natTruncTransfer_basis_six_row_63 (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) (63 : Fin (2 ^ 6)) = 1 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    natTruncTransfer, oddPreimage, coprimeMulMod, Nat.chineseRemainder,
    Nat.chineseRemainder', Nat.xgcd, Nat.xgcdAux, Nat.strongRec]
  revert x
  decide

/-- After six steps every initial basis vector has one path to every output. -/
theorem natTruncTransfer_basis_six (x : Fin (2 ^ 6)) :
    (natTruncTransfer 6)^[6] (Pi.single x 1) = (fun _ => 1) := by
  funext r
  fin_cases r
  · exact natTruncTransfer_basis_six_row_0 x
  · exact natTruncTransfer_basis_six_row_1 x
  · exact natTruncTransfer_basis_six_row_2 x
  · exact natTruncTransfer_basis_six_row_3 x
  · exact natTruncTransfer_basis_six_row_4 x
  · exact natTruncTransfer_basis_six_row_5 x
  · exact natTruncTransfer_basis_six_row_6 x
  · exact natTruncTransfer_basis_six_row_7 x
  · exact natTruncTransfer_basis_six_row_8 x
  · exact natTruncTransfer_basis_six_row_9 x
  · exact natTruncTransfer_basis_six_row_10 x
  · exact natTruncTransfer_basis_six_row_11 x
  · exact natTruncTransfer_basis_six_row_12 x
  · exact natTruncTransfer_basis_six_row_13 x
  · exact natTruncTransfer_basis_six_row_14 x
  · exact natTruncTransfer_basis_six_row_15 x
  · exact natTruncTransfer_basis_six_row_16 x
  · exact natTruncTransfer_basis_six_row_17 x
  · exact natTruncTransfer_basis_six_row_18 x
  · exact natTruncTransfer_basis_six_row_19 x
  · exact natTruncTransfer_basis_six_row_20 x
  · exact natTruncTransfer_basis_six_row_21 x
  · exact natTruncTransfer_basis_six_row_22 x
  · exact natTruncTransfer_basis_six_row_23 x
  · exact natTruncTransfer_basis_six_row_24 x
  · exact natTruncTransfer_basis_six_row_25 x
  · exact natTruncTransfer_basis_six_row_26 x
  · exact natTruncTransfer_basis_six_row_27 x
  · exact natTruncTransfer_basis_six_row_28 x
  · exact natTruncTransfer_basis_six_row_29 x
  · exact natTruncTransfer_basis_six_row_30 x
  · exact natTruncTransfer_basis_six_row_31 x
  · exact natTruncTransfer_basis_six_row_32 x
  · exact natTruncTransfer_basis_six_row_33 x
  · exact natTruncTransfer_basis_six_row_34 x
  · exact natTruncTransfer_basis_six_row_35 x
  · exact natTruncTransfer_basis_six_row_36 x
  · exact natTruncTransfer_basis_six_row_37 x
  · exact natTruncTransfer_basis_six_row_38 x
  · exact natTruncTransfer_basis_six_row_39 x
  · exact natTruncTransfer_basis_six_row_40 x
  · exact natTruncTransfer_basis_six_row_41 x
  · exact natTruncTransfer_basis_six_row_42 x
  · exact natTruncTransfer_basis_six_row_43 x
  · exact natTruncTransfer_basis_six_row_44 x
  · exact natTruncTransfer_basis_six_row_45 x
  · exact natTruncTransfer_basis_six_row_46 x
  · exact natTruncTransfer_basis_six_row_47 x
  · exact natTruncTransfer_basis_six_row_48 x
  · exact natTruncTransfer_basis_six_row_49 x
  · exact natTruncTransfer_basis_six_row_50 x
  · exact natTruncTransfer_basis_six_row_51 x
  · exact natTruncTransfer_basis_six_row_52 x
  · exact natTruncTransfer_basis_six_row_53 x
  · exact natTruncTransfer_basis_six_row_54 x
  · exact natTruncTransfer_basis_six_row_55 x
  · exact natTruncTransfer_basis_six_row_56 x
  · exact natTruncTransfer_basis_six_row_57 x
  · exact natTruncTransfer_basis_six_row_58 x
  · exact natTruncTransfer_basis_six_row_59 x
  · exact natTruncTransfer_basis_six_row_60 x
  · exact natTruncTransfer_basis_six_row_61 x
  · exact natTruncTransfer_basis_six_row_62 x
  · exact natTruncTransfer_basis_six_row_63 x

/-- The natural power certificate at K=6. -/
theorem truncNatMatrix_pow_six : truncNatMatrix 6 ^ 6 = natOnesMatrix 6 :=
  truncNatMatrix_pow_of_basis natTruncTransfer_basis_six

/-- The rational uniform projection certificate at K=6. -/
theorem truncMatrix_pow_six : truncMatrix 6 ^ 6 = uniformMatrix 6 := by
  rw [truncMatrix_eq_smul_ratNat, matrix_smul_pow]
  rw [ratNatMatrix, ← Matrix.map_pow (truncNatMatrix 6) (Nat.castRingHom ℚ) 6]
  rw [truncNatMatrix_pow_six]
  ext r x
  simp [natOnesMatrix, uniformMatrix]

/-- A state unreachable from the two basis vector after three steps at K=4. -/
theorem truncTransfer_basis_three_at_two :
    (truncTransfer 4)^[3] (Pi.single (2 : Fin (2 ^ 4)) (1 : ℚ)) (2 : Fin (2 ^ 4)) = 0 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    truncTransfer_eq_transfer_periodic, transferOp, periodicExtend, residue,
    oddPreimage, coprimeMulMod, Nat.chineseRemainder, Nat.chineseRemainder',
    Nat.xgcd, Nat.xgcdAux, Nat.strongRec, Int.toNat, Pi.single_apply, Fin.ext_iff]

/-- Three steps are not yet mixing at K=4. -/
theorem truncMatrix_pow_three_ne_uniform_four : truncMatrix 4 ^ 3 ≠ uniformMatrix 4 := by
  intro h
  have hi := truncTransfer_iterate 4 3 (Pi.single (2 : Fin (2 ^ 4)) (1 : ℚ))
  rw [h] at hi
  have h2 := congrFun hi (2 : Fin (2 ^ 4))
  rw [truncTransfer_basis_three_at_two] at h2
  norm_num [uniformMatrix, Matrix.mulVec_single_one] at h2

/-- A state unreachable from the two basis vector after five steps at K=6. -/
theorem truncTransfer_basis_five_at_two :
    (truncTransfer 6)^[5] (Pi.single (2 : Fin (2 ^ 6)) (1 : ℚ)) (2 : Fin (2 ^ 6)) = 0 := by
  norm_num [Function.iterate_succ_apply', Function.iterate_zero_apply,
    truncTransfer_eq_transfer_periodic, transferOp, periodicExtend, residue,
    oddPreimage, coprimeMulMod, Nat.chineseRemainder, Nat.chineseRemainder',
    Nat.xgcd, Nat.xgcdAux, Nat.strongRec, Int.toNat, Pi.single_apply, Fin.ext_iff]

/-- Five steps are not yet mixing at K=6. -/
theorem truncMatrix_pow_five_ne_uniform_six : truncMatrix 6 ^ 5 ≠ uniformMatrix 6 := by
  intro h
  have hi := truncTransfer_iterate 6 5 (Pi.single (2 : Fin (2 ^ 6)) (1 : ℚ))
  rw [h] at hi
  have h2 := congrFun hi (2 : Fin (2 ^ 6))
  rw [truncTransfer_basis_five_at_two] at h2
  norm_num [uniformMatrix, Matrix.mulVec_single_one] at h2


/-- Exact finite-time mixing at K = 4. -/
theorem truncTransfer_pow_uniform_four (μ : Obs 4) :
    (truncTransfer 4)^[4] μ = (mass μ) • uniformProb 4 := by
  rw [truncTransfer_iterate, truncMatrix_pow_four]
  funext r
  rw [uniformMatrix_mulVec]
  simp [uniformProb, mass, div_eq_mul_inv]

/-- Exact finite-time mixing at K = 6. -/
theorem truncTransfer_pow_uniform_six (μ : Obs 6) :
    (truncTransfer 6)^[6] μ = (mass μ) • uniformProb 6 := by
  rw [truncTransfer_iterate, truncMatrix_pow_six]
  funext r
  rw [uniformMatrix_mulVec]
  simp [uniformProb, mass, div_eq_mul_inv]

/-- Any stationary observable at K = 4 has the mass-weighted uniform form. -/
theorem stationary_uniform_four {μ : Obs 4} (h : truncTransfer 4 μ = μ) :
    μ = (mass μ) • uniformProb 4 := by
  have hpow := truncTransfer_pow_uniform_four μ
  rw [iterate_stationary (truncTransfer 4) h 4] at hpow
  exact hpow

/-- Any stationary observable at K = 6 has the mass-weighted uniform form. -/
theorem stationary_uniform_six {μ : Obs 6} (h : truncTransfer 6 μ = μ) :
    μ = (mass μ) • uniformProb 6 := by
  have hpow := truncTransfer_pow_uniform_six μ
  rw [iterate_stationary (truncTransfer 6) h 6] at hpow
  exact hpow

/-- Mean-zero vectors are annihilated exactly after four steps at K = 4. -/
theorem meanZero_vanishes_four {μ : Obs 4} (hμ : mass μ = 0) :
    (truncTransfer 4)^[4] μ = 0 := by
  rw [truncTransfer_pow_uniform_four, hμ, zero_smul]

/-- Mean-zero vectors are annihilated exactly after six steps at K = 6. -/
theorem meanZero_vanishes_six {μ : Obs 6} (hμ : mass μ = 0) :
    (truncTransfer 6)^[6] μ = 0 := by
  rw [truncTransfer_pow_uniform_six, hμ, zero_smul]

end CollatzTransferOperator
