/- Consequences of the actual periodic truncation, adapted to the canonical
matrix definition. The false concrete identity adapter is deliberately absent. -/

namespace CollatzTransferOperator

open scoped BigOperators

@[simp] theorem truncTransfer_apply (K : ℕ) (μ : Obs K) (r : Fin (2 ^ K)) :
    truncTransfer K μ r = (1 / 2 : ℚ) *
      (μ (residue K (evenPreimage K r).val) +
        μ (residue K (oddPreimage K r).val)) := by
  rw [truncTransfer_eq_transfer_periodic]
  rfl

/-- The all-ones observable, normalized as in the transfer problem. -/
def uniform (K : ℕ) : Obs K := fun _ => 1

/-- The explicit product parametrization `r + 2 ^ K * q` of extended states. -/
def extendedEquiv (K : ℕ) : Fin 2 × Fin (2 ^ K) ≃ Fin (2 ^ (K + 1)) :=
  finProdFinEquiv.trans (finCongr (by
    simp only [pow_succ]
    exact Nat.mul_comm _ _))

@[simp] theorem extendedEquiv_val (K : ℕ) (q : Fin 2) (r : Fin (2 ^ K)) :
    (extendedEquiv K (q, r)).val = r.val + 2 ^ K * q.val := rfl

@[simp] theorem residue_extendedEquiv (K : ℕ) (q : Fin 2) (r : Fin (2 ^ K)) :
    residue K (extendedEquiv K (q, r)).val = r := by
  apply Fin.ext
  change (r.val + 2 ^ K * q.val) % 2 ^ K = r.val
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]

/-- Periodic extension exactly doubles mass. -/
theorem mass_periodicExtend (K : ℕ) (μ : Obs K) :
    mass (periodicExtend K μ) = 2 * mass μ := by
  classical
  calc
    mass (periodicExtend K μ) =
        ∑ qr : Fin 2 × Fin (2 ^ K), periodicExtend K μ (extendedEquiv K qr) := by
      symm
      exact Fintype.sum_equiv (extendedEquiv K) _ _ (fun _ => rfl)
    _ = ∑ qr : Fin 2 × Fin (2 ^ K), μ qr.2 := by
      apply Finset.sum_congr rfl
      intro qr _
      rcases qr with ⟨q, r⟩
      simp only [periodicExtend, residue_extendedEquiv]
    _ = 2 * mass μ := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [mass, two_mul]

/-- B's exact duality with the constant-one test function shows that transfer
halves mass. -/
theorem mass_transferOp (K : ℕ) (ρ : Obs (K + 1)) :
    mass (transferOp K ρ) = (1 / 2 : ℚ) * mass ρ := by
  have h : (∑ x : Fin (2 ^ (K + 1)), ρ x) =
      2 * ∑ r : Fin (2 ^ K), transferOp K ρ r := by
    simpa only [koopmanOp, one_mul] using
      (koopman_transfer_duality K (fun _ => (1 : ℚ)) ρ)
  change (∑ r : Fin (2 ^ K), transferOp K ρ r) =
    (1 / 2 : ℚ) * ∑ x : Fin (2 ^ (K + 1)), ρ x
  rw [h]
  ring

/-- Mass preservation for the actual truncated transfer. -/
theorem mass_truncTransfer (K : ℕ) (μ : Obs K) :
    mass (truncTransfer K μ) = mass μ := by
  rw [truncTransfer_eq_transfer_periodic, mass_transferOp, mass_periodicExtend]
  ring

/-- Nonnegativity preservation for the actual truncated transfer. -/
theorem truncTransfer_nonneg (K : ℕ) (μ : Obs K)
    (hμ : ∀ r, 0 ≤ μ r) (r : Fin (2 ^ K)) : 0 ≤ truncTransfer K μ r := by
  rw [truncTransfer_apply]
  exact mul_nonneg (by norm_num) (add_nonneg (hμ _) (hμ _))

/-- Strict positivity preservation for the actual truncated transfer. -/
theorem truncTransfer_pos (K : ℕ) (μ : Obs K)
    (hμ : ∀ r, 0 < μ r) (r : Fin (2 ^ K)) : 0 < truncTransfer K μ r := by
  rw [truncTransfer_apply]
  exact mul_pos (by norm_num) (add_pos (hμ _) (hμ _))

/-- The all-ones observable is stationary. This does not assert that every
observable is stationary. -/
theorem uniform_stationary_truncTransfer (K : ℕ) :
    truncTransfer K (uniform K) = uniform K := by
  funext r
  rw [truncTransfer_apply]
  norm_num [uniform]

@[simp] theorem trunc_rat_half_norm : ‖(1 / 2 : ℚ)‖ = (1 / 2 : ℝ) := by
  change ‖((1 / 2 : ℚ) : ℝ)‖ = (1 / 2 : ℝ)
  norm_num

/-- The actual truncated transfer is nonexpansive in the finite sup norm. -/
theorem truncTransfer_norm_le (K : ℕ) (μ : Obs K) :
    ‖truncTransfer K μ‖ ≤ ‖μ‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg μ)).mpr
  intro r
  calc
    ‖truncTransfer K μ r‖ = ‖(1 / 2 : ℚ) *
        (μ (residue K (evenPreimage K r).val) +
          μ (residue K (oddPreimage K r).val))‖ := by rw [truncTransfer_apply]
    _ = ‖(1 / 2 : ℚ)‖ * ‖μ (residue K (evenPreimage K r).val) +
          μ (residue K (oddPreimage K r).val)‖ := norm_mul _ _
    _ ≤ ‖(1 / 2 : ℚ)‖ * (‖μ (residue K (evenPreimage K r).val)‖ +
          ‖μ (residue K (oddPreimage K r).val)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = (1 / 2 : ℝ) * (‖μ (residue K (evenPreimage K r).val)‖ +
          ‖μ (residue K (oddPreimage K r).val)‖) := by rw [trunc_rat_half_norm]
    _ ≤ (1 / 2 : ℝ) * (‖μ‖ + ‖μ‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (norm_le_pi_norm μ _) (norm_le_pi_norm μ _)) (by norm_num)
    _ = ‖μ‖ := by ring

/-- A non-stationary point refutes function-level identity. -/
theorem ne_id_of_not_stationary {α : Type*} {T : α → α} {x : α} (h : T x ≠ x) :
    T ≠ id := by
  intro hT
  apply h
  simp [hT]

/-- The even preimage of zero at `K = 1` is zero. -/
lemma evenPreimage_one_zero : evenPreimage 1 (0 : Fin (2 ^ 1)) = (0 : Fin (2 ^ (1 + 1))) := by
  apply Fin.ext
  norm_num [evenPreimage]

/-- A's parity-separated uniqueness identifies the odd preimage of zero at
`K = 1` as the natural number one, without evaluating a modular inverse. -/
lemma oddPreimage_one_zero : oddPreimage 1 (0 : Fin (2 ^ 1)) = (1 : Fin (2 ^ (1 + 1))) := by
  symm
  apply preimage_unique_of_odd
  · norm_num [Nat.odd_iff]
  · norm_num [acceleratedStep, Nat.even_iff]

/-- Exact `K = 1` calculation on the point mass at zero. -/
theorem truncTransfer_one_delta_at_zero :
    truncTransfer 1 (Pi.single (0 : Fin (2 ^ 1)) (1 : ℚ)) (0 : Fin (2 ^ 1)) =
      (1 / 2 : ℚ) := by
  rw [truncTransfer_apply, evenPreimage_one_zero, oddPreimage_one_zero]
  norm_num [residue, Pi.single_apply, Fin.ext_iff]

/-- REFUTED: standard periodic truncation is not the identity, already at
`K = 1`; in particular, not every observable is stationary. -/
theorem truncTransfer_one_delta_not_stationary :
    truncTransfer 1 (Pi.single (0 : Fin (2 ^ 1)) (1 : ℚ)) ≠
      Pi.single (0 : Fin (2 ^ 1)) (1 : ℚ) := by
  intro h
  have h0 := congrFun h (0 : Fin (2 ^ 1))
  rw [truncTransfer_one_delta_at_zero] at h0
  norm_num [Pi.single_apply] at h0

theorem truncTransfer_one_ne_id : truncTransfer 1 ≠ id :=
  ne_id_of_not_stationary truncTransfer_one_delta_not_stationary

/-- Four signed point masses: `+1` at `a,b` and `-1` at `c,d`. -/
def fourSign {K : ℕ} (a b c d : Fin (2 ^ K)) : Obs K :=
  Pi.single a (1 : ℚ) + Pi.single b (1 : ℚ) - Pi.single c (1 : ℚ) - Pi.single d (1 : ℚ)

theorem mass_fourSign {K : ℕ} (a b c d : Fin (2 ^ K)) : mass (fourSign a b c d) = 0 := by
  classical
  simp [mass, fourSign, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- At four pairwise-distinct states, `fourSign` has sup norm one. -/
theorem fourSign_norm_eq_one {K : ℕ} {a b c d : Fin (2 ^ K)}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ‖fourSign a b c d‖ = 1 := by
  classical
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : 0 ≤ (1 : ℝ))).mpr
    intro r
    by_cases hra : r = a
    · subst r
      norm_num [fourSign, Pi.single_apply, hab, hac, had]
    by_cases hrb : r = b
    · subst r
      norm_num [fourSign, Pi.single_apply, Ne.symm hab, hbc, hbd]
    by_cases hrc : r = c
    · subst r
      norm_num [fourSign, Pi.single_apply, Ne.symm hac, Ne.symm hbc, hcd]
    by_cases hrd : r = d
    · subst r
      norm_num [fourSign, Pi.single_apply, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
    · norm_num [fourSign, Pi.single_apply, hra, hrb, hrc, hrd]
  · have h := norm_le_pi_norm (fourSign a b c d) a
    have ha : fourSign a b c d a = 1 := by
      simp [fourSign, hab, hac, had]
    rw [ha] at h
    norm_num at h
    exact h

/-- The shared exact G witness: `+1` at `1,4`, `-1` at `3,10`, zero elsewhere. -/
def contractionWitness4 : Obs 4 :=
  fourSign (1 : Fin (2 ^ 4)) (4 : Fin (2 ^ 4)) (3 : Fin (2 ^ 4)) (10 : Fin (2 ^ 4))

/-- The same four signed states in `Fin (2 ^ 6)`. -/
def contractionWitness6 : Obs 6 :=
  fourSign (1 : Fin (2 ^ 6)) (4 : Fin (2 ^ 6)) (3 : Fin (2 ^ 6)) (10 : Fin (2 ^ 6))

theorem mass_contractionWitness4 : mass contractionWitness4 = 0 := by
  exact mass_fourSign _ _ _ _

theorem mass_contractionWitness6 : mass contractionWitness6 = 0 := by
  exact mass_fourSign _ _ _ _

theorem contractionWitness4_norm : ‖contractionWitness4‖ = 1 := by
  unfold contractionWitness4
  apply fourSign_norm_eq_one <;> norm_num [Fin.ext_iff]

theorem contractionWitness6_norm : ‖contractionWitness6‖ = 1 := by
  unfold contractionWitness6
  apply fourSign_norm_eq_one <;> norm_num [Fin.ext_iff]

theorem contractionWitness4_ne_zero : contractionWitness4 ≠ 0 := by
  apply norm_pos_iff.mp
  rw [contractionWitness4_norm]
  norm_num

theorem contractionWitness6_ne_zero : contractionWitness6 ≠ 0 := by
  apply norm_pos_iff.mp
  rw [contractionWitness6_norm]
  norm_num

@[simp] theorem contractionWitness4_at_two : contractionWitness4 (2 : Fin (2 ^ 4)) = 0 := by
  norm_num [contractionWitness4, fourSign, Pi.single_apply, Fin.ext_iff]

@[simp] theorem contractionWitness6_at_two : contractionWitness6 (2 : Fin (2 ^ 6)) = 0 := by
  norm_num [contractionWitness6, fourSign, Pi.single_apply, Fin.ext_iff]

/-- Small closed preimage computations, proved through A's specifications. -/
lemma evenPreimage_four_two : evenPreimage 4 (2 : Fin (2 ^ 4)) = (4 : Fin (2 ^ (4 + 1))) := by
  apply Fin.ext
  norm_num [evenPreimage]

lemma oddPreimage_four_two : oddPreimage 4 (2 : Fin (2 ^ 4)) = (1 : Fin (2 ^ (4 + 1))) := by
  symm
  apply preimage_unique_of_odd
  · norm_num [Nat.odd_iff]
  · norm_num [acceleratedStep, Nat.even_iff]

lemma evenPreimage_six_two : evenPreimage 6 (2 : Fin (2 ^ 6)) = (4 : Fin (2 ^ (6 + 1))) := by
  apply Fin.ext
  norm_num [evenPreimage]

lemma oddPreimage_six_two : oddPreimage 6 (2 : Fin (2 ^ 6)) = (1 : Fin (2 ^ (6 + 1))) := by
  symm
  apply preimage_unique_of_odd
  · norm_num [Nat.odd_iff]
  · norm_num [acceleratedStep, Nat.even_iff]

/-- At output state `2`, the even preimage reduces to `4` and the odd
preimage `1` reduces to `1`; hence the witness has image `1`, not `0`. -/
theorem truncTransfer_contractionWitness4_at_two :
    truncTransfer 4 contractionWitness4 (2 : Fin (2 ^ 4)) = 1 := by
  rw [truncTransfer_apply, evenPreimage_four_two, oddPreimage_four_two]
  norm_num [residue, contractionWitness4, fourSign, Pi.single_apply, Fin.ext_iff]

/-- The analogous evaluation for `K = 6`. -/
theorem truncTransfer_contractionWitness6_at_two :
    truncTransfer 6 contractionWitness6 (2 : Fin (2 ^ 6)) = 1 := by
  rw [truncTransfer_apply, evenPreimage_six_two, oddPreimage_six_two]
  norm_num [residue, contractionWitness6, fourSign, Pi.single_apply, Fin.ext_iff]

/-- REFUTED at `K = 4`: identity and every-vector stationarity. -/
theorem contractionWitness4_not_stationary :
    truncTransfer 4 contractionWitness4 ≠ contractionWitness4 := by
  intro h
  have h2 := congrFun h (2 : Fin (2 ^ 4))
  rw [truncTransfer_contractionWitness4_at_two, contractionWitness4_at_two] at h2
  norm_num at h2

/-- REFUTED at `K = 6`: identity and every-vector stationarity. -/
theorem contractionWitness6_not_stationary :
    truncTransfer 6 contractionWitness6 ≠ contractionWitness6 := by
  intro h
  have h2 := congrFun h (2 : Fin (2 ^ 6))
  rw [truncTransfer_contractionWitness6_at_two, contractionWitness6_at_two] at h2
  norm_num at h2

theorem truncTransfer4_ne_id : truncTransfer 4 ≠ id :=
  ne_id_of_not_stationary contractionWitness4_not_stationary

theorem truncTransfer6_ne_id : truncTransfer 6 ≠ id :=
  ne_id_of_not_stationary contractionWitness6_not_stationary

theorem truncTransfer_contractionWitness4_norm :
    ‖truncTransfer 4 contractionWitness4‖ = 1 := by
  apply le_antisymm
  · exact (truncTransfer_norm_le 4 contractionWitness4).trans_eq contractionWitness4_norm
  · have h := norm_le_pi_norm (truncTransfer 4 contractionWitness4) (2 : Fin (2 ^ 4))
    rw [truncTransfer_contractionWitness4_at_two] at h
    norm_num at h
    exact h

theorem truncTransfer_contractionWitness6_norm :
    ‖truncTransfer 6 contractionWitness6‖ = 1 := by
  apply le_antisymm
  · exact (truncTransfer_norm_le 6 contractionWitness6).trans_eq contractionWitness6_norm
  · have h := norm_le_pi_norm (truncTransfer 6 contractionWitness6) (2 : Fin (2 ^ 6))
    rw [truncTransfer_contractionWitness6_at_two] at h
    norm_num at h
    exact h

/-- REFUTED at `K = 4`: every one-step sup-norm contraction factor `c < 1`
on nonzero mean-zero vectors. This is compatible with exact later mixing. -/
theorem no_meanZero_one_step_contraction_4 {c : ℝ} (hc : c < 1) :
    mass contractionWitness4 = 0 ∧ contractionWitness4 ≠ 0 ∧
      ¬ ‖truncTransfer 4 contractionWitness4‖ ≤ c * ‖contractionWitness4‖ := by
  refine ⟨mass_contractionWitness4, contractionWitness4_ne_zero, ?_⟩
  intro hle
  rw [truncTransfer_contractionWitness4_norm, contractionWitness4_norm] at hle
  norm_num at hle
  linarith

/-- REFUTED at `K = 6`: every one-step sup-norm contraction factor `c < 1`
on nonzero mean-zero vectors. This is compatible with exact later mixing. -/
theorem no_meanZero_one_step_contraction_6 {c : ℝ} (hc : c < 1) :
    mass contractionWitness6 = 0 ∧ contractionWitness6 ≠ 0 ∧
      ¬ ‖truncTransfer 6 contractionWitness6‖ ≤ c * ‖contractionWitness6‖ := by
  refine ⟨mass_contractionWitness6, contractionWitness6_ne_zero, ?_⟩
  intro hle
  rw [truncTransfer_contractionWitness6_norm, contractionWitness6_norm] at hle
  norm_num at hle
  linarith

end CollatzTransferOperator
