/-
General basis collapse for component C.  Place after A_integration.inc.lean,
inside namespace CollatzWeightedTransfer.  This uses only the local orbit,
preimage, two-preimage bijection, and weighted-mass APIs.
-/

open scoped BigOperators

/-- `μ` depends only on its input residue modulo `p`. -/
def PeriodicMod (K p : ℕ) (μ : Obs K) : Prop :=
  ∀ r s : Fin (2 ^ K), r.val ≡ s.val [MOD p] → μ r = μ s

/-- Every observable is periodic modulo its full residue modulus. -/
theorem periodicMod_self (K : ℕ) (μ : Obs K) : PeriodicMod K (2 ^ K) μ := by
  intro r s h
  have hrs : r = s := Fin.ext (h.eq_of_lt_of_lt r.isLt s.isLt)
  rw [hrs]

/-- Transfer exactly halves the period of an observable. -/
theorem periodicMod_weightedTransfer {K j : ℕ} (hj : 0 < j) (hjK : j ≤ K)
    (lambda : ℚ) (μ : Obs K) (hμ : PeriodicMod K (2 ^ j) μ) :
    PeriodicMod K (2 ^ (j - 1)) (weightedTransfer K lambda μ) := by
  intro r s hrs
  have hpow : 2 * 2 ^ (j - 1) = 2 ^ j := by
    rw [← Nat.pow_succ, Nat.sub_add_cancel hj]
  have hrs' : 2 * r.val ≡ 2 * s.val [MOD 2 ^ j] := by
    rw [← hpow]
    exact hrs.mul_left' 2
  have he : (evenPreimage K r).val ≡ (evenPreimage K s).val [MOD 2 ^ j] := by
    simpa only [evenPreimage_val] using hrs'
  have hrOdd := (oddPreimage_numerator_modEq K r).of_dvd
    (Nat.pow_dvd_pow 2 (show j ≤ K + 1 by omega))
  have hsOdd := (oddPreimage_numerator_modEq K s).of_dvd
    (Nat.pow_dvd_pow 2 (show j ≤ K + 1 by omega))
  have ho : (oddPreimage K r).val ≡ (oddPreimage K s).val [MOD 2 ^ j] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (show Nat.Coprime 3 (2 ^ j) from
        (by norm_num [Nat.Coprime] : Nat.Coprime 3 2).pow_right j).symm
    apply Nat.ModEq.add_right_cancel' 1
    exact hrOdd.trans (hrs'.trans hsOdd.symm)
  have hjdvd : 2 ^ j ∣ 2 ^ K := Nat.pow_dvd_pow 2 hjK
  have he' : (eK K r).val ≡ (eK K s).val [MOD 2 ^ j] :=
    ((residue_modEq K (evenPreimage K r).val).of_dvd hjdvd).trans
      (he.trans ((residue_modEq K (evenPreimage K s).val).of_dvd hjdvd).symm)
  have ho' : (oK K r).val ≡ (oK K s).val [MOD 2 ^ j] :=
    ((residue_modEq K (oddPreimage K r).val).of_dvd hjdvd).trans
      (ho.trans ((residue_modEq K (oddPreimage K s).val).of_dvd hjdvd).symm)
  simp only [weightedTransfer]
  rw [hμ _ _ he', hμ _ _ ho']

/-- After `j ≤ K` steps the output period is `2^(K-j)`. -/
theorem periodicMod_weightedTransfer_iterate {K j : ℕ} (hj : j ≤ K)
    (lambda : ℚ) (μ : Obs K) :
    PeriodicMod K (2 ^ (K - j)) ((weightedTransfer K lambda)^[j] μ) := by
  revert hj μ
  induction j with
  | zero =>
      intro hj μ
      simpa only [Nat.sub_zero, Function.iterate_zero_apply] using periodicMod_self K μ
  | succ j ih =>
      intro hj μ
      have hjk : j ≤ K := by omega
      rw [Function.iterate_succ_apply']
      have hprev := ih hjk μ
      have hpos : 0 < K - j := by omega
      have hle : K - j ≤ K := Nat.sub_le _ _
      have h := periodicMod_weightedTransfer hpos hle lambda _ hprev
      simpa only [Nat.sub_sub] using h

/-- At time `K`, every two output rows agree. -/
theorem weightedTransfer_iterate_rows_eq (K : ℕ) (lambda : ℚ) (μ : Obs K)
    (r s : Fin (2 ^ K)) :
    (weightedTransfer K lambda)^[K] μ r = (weightedTransfer K lambda)^[K] μ s := by
  have h := periodicMod_weightedTransfer_iterate (K := K) (j := K)
    (Nat.le_refl K) lambda μ r s
  apply h
  simp only [Nat.sub_self, pow_zero]
  exact Nat.modEq_one

/-- Weight attached to one full preimage, before summing its two lifts. -/
def pathWeight (K j : ℕ) (lambda : ℚ) (n : ℕ) : ℚ :=
  (if Even n then (1 / 2 : ℚ) else lambda / 2) *
    lambda ^ cycleOdds (stepResidue K n).val j

/-- The two-lift weight is half of the target word weight. -/
theorem pathWeight_of_residue {K j : ℕ} (hj : j + 1 ≤ K) (lambda : ℚ)
    (x : Fin (2 ^ K)) (n : ℕ) (hn : residue K n = x) :
    pathWeight K j lambda n = (1 / 2 : ℚ) * lambda ^ cycleOdds x.val (j + 1) := by
  have hxn : x.val ≡ n.val [MOD 2 ^ K] := by
    rw [← hn]
    exact residue_modEq K n
  have hnx : n.val ≡ x.val [MOD 2 ^ (j + 1)] :=
    hxn.symm.of_dvd (Nat.pow_dvd_pow 2 hj)
  have hcount : cycleOdds n (j + 1) = cycleOdds x.val (j + 1) :=
    cycleOdds_eq_of_modEq hnx
  have hstepMod : (stepResidue K n).val ≡ acceleratedStep n [MOD 2 ^ j] :=
    (residue_modEq K (acceleratedStep n)).of_dvd
      (Nat.pow_dvd_pow 2 (show j ≤ K by omega))
  have hstep : cycleOdds (stepResidue K n).val j = cycleOdds (acceleratedStep n) j :=
    cycleOdds_eq_of_modEq hstepMod
  by_cases he : Even n
  · have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    have hS : cycleOdds x.val (j + 1) = cycleOdds (stepResidue K n).val j := by
      rw [← hcount, cycleOdds_succ_apply, if_neg hno, zero_add, hstep]
    simp only [pathWeight, he, if_true, hS]
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    have hS : cycleOdds x.val (j + 1) = cycleOdds (stepResidue K n).val j + 1 := by
      rw [← hcount, cycleOdds_succ_apply, if_pos ho, hstep]
    simp only [pathWeight, he, if_false, hS, pow_succ]
    ring

/-- Reindexing by the two full preimages gives the one-step dual sum. -/
theorem sum_pathWeight_eq_transfer (K j : ℕ) (lambda : ℚ) (μ : Obs K) :
    (∑ n : Fin (2 ^ (K + 1)),
      μ (residue K n.val) * pathWeight K j lambda n.val) =
    ∑ y : Fin (2 ^ K),
      weightedTransfer K lambda μ y * lambda ^ cycleOdds y.val j := by
  let pair := parityPreimagePair (evenPreimage K) (oddPreimage K)
  have hpair : Function.Bijective pair := by
    apply parityPreimagePair_bijective
      (fun x : Fin (2 ^ (K + 1)) => stepResidue K x.val)
      (evenPreimage K) (oddPreimage K)
    · exact stepResidue_evenPreimage K
    · exact stepResidue_oddPreimage K
    · exact evenPreimage_ne_oddPreimage K
    · intro n
      exact preimage_eq_even_or_odd n rfl
  calc
    (∑ n : Fin (2 ^ (K + 1)),
        μ (residue K n.val) * pathWeight K j lambda n.val) =
      ∑ p : Fin (2 ^ K) × Bool,
        μ (residue K (pair p).val) * pathWeight K j lambda (pair p).val := by
      symm
      exact Fintype.sum_bijective pair hpair _ _ (fun _ ↦ rfl)
    _ = ∑ y : Fin (2 ^ K), ∑ b : Bool,
        μ (residue K (pair (y, b)).val) * pathWeight K j lambda (pair (y, b)).val := by
      rw [Fintype.sum_prod_type]
    _ = ∑ y : Fin (2 ^ K),
        weightedTransfer K lambda μ y * lambda ^ cycleOdds y.val j := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Fintype.sum_bool]
      simp only [pair, parityPreimagePair, Bool.false_eq_true, if_false, if_true,
        pathWeight, weightedTransfer, eK, oK, stepResidue_evenPreimage,
        stepResidue_oddPreimage, evenPreimage_even, oddPreimage_odd,
        Nat.not_even_iff_odd]
      ring

/-- High-bit/low-residue equivalence for the two lifts. -/
def residueLiftEquiv (K : ℕ) : Fin 2 × Fin (2 ^ K) ≃ Fin (2 ^ (K + 1)) :=
  finProdFinEquiv.trans (finCongr (by rw [Nat.pow_succ, Nat.mul_comm]))

/-- The second inverse component is exactly the canonical residue. -/
theorem residueLiftEquiv_symm_snd (K : ℕ) (n : Fin (2 ^ (K + 1))) :
    ((residueLiftEquiv K).symm n).2 = residue K n.val := by
  apply Fin.ext
  rfl

@[simp] theorem residue_residueLiftEquiv_apply (K : ℕ)
    (b : Fin 2) (x : Fin (2 ^ K)) :
    residue K ((residueLiftEquiv K) (b, x)).val = x := by
  rw [← residueLiftEquiv_symm_snd]
  simp only [Equiv.symm_apply_apply]

/-- Reindexing by high bit and low residue evaluates the same full-preimage
sum as the next odd-count weight. -/
theorem sum_pathWeight_eq_next (K j : ℕ) (hj : j + 1 ≤ K) (lambda : ℚ) (μ : Obs K) :
    (∑ n : Fin (2 ^ (K + 1)),
      μ (residue K n.val) * pathWeight K j lambda n.val) =
    ∑ x : Fin (2 ^ K), μ x * lambda ^ cycleOdds x.val (j + 1) := by
  let liftEquiv := residueLiftEquiv K
  calc
    (∑ n : Fin (2 ^ (K + 1)),
        μ (residue K n.val) * pathWeight K j lambda n.val) =
      ∑ p : Fin 2 × Fin (2 ^ K),
        μ (residue K (liftEquiv p).val) * pathWeight K j lambda (liftEquiv p).val := by
      symm
      exact liftEquiv.sum_comp _
    _ = ∑ b : Fin 2, ∑ x : Fin (2 ^ K),
        μ (residue K (liftEquiv (b, x)).val) * pathWeight K j lambda (liftEquiv (b, x)).val := by
      rw [Fintype.sum_prod_type]
    _ = ∑ x : Fin (2 ^ K), ∑ b : Fin 2,
        μ (residue K (liftEquiv (b, x)).val) * pathWeight K j lambda (liftEquiv (b, x)).val := by
      exact Fintype.sum_comm
    _ = ∑ x : Fin (2 ^ K), μ x * lambda ^ cycleOdds x.val (j + 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Fin.sum_univ_two]
      have h0 := pathWeight_of_residue hj lambda x (liftEquiv (0, x)).val
        (residue_residueLiftEquiv_apply K 0 x)
      have h1 := pathWeight_of_residue hj lambda x (liftEquiv (1, x)).val
        (residue_residueLiftEquiv_apply K 1 x)
      simp only [liftEquiv, residue_residueLiftEquiv_apply, h0, h1]
      ring

/-- Exact dual mass formula for every observable and every `j ≤ K`. -/
theorem mass_weightedTransfer_iterate_eq_sum {K j : ℕ} (hj : j ≤ K)
    (lambda : ℚ) (μ : Obs K) :
    mass ((weightedTransfer K lambda)^[j] μ) =
      ∑ x : Fin (2 ^ K), μ x * lambda ^ cycleOdds x.val j := by
  revert hj μ
  induction j with
  | zero =>
      intro hj μ
      simp only [Function.iterate_zero_apply, mass, cycleOdds_zero, pow_zero, mul_one]
  | succ j ih =>
      intro hj μ
      rw [Function.iterate_succ_apply, ih (show j ≤ K by omega)]
      rw [← sum_pathWeight_eq_transfer]
      exact sum_pathWeight_eq_next K j (by omega) lambda μ

/-- General sparse basis collapse: at time `K`, each basis vector has constant
rows and its value is the exact weight of its length-`K` parity word. -/
theorem weightedTransfer_basis_collapse (K : ℕ) (lambda : ℚ)
    (x r : Fin (2 ^ K)) :
    (weightedTransfer K lambda)^[K] (Pi.single x (1 : ℚ)) r =
      (1 / (2 : ℚ) ^ K) * lambda ^ cycleOdds x.val K := by
  let μ : Obs K := Pi.single x (1 : ℚ)
  have hrow : (weightedTransfer K lambda)^[K] μ r =
      (weightedTransfer K lambda)^[K] μ 0 :=
    weightedTransfer_iterate_rows_eq K lambda μ r 0
  rw [hrow]
  have hmass : mass ((weightedTransfer K lambda)^[K] μ) =
      (2 ^ K : ℚ) * (weightedTransfer K lambda)^[K] μ 0 := by
    have hc (s : Fin (2 ^ K)) : (weightedTransfer K lambda)^[K] μ s =
        (weightedTransfer K lambda)^[K] μ 0 :=
      weightedTransfer_iterate_rows_eq K lambda μ s 0
    simp only [mass]
    simp_rw [hc]
    simp
  have hdual := mass_weightedTransfer_iterate_eq_sum (K := K) (j := K)
    (Nat.le_refl K) lambda μ
  have hsingle : (∑ y : Fin (2 ^ K), μ y * lambda ^ cycleOdds y.val K) =
      lambda ^ cycleOdds x.val K := by
    simp [μ]
  rw [hsingle] at hdual
  have hscale : (2 ^ K : ℚ) * (weightedTransfer K lambda)^[K] μ 0 =
      lambda ^ cycleOdds x.val K := by
    rw [← hmass]
    exact hdual
  have hq : (2 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
  have hc : (weightedTransfer K lambda)^[K] μ 0 =
      lambda ^ cycleOdds x.val K / (2 : ℚ) ^ K := by
    apply (eq_div_iff hq).mpr
    rw [mul_comm]
    exact hscale
  rw [hc]
  ring
