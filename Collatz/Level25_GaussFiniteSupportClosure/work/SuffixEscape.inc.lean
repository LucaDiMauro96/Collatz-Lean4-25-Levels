-- Append after the renamed Level 24 API.  No Lean/Lake invocation was made.
-- The namespace below assumes the autonomous base rename CollatzGaussClosure
-- to CollatzGaussClosure.

namespace CollatzGaussClosure

/-- A parity word at time `k + m` splits into its prefix and the word of the
time-`k` orbit. -/
theorem parityWord_add_25 (n k m : ℕ) :
    parityWord n (k + m) = parityWord n k ++ parityWord (acceleratedOrbit n k) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hbit : parityVector n (k + m) =
          parityVector (acceleratedOrbit n k) m := by
        simpa [parityVector] using congrArg parityBit (acceleratedOrbit_add n k m)
      rw [show k + (m + 1) = (k + m) + 1 by omega,
        parityWord_succ n (k + m), ih,
        parityWord_succ (acceleratedOrbit n k) m, hbit, List.append_assoc]

/-- The correction has a subtraction-free geometric cap. -/
theorem cycleCorrection_add_two_pow_le_three_pow_25 (n k : ℕ) :
    cycleCorrection n k + 2 ^ k ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · simp only [cycleCorrection, h, ↓reduceIte, pow_succ]
        have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
        omega
      · simp only [cycleCorrection, h, ↓reduceIte, pow_succ]
        nlinarith [ih]

/-- An all-`true` parity word of length `m` forces `n + 1` to be divisible by
`2^m`.  The proof uses only the affine and Gauss congruences and coprime
cancellation; no binary-size hypothesis is needed. -/
theorem two_pow_dvd_add_one_of_parityWord_eq_replicate_true_25 {n m : ℕ}
    (hword : parityWord n m = List.replicate m true) :
    2 ^ m ∣ n + 1 := by
  have hxmod : 3 ^ cycleOdds n m * n + cycleCorrection n m ≡
      0 [MOD 2 ^ m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨acceleratedOrbit n m, (affine_identity n m).symm⟩
  rw [cycleOdds_eq_count_true, cycleCorrection_eq_wordCorrection, hword,
    List.count_replicate_self] at hxmod
  have hrmod := gaussCanonicalResidue_modEq (List.replicate m true)
  rw [List.count_replicate_self, gaussCanonicalResidue_replicate_true,
    List.length_replicate] at hrmod
  have hmul : 3 ^ m * n ≡ 3 ^ m * (2 ^ m - 1) [MOD 2 ^ m] :=
    Nat.ModEq.add_right_cancel' (wordCorrection (List.replicate m true))
      (hxmod.trans hrmod.symm)
  have hcop : Nat.gcd (2 ^ m) (3 ^ m) = 1 := by
    rw [Nat.gcd_comm]
    exact three_pow_coprime_two_pow m m
  have hmod : n ≡ 2 ^ m - 1 [MOD 2 ^ m] :=
    Nat.ModEq.cancel_left_of_coprime hcop hmul
  have hp : 0 < 2 ^ m := by positivity
  have hzero : (2 ^ m - 1) + 1 ≡ 0 [MOD 2 ^ m] := by
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.modulus_modEq_zero
  exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right 1 hmod).trans hzero)

/-- The affine identity and the additive correction cap give a coarse bound on
`orbit + 1`, with no truncated subtraction. -/
theorem two_pow_mul_orbit_add_one_le_25 (n k : ℕ) :
    2 ^ k * (acceleratedOrbit n k + 1) ≤ 3 ^ k * (n + 1) := by
  have hS : cycleOdds n k ≤ k := cycleOdds_le n k
  have hthree : 3 ^ cycleOdds n k ≤ 3 ^ k :=
    Nat.pow_le_pow_right (by decide) hS
  have hcorrection := cycleCorrection_add_two_pow_le_three_pow_25 n k
  calc
    2 ^ k * (acceleratedOrbit n k + 1) =
        3 ^ cycleOdds n k * n + (cycleCorrection n k + 2 ^ k) := by
      simp only [mul_add, mul_one, affine_identity, Nat.add_assoc]
    _ ≤ 3 ^ k * n + 3 ^ k :=
      Nat.add_le_add (Nat.mul_le_mul_right n hthree) hcorrection
    _ = 3 ^ k * (n + 1) := by rw [mul_add, mul_one]

/-- Arithmetic core of the suffix escape.  A canonical full parity word with a
sufficiently long all-`true` suffix cannot start below `2^L`. -/
theorem not_lt_two_pow_of_parityWord_append_replicate_true_25
    {n : ℕ} {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hm : k0 + L + 1 ≤ m)
    (hword : parityWord n (k0 + m) = w0 ++ List.replicate m true)
    (hn : n < 2 ^ L) : False := by
  have hcat : parityWord n k0 ++ parityWord (acceleratedOrbit n k0) m =
      w0 ++ List.replicate m true :=
    (parityWord_add_25 n k0 m).symm.trans hword
  have hlen : (parityWord n k0).length = w0.length := by simp [hw0]
  have hsuffix : parityWord (acceleratedOrbit n k0) m = List.replicate m true :=
    (List.append_inj hcat hlen).2
  have hdvd : 2 ^ m ∣ acceleratedOrbit n k0 + 1 :=
    two_pow_dvd_add_one_of_parityWord_eq_replicate_true_25 hsuffix
  have hlow : 2 ^ m ≤ acceleratedOrbit n k0 + 1 :=
    Nat.le_of_dvd (by omega) hdvd
  have hpowlow : 2 ^ (k0 + m) ≤ 2 ^ k0 * (acceleratedOrbit n k0 + 1) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hlow
  have hthree : 3 ^ k0 ≤ 2 ^ (2 * k0) := by
    calc
      3 ^ k0 ≤ 4 ^ k0 := Nat.pow_le_pow_left (by decide) k0
      _ = (2 ^ 2) ^ k0 := by norm_num
      _ = 2 ^ (2 * k0) := (pow_mul 2 2 k0).symm
  have hn1 : n + 1 ≤ 2 ^ L := by omega
  have hupper : 2 ^ k0 * (acceleratedOrbit n k0 + 1) ≤ 2 ^ (2 * k0 + L) := by
    calc
      2 ^ k0 * (acceleratedOrbit n k0 + 1) ≤ 3 ^ k0 * (n + 1) :=
        two_pow_mul_orbit_add_one_le_25 n k0
      _ ≤ 3 ^ k0 * 2 ^ L := Nat.mul_le_mul_left _ hn1
      _ ≤ 2 ^ (2 * k0) * 2 ^ L := Nat.mul_le_mul_right _ hthree
      _ = 2 ^ (2 * k0 + L) := by rw [pow_add]
  have hexponent : 2 * k0 + L < k0 + m := by omega
  have hstrict : 2 ^ (2 * k0 + L) < 2 ^ (k0 + m) :=
    Nat.pow_lt_pow_right (by decide) hexponent
  exact (not_lt_of_ge (hpowlow.trans hupper)) hstrict

/-- Sharp uniform cutoff for an arbitrary prefix followed by an all-`true`
suffix.  In particular the final residue is outside every shell below `2^L`. -/
theorem two_pow_le_gaussCanonicalResidue_append_replicate_true_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hm : k0 + L + 1 ≤ m) :
    2 ^ L ≤ gaussCanonicalResidue (w0 ++ List.replicate m true) := by
  by_contra! hn
  apply not_lt_two_pow_of_parityWord_append_replicate_true_25 hw0 hm ?_ hn
  have hword := parityWord_gaussCanonicalResidue (w0 ++ List.replicate m true)
  simpa [hw0] using hword

/-- Strong size-shell form, with a cutoff strictly smaller than the requested
Level 25 cutoff. -/
theorem gaussCanonicalResidue_append_replicate_true_size_ne_strong_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hL : 2 ≤ L) (hm : k0 + L + 1 ≤ m) :
    Nat.size (gaussCanonicalResidue (w0 ++ List.replicate m true)) ≠ L := by
  have hge := two_pow_le_gaussCanonicalResidue_append_replicate_true_25 hw0 hm
  intro hsize
  have hlt := (size_bounds hsize (by omega)).2
  exact (not_lt_of_ge hge) hlt

/-- Requested Level 25 uniform all-`true` suffix escape. -/
theorem gaussCanonicalResidue_append_replicate_true_size_ne_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hL : 2 ≤ L) (hm : 3 * k0 + L + 2 ≤ m) :
    Nat.size (gaussCanonicalResidue (w0 ++ List.replicate m true)) ≠ L := by
  apply gaussCanonicalResidue_append_replicate_true_size_ne_strong_25 hw0 hL
  omega

/-- Equivalent open-shell formulation at the stronger cutoff. -/
theorem gaussCanonicalResidue_append_replicate_true_not_mem_shell_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hm : k0 + L + 1 ≤ m) :
    ¬ (2 ^ (L - 1) ≤ gaussCanonicalResidue (w0 ++ List.replicate m true) ∧
      gaussCanonicalResidue (w0 ++ List.replicate m true) < 2 ^ L) := by
  rintro ⟨-, hlt⟩
  exact (not_lt_of_ge
    (two_pow_le_gaussCanonicalResidue_append_replicate_true_25 hw0 hm)) hlt

/-- The strengthened cutoff cannot be weakened to `m ≥ k0 + L`: at `k0 = 0`,
`L = m = 2`, the residue is `3`, whose binary size is `2`. -/
theorem audit_suffix_escape_weakening_k0_zero_L2_25 :
    gaussCanonicalResidue ([] ++ List.replicate 2 true) = 3 ∧
      Nat.size 3 = 2 ∧ (2 : ℕ) = 0 + 2 := by
  have hR : gaussCanonicalResidue (List.replicate 2 true) = 3 := by
    norm_num [gaussCanonicalResidue_replicate_true]
  rw [List.nil_append, hR]
  decide

end CollatzGaussClosure
