namespace CollatzEliminateOscillating

/-- Squaring lifts a congruence for an odd base from `2^k` to `2^(k+1)`. -/
theorem odd_pow_modEq_two_pow_succ {a e k : ℕ} (ha : Odd a)
    (h : a ^ e ≡ 1 [MOD 2 ^ k]) :
    a ^ (2 * e) ≡ 1 [MOD 2 ^ (k + 1)] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  simp only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h ⊢
  rw [pow_succ, show (a : ℤ) ^ (2 * e) = ((a : ℤ) ^ e) ^ 2 by
    rw [mul_comm, pow_mul]]
  have htwo : (2 : ℤ) ∣ (a : ℤ) ^ e + 1 := by
    have hodd : Odd ((a ^ e : ℕ) : ℤ) := ha.pow.natCast
    simpa only [Nat.cast_pow] using hodd.add_one.two_dvd
  have hfactor :
      (1 - (a : ℤ) ^ e) * ((a : ℤ) ^ e + 1) =
        1 - ((a : ℤ) ^ e) ^ 2 := by
    ring
  rw [← hfactor]
  exact mul_dvd_mul h htwo

/-- The base congruence for the power-of-three lifting family. -/
theorem three_sq_modEq_eight : 3 ^ 2 ≡ 1 [MOD 8] := by
  decide

/-- For `k ≥ 3`, the `2^(k-2)`-th power of three is one modulo `2^k`. -/
theorem three_pow_two_pow_sub_two_modEq (k : ℕ) (hk : 3 ≤ k) :
    3 ^ (2 ^ (k - 2)) ≡ 1 [MOD 2 ^ k] := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hexponent : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
        ring
      rw [hexponent]
      exact odd_pow_modEq_two_pow_succ (by decide : Odd 3) ih

/-- The lower bound is necessary: the truncated-exponent statement fails at `k = 2`. -/
theorem three_pow_two_pow_sub_two_not_modEq_two :
    ¬ (3 ^ (2 ^ (2 - 2)) ≡ 1 [MOD 2 ^ 2]) := by
  decide

end CollatzEliminateOscillating
