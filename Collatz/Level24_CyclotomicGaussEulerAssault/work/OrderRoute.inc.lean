-- Alternative order/injectivity route. Append after the corrected critical formula.
-- Dependencies in the parent namespace:
--   three_pow_two_pow_sub_two_modEq
--   three_pow_critical_modEq

namespace CollatzGaussEulerAssault.OrderRoute

/-- Powers of a natural number are one in `ZMod (2^k)` exactly when they are
congruent to one modulo `2^k`. -/
theorem three_pow_eq_one_zmod_iff (k e : ℕ) :
    (((3 : ℕ) : ZMod (2 ^ k)) ^ e = 1) ↔
      3 ^ e ≡ 1 [MOD 2 ^ k] := by
  simpa only [Nat.cast_pow, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff (3 ^ e) 1 (2 ^ k))

/-- The corrected critical power is not one modulo `2^k`. -/
theorem three_pow_two_pow_sub_three_not_modEq_one (k : ℕ) (hk : 4 ≤ k) :
    ¬ (3 ^ (2 ^ (k - 3)) ≡ 1 [MOD 2 ^ k]) := by
  intro h
  have hadd : 1 + 2 ^ (k - 1) ≡ 1 + 0 [MOD 2 ^ k] := by
    simpa only [Nat.add_zero] using
      (CollatzGaussEulerAssault.three_pow_critical_modEq k hk).symm.trans h
  have hzero : 2 ^ (k - 1) ≡ 0 [MOD 2 ^ k] :=
    Nat.ModEq.add_left_cancel' 1 hadd
  have hdvd : 2 ^ k ∣ 2 ^ (k - 1) := Nat.modEq_zero_iff_dvd.mp hzero
  have hle : k ≤ k - 1 :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
  omega

/-- In the multiplicative monoid of `ZMod (2^k)`, three has exact order
`2^(k-2)` for every `k ≥ 3`. -/
theorem three_pow_orderOf_zmod (k : ℕ) (hk : 3 ≤ k) :
    orderOf (((3 : ℕ) : ZMod (2 ^ k))) = 2 ^ (k - 2) := by
  by_cases hk3 : k = 3
  · subst k
    refine (orderOf_eq_iff (by norm_num : 0 < 2 ^ (3 - 2))).2 ?_
    constructor
    · exact (three_pow_eq_one_zmod_iff 3 (2 ^ (3 - 2))).2
        (CollatzGaussEulerAssault.three_pow_two_pow_sub_two_modEq 3 (by decide))
    · intro m hm hpos
      have hmone : m = 1 := by
        norm_num at hm
        omega
      subst m
      decide
  · have hk4 : 4 ≤ k := by omega
    let x := ((3 : ℕ) : ZMod (2 ^ k))
    change orderOf x = 2 ^ (k - 2)
    have hpow : x ^ (2 ^ (k - 2)) = 1 :=
      (three_pow_eq_one_zmod_iff k (2 ^ (k - 2))).2
        (CollatzGaussEulerAssault.three_pow_two_pow_sub_two_modEq k hk)
    have hdvd : orderOf x ∣ 2 ^ (k - 2) := orderOf_dvd_of_pow_eq_one hpow
    have hnot : ¬ orderOf x ∣ 2 ^ (k - 3) := by
      intro hd
      have hone : x ^ (2 ^ (k - 3)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      have hc : 3 ^ (2 ^ (k - 3)) ≡ 1 [MOD 2 ^ k] :=
        (three_pow_eq_one_zmod_iff k (2 ^ (k - 3))).1 hone
      exact three_pow_two_pow_sub_three_not_modEq_one k hk4 hc
    have hexponent : k - 2 = (k - 3) + 1 := by omega
    rw [hexponent] at hdvd ⊢
    exact Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two hnot hdvd

/-- No positive exponent below `2^(k-2)` is a period of three modulo `2^k`. -/
theorem three_pow_not_modEq_one_of_pos_lt {k j : ℕ} (hk : 3 ≤ k)
    (hjpos : 0 < j) (hj : j < 2 ^ (k - 2)) :
    ¬ (3 ^ j ≡ 1 [MOD 2 ^ k]) := by
  intro h
  have hone : (((3 : ℕ) : ZMod (2 ^ k)) ^ j = 1) :=
    (three_pow_eq_one_zmod_iff k j).2 h
  have hjorder : j < orderOf (((3 : ℕ) : ZMod (2 ^ k))) := by
    rwa [three_pow_orderOf_zmod k hk]
  exact pow_ne_one_of_lt_orderOf (Nat.ne_of_gt hjpos) hjorder hone

/-- Alternative proof of power-of-three injectivity, with no high/low exponent
split: the exponents lie below the exact order in `ZMod (2^k)`. -/
theorem three_pow_inj_mod_pow2_modEq {k i j : ℕ} (hk : 3 ≤ k)
    (hi : i < 2 ^ (k - 2)) (hj : j < 2 ^ (k - 2))
    (hij : 3 ^ i ≡ 3 ^ j [MOD 2 ^ k]) : i = j := by
  have hz : (((3 : ℕ) : ZMod (2 ^ k)) ^ i =
      ((3 : ℕ) : ZMod (2 ^ k)) ^ j) := by
    simpa only [Nat.cast_pow] using
      (ZMod.natCast_eq_natCast_iff (3 ^ i) (3 ^ j) (2 ^ k)).2 hij
  have hiorder : i < orderOf (((3 : ℕ) : ZMod (2 ^ k))) := by
    rwa [three_pow_orderOf_zmod k hk]
  have hjorder : j < orderOf (((3 : ℕ) : ZMod (2 ^ k))) := by
    rwa [three_pow_orderOf_zmod k hk]
  exact pow_injOn_Iio_orderOf hiorder hjorder hz

/-- The same alternative injectivity proof for literal least-residue equality. -/
theorem three_pow_inj_mod_pow2 {k i j : ℕ} (hk : 3 ≤ k)
    (hi : i < 2 ^ (k - 2)) (hj : j < 2 ^ (k - 2))
    (h : 3 ^ i % 2 ^ k = 3 ^ j % 2 ^ k) : i = j := by
  exact three_pow_inj_mod_pow2_modEq hk hi hj h

end CollatzGaussEulerAssault.OrderRoute
