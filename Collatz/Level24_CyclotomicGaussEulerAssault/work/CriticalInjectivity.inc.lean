namespace CollatzGaussEulerAssault

/-- Squaring lifts the critical half-period residue to the next power of two. -/
theorem odd_pow_critical_modEq_two_pow_succ {a e k : ℕ} (ha : Odd a)
    (hk : 3 ≤ k) (h : a ^ e ≡ 1 + 2 ^ (k - 1) [MOD 2 ^ k]) :
    a ^ (2 * e) ≡ 1 + 2 ^ k [MOD 2 ^ (k + 1)] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h ⊢
  rw [show (a : ℤ) ^ (2 * e) = ((a : ℤ) ^ e) ^ 2 by
    rw [mul_comm, pow_mul]]
  have hevenPow : Even (2 ^ (k - 1)) :=
    (show Even (2 : ℕ) by decide).pow_of_ne_zero (by omega)
  have hbOdd : Odd (((1 + 2 ^ (k - 1) : ℕ) : ℤ)) :=
    hevenPow.one_add.natCast
  have haOdd : Odd ((a ^ e : ℕ) : ℤ) := ha.pow.natCast
  have htwo : (2 : ℤ) ∣ (1 + (2 : ℤ) ^ (k - 1)) + (a : ℤ) ^ e := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      (hbOdd.add_odd haOdd).two_dvd
  have hmain : (2 : ℤ) ^ (k + 1) ∣
      ((1 + (2 : ℤ) ^ (k - 1)) - (a : ℤ) ^ e) *
        ((1 + (2 : ℤ) ^ (k - 1)) + (a : ℤ) ^ e) := by
    rw [pow_succ]
    exact mul_dvd_mul h htwo
  have htail : (2 : ℤ) ^ (k + 1) ∣ ((2 : ℤ) ^ (k - 1)) ^ 2 := by
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have hkpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    calc
      (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (k - 1) := by rw [pow_succ]; ring
  have hfactor :
      ((1 + (2 : ℤ) ^ (k - 1)) - (a : ℤ) ^ e) *
          ((1 + (2 : ℤ) ^ (k - 1)) + (a : ℤ) ^ e) -
        ((2 : ℤ) ^ (k - 1)) ^ 2 =
      1 + (2 : ℤ) ^ k - ((a : ℤ) ^ e) ^ 2 := by
    rw [hkpow]
    ring
  rw [← hfactor]
  exact dvd_sub hmain htail

/-- The corrected critical congruence, valid from modulus `2^4` onwards. -/
theorem three_pow_critical_modEq (k : ℕ) (hk : 4 ≤ k) :
    3 ^ (2 ^ (k - 3)) ≡ 1 + 2 ^ (k - 1) [MOD 2 ^ k] := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hexponent : 2 ^ (k + 1 - 3) = 2 * 2 ^ (k - 3) := by
        rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ]
        ring
      rw [hexponent]
      have he : k + 1 - 1 = k := by omega
      simpa only [he] using
        odd_pow_critical_modEq_two_pow_succ (a := 3) (e := 2 ^ (k - 3))
          (k := k) (by decide) (by omega) ih

/-- Descriptive exponent-named alias for the corrected critical congruence. -/
theorem three_pow_two_pow_sub_three_modEq (k : ℕ) (hk : 4 ≤ k) :
    3 ^ (2 ^ (k - 3)) ≡ 1 + 2 ^ (k - 1) [MOD 2 ^ k] :=
  three_pow_critical_modEq k hk

/-- The originally requested extension to `k = 3` is false: `3 ≢ 5 [MOD 8]`. -/
theorem three_pow_critical_not_modEq_three :
    ¬ (3 ^ (2 ^ (3 - 3)) ≡ 1 + 2 ^ (3 - 1) [MOD 2 ^ 3]) := by
  decide

/-- Bounded injectivity of powers of three, in congruence form. -/
theorem three_pow_inj_mod_pow2_modEq (k : ℕ) (hk : 3 ≤ k) :
    ∀ {i j : ℕ}, i < 2 ^ (k - 2) → j < 2 ^ (k - 2) →
      3 ^ i ≡ 3 ^ j [MOD 2 ^ k] → i = j := by
  induction k, hk using Nat.le_induction with
  | base =>
      intro i j hi hj h
      have hi' : i = 0 ∨ i = 1 := by omega
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · rfl
      · norm_num [Nat.ModEq] at h
      · norm_num [Nat.ModEq] at h
      · rfl
  | succ k hk ih =>
      intro i j hi hj h
      have hexponent : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
        ring
      rw [hexponent] at hi hj
      let q : ℕ := 2 ^ (k - 2)
      change i < 2 * q at hi
      change j < 2 * q at hj
      have hcrit : 3 ^ q ≡ 1 + 2 ^ k [MOD 2 ^ (k + 1)] := by
        dsimp only [q]
        have he : k + 1 - 3 = k - 2 := by omega
        have hs : k + 1 - 1 = k := by omega
        simpa only [he, hs] using three_pow_critical_modEq (k + 1) (by omega)
      have hhighlow : ∀ r s : ℕ, r < q → s < q →
          3 ^ (q + r) ≡ 3 ^ s [MOD 2 ^ (k + 1)] → False := by
        intro r s hr hs hmix
        rw [pow_add] at hmix
        have hmix' : 3 ^ q * 3 ^ r ≡ 3 ^ s [MOD 2 ^ (k + 1)] := by
          simpa only [pow_add, Nat.pow_succ, pow_one] using hmix
        have hmixed : (1 + 2 ^ k) * 3 ^ r ≡ 3 ^ s [MOD 2 ^ (k + 1)] :=
          (hcrit.mul_right (3 ^ r)).symm.trans hmix' 
        have hmod := hmixed.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
        have hzeroSmall : 2 ^ k * 3 ^ r ≡ 0 [MOD 2 ^ k] :=
          Nat.modEq_zero_iff_dvd.mpr ⟨3 ^ r, rfl⟩
        have hleft : (1 + 2 ^ k) * 3 ^ r ≡ 3 ^ r [MOD 2 ^ k] := by
          rw [add_mul, one_mul]
          have h := (Nat.ModEq.refl (n := 2 ^ k) (3 ^ r)).add hzeroSmall
          simp only [Nat.add_zero] at h
          exact h
        have hrs : r = s := ih hr hs (hleft.symm.trans hmod)
        subst s
        have hsum : 2 ^ k * 3 ^ r + 3 ^ r ≡ 0 + 3 ^ r [MOD 2 ^ (k + 1)] := by
          rw [show 2 ^ k * 3 ^ r + 3 ^ r = (1 + 2 ^ k) * 3 ^ r by ring]
          convert hmixed using 1 ; simp only [Nat.zero_add]
        have hzero : 2 ^ k * 3 ^ r ≡ 0 [MOD 2 ^ (k + 1)] :=
          Nat.ModEq.add_right_cancel' (3 ^ r) hsum
        have hcop : Nat.gcd (2 ^ (k + 1)) (3 ^ r) = 1 := by
          rw [Nat.gcd_comm]
          exact three_pow_coprime_two_pow r (k + 1)
        have hbad : 2 ^ k ≡ 0 [MOD 2 ^ (k + 1)] :=
          Nat.ModEq.cancel_left_of_coprime (c := 3 ^ r) hcop
            (by simpa [Nat.mul_comm] using hzero)
        have hdvd : 2 ^ (k + 1) ∣ 2 ^ k := Nat.modEq_zero_iff_dvd.mp hbad
        have hle : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (by positivity) hdvd
        have hlt : 2 ^ k < 2 ^ (k + 1) := by
          rw [pow_succ]
          have hp : 0 < 2 ^ k := by positivity
          omega
        omega
      by_cases hiHigh : q ≤ i
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hiHigh
        have hr : r < q := by omega
        by_cases hjHigh : q ≤ j
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjHigh
          have hs : s < q := by omega
          rw [pow_add, pow_add] at h
          have h' : 3 ^ q * 3 ^ r ≡ 3 ^ q * 3 ^ s [MOD 2 ^ (k + 1)] := by
            simpa only [pow_add, Nat.pow_succ, pow_one] using h
          have hcop : Nat.gcd (2 ^ (k + 1)) (3 ^ q) = 1 := by
            rw [Nat.gcd_comm]
            exact three_pow_coprime_two_pow q (k + 1)
          have hcancel : 3 ^ r ≡ 3 ^ s [MOD 2 ^ (k + 1)] :=
            Nat.ModEq.cancel_left_of_coprime hcop h'
          have hmod := hcancel.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
          have hrs : r = s := ih hr hs hmod
          rw [hrs]
        · have hjlow : j < q := by omega
          exact (hhighlow r j hr hjlow h).elim
      · have hilow : i < q := by omega
        by_cases hjHigh : q ≤ j
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjHigh
          have hs : s < q := by omega
          exact (hhighlow s i hs hilow h.symm).elim
        · have hjlow : j < q := by omega
          exact ih hilow hjlow (h.of_dvd (pow_dvd_pow 2 (Nat.le_succ k)))

/-- Bounded injectivity with implicit modulus and exponent parameters. -/
theorem three_pow_inj_mod_pow2 {k i j : ℕ} (hk : 3 ≤ k)
    (hi : i < 2 ^ (k - 2)) (hj : j < 2 ^ (k - 2))
    (hij : 3 ^ i ≡ 3 ^ j [MOD 2 ^ k]) : i = j :=
  three_pow_inj_mod_pow2_modEq k hk hi hj hij

/-- Bounded injectivity of the actual least residues modulo a power of two. -/
theorem three_pow_inj_mod_pow2_mod {k i j : ℕ} (hk : 3 ≤ k)
    (hi : i < 2 ^ (k - 2)) (hj : j < 2 ^ (k - 2))
    (h : 3 ^ i % 2 ^ k = 3 ^ j % 2 ^ k) : i = j := by
  exact three_pow_inj_mod_pow2_modEq k hk hi hj h

/-- No positive exponent below `2^(k-2)` is a period of three modulo `2^k`. -/
theorem three_pow_not_modEq_one_of_pos_of_lt {k j : ℕ} (hk : 3 ≤ k)
    (hj : 0 < j) (hjlt : j < 2 ^ (k - 2)) :
    ¬ (3 ^ j ≡ 1 [MOD 2 ^ k]) := by
  intro h
  have hzero : 3 ^ j ≡ 3 ^ 0 [MOD 2 ^ k] := by simpa using h
  have heq : j = 0 :=
    three_pow_inj_mod_pow2_modEq k hk hjlt (by positivity) hzero
  omega

/-- The exact maximal-order assertion, without using `orderOf`. -/
theorem three_pow_maximal_order_mod_pow2 (k : ℕ) (hk : 3 ≤ k) :
    3 ^ (2 ^ (k - 2)) ≡ 1 [MOD 2 ^ k] ∧
      ∀ j : ℕ, 0 < j → j < 2 ^ (k - 2) →
        ¬ (3 ^ j ≡ 1 [MOD 2 ^ k]) := by
  exact ⟨three_pow_two_pow_sub_two_modEq k hk,
    fun j hj hjlt => three_pow_not_modEq_one_of_pos_of_lt hk hj hjlt⟩

/-- The critical half-period power is not congruent to one. -/
theorem three_pow_critical_not_modEq_one (k : ℕ) (hk : 4 ≤ k) :
    ¬ (3 ^ (2 ^ (k - 3)) ≡ 1 [MOD 2 ^ k]) := by
  refine three_pow_not_modEq_one_of_pos_of_lt (k := k) (j := 2 ^ (k - 3))
    (by omega) (by positivity) ?_
  rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]
  have hp : 0 < 2 ^ (k - 3) := by positivity
  omega

end CollatzGaussEulerAssault
