namespace CollatzGaussEulerAssault

/-- A natural below twice the modulus has only two lifts of a fixed canonical
residue. -/
theorem gauss_eq_or_eq_add_of_modEq {x r m : ℕ}
    (hmod : x ≡ r [MOD m]) (hr : r < m) (hx : x < m * 2) :
    x = r ∨ x = r + m := by
  rcases le_total x r with hxr | hrx
  · exact Or.inl (hmod.eq_of_lt_of_lt (hxr.trans_lt hr) hr)
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hrx).mp hmod.symm
    have ht2 : t < 2 := by
      by_contra! h
      have hmul : m * 2 ≤ m * t := Nat.mul_le_mul_left m h
      have hle : m * 2 ≤ x := by
        calc
          m * 2 ≤ m * t := hmul
          _ ≤ r + m * t := Nat.le_add_left _ _
          _ = x := ht.symm
      exact (not_le_of_gt hx) hle
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · exact Or.inl (by simpa using ht)
    · exact Or.inr (by simpa using ht)

/-- Appending either bit does not change the Gauss residue modulo the original
modulus.  In the `true` case, one factor `3` and then `3 ^ S` are cancelled
using coprimality with the power-of-two modulus. -/
theorem gaussCanonicalResidue_snoc_modEq (w : List Bool) (b : Bool) :
    gaussCanonicalResidue (w ++ [b]) ≡ gaussCanonicalResidue w
      [MOD 2 ^ w.length] := by
  have hr := gaussCanonicalResidue_modEq w
  have hcop : Nat.gcd (2 ^ w.length) (3 ^ (List.count true w)) = 1 := by
    rw [Nat.gcd_comm]
    exact three_pow_coprime_two_pow (List.count true w) w.length
  have hdvd : 2 ^ w.length ∣ 2 ^ (w.length + 1) :=
    ⟨2, by rw [pow_succ]⟩
  have finish {x : ℕ}
      (hx : 3 ^ (List.count true w) * x + wordCorrection w ≡ 0 [MOD 2 ^ w.length]) :
      x ≡ gaussCanonicalResidue w [MOD 2 ^ w.length] := by
    have hmul : 3 ^ (List.count true w) * x ≡
        3 ^ (List.count true w) * gaussCanonicalResidue w [MOD 2 ^ w.length] :=
      Nat.ModEq.add_right_cancel' (wordCorrection w) (hx.trans hr.symm)
    exact Nat.ModEq.cancel_left_of_coprime hcop hmul
  cases b with
  | false =>
      apply finish
      apply Nat.ModEq.of_dvd hdvd
      simpa [wordCorrection_snoc] using
        (gaussCanonicalResidue_modEq (w ++ [false]))
  | true =>
      apply finish
      have hs : 3 ^ ((List.count true w) + 1) * gaussCanonicalResidue (w ++ [true]) +
          (3 * wordCorrection w + 2 ^ w.length) ≡ 0 [MOD 2 ^ (w.length + 1)] := by
        simpa [wordCorrection_snoc] using
          (gaussCanonicalResidue_modEq (w ++ [true]))
      have hs0 := hs.of_dvd hdvd
      have hs0' : 3 ^ ((List.count true w) + 1) * gaussCanonicalResidue (w ++ [true]) +
          3 * wordCorrection w + 2 ^ w.length ≡ 0 [MOD 2 ^ w.length] := by
        simpa [Nat.add_assoc] using hs0
      have hs1 : 3 ^ ((List.count true w) + 1) * gaussCanonicalResidue (w ++ [true]) +
          3 * wordCorrection w ≡ 0 [MOD 2 ^ w.length] :=
        (Nat.add_modEq_right).symm.trans hs0'
      have hs2 : 3 * (3 ^ (List.count true w) * gaussCanonicalResidue (w ++ [true]) +
          wordCorrection w) ≡ 0 [MOD 2 ^ w.length] := by
        rw [pow_succ] at hs1
        convert hs1 using 1 ; ring
      have hcop3 : Nat.gcd (2 ^ w.length) 3 = 1 := by
        rw [Nat.gcd_comm]
        simpa using three_pow_coprime_two_pow 1 w.length
      apply Nat.ModEq.cancel_left_of_coprime hcop3
      simpa using hs2

/-- The appended Gauss residue is either the old residue or its other canonical
lift by `2 ^ w.length`. -/
theorem gaussCanonicalResidue_snoc_eq_or_eq_add (w : List Bool) (b : Bool) :
    gaussCanonicalResidue (w ++ [b]) = gaussCanonicalResidue w ∨
      gaussCanonicalResidue (w ++ [b]) =
        gaussCanonicalResidue w + 2 ^ w.length := by
  have hx : gaussCanonicalResidue (w ++ [b]) < 2 ^ w.length * 2 := by
    simpa [pow_succ] using gaussCanonicalResidue_lt (w ++ [b])
  exact gauss_eq_or_eq_add_of_modEq
    (gaussCanonicalResidue_snoc_modEq w b) (gaussCanonicalResidue_lt w) hx

/-- Appending `b` leaves the residue unchanged exactly when `b` is the next
parity bit of the old residue's orbit. -/
theorem gaussCanonicalResidue_snoc_eq_self_iff (w : List Bool) (b : Bool) :
    gaussCanonicalResidue (w ++ [b]) = gaussCanonicalResidue w ↔
      parityVector (gaussCanonicalResidue w) w.length = b := by
  constructor
  · intro h
    have hword := parityWord_gaussCanonicalResidue (w ++ [b])
    rw [h] at hword
    simp only [List.length_append, List.length_singleton] at hword
    rw [parityWord_succ, parityWord_gaussCanonicalResidue] at hword
    exact (List.append_singleton_inj.mp hword).2
  · intro hbit
    have hword : parityWord (gaussCanonicalResidue w) (w.length + 1) = w ++ [b] := by
      rw [parityWord_succ, parityWord_gaussCanonicalResidue, hbit]
    have hsize : Nat.size (gaussCanonicalResidue w) ≤ w.length + 1 :=
      (Nat.size_le.mpr (gaussCanonicalResidue_lt w)).trans (Nat.le_succ w.length)
    calc
      gaussCanonicalResidue (w ++ [b]) =
          gaussCanonicalResidue
            (parityWord (gaussCanonicalResidue w) (w.length + 1)) :=
        congrArg gaussCanonicalResidue hword.symm
      _ = gaussCanonicalResidue w := gaussCanonicalResidue_parityWord hsize

/-- Uniform update by one appended Boolean, expressed through the next parity
bit of the old canonical residue. -/
theorem gaussCanonicalResidue_snoc_update (w : List Bool) (b : Bool) :
    gaussCanonicalResidue (w ++ [b]) =
      if parityVector (gaussCanonicalResidue w) w.length = b then
        gaussCanonicalResidue w
      else gaussCanonicalResidue w + 2 ^ w.length := by
  by_cases h : parityVector (gaussCanonicalResidue w) w.length = b
  · rw [if_pos h]
    exact (gaussCanonicalResidue_snoc_eq_self_iff w b).2 h
  · rw [if_neg h]
    rcases gaussCanonicalResidue_snoc_eq_or_eq_add w b with heq | heq
    · exact (h ((gaussCanonicalResidue_snoc_eq_self_iff w b).1 heq)).elim
    · exact heq

/-- Exact false-snoc law: the other lift is selected exactly on an odd next
input. -/
theorem gaussCanonicalResidue_snoc_false (w : List Bool) :
    gaussCanonicalResidue (w ++ [false]) = gaussCanonicalResidue w +
      (if Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length) then
        2 ^ w.length else 0) := by
  by_cases h : Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length)
  · have hbit : parityVector (gaussCanonicalResidue w) w.length = true :=
      parityBit_of_odd h
    simp [gaussCanonicalResidue_snoc_update, hbit, h]
  · have hbit : parityVector (gaussCanonicalResidue w) w.length = false :=
      parityBit_of_even (Nat.not_odd_iff_even.mp h)
    simp [gaussCanonicalResidue_snoc_update, hbit, h]

/-- Defining affine congruence for a true-snoc word. -/
theorem gaussCanonicalResidue_snoc_true_congr (w : List Bool) :
    3 ^ ((List.count true w) + 1) * gaussCanonicalResidue (w ++ [true]) +
      3 * wordCorrection w + 2 ^ w.length ≡ 0 [MOD 2 ^ (w.length + 1)] := by
  simpa [wordCorrection_snoc, Nat.add_assoc] using
    (gaussCanonicalResidue_modEq (w ++ [true]))

/-- A true append is stationary exactly when the next accelerated input is
odd. -/
theorem gaussCanonicalResidue_snoc_true_eq_self_iff (w : List Bool) :
    gaussCanonicalResidue (w ++ [true]) = gaussCanonicalResidue w ↔
      Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length) := by
  rw [gaussCanonicalResidue_snoc_eq_self_iff]
  change decide (Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length)) = true ↔
    Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length)
  exact decide_eq_true_iff

end CollatzGaussEulerAssault
