/-!
Two-adic rigidity of chronological accelerated parity words.

The proof descends congruences through an accelerated step and lifts them back
using the common input parity.  No finite enumeration or unproved existence
statement is used.
-/

namespace CollatzNonDescentRigidity

/-- An accelerated step lowers a congruence modulo `2*M` to one modulo `M`. -/
theorem acceleratedStep_modEq_of_modEq_two_mul {n m M : ℕ}
    (h : n ≡ m [MOD 2 * M]) :
    acceleratedStep n ≡ acceleratedStep m [MOD M] := by
  have hpar : n % 2 = m % 2 := h.of_mul_right M
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    have hnEven : Even n := Nat.even_iff.mpr hn
    have hmEven : Even m := Nat.even_iff.mpr hm
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hnEven, hmEven,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnOdd : ¬ Even n := fun he => hn (Nat.even_iff.mp he)
    have hmOdd : ¬ Even m := fun he => hm (Nat.even_iff.mp he)
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    apply Nat.ModEq.mul_left_cancel' (c := 2) (by omega)
    simpa [acceleratedStep, hnOdd, hmOdd,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h.mul_left 3 |>.add_right 1

/-- Common input parity and step congruence lift a congruence to the next
power of two. -/
theorem modEq_two_pow_succ_of_acceleratedStep_modEq {n m k : ℕ}
    (hpar : n % 2 = m % 2)
    (h : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k]) :
    n ≡ m [MOD 2 ^ (k + 1)] := by
  have hcop23 : Nat.Coprime 2 3 := by norm_num [Nat.Coprime]
  have hcop : Nat.Coprime (2 * 2 ^ k) 3 :=
    hcop23.mul_left (hcop23.pow_left k)
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  by_cases hn : n % 2 = 0
  · have hm : m % 2 = 0 := hpar ▸ hn
    have hnEven : Even n := Nat.even_iff.mpr hn
    have hmEven : Even m := Nat.even_iff.mpr hm
    have h' := h.mul_left' 2
    simpa [acceleratedStep, hnEven, hmEven,
      Nat.two_mul_div_two_of_even hnEven,
      Nat.two_mul_div_two_of_even hmEven] using h'
  · have hm : m % 2 ≠ 0 := by simpa [hpar] using hn
    have hn1 : n % 2 = 1 := by omega
    have hm1 : m % 2 = 1 := by omega
    have hnOdd : ¬ Even n := fun he => hn (Nat.even_iff.mp he)
    have hmOdd : ¬ Even m := fun he => hm (Nat.even_iff.mp he)
    have hnEven : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    have hmEven : Even (3 * m + 1) := Nat.even_iff.mpr (by omega)
    have h' := h.mul_left' 2
    have h3 : 3 * n + 1 ≡ 3 * m + 1 [MOD 2 * 2 ^ k] := by
      simpa [acceleratedStep, hnOdd, hmOdd,
        Nat.two_mul_div_two_of_even hnEven,
        Nat.two_mul_div_two_of_even hmEven] using h'
    exact Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' 1 h3)

/-- Congruent inputs have the same chronological parity word. -/
theorem parityWord_eq_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    parityWord n k = parityWord m k := by
  induction k generalizing n m with
  | zero => simp
  | succ k ih =>
      have hmod : n ≡ m [MOD 2 * 2 ^ k] := by
        simpa [Nat.pow_succ, Nat.mul_comm] using h
      have hstep : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k] :=
        acceleratedStep_modEq_of_modEq_two_mul hmod
      have htail : parityWord (acceleratedStep n) k =
          parityWord (acceleratedStep m) k := ih hstep
      have hpar : n % 2 = m % 2 := hmod.of_mul_right (2 ^ k)
      have hbit : parityBit n = parityBit m := by
        rw [parityBit_eq_decide_mod, parityBit_eq_decide_mod, hpar]
      rw [parityWord_succ_cons, parityWord_succ_cons, htail, hbit]

/-- Conversely, a shared chronological parity word forces congruence modulo
its length's power of two. -/
theorem modEq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) : n ≡ m [MOD 2 ^ k] := by
  induction k generalizing n m with
  | zero =>
      change n % 1 = m % 1
      rw [Nat.mod_one, Nat.mod_one]
  | succ k ih =>
      rw [parityWord_succ_cons, parityWord_succ_cons] at h
      have hbits := List.cons.inj h
      have htail : acceleratedStep n ≡ acceleratedStep m [MOD 2 ^ k] := ih hbits.2
      have hdec : decide (n % 2 = 1) = decide (m % 2 = 1) := by
        simpa only [parityBit_eq_decide_mod] using hbits.1
      have hprop := decide_eq_decide.mp hdec
      have hn := Nat.mod_two_eq_zero_or_one n
      have hm := Nat.mod_two_eq_zero_or_one m
      have hpar : n % 2 = m % 2 := by omega
      exact modEq_two_pow_succ_of_acceleratedStep_modEq hpar htail

/-- Euler--Gauss rigidity: a complete accelerated parity word is exactly a
residue class modulo the corresponding power of two. -/
theorem parity_word_fixes_residue_mod_pow2 (n m k : ℕ) :
    parityWord n k = parityWord m k ↔ n ≡ m [MOD 2 ^ k] := by
  exact ⟨modEq_of_parityWord_eq, parityWord_eq_of_modEq⟩

/-- Remainder form of the same rigidity theorem. -/
theorem parityWord_eq_iff_mod (n m k : ℕ) :
    parityWord n k = parityWord m k ↔ n % 2 ^ k = m % 2 ^ k := by
  exact parity_word_fixes_residue_mod_pow2 n m k

/-- Two representatives of the same prescribed word lie in one residue class. -/
theorem non_descent_class_uniqueness {n m k : ℕ} {w : List Bool}
    (hn : parityWord n k = w) (hm : parityWord m k = w) :
    n ≡ m [MOD 2 ^ k] := by
  apply modEq_of_parityWord_eq
  exact hn.trans hm.symm

/-- Divisibility of the affine right-hand side is immediate from the exact
identity; it requires no non-descent or positivity hypothesis. -/
theorem two_pow_dvd_three_pow_mul_add_correction (n k : ℕ) :
    2 ^ k ∣ 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  exact ⟨acceleratedOrbit n k, (two_pow_mul_orbit_eq_three_pow_mul_add_correction n k).symm⟩

/-- Shared parity words determine both affine parameters. -/
theorem affine_data_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleOdds n k = cycleOdds m k ∧ cycleCorrection n k = cycleCorrection m k := by
  exact cycleOdds_and_cycleCorrection_eq_of_parityWord_eq h

/-- The non-descent class has at most one residue representative, and every
actual orbit in it satisfies the affine divisibility relation. -/
theorem non_descent_class_uniqueness_and_dvd {n m k : ℕ} {w : List Bool}
    (hn : parityWord n k = w) (hm : parityWord m k = w) :
    n ≡ m [MOD 2 ^ k] ∧ 2 ^ k ∣ 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  exact ⟨non_descent_class_uniqueness hn hm, two_pow_dvd_three_pow_mul_add_correction n k⟩

end CollatzNonDescentRigidity
