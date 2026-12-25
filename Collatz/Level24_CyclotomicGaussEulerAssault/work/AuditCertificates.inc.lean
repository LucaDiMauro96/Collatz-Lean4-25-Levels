-- Optional Level 24 arithmetic certificates. Append after the reused Level 23 API.
-- This fragment deliberately has no import and has not been compiled by member m2.

namespace CollatzGaussEulerAssault

/-- The unshifted critical formula is false at the boundary `k = 3`. -/
theorem audit_critical_formula_k3_false :
    ¬ (3 ^ (2 ^ (3 - 3)) ≡ 1 + 2 ^ (3 - 1) [MOD 2 ^ 3]) := by
  decide

/-- The full-order power is already one at the same modulus, not the critical residue. -/
theorem audit_full_order_factor_same_modulus_k4_false :
    ¬ (3 ^ (2 ^ (4 - 2)) ≡ 1 + 2 ^ (4 - 1) [MOD 2 ^ 4]) := by
  decide

/-- This is the correctly shifted modulus and residue for the induction factor. -/
theorem audit_shifted_critical_factor_k3 :
    3 ^ (2 ^ (3 - 2)) ≡ 1 + 2 ^ 3 [MOD 2 ^ (3 + 1)] := by
  decide

/-- A Gauss word whose next orbit input is odd. -/
theorem audit_gauss_true_false_residue :
    gaussCanonicalResidue [true, false] = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq (w := [true, false]) (n := 1)
  · decide
  · decide

/-- Extending that word by `false` adds `2^2` to its canonical residue. -/
theorem audit_gauss_true_false_snoc_false :
    gaussCanonicalResidue [true, false, false] = 5 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq (w := [true, false, false]) (n := 5)
  · decide
  · decide

/-- Extending the same word by `true` leaves its canonical residue stationary. -/
theorem audit_gauss_true_false_snoc_true :
    gaussCanonicalResidue [true, false, true] = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq (w := [true, false, true]) (n := 1)
  · decide
  · decide

/-- The next orbit input in the preceding two certificates is indeed odd. -/
theorem audit_gauss_true_false_next_orbit :
    acceleratedOrbit 1 2 = 1 := by
  decide

/-- The length-three all-true word has canonical residue `2^3 - 1`. -/
theorem audit_all_true_residue_k3 :
    gaussCanonicalResidue [true, true, true] = 7 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq (w := [true, true, true]) (n := 7)
  · decide
  · decide

/-- Replacing `L + 1 ≤ k` by `L ≤ k` makes the all-true escape statement false. -/
theorem audit_all_true_escape_weakening_k_eq_L :
    Nat.size 3 = 2 ∧ parityWord 3 2 = [true, true] := by
  decide

/-- Size and a positive gap alone do not imply the compensation band: non-drop is essential. -/
theorem audit_euler_band_requires_nonDrop :
    Nat.size 4097 = 13 ∧
      cycleOdds 4097 2 = 1 ∧
      cycleCorrection 4097 2 = 1 ∧
      3 ^ cycleOdds 4097 2 < 2 ^ 2 ∧
      acceleratedOrbit 4097 2 < 4097 ∧
      (3 ^ cycleOdds 4097 2 - 2 ^ cycleOdds 4097 2) * 2 ^ 2 <
        (2 ^ 2 - 3 ^ cycleOdds 4097 2) * 2 ^ (13 - 1 + cycleOdds 4097 2) := by
  decide

/-- The even-tail band likewise needs endpoint non-drop; its cap remains at original `k`. -/
theorem audit_even_tail_band_requires_nonDrop :
    Nat.size 4097 = 13 ∧
      cycleOdds 4097 1 = 1 ∧
      cycleCorrection 4097 1 = 1 ∧
      Even (acceleratedOrbit 4097 1) ∧
      acceleratedOrbit 4097 2 < 4097 ∧
      (3 ^ cycleOdds 4097 1 - 2 ^ cycleOdds 4097 1) * 2 ^ 1 <
        (2 ^ (1 + 1) - 3 ^ cycleOdds 4097 1) *
          2 ^ (13 - 1 + cycleOdds 4097 1) := by
  decide

end CollatzGaussEulerAssault
