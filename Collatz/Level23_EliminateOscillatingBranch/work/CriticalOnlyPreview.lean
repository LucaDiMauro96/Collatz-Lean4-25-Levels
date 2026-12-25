import Collatz.Level22_CollatzContradictionClosure.CollatzContradictionClosure

open CollatzContradictionClosure

set_option warningAsError true
set_option autoImplicit false

namespace CollatzEliminateOscillating

/-- A word is non-rebel exactly when the multiplicative power gap is positive. -/
abbrev NonRebelWord (w : List Bool) : Prop :=
  3 ^ (List.count true w) < 2 ^ w.length

/-- Least natural threshold for the strict non-rebel correction inequality.
The formula is used only under `NonRebelWord`, where the divisor is positive. -/
def nonCompensationCritical (w : List Bool) : ℕ :=
  wordCorrection w / (2 ^ w.length - 3 ^ (List.count true w)) + 1

/-- Exact division criterion, with no rational approximation. -/
theorem nonCompensationCritical_le_iff {w : List Bool} {n : ℕ}
    (hnonrebel : NonRebelWord w) :
    nonCompensationCritical w ≤ n ↔
      wordCorrection w < (2 ^ w.length - 3 ^ (List.count true w)) * n := by
  have hgap : 0 < 2 ^ w.length - 3 ^ (List.count true w) := by
    unfold NonRebelWord at hnonrebel
    omega
  unfold nonCompensationCritical
  rw [show wordCorrection w / (2 ^ w.length - 3 ^ (List.count true w)) + 1 ≤ n ↔
    wordCorrection w / (2 ^ w.length - 3 ^ (List.count true w)) < n by omega]
  rw [Nat.div_lt_iff_lt_mul hgap]
  simp [Nat.mul_comm]

/-- The threshold itself satisfies the strict correction inequality. -/
theorem nonCompensationCritical_spec {w : List Bool}
    (hnonrebel : NonRebelWord w) :
    wordCorrection w <
      (2 ^ w.length - 3 ^ (List.count true w)) * nonCompensationCritical w := by
  exact (nonCompensationCritical_le_iff hnonrebel).mp (Nat.le_refl _)

/-- Every natural satisfying the strict correction inequality is at least the
computed critical threshold. -/
theorem le_nonCompensationCritical_of_lt {w : List Bool} {n : ℕ}
    (hnonrebel : NonRebelWord w)
    (hlt : wordCorrection w < (2 ^ w.length - 3 ^ (List.count true w)) * n) :
    nonCompensationCritical w ≤ n := by
  exact (nonCompensationCritical_le_iff hnonrebel).mpr hlt

end CollatzEliminateOscillating

#print axioms CollatzEliminateOscillating.nonCompensationCritical_le_iff
#print axioms CollatzEliminateOscillating.nonCompensationCritical_spec
