import Collatz.Level22_CollatzContradictionClosure.CollatzContradictionClosure

set_option warningAsError true
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-
Direction F: small adversarial kernel checks for the integrated module.

Place at top level after the semantic core, the `gaussRebelWordNatCount` table, and
Direction D's `reachesOneFuel`.  The fragment introduces no declarations or
options.  Every check uses ordinary `decide`; none is a substitute for the
generic semantic soundness theorem or for the complete finite certificates.
-/

namespace CollatzContradictionClosure

-- Chronology and the outer negative sign in the Gauss formula.
example : wordCorrection [true, false, true] = 7 := by decide
example : gaussCanonicalResidue [true, false] = 1 := by
  rw [show [true, false] = parityWord 1 2 by decide]
  exact gaussCanonicalResidue_parityWord (by decide)
example : gaussCanonicalResidue [true, true] = 3 := by
  rw [show [true, true] = parityWord 3 2 by decide]
  exact gaussCanonicalResidue_parityWord (by decide)
example : gaussCanonicalResidue [true, false, false] = 5 := by
  rw [show [true, false, false] = parityWord 5 3 by decide]
  exact gaussCanonicalResidue_parityWord (by decide)
example : gaussCanonicalResidue (parityWord 1 3) = 1 := by
  exact gaussCanonicalResidue_parityWord (by decide)

-- Sharp finite cutoff boundaries and the last nonzero entries before them.
example : gaussRebelWordNatCount 2 3 = 1 := by decide
example : gaussRebelWordNatCount 2 4 = 0 := by decide
example : gaussRebelWordNatCount 3 6 = 1 := by decide
example : gaussRebelWordNatCount 3 7 = 0 := by decide
example : gaussRebelWordNatCount 4 7 = 1 := by decide
example : gaussRebelWordNatCount 4 8 = 0 := by decide

-- Non-vacuity on every high-shell diagonal L = k, for L = 5,...,12.
example : gaussRebelWordNatCount 5 5 = 3 := by decide
example : gaussRebelWordNatCount 6 6 = 13 := by decide
example : gaussRebelWordNatCount 7 7 = 19 := by decide
example : gaussRebelWordNatCount 8 8 = 20 := by decide
example : gaussRebelWordNatCount 9 9 = 69 := by decide
example : gaussRebelWordNatCount 10 10 = 86 := by decide
example : gaussRebelWordNatCount 11 11 = 277 := by decide
example : gaussRebelWordNatCount 12 12 = 387 := by decide

-- Fuel `f` includes time zero and all times through `f`.
example : reachesOneFuel 1 0 = true := by decide
example : reachesOneFuel 2 0 = false := by decide
example : reachesOneFuel 2 1 = true := by decide
example : reachesOneFuel 0 150 = false := by decide
example : reachesOneFuel 3711 149 = false := by decide
example : reachesOneFuel 3711 150 = true := by decide

-- Statement-fidelity checks: zero is excluded, and both bridge premises remain.
example : NeverReachesOne 0 := neverReachesOne_zero
example (hnontrapping : FiniteSupportNonTrapping)
    (hosc : OscillatingNonCompensation) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n :=
  collatz_reaches_one_of_bridge hnontrapping hosc

end CollatzContradictionClosure
