/-! Shared chronological words determine the recursive affine data. -/

namespace CollatzNonDescentRigidity

/-- The odd count and natural correction have the same head/tail recursion as
`parityWord`; this discharges the affine-data dependency of the residue API. -/
theorem cycleOdds_and_cycleCorrection_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleOdds n k = cycleOdds m k ∧ cycleCorrection n k = cycleCorrection m k := by
  induction k generalizing n m with
  | zero => simp
  | succ k ih =>
      rw [parityWord_succ_cons, parityWord_succ_cons] at h
      have hbits := List.cons.inj h
      have hprev := ih hbits.2
      have hpar : Even n ↔ Even m := by
        rw [← parityBit_eq_false, ← parityBit_eq_false, hbits.1]
      constructor
      · simp [cycleOdds, hpar, hprev.1]
      · simp [cycleCorrection, hpar, hprev.2]

end CollatzNonDescentRigidity
