namespace CollatzGaussClosure

/-- Small independent kernel certificate: zero has three even inputs. -/
theorem parityWord_zero_three :
    parityWord 0 3 = [false, false, false] := by decide

/-- Small independent kernel certificate: eight has the same three inputs. -/
theorem parityWord_eight_three :
    parityWord 8 3 = [false, false, false] := by decide

/-- Reconstruction at unbounded input returns the residue, not the input. -/
theorem gaussCanonicalResidue_parityWord_eight_three :
    gaussCanonicalResidue (parityWord 8 3) = 0 := by decide

/-- The unbounded injectivity strengthening is false already at depth three. -/
theorem parityWord_unbounded_injectivity_counterexample :
    parityWord 0 3 = parityWord 8 3 ∧ 0 ≠ 8 := by decide

/-- The unbounded reconstruction strengthening is false at the same input. -/
theorem not_gaussCanonicalResidue_parityWord_eq_self_unbounded :
    ¬ ∀ n k : ℕ, gaussCanonicalResidue (parityWord n k) = n := by
  intro h
  have h8 := h 8 3
  rw [gaussCanonicalResidue_parityWord_eight_three] at h8
  norm_num at h8

end CollatzGaussClosure
