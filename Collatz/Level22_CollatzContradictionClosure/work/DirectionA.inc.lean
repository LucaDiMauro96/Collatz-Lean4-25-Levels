namespace CollatzContradictionClosure

/-- From some cutoff at least as large as the binary size, every chronological
parity word is rebel. -/
abbrev DefinitiveRebelBranch (n : ℕ) : Prop :=
  ∃ K0 : ℕ, Nat.size n ≤ K0 ∧
    ∀ k : ℕ, K0 ≤ k → IsRebelWord (parityWord n k)

/-- Arbitrarily late times have strict non-rebel growth together with the
minimal-counterexample correction lower bound. -/
abbrev CompensatedOscillatingBranch (n : ℕ) : Prop :=
  ∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧
    3 ^ cycleOdds n k < 2 ^ k ∧
      (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k

/-- Every minimal counterexample lies in at least one of the two specified
branches.  No non-trapping or non-compensation premise is used. -/
theorem minimal_counterexample_dichotomy {n : ℕ}
    (hmin : IsMinimalCounterexample n) :
    DefinitiveRebelBranch n ∨ CompensatedOscillatingBranch n := by
  classical
  by_cases hdefinitive : DefinitiveRebelBranch n
  · exact Or.inl hdefinitive
  · right
    intro K0
    have hnot : ¬ ∀ k : ℕ, max K0 (Nat.size n) ≤ k →
        IsRebelWord (parityWord n k) := by
      intro hall
      apply hdefinitive
      exact ⟨max K0 (Nat.size n), le_max_right _ _, hall⟩
    obtain ⟨k, hk⟩ := not_forall.mp hnot
    have hkbound : max K0 (Nat.size n) ≤ k := (Classical.not_imp.mp hk).1
    have hnrebel : ¬ IsRebelWord (parityWord n k) := (Classical.not_imp.mp hk).2
    have hgrowth : 3 ^ cycleOdds n k < 2 ^ k := by
      simpa only [IsRebelWord, parityWord_length, cycleOdds_eq_count_true,
        not_le] using hnrebel
    exact ⟨k, (le_max_left K0 (Nat.size n)).trans hkbound, hgrowth,
      minimal_counterexample_correction_lower_bound hmin⟩

end CollatzContradictionClosure
