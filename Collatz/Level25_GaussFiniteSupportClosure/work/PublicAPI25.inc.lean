namespace CollatzGaussClosure

/-- Requested public all-true suffix escape, at the exact Level25 cutoff. -/
theorem uniform_suffix_all_true_escape {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hL : 2 ≤ L) (hm : 3 * k0 + L + 2 ≤ m) :
    Nat.size (gaussCanonicalResidue (w0 ++ List.replicate m true)) ≠ L :=
  gaussCanonicalResidue_append_replicate_true_size_ne_25 hw0 hL hm

/-- Uniform shell escape for every prefix of each requested periodic block.
The stronger divisibility argument needs no rebellion hypothesis on partial
prefixes. -/
theorem periodic_rebel_word_escape_p2_p3 (u : List Bool) (d : ℕ)
    (hu : (u = [true, true] ∧ d = 1) ∨
      (u = [true, true, false] ∧ d = 5) ∨
      (u = [true, false, true] ∧ d = 7) ∨
      (u = [false, true, true] ∧ d = 10))
    {L k : ℕ} (hcut : 2 ^ L + d ≤ 2 ^ k) :
    ¬ (2 ^ (L - 1) ≤ gaussCanonicalResidue (periodicPrefix u k) ∧
      gaussCanonicalResidue (periodicPrefix u k) < 2 ^ L) := by
  have hge : 2 ^ L ≤ gaussCanonicalResidue (periodicPrefix u k) := by
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact periodicPrefix_TT_shell_escape hcut
    · exact periodicPrefix_TTF_shell_escape hcut
    · exact periodicPrefix_TFT_shell_escape hcut
    · exact periodicPrefix_FTT_shell_escape hcut
  exact fun h => (not_lt_of_ge hge) h.2

/-- Exact elementary shell-tail equivalent of the open NonTrapping frontier. -/
theorem finiteSupportNonTrapping_iff_no_rebel_orbit :
    FiniteSupportNonTrapping ↔
      ∀ L : ℕ, 13 ≤ L → ∃ K1 : ℕ, L ≤ K1 ∧
        ∀ n : ℕ, 2 ^ (L - 1) ≤ n → n < 2 ^ L →
          ∀ k : ℕ, K1 ≤ k → 3 ^ cycleOdds n k < 2 ^ k :=
  finiteSupportNonTrapping_iff_dynamic

end CollatzGaussClosure
