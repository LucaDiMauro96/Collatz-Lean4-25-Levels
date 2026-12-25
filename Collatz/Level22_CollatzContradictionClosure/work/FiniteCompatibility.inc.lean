namespace CollatzContradictionClosure

/-- Membership of the Gauss representative in a binary size shell. -/
abbrev GaussInShell (L : ℕ) (w : List Bool) : Prop :=
  2 ^ (L - 1) ≤ gaussCanonicalResidue w ∧ gaussCanonicalResidue w < 2 ^ L

/-- Semantic emptiness rules out every arbitrary word in the corresponding
shell, using the all-words membership characterization. -/
theorem not_gaussInShell_of_set_empty {L k : ℕ} {w : List Bool}
    (hempty : gaussRebelWordSet L k = ∅) (hwlen : w.length = k)
    (hwrebel : IsRebelWord w) : ¬ GaussInShell L w := by
  intro hshell
  have hw : w ∈ gaussRebelWordSet L k :=
    mem_gaussRebelWordSet_iff.mpr ⟨hwlen, hwrebel, hshell⟩
  rw [hempty] at hw
  simp at hw

/-- The certified empty shells with L=2 and 4≤k≤12. -/
theorem gaussRebelWordSet_two_empty_of_bounds {k : ℕ}
    (hk4 : 4 ≤ k) (hk12 : k ≤ 12) : gaussRebelWordSet 2 k = ∅ := by
  interval_cases k
  · exact gaussRebelWordSet_empty_2_4
  · exact gaussRebelWordSet_empty_2_5
  · exact gaussRebelWordSet_empty_2_6
  · exact gaussRebelWordSet_empty_2_7
  · exact gaussRebelWordSet_empty_2_8
  · exact gaussRebelWordSet_empty_2_9
  · exact gaussRebelWordSet_empty_2_10
  · exact gaussRebelWordSet_empty_2_11
  · exact gaussRebelWordSet_empty_2_12

/-- The certified empty shells with L=3 and 7≤k≤12. -/
theorem gaussRebelWordSet_three_empty_of_bounds {k : ℕ}
    (hk7 : 7 ≤ k) (hk12 : k ≤ 12) : gaussRebelWordSet 3 k = ∅ := by
  interval_cases k
  · exact gaussRebelWordSet_empty_3_7
  · exact gaussRebelWordSet_empty_3_8
  · exact gaussRebelWordSet_empty_3_9
  · exact gaussRebelWordSet_empty_3_10
  · exact gaussRebelWordSet_empty_3_11
  · exact gaussRebelWordSet_empty_3_12

/-- The certified empty shells with L=4 and 8≤k≤12. -/
theorem gaussRebelWordSet_four_empty_of_bounds {k : ℕ}
    (hk8 : 8 ≤ k) (hk12 : k ≤ 12) : gaussRebelWordSet 4 k = ∅ := by
  interval_cases k
  · exact gaussRebelWordSet_empty_4_8
  · exact gaussRebelWordSet_empty_4_9
  · exact gaussRebelWordSet_empty_4_10
  · exact gaussRebelWordSet_empty_4_11
  · exact gaussRebelWordSet_empty_4_12

/-- Explicit finite cutoffs. The fallback 13 is outside the certified window
and is not used as non-vacuous evidence for NonTrapping. -/
def finiteSupportCutoff (L : ℕ) : ℕ :=
  if L = 2 then 4 else if L = 3 then 7 else if L = 4 then 8 else 13

/-- Non-vacuous finite NonTrapping compatibility for the three shells where
the data actually prove a vanishing cutoff. -/
theorem no_rebel_shell_of_finiteSupportCutoff {L k : ℕ}
    (hL2 : 2 ≤ L) (hL4 : L ≤ 4) (hkcut : finiteSupportCutoff L ≤ k)
    (hk12 : k ≤ 12) (w : List Bool) (hwlen : w.length = k)
    (hwrebel : IsRebelWord w) : ¬ GaussInShell L w := by
  interval_cases L
  · apply not_gaussInShell_of_set_empty
      (gaussRebelWordSet_two_empty_of_bounds (by simpa [finiteSupportCutoff] using hkcut) hk12)
      hwlen hwrebel
  · apply not_gaussInShell_of_set_empty
      (gaussRebelWordSet_three_empty_of_bounds (by simpa [finiteSupportCutoff] using hkcut) hk12)
      hwlen hwrebel
  · apply not_gaussInShell_of_set_empty
      (gaussRebelWordSet_four_empty_of_bounds (by simpa [finiteSupportCutoff] using hkcut) hk12)
      hwlen hwrebel

/-- For every L=5,...,12, a rebel word remains in shell L at k=12. Thus no
cutoff ≤12 annihilates these shells throughout the finite window. -/
theorem gaussRebelWordSet_nonempty_at_twelve_of_five_le {L : ℕ}
    (hL5 : 5 ≤ L) (hL12 : L ≤ 12) : gaussRebelWordSet L 12 ≠ ∅ := by
  intro hempty
  have hzero : (gaussRebelWordSet L 12).card = 0 := Finset.card_eq_zero.mpr hempty
  have hpos : 0 < gaussRebelWordCount L 12 := by
    interval_cases L
    · have h := gaussRebelWordCount_5_12
      omega
    · have h := gaussRebelWordCount_6_12
      omega
    · have h := gaussRebelWordCount_7_12
      omega
    · have h := gaussRebelWordCount_8_12
      omega
    · have h := gaussRebelWordCount_9_12
      omega
    · have h := gaussRebelWordCount_10_12
      omega
    · have h := gaussRebelWordCount_11_12
      omega
    · have h := gaussRebelWordCount_12_12
      omega
  rw [gaussRebelWordCount] at hpos
  omega

/-- The exact non-vacuous finite compatibility package. This is not a global
consistency claim about either asymptotic bridge premise. -/
abbrev FiniteSupportCompatibilityThrough12 : Prop :=
  (∀ L k : ℕ, 2 ≤ L → L ≤ 4 → finiteSupportCutoff L ≤ k → k ≤ 12 →
    ∀ w : List Bool, w.length = k → IsRebelWord w → ¬ GaussInShell L w) ∧
  (∀ L : ℕ, 5 ≤ L → L ≤ 12 → gaussRebelWordSet L 12 ≠ ∅)

/-- Kernel proof of the finite compatibility package. -/
theorem finiteSupportCompatibilityThrough12 : FiniteSupportCompatibilityThrough12 := by
  constructor
  · intro L k hL2 hL4 hkcut hk12 w hwlen hwrebel
    exact no_rebel_shell_of_finiteSupportCutoff hL2 hL4 hkcut hk12 w hwlen hwrebel
  · intro L hL5 hL12
    exact gaussRebelWordSet_nonempty_at_twelve_of_five_le hL5 hL12

end CollatzContradictionClosure
