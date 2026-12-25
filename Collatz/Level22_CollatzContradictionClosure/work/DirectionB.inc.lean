/-- Non-trapping in the binary-size shell contradicts a definitive rebel branch.

At `k = max K0 K1`, the branch supplies a rebel word.  Gauss reconstruction is
valid because `Nat.size n ≤ K1 ≤ k`, and puts its residue in precisely the shell
that non-trapping excludes. -/
theorem no_definitive_rebel_branch_of_nonTrapping
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    ¬ DefinitiveRebelBranch n := by
  intro hdefinitive
  obtain ⟨K0, _, hrebel⟩ := hdefinitive
  have hsize : 2 ≤ Nat.size n := two_le_size_of_three_le hn.1
  obtain ⟨K1, hsizeK1, hout⟩ := hnontrapping (Nat.size n) hsize
  let k := max K0 K1
  have hK0k : K0 ≤ k := le_max_left _ _
  have hK1k : K1 ≤ k := le_max_right _ _
  have hsizek : Nat.size n ≤ k := hsizeK1.trans hK1k
  exact (hout k hK1k (parityWord n k) (parityWord_length n k) (hrebel k hK0k))
    (gaussCanonicalResidue_mem_size_shell (n := n) (L := Nat.size n) (k := k)
      rfl (by omega) hsizek)
