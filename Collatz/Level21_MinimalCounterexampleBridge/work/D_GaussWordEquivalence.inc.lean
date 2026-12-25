/-!
Direction D: realized parity-word finsets and natural-number certificates.

Integration prerequisites in `CollatzMinimalBridge`:
`cycleOdds`, `parityWord`, `parityWord_length`, `cycleOdds_eq_count_true`, and
`gaussCanonicalResidue`. The final module owns the sole `import Mathlib` and
`set_option warningAsError true`; this fragment deliberately has no import.

The Gauss correctness theorem is an explicit hypothesis of the generic bridge.
The adapter should supply C's theorem
`n < 2^k → gaussCanonicalResidue (parityWord n k) = n`.
No `Fin.univ` enumeration or filtering occurs here.
-/

namespace CollatzMinimalBridge

/-- A word is rebel when its odd count wins against its length. -/
def IsRebelWord (w : List Bool) : Prop :=
  2 ^ w.length ≤ 3 ^ (List.count true w)

/-- All words realized by canonical representatives below `2^k`.

This is a semantic finset built from `List.range`; numeric certificates below
use only the much smaller shell ranges, never this whole list. -/
def realizedParityWords (k : ℕ) : Finset (List Bool) :=
  (List.range (2 ^ k)).toFinset.image (fun n => parityWord n k)

/-- Realized rebel words whose signed Gauss representative lies in one shell. -/
def gaussRebelWordSet (L k : ℕ) : Finset (List Bool) :=
  (realizedParityWords k).filter (fun w =>
    IsRebelWord w ∧
      2 ^ (L - 1) ≤ gaussCanonicalResidue w ∧
      gaussCanonicalResidue w < 2 ^ L)

/-- Cardinality of the realized-word certificate set. -/
def gaussRebelWordCount (L k : ℕ) : ℕ :=
  (gaussRebelWordSet L k).card

/-- Natural shell representatives whose parity words are rebel. -/
def rebelShellResidues (L k : ℕ) : Finset ℕ :=
  (List.range' (2 ^ (L - 1)) (2 ^ (L - 1))).toFinset.filter
    (fun n => 2 ^ k ≤ 3 ^ cycleOdds n k)

/-- The efficient, closed natural-number computation used by all certificates. -/
def gaussRebelWordNatCount (L k : ℕ) : ℕ :=
  (List.range' (2 ^ (L - 1)) (2 ^ (L - 1))).countP
    (fun n => decide (2 ^ k ≤ 3 ^ cycleOdds n k))

@[simp] theorem mem_rebelShellResidues {n L k : ℕ} :
    n ∈ rebelShellResidues L k ↔
      n ∈ List.range' (2 ^ (L - 1)) (2 ^ (L - 1)) ∧
        2 ^ k ≤ 3 ^ cycleOdds n k := by
  simp [rebelShellResidues]

/-- The list counter is definitionally the cardinality of the natural finset. -/
theorem rebelShellResidues_card_eq_natCount (L k : ℕ) :
    (rebelShellResidues L k).card = gaussRebelWordNatCount L k := by
  unfold rebelShellResidues gaussRebelWordNatCount
  exact List.nodup_range'.card_eq_countP

/-- A positive shell has upper endpoint twice its lower endpoint. -/
theorem two_pow_shell_eq {L : ℕ} (hL : 1 ≤ L) :
    2 ^ L = 2 * 2 ^ (L - 1) := by
  calc
    2 ^ L = 2 ^ (L - 1 + 1) := by rw [show L - 1 + 1 = L by omega]
    _ = 2 ^ (L - 1) * 2 := Nat.pow_succ _ _
    _ = 2 * 2 ^ (L - 1) := Nat.mul_comm _ _

/-- Every natural representative in the auxiliary set lies below `2^L`. -/
theorem mem_rebelShellResidues_lt_two_pow {n L k : ℕ} (hL : 1 ≤ L)
    (hn : n ∈ rebelShellResidues L k) : n < 2 ^ L := by
  have hpow := two_pow_shell_eq hL
  have hmem := (mem_rebelShellResidues.mp hn).1
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hmem
  omega

/-- The zero shell is empty; no auxiliary natural-count formula is claimed there. -/
theorem gaussRebelWordSet_zero_left (k : ℕ) : gaussRebelWordSet 0 k = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  rw [gaussRebelWordSet, Finset.mem_filter] at hw
  rcases hw with ⟨_, _, hlo, hhi⟩
  simp only [Nat.zero_sub, pow_zero] at hlo hhi
  omega

/-- Bijection between natural shell representatives and realized rebel words.

The map in the forward direction is `n ↦ parityWord n k`; Gauss correctness
makes `w ↦ gaussCanonicalResidue w` its inverse. -/
theorem gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss
    {L k : ℕ} (hL : 1 ≤ L) (hLk : L ≤ k)
    (hgauss : ∀ n, n < 2 ^ k →
      gaussCanonicalResidue (parityWord n k) = n) :
    (gaussRebelWordSet L k).card = (rebelShellResidues L k).card := by
  have hpowle : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hLk
  symm
  refine Finset.card_bij (fun n _ => parityWord n k) ?_ ?_ ?_
  · intro n hn
    have hdata := mem_rebelShellResidues.mp hn
    have hlo := List.left_le_of_mem_range' hdata.1
    have hupper := mem_rebelShellResidues_lt_two_pow hL hn
    have hnk : n < 2 ^ k := hupper.trans_le hpowle
    rw [gaussRebelWordSet, Finset.mem_filter]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [realizedParityWords, Finset.mem_image]
      exact ⟨n, List.mem_toFinset.mpr (List.mem_range.mpr hnk), rfl⟩
    · rw [IsRebelWord, parityWord_length, ← cycleOdds_eq_count_true]
      exact hdata.2
    · rw [hgauss n hnk]
      exact hlo
    · rw [hgauss n hnk]
      exact hupper
  · intro a ha b hb hab
    have ha2k : a < 2 ^ k :=
      (mem_rebelShellResidues_lt_two_pow hL ha).trans_le hpowle
    have hb2k : b < 2 ^ k :=
      (mem_rebelShellResidues_lt_two_pow hL hb).trans_le hpowle
    have h := congrArg gaussCanonicalResidue hab
    rw [hgauss a ha2k, hgauss b hb2k] at h
    exact h
  · intro w hw
    rw [gaussRebelWordSet, Finset.mem_filter] at hw
    rcases hw with ⟨hwreal, hwrebel, hwlo, hwhi⟩
    rw [realizedParityWords, Finset.mem_image] at hwreal
    obtain ⟨n, hn, rfl⟩ := hwreal
    have hnk : n < 2 ^ k := List.mem_range.mp (List.mem_toFinset.mp hn)
    have hgn := hgauss n hnk
    rw [hgn] at hwlo hwhi
    rw [IsRebelWord, parityWord_length, ← cycleOdds_eq_count_true] at hwrebel
    refine ⟨n, mem_rebelShellResidues.mpr ⟨?_, hwrebel⟩, rfl⟩
    apply List.mem_range'.mpr
    have hpow := two_pow_shell_eq hL
    exact ⟨n - 2 ^ (L - 1), by omega, by omega⟩

/-- Conditional semantic bridge, with the precise Gauss dependency exposed. -/
theorem gaussRebelWordCount_eq_natCount_of_gauss {L k : ℕ}
    (hL : 1 ≤ L) (hLk : L ≤ k)
    (hgauss : ∀ n, n < 2 ^ k →
      gaussCanonicalResidue (parityWord n k) = n) :
    gaussRebelWordCount L k = gaussRebelWordNatCount L k := by
  unfold gaussRebelWordCount
  rw [gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss hL hLk hgauss]
  exact rebelShellResidues_card_eq_natCount L k

/-- Unconditional bridge using C's `gaussCanonicalResidue_parityWord`. -/
theorem gaussRebelWordCount_eq_natCount {L k : ℕ}
    (hL : 1 ≤ L) (hLk : L ≤ k) :
    gaussRebelWordCount L k = gaussRebelWordNatCount L k := by
  apply gaussRebelWordCount_eq_natCount_of_gauss hL hLk
  intro n hn
  exact gaussCanonicalResidue_parityWord (Nat.size_le.mpr hn)

end CollatzMinimalBridge
