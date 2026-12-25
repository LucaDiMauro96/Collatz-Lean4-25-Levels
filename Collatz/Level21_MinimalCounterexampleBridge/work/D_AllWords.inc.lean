/- Integration patch for Direction D: every length-k word is realized.
Place after C and D_GaussWordEquivalence, before the numeric certificates.
No finite-universe enumeration is used in this proof. -/
namespace CollatzMinimalBridge

/-- The parity vector produced by a canonical residue below `2^k`. -/
def parityVectorResidue (k : ℕ) (n : Fin (2 ^ k)) : Fin k → Bool :=
  fun j => parityVector n.val j.val

/-- Gauss reconstruction makes residue parity vectors injective. -/
theorem parityVectorResidue_injective (k : ℕ) :
    Function.Injective (parityVectorResidue k) := by
  intro a b hab
  apply Fin.ext
  have hword : parityWord a.val k = parityWord b.val k := by
    exact congrArg (fun f : Fin k → Bool => List.ofFn f) hab
  have haR : gaussCanonicalResidue (parityWord a.val k) = a.val :=
    gaussCanonicalResidue_parityWord (Nat.size_le.mpr a.isLt)
  have hbR : gaussCanonicalResidue (parityWord b.val k) = b.val :=
    gaussCanonicalResidue_parityWord (Nat.size_le.mpr b.isLt)
  calc
    a.val = gaussCanonicalResidue (parityWord a.val k) := haR.symm
    _ = gaussCanonicalResidue (parityWord b.val k) := congrArg _ hword
    _ = b.val := hbR

/-- Equal finite cardinalities turn that injectivity into surjectivity. -/
theorem parityVectorResidue_surjective (k : ℕ) :
    Function.Surjective (parityVectorResidue k) := by
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by
    simp
  exact ((Fintype.bijective_iff_injective_and_card (parityVectorResidue k)).2
    ⟨parityVectorResidue_injective k, hcard⟩).2

/-- Every Boolean list of length `k` is the parity word of a residue below `2^k`. -/
theorem exists_parityWord_eq_of_length (w : List Bool) {k : ℕ}
    (hw : w.length = k) :
    ∃ n : Fin (2 ^ k), parityWord n.val k = w := by
  let f : Fin k → Bool := fun j => w.get (Fin.cast hw.symm j)
  obtain ⟨n, hn⟩ := parityVectorResidue_surjective k f
  refine ⟨n, ?_⟩
  have hofn : List.ofFn f = w := by
    dsimp [f]
    exact (List.ofFn_congr hw (List.get w)).symm.trans (List.ofFn_get w)
  exact (congrArg (fun g : Fin k → Bool => List.ofFn g) hn).trans hofn

/-- The arbitrary-word inverse of Gauss reconstruction. -/
theorem parityWord_gaussCanonicalResidue (w : List Bool) :
    parityWord (gaussCanonicalResidue w) w.length = w := by
  obtain ⟨n, hn⟩ := exists_parityWord_eq_of_length w rfl
  have hR : gaussCanonicalResidue w = n.val := by
    calc
      gaussCanonicalResidue w =
          gaussCanonicalResidue (parityWord n.val w.length) :=
        congrArg gaussCanonicalResidue hn.symm
      _ = n.val := gaussCanonicalResidue_parityWord (Nat.size_le.mpr n.isLt)
  rw [hR]
  exact hn

/-- D's realized-word finset is exactly the length-`k` Boolean words. -/
@[simp] theorem mem_realizedParityWords_iff {w : List Bool} {k : ℕ} :
    w ∈ realizedParityWords k ↔ w.length = k := by
  constructor
  · intro hw
    rw [realizedParityWords, Finset.mem_image] at hw
    obtain ⟨n, hn, rfl⟩ := hw
    exact parityWord_length n k
  · intro hw
    rw [realizedParityWords, Finset.mem_image]
    refine ⟨gaussCanonicalResidue w, ?_, ?_⟩
    · apply List.mem_toFinset.mpr
      apply List.mem_range.mpr
      simpa [hw] using gaussCanonicalResidue_lt w
    · simpa [hw] using parityWord_gaussCanonicalResidue w

/-- Exact membership in D's counted set: no realized-word restriction remains. -/
@[simp] theorem mem_gaussRebelWordSet_iff {w : List Bool} {L k : ℕ} :
    w ∈ gaussRebelWordSet L k ↔
      w.length = k ∧ IsRebelWord w ∧
        2 ^ (L - 1) ≤ gaussCanonicalResidue w ∧
          gaussCanonicalResidue w < 2 ^ L := by
  simp only [gaussRebelWordSet, Finset.mem_filter, mem_realizedParityWords_iff]

end CollatzMinimalBridge
