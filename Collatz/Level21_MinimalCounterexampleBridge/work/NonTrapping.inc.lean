/- Direction E: finite-support non-trapping and its conditional consequences.

Integration prerequisites already in `CollatzMinimalBridge`:
`parityWord`, `parityWord_length`, `cycleOdds_eq_count_true`,
`gaussCanonicalResidue`, `gaussCanonicalResidue_parityWord`,
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `affine_identity`, and
`IsMinimalCounterexample`.  This scope-balanced fragment adds no imports or
options and is concatenated after those prerequisites.
-/

namespace CollatzMinimalBridge

/-- A word is rebel when its odd count wins against its length in the
affine growth comparison.  This is a proposition about the word alone. -/
def IsRebelWord (ω : List Bool) : Prop :=
  2 ^ ω.length ≤ 3 ^ ω.count true

/-- The exact fixed-shell non-trapping frontier.  This is a hypothesis of the
conditional results below, never a theorem asserted by this component. -/
def FiniteSupportNonTrapping : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∃ K1 : ℕ, L ≤ K1 ∧
    ∀ k : ℕ, K1 ≤ k → ∀ ω : List Bool, ω.length = k →
      IsRebelWord ω →
        ¬ (2 ^ (L - 1) ≤ gaussCanonicalResidue ω ∧
          gaussCanonicalResidue ω < 2 ^ L)

/-- For a parity word, non-rebellion is exactly the strict large-`k`
arithmetic inequality. -/
theorem not_isRebelWord_parityWord_iff {n k : ℕ} :
    ¬ IsRebelWord (parityWord n k) ↔ 3 ^ cycleOdds n k < 2 ^ k := by
  simp only [IsRebelWord, parityWord_length, cycleOdds_eq_count_true, not_le]

/-- NonTrapping gives a uniform cutoff after which every parity word of the
fixed integer `n` is non-rebel.  Only `2 ≤ n` is needed here. -/
theorem eventually_not_isRebelWord_parityWord
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ¬ IsRebelWord (parityWord n k) := by
  have hsizeTwo : Nat.size 2 = 2 := by decide
  have hmono := Nat.size_le_size hn
  have hL : 2 ≤ Nat.size n := by omega
  obtain ⟨K1, hLK1, hout⟩ := hnontrapping (Nat.size n) hL
  refine ⟨K1, by omega, ?_⟩
  intro k hK1k hrebel
  have hLk : Nat.size n ≤ k := hLK1.trans hK1k
  have hR : gaussCanonicalResidue (parityWord n k) = n :=
    gaussCanonicalResidue_parityWord hLk
  have hlo : 2 ^ (Nat.size n - 1) ≤ n := by
    apply Nat.lt_size.mp
    omega
  have hhi : n < 2 ^ Nat.size n := Nat.lt_size_self n
  exact (hout k hK1k (parityWord n k) (parityWord_length n k) hrebel)
    (by rw [hR]; exact ⟨hlo, hhi⟩)

/-- Orbit arithmetic form of the same eventual conclusion. -/
theorem eventually_nonrebel_growth_of_nonTrapping
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      3 ^ cycleOdds n k < 2 ^ k := by
  obtain ⟨K, hK, hout⟩ :=
    eventually_not_isRebelWord_parityWord hnontrapping hn
  refine ⟨K, hK, ?_⟩
  intro k hk
  exact not_isRebelWord_parityWord_iff.mp (hout k hk)

/-- Additive form of the correction lower bound.  In the rebel case the
truncated factor is zero, so no rebel hypothesis is needed for this Nat
statement; the strict growth inequality is kept separately in the main API. -/
theorem correction_lower_bound_of_le_orbit {n k : ℕ}
    (hnd : n ≤ acceleratedOrbit n k) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  have hmain : 2 ^ k * n ≤ 3 ^ cycleOdds n k * n + cycleCorrection n k := by
    calc
      2 ^ k * n ≤ 2 ^ k * acceleratedOrbit n k :=
        Nat.mul_le_mul_left _ hnd
      _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := affine_identity n k
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  simpa [Nat.add_comm] using hmain

/-- A minimal counterexample has a positive-time cutoff after which every
step is non-rebel and satisfies the correction lower bound. -/
theorem minimalCounterexample_eventually_nonrebel_correction
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      3 ^ cycleOdds n k < 2 ^ k ∧
        (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  obtain ⟨K, hK, hout⟩ :=
    eventually_nonrebel_growth_of_nonTrapping hnontrapping (n := n) (by have h3 := hn.1; omega : 2 ≤ n)
  refine ⟨K, hK, ?_⟩
  intro k hk
  have hgrowth := hout k hk
  refine ⟨hgrowth, correction_lower_bound_of_le_orbit ?_⟩
  exact hn.2.1 k (by omega)

/-- Under NonTrapping, a minimal counterexample has only finitely many rebel
steps.  The bound is the cutoff supplied by its own binary size shell. -/
theorem minimalCounterexample_rebelSteps_finite
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    {k : ℕ | IsRebelWord (parityWord n k)}.Finite := by
  obtain ⟨K, _hK, hout⟩ :=
    eventually_not_isRebelWord_parityWord hnontrapping (n := n) (by have h3 := hn.1; omega : 2 ≤ n)
  apply (Set.finite_le_nat K).subset
  intro k hk
  by_cases hle : k ≤ K
  · exact hle
  · exact (hout k (by omega) hk).elim

/-- In particular, the rebel steps cannot be infinite. -/
theorem minimalCounterexample_rebelSteps_not_infinite
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    ¬ {k : ℕ | IsRebelWord (parityWord n k)}.Infinite := by
  intro hinfinite
  exact hinfinite (minimalCounterexample_rebelSteps_finite hnontrapping hn)

/-- Stronger than infinitude of bare non-rebel steps: there are infinitely
many positive times carrying both the strict growth inequality and the
correction lower bound. -/
theorem minimalCounterexample_correctedNonrebelSteps_infinite
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    {k : ℕ | 1 ≤ k ∧
      3 ^ cycleOdds n k < 2 ^ k ∧
        (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k}.Infinite := by
  obtain ⟨K, hK, hout⟩ :=
    minimalCounterexample_eventually_nonrebel_correction hnontrapping hn
  apply Set.infinite_of_forall_exists_gt
  intro a
  have hKa : K ≤ max K (a + 1) := le_max_left _ _
  have hk := hout (max K (a + 1)) hKa
  refine ⟨max K (a + 1), ⟨hK.trans hKa, hk.1, hk.2⟩, ?_⟩
  exact (Nat.lt_succ_self a).trans_le (le_max_right _ _)

/-- Bare non-rebel parity words are infinite as well. -/
theorem minimalCounterexample_nonrebelSteps_infinite
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    {k : ℕ | ¬ IsRebelWord (parityWord n k)}.Infinite := by
  apply Set.Infinite.mono
      (s := {k : ℕ | 1 ≤ k ∧
        3 ^ cycleOdds n k < 2 ^ k ∧
          (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k})
      (fun k hk => not_isRebelWord_parityWord_iff.mpr hk.2.1)
  exact minimalCounterexample_correctedNonrebelSteps_infinite hnontrapping hn

end CollatzMinimalBridge
