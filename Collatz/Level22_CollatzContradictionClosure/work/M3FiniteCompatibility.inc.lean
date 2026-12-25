/-
Finite k<=12 compatibility data. Insert after the canonical semantic core,
all-word realization, and shared shell counts. The generated numerical patch
also uses `minimalCounterexample_4097_le` for its explicitly vacuous ONC part.

Shared prerequisites: `gaussCanonicalResidue_parityWord`,
`cycleOdds_eq_count_true`, `parityWord_length`, the all-word realization theorem
`exists_parityWord_eq_of_length`, and the canonical `gaussRebelWordNatCount`
with its 78 numerical theorems. No finite universe is enumerated here.
All new numerical evaluation is over `List.range'` with `List.all`; the shared
count itself uses `List.range'` with `List.countP`.
-/

namespace CollatzContradictionClosure

/-- The canonical binary-size shell. -/
abbrev InSizeShell (L r : ℕ) : Prop :=
  2 ^ (L - 1) ≤ r ∧ r < 2 ^ L

/-- A rebel word of length `k` whose Gauss residue lies in shell `L`. -/
abbrev RebelShellWord (L k : ℕ) (w : List Bool) : Prop :=
  w.length = k ∧ IsRebelWord w ∧ InSizeShell L (gaussCanonicalResidue w)

/-- The fixed-shell non-trapping conclusion at one time `k`. -/
abbrev NoRebelShellWord (L k : ℕ) : Prop :=
  ∀ w : List Bool, w.length = k → IsRebelWord w →
    ¬ InSizeShell L (gaussCanonicalResidue w)

/-- A positive shell has upper endpoint twice its lower endpoint. -/
theorem finiteCompatibility_two_pow_shell_eq {L : ℕ} (hL : 1 ≤ L) :
    2 ^ L = 2 * 2 ^ (L - 1) := by
  calc
    2 ^ L = 2 ^ (L - 1 + 1) := by rw [show L - 1 + 1 = L by omega]
    _ = 2 ^ (L - 1) * 2 := Nat.pow_succ _ _
    _ = 2 * 2 ^ (L - 1) := Nat.mul_comm _ _

/-- Exact membership in the efficient list of shell representatives. -/
theorem mem_finiteCompatibility_shell_range {n L : ℕ} (hL : 1 ≤ L) :
    n ∈ List.range' (2 ^ (L - 1)) (2 ^ (L - 1)) ↔ InSizeShell L n := by
  rw [List.mem_range'_1]
  have hpow := finiteCompatibility_two_pow_shell_eq hL
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨hlo, by omega⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨hlo, by omega⟩

/-- Zero count is exactly non-rebellion on every natural shell representative. -/
theorem gaussRebelWordNatCount_eq_zero_iff {L k : ℕ} (hL : 1 ≤ L) :
    gaussRebelWordNatCount L k = 0 ↔
      ∀ n : ℕ, InSizeShell L n → 3 ^ cycleOdds n k < 2 ^ k := by
  constructor
  · intro hz n hn
    have hmem := (mem_finiteCompatibility_shell_range hL).mpr hn
    have hfalse := List.countP_eq_zero.mp hz n hmem
    have hnot : ¬ 2 ^ k ≤ 3 ^ cycleOdds n k := by
      intro hle
      exact hfalse (decide_eq_true hle)
    exact Nat.lt_of_not_ge hnot
  · intro h
    apply List.countP_eq_zero.mpr
    intro n hn hbool
    have hle : 2 ^ k ≤ 3 ^ cycleOdds n k := of_decide_eq_true hbool
    have hnshell := (mem_finiteCompatibility_shell_range hL).mp hn
    exact (Nat.not_le_of_lt (h n hnshell)) hle

/-- Soundness of a zero shell count for every word of the given length. -/
theorem noRebelShellWord_of_gaussRebelWordNatCount_eq_zero {L k : ℕ}
    (hL : 1 ≤ L) (hz : gaussRebelWordNatCount L k = 0) :
    NoRebelShellWord L k := by
  intro w hwlen hwrebel hwshell
  obtain ⟨n, hnword⟩ := exists_parityWord_eq_of_length w hwlen
  have hnR : gaussCanonicalResidue w = n.val := by
    calc
      gaussCanonicalResidue w = gaussCanonicalResidue (parityWord n.val k) :=
        congrArg _ hnword.symm
      _ = n.val := gaussCanonicalResidue_parityWord (Nat.size_le.mpr n.isLt)
  have hncount : cycleOdds n.val k = List.count true w := by
    rw [cycleOdds_eq_count_true, hnword]
  have hnshell : InSizeShell L n.val := by
    rw [← hnR]
    exact hwshell
  have hgrowth := (gaussRebelWordNatCount_eq_zero_iff hL).mp hz n.val hnshell
  have hwrebel' : 2 ^ w.length ≤ 3 ^ (List.count true w) := hwrebel
  rw [hwlen, ← hncount] at hwrebel'
  exact (Nat.not_le_of_lt hgrowth) hwrebel'

/-- Completeness: a nonzero representative appears if any bad word exists. -/
theorem gaussRebelWordNatCount_pos_of_exists_rebelShellWord {L k : ℕ}
    (hL : 1 ≤ L) (hw : ∃ w, RebelShellWord L k w) :
    0 < gaussRebelWordNatCount L k := by
  obtain ⟨w, hwlen, hwrebel, hwshell⟩ := hw
  obtain ⟨n, hnword⟩ := exists_parityWord_eq_of_length w hwlen
  have hnR : gaussCanonicalResidue w = n.val := by
    calc
      gaussCanonicalResidue w = gaussCanonicalResidue (parityWord n.val k) :=
        congrArg _ hnword.symm
      _ = n.val := gaussCanonicalResidue_parityWord (Nat.size_le.mpr n.isLt)
  have hncount : cycleOdds n.val k = List.count true w := by
    rw [cycleOdds_eq_count_true, hnword]
  have hnshell : InSizeShell L n.val := by
    rw [← hnR]
    exact hwshell
  have hnmem := (mem_finiteCompatibility_shell_range hL).mpr hnshell
  apply List.countP_pos_iff.mpr
  refine ⟨n.val, hnmem, ?_⟩
  apply decide_eq_true
  have hwrebel' : 2 ^ w.length ≤ 3 ^ (List.count true w) := hwrebel
  rw [hwlen, ← hncount] at hwrebel'
  exact hwrebel'

/-- A bad word supplies the required zero-count contradiction. -/
theorem gaussRebelWordNatCount_ne_zero_of_exists_rebelShellWord {L k : ℕ}
    (hL : 1 ≤ L) (hw : ∃ w, RebelShellWord L k w) :
    gaussRebelWordNatCount L k ≠ 0 := by
  exact Nat.ne_of_gt (gaussRebelWordNatCount_pos_of_exists_rebelShellWord hL hw)

/-- Completeness of zero counts for the universal word statement. -/
theorem gaussRebelWordNatCount_eq_zero_of_noRebelShellWord {L k : ℕ}
    (hL : 1 ≤ L) (hLk : L ≤ k) (h : NoRebelShellWord L k) :
    gaussRebelWordNatCount L k = 0 := by
  by_contra hz
  have hpos : 0 < gaussRebelWordNatCount L k := Nat.pos_of_ne_zero hz
  have hnex : ∃ n, n ∈ List.range' (2 ^ (L - 1)) (2 ^ (L - 1)) ∧
      decide (2 ^ k ≤ 3 ^ cycleOdds n k) = true := by
    exact List.countP_pos_iff.mp hpos
  obtain ⟨n, hnmem, hnrebel⟩ := hnex
  have hnshell := (mem_finiteCompatibility_shell_range hL).mp hnmem
  have hnk : n < 2 ^ k :=
    hnshell.2.trans_le (Nat.pow_le_pow_right (by decide) hLk)
  have hnR : gaussCanonicalResidue (parityWord n k) = n :=
    gaussCanonicalResidue_parityWord (Nat.size_le.mpr hnk)
  have hle : 2 ^ k ≤ 3 ^ cycleOdds n k := of_decide_eq_true hnrebel
  apply h (parityWord n k) (parityWord_length n k)
  · change 2 ^ (parityWord n k).length ≤ 3 ^ (List.count true (parityWord n k))
    rw [parityWord_length, ← cycleOdds_eq_count_true]
    exact hle
  · rw [hnR]
    exact hnshell

/-- Exact generic semantic soundness and completeness of the list count. -/
theorem gaussRebelWordNatCount_eq_zero_iff_noRebelShellWord {L k : ℕ}
    (hL : 1 ≤ L) (hLk : L ≤ k) :
    gaussRebelWordNatCount L k = 0 ↔ NoRebelShellWord L k := by
  exact ⟨noRebelShellWord_of_gaussRebelWordNatCount_eq_zero hL,
    gaussRebelWordNatCount_eq_zero_of_noRebelShellWord hL hLk⟩

/-- A positive count constructs an actual bad word. -/
theorem exists_rebelShellWord_of_gaussRebelWordNatCount_pos {L k : ℕ}
    (hL : 1 ≤ L) (hLk : L ≤ k) (hpos : 0 < gaussRebelWordNatCount L k) :
    ∃ w, RebelShellWord L k w := by
  have hnex : ∃ n, n ∈ List.range' (2 ^ (L - 1)) (2 ^ (L - 1)) ∧
      decide (2 ^ k ≤ 3 ^ cycleOdds n k) = true := by
    exact List.countP_pos_iff.mp hpos
  obtain ⟨n, hnmem, hnrebel⟩ := hnex
  have hnshell := (mem_finiteCompatibility_shell_range hL).mp hnmem
  have hnk : n < 2 ^ k :=
    hnshell.2.trans_le (Nat.pow_le_pow_right (by decide) hLk)
  have hnR : gaussCanonicalResidue (parityWord n k) = n :=
    gaussCanonicalResidue_parityWord (Nat.size_le.mpr hnk)
  have hle : 2 ^ k ≤ 3 ^ cycleOdds n k := of_decide_eq_true hnrebel
  refine ⟨parityWord n k, parityWord_length n k, ?_, ?_⟩
  · change 2 ^ (parityWord n k).length ≤ 3 ^ (List.count true (parityWord n k))
    rw [parityWord_length, ← cycleOdds_eq_count_true]
    exact hle
  · rw [hnR]
    exact hnshell

/-- Positive-count completeness in existential form. -/
theorem gaussRebelWordNatCount_pos_iff_exists_rebelShellWord {L k : ℕ}
    (hL : 1 ≤ L) (hLk : L ≤ k) :
    0 < gaussRebelWordNatCount L k ↔ ∃ w, RebelShellWord L k w := by
  exact ⟨exists_rebelShellWord_of_gaussRebelWordNatCount_pos hL hLk,
    gaussRebelWordNatCount_pos_of_exists_rebelShellWord hL⟩

/-- Boolean all-check over a finite time interval `[start,stop)`. -/
def vanishingRangeCheck (L start stop : ℕ) : Bool :=
  (List.range' start (stop - start)).all
    (fun k => decide (gaussRebelWordNatCount L k = 0))

/-- Boolean positivity check over a finite time interval `[start,stop)`. -/
def positiveRangeCheck (L start stop : ℕ) : Bool :=
  (List.range' start (stop - start)).all
    (fun k => decide (0 < gaussRebelWordNatCount L k))

/-- Membership elimination for the vanishing check. -/
theorem gaussRebelWordNatCount_eq_zero_of_vanishingRangeCheck
    {L start stop k : ℕ} (hstart : start ≤ k) (hk : k < stop)
    (hcheck : vanishingRangeCheck L start stop = true) :
    gaussRebelWordNatCount L k = 0 := by
  have hmem : k ∈ List.range' start (stop - start) :=
    List.mem_range'_1.mpr ⟨hstart, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp hcheck k hmem)

/-- Membership elimination for the positivity check. -/
theorem gaussRebelWordNatCount_pos_of_positiveRangeCheck
    {L start stop k : ℕ} (hstart : start ≤ k) (hk : k < stop)
    (hcheck : positiveRangeCheck L start stop = true) :
    0 < gaussRebelWordNatCount L k := by
  have hmem : k ∈ List.range' start (stop - start) :=
    List.mem_range'_1.mpr ⟨hstart, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp hcheck k hmem)

/-- The global fixed-shell conclusion restricted to times at most `B`. -/
abbrev FiniteSupportTail (L K1 B : ℕ) : Prop :=
  L ≤ K1 ∧ ∀ k : ℕ, K1 ≤ k → k ≤ B → NoRebelShellWord L k

/-- Non-vacuity at bound 12 is explicit: at least one time is checked. -/
abbrev NonvacuousFiniteSupportCertificate12 (L K1 : ℕ) : Prop :=
  K1 ≤ 12 ∧ FiniteSupportTail L K1 12

/-- A certificate is sharp if no smaller cutoff has the same finite tail. -/
abbrev SharpNonvacuousFiniteSupportCertificate12 (L K1 : ℕ) : Prop :=
  NonvacuousFiniteSupportCertificate12 L K1 ∧
    ¬ ∃ K0 : ℕ, K0 < K1 ∧ NonvacuousFiniteSupportCertificate12 L K0

/-- Convert a successful all-check into a finite support tail. -/
theorem finiteSupportTail_of_vanishingRangeCheck {L K1 : ℕ}
    (hL : 1 ≤ L) (hLK1 : L ≤ K1)
    (hcheck : vanishingRangeCheck L K1 13 = true) :
    FiniteSupportTail L K1 12 := by
  refine ⟨hLK1, ?_⟩
  intro k hK1k hk
  apply (gaussRebelWordNatCount_eq_zero_iff_noRebelShellWord hL
    (hLK1.trans hK1k)).mp
  exact gaussRebelWordNatCount_eq_zero_of_vanishingRangeCheck hK1k
    (by omega) hcheck

/-- Positive checks rule out every cutoff in the checked interval. -/
theorem no_nonvacuousCutoff_in_range_of_positiveRangeCheck
    {L start stop : ℕ} (hL : 1 ≤ L)
    (hcheck : positiveRangeCheck L start stop = true) :
    ¬ ∃ K1 : ℕ, start ≤ K1 ∧ K1 < stop ∧
      NonvacuousFiniteSupportCertificate12 L K1 := by
  rintro ⟨K1, hstart, hstop, hK12, hLK1, hout⟩
  have hpos := gaussRebelWordNatCount_pos_of_positiveRangeCheck
    hstart hstop hcheck
  obtain ⟨w, hw⟩ :=
    (gaussRebelWordNatCount_pos_iff_exists_rebelShellWord hL hLK1).mp hpos
  exact hout K1 (le_refl K1) hK12 w hw.1 hw.2.1 hw.2.2

/-- Empty finite intervals are available, but are explicitly vacuous. -/
theorem finiteSupportTail_vacuous_of_bound_lt_cutoff {L K1 B : ℕ}
    (hLK1 : L ≤ K1) (hB : B < K1) : FiniteSupportTail L K1 B := by
  refine ⟨hLK1, ?_⟩
  intro k hK1k hk
  exact ((Nat.not_le_of_lt hB) (hK1k.trans hk)).elim

/-- In particular, cutoff 13 at bound 12 proves nothing about actual words. -/
theorem highShell_vacuousTailAt13 {L : ℕ} (hL13 : L ≤ 13) :
    FiniteSupportTail L 13 12 := by
  exact finiteSupportTail_vacuous_of_bound_lt_cutoff hL13 (by decide)

/-- The unresolved part beyond time 12, with the same cutoff as the prefix. -/
abbrev FiniteSupportBeyond12 (L K1 : ℕ) : Prop :=
  ∀ k : ℕ, K1 ≤ k → 12 < k → NoRebelShellWord L k

/-- Exact same-cutoff decomposition of the asymptotic support frontier. -/
abbrev FiniteSupportDecomposition12 : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∃ K1 : ℕ,
    FiniteSupportTail L K1 12 ∧ FiniteSupportBeyond12 L K1

/-- Finite data are only the first conjunct; the unbounded residual remains. -/
theorem finiteSupportNonTrapping_iff_decomposition12 :
    FiniteSupportNonTrapping ↔ FiniteSupportDecomposition12 := by
  constructor
  · intro h L hL
    obtain ⟨K1, hLK1, hout⟩ := h L hL
    refine ⟨K1, ⟨hLK1, ?_⟩, ?_⟩
    · intro k hK1k _
      exact hout k hK1k
    · intro k hK1k _
      exact hout k hK1k
  · intro h L hL
    obtain ⟨K1, htail, hbeyond⟩ := h L hL
    refine ⟨K1, htail.1, ?_⟩
    intro k hK1k
    by_cases hk : k ≤ 12
    · exact htail.2 k hK1k hk
    · exact hbeyond k hK1k (by omega)

/-- ONC restricted to small hypothetical minimal counterexamples. -/
abbrev OscillatingNonCompensationOn (N : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ N → IsMinimalCounterexample n →
    ¬ CompensatedOscillatingBranch n

/-- The unresolved large-`n` part of ONC. -/
abbrev OscillatingNonCompensationFrom (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → IsMinimalCounterexample n →
    ¬ CompensatedOscillatingBranch n

/-- ONC decomposes into a finite-index restriction and an asymptotic residual. -/
theorem oscillatingNonCompensation_iff_on_4096_and_from_4097 :
    OscillatingNonCompensation ↔
      OscillatingNonCompensationOn 4096 ∧ OscillatingNonCompensationFrom 4097 := by
  constructor
  · intro h
    exact ⟨fun n hn _ hmin => h n hn hmin,
      fun n hn hmin => h n (by omega) hmin⟩
  · rintro ⟨hs, hl⟩ n hn hmin
    by_cases hmax : n ≤ 4096
    · exact hs n hn hmax hmin
    · exact hl n (by omega) hmin


end CollatzContradictionClosure
