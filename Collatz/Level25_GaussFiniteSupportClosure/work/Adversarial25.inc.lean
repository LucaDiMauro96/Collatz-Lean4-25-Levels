-- Optional audit certificates. Append after the renamed Level24 base.
-- The surrounding file owns `import Mathlib` and its options.

namespace CollatzGaussClosure

/-- Dropping the prefix condition from arbitrary-`N` prefix coherence is
unsound: the tail condition is vacuous here, but the residue is not zero. -/
theorem audit_general_prefix_coherence_counterexample_m8 :
    gaussCanonicalResidue ([true] ++ []) ≠ 0 ∧
      parityWord (acceleratedOrbit 0 1) 0 = [] := by
  have hR : gaussCanonicalResidue ([true] : List Bool) = 1 := by
    simpa using gaussCanonicalResidue_replicate_true 1
  simp [hR]

/-- Even with empty prefix, an arbitrary noncanonical `N` cannot be recovered
from its length-one parity word. -/
theorem audit_uncano_nical_N_counterexample_m8 :
    gaussCanonicalResidue ([false] : List Bool) ≠ 2 ∧
      parityWord 2 1 = [false] := by decide

/-- The original suffix argument cannot infer prefix stationarity merely from
the identity of the final residue with `N`. -/
theorem audit_suffix_route_prefix_not_stationary_m8 :
    gaussCanonicalResidue (([] : List Bool) ++ List.replicate 2 true) = 3 ∧
      gaussCanonicalResidue ([] : List Bool) = 0 := by
  constructor
  · rw [List.nil_append, gaussCanonicalResidue_replicate_true]
    norm_num
  · exact gaussCanonicalResidue_nil

/-- The sharp suffix cutoff cannot be relaxed to `m ≥ k0 + L`: take the empty
prefix and `m = L`. This is a uniform certificate, not a finite test. -/
theorem audit_suffix_sharp_cutoff_m8 (L : ℕ) (hL : 2 ≤ L) :
    2 ^ (L - 1) ≤
        gaussCanonicalResidue (([] : List Bool) ++ List.replicate L true) ∧
      gaussCanonicalResidue (([] : List Bool) ++ List.replicate L true) < 2 ^ L ∧
        L = ([] : List Bool).length + L := by
  rw [List.nil_append, gaussCanonicalResidue_replicate_true]
  have hlt : 2 ^ (L - 1) < 2 ^ L :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 0 < 2 ^ L := by positivity
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    calc
      2 ^ L = 2 ^ ((L - 1) + 1) := by congr 1; omega
      _ = 2 ^ (L - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (L - 1) := by ring
  have hge : 2 ^ (L - 1) ≤ 2 ^ L - 1 := by
    rw [hpow]
    have hpos' : 0 < 2 ^ (L - 1) := by positivity
    omega
  have hlt' : 2 ^ L - 1 < 2 ^ L := Nat.sub_lt hp (by decide)
  simp only [List.length_nil, Nat.zero_add]
  exact ⟨hge, hlt', True.intro⟩

/-- Repetition of `[true,false,true]` has a non-rebel proper prefix. -/
theorem audit_periodic_TFT_prefix_not_rebel_m8 :
    ¬ IsRebelWord ([true, false] : List Bool) := by decide

/-- Repetition of `[false,true,true]` already has non-rebel prefixes of lengths
one and two. -/
theorem audit_periodic_FTT_prefixes_not_rebel_m8 :
    ¬ IsRebelWord ([false] : List Bool) ∧
      ¬ IsRebelWord ([false, true] : List Bool) := by decide

/-- Full-block residues for `[true,true,false]` through depth twelve. -/
theorem audit_periodic_TTF_blocks_through_twelve_m8 :
    gaussCanonicalResidue ([true, true, false] : List Bool) = 3 ∧
    gaussCanonicalResidue
      ([true, true, false, true, true, false] : List Bool) = 59 ∧
    gaussCanonicalResidue
      ([true, true, false, true, true, false,
        true, true, false] : List Bool) = 507 ∧
    gaussCanonicalResidue
      ([true, true, false, true, true, false,
        true, true, false, true, true, false] : List Bool) = 4091 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨4, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨76, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨724, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨6556, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num

/-- Full-block residues for `[true,false,true]` through depth twelve. -/
theorem audit_periodic_TFT_blocks_through_twelve_m8 :
    gaussCanonicalResidue ([true, false, true] : List Bool) = 1 ∧
    gaussCanonicalResidue
      ([true, false, true, true, false, true] : List Bool) = 57 ∧
    gaussCanonicalResidue
      ([true, false, true, true, false, true,
        true, false, true] : List Bool) = 505 ∧
    gaussCanonicalResidue
      ([true, false, true, true, false, true,
        true, false, true, true, false, true] : List Bool) = 4089 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨2, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨74, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨722, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨6554, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num

/-- Full-block residues for `[false,true,true]` through depth twelve. -/
theorem audit_periodic_FTT_blocks_through_twelve_m8 :
    gaussCanonicalResidue ([false, true, true] : List Bool) = 6 ∧
    gaussCanonicalResidue
      ([false, true, true, false, true, true] : List Bool) = 54 ∧
    gaussCanonicalResidue
      ([false, true, true, false, true, true,
        false, true, true] : List Bool) = 502 ∧
    gaussCanonicalResidue
      ([false, true, true, false, true, true,
        false, true, true, false, true, true] : List Bool) = 4086 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨8, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨71, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨719, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨6551, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num

end CollatzGaussClosure
