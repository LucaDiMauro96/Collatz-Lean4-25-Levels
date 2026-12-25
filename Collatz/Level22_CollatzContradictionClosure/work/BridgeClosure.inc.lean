/-!
# Conditional contradiction closure

This fragment is intended to follow the canonical orbit semantics and the
Level-22 dichotomy/non-trapping components in the same sole-`Mathlib` module.
It asserts neither `FiniteSupportNonTrapping` nor `OscillatingNonCompensation`.
Both occur explicitly as arguments of the two final theorems.
-/

namespace CollatzContradictionClosure

/-- A nonreaching integer in the nontrivial range. -/
abbrev NonreachingFromThree (n : ℕ) : Prop :=
  3 ≤ n ∧ NeverReachesOne n

/-- The least nonreaching integer at least three, under an explicit existence
hypothesis.  This is a numerical definition, so `noncomputable def` is used;
all propositional declarations in this component are `abbrev` or theorems. -/
noncomputable def minimalNonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) : ℕ :=
  @Nat.find NonreachingFromThree (Classical.decPred _) h

theorem minimalNonreaching_spec
    (h : ∃ n : ℕ, NonreachingFromThree n) :
    NonreachingFromThree (minimalNonreaching h) := by
  exact @Nat.find_spec NonreachingFromThree (Classical.decPred _) h

theorem minimalNonreaching_three_le
    (h : ∃ n : ℕ, NonreachingFromThree n) : 3 ≤ minimalNonreaching h :=
  (minimalNonreaching_spec h).1

theorem minimalNonreaching_neverReachesOne
    (h : ∃ n : ℕ, NonreachingFromThree n) : NeverReachesOne (minimalNonreaching h) :=
  (minimalNonreaching_spec h).2

theorem not_nonreachingFromThree_of_lt_minimal
    (h : ∃ n : ℕ, NonreachingFromThree n) {m : ℕ}
    (hm : m < minimalNonreaching h) : ¬ NonreachingFromThree m := by
  exact @Nat.find_min NonreachingFromThree (Classical.decPred _) h m hm

theorem minimalNonreaching_le_of_nonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) {m : ℕ}
    (hm : NonreachingFromThree m) : minimalNonreaching h ≤ m := by
  exact @Nat.find_min' NonreachingFromThree (Classical.decPred _) h m hm

/-- The least nonreaching witness has no descent, at any time.  If an orbit
value below the minimum is at least three, its nonreaching tail contradicts
`Nat.find_min`.  Otherwise positivity puts it at one or two, so the original
orbit reaches one. -/
theorem minimalNonreaching_le_orbit
    (h : ∃ n : ℕ, NonreachingFromThree n) (k : ℕ) :
    minimalNonreaching h ≤ acceleratedOrbit (minimalNonreaching h) k := by
  apply Nat.le_of_not_gt
  intro hdrop
  by_cases hm : 3 ≤ acceleratedOrbit (minimalNonreaching h) k
  · exact (not_nonreachingFromThree_of_lt_minimal h hdrop)
      ⟨hm, neverReachesOne_tail (minimalNonreaching_neverReachesOne h) k⟩
  · have hlt : acceleratedOrbit (minimalNonreaching h) k < 3 := by omega
    have hreach : ReachesOne (minimalNonreaching h) :=
      reachesOne_of_orbit_lt_three (k := k)
        (by have hthree := minimalNonreaching_three_le h; omega) hlt
    exact (minimalNonreaching_neverReachesOne h) hreach

/-- Every smaller integer at least three reaches one. -/
theorem reachesOne_of_lt_minimalNonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) {m : ℕ}
    (hm : 3 ≤ m) (hmlt : m < minimalNonreaching h) : ReachesOne m := by
  classical
  by_contra hnreach
  exact (not_nonreachingFromThree_of_lt_minimal h hmlt) ⟨hm, hnreach⟩

/-- The `Nat.find` minimum satisfies exactly the sealed Level-20 predicate. -/
theorem minimalNonreaching_isMinimalCounterexample
    (h : ∃ n : ℕ, NonreachingFromThree n) :
    IsMinimalCounterexample (minimalNonreaching h) := by
  refine ⟨minimalNonreaching_three_le h, ?_, ?_⟩
  · intro k _hk
    exact minimalNonreaching_le_orbit h k
  · intro m hm hmlt
    exact exists_pos_orbit_lt_of_reachesOne hm
      (reachesOne_of_lt_minimalNonreaching h hm hmlt)

/-- Conditional existence only: this theorem does not assert that a
nonreaching Collatz orbit exists. -/
theorem exists_minimalCounterexample_of_nonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) :
    ∃ n : ℕ, IsMinimalCounterexample n ∧ NeverReachesOne n :=
  ⟨minimalNonreaching h, minimalNonreaching_isMinimalCounterexample h,
    minimalNonreaching_neverReachesOne h⟩

/-- The second open frontier: every hypothetical minimal counterexample fails
to have arbitrarily late compensated oscillating times.  This is only an
abbreviation for a proposition, never an asserted theorem. -/
abbrev OscillatingNonCompensation : Prop :=
  ∀ n : ℕ, 3 ≤ n → IsMinimalCounterexample n →
    ¬ CompensatedOscillatingBranch n

/-- The two explicit bridge premises rule out every minimal counterexample.
The definitive branch is excluded by non-trapping and Gauss reconstruction;
the compensated oscillating branch is excluded by the second premise. -/
theorem no_minimal_counterexample_of_bridge
    (hnontrapping : FiniteSupportNonTrapping)
    (hosc : OscillatingNonCompensation) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n := by
  rintro ⟨n, hn⟩
  rcases minimal_counterexample_dichotomy hn with hdefinitive | hcompensated
  · exact no_definitive_rebel_branch_of_nonTrapping hnontrapping hn hdefinitive
  · exact hosc n hn.1 hn hcompensated

/-- Conditional Collatz closure for every positive integer.  After the direct
cases one and two, a counterexample would provide a nonreaching witness at
least three.  Its `Nat.find` minimum is a minimal counterexample, contradicting
`no_minimal_counterexample_of_bridge`. -/
theorem collatz_reaches_one_of_bridge
    (hnontrapping : FiniteSupportNonTrapping)
    (hosc : OscillatingNonCompensation) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  classical
  intro n hn
  by_cases hn1 : n = 1
  · subst n
    exact reachesOne_one
  by_cases hn2 : n = 2
  · subst n
    exact reachesOne_two
  have hn3 : 3 ≤ n := by omega
  by_contra hnever
  have hex : ∃ m : ℕ, NonreachingFromThree m := ⟨n, hn3, hnever⟩
  obtain ⟨m, hm, _hmnever⟩ := exists_minimalCounterexample_of_nonreaching hex
  exact no_minimal_counterexample_of_bridge hnontrapping hosc ⟨m, hm⟩

end CollatzContradictionClosure
