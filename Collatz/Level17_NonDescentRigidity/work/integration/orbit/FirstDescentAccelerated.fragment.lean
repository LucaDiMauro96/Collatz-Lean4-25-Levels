/-!
Instantiation of the abstract first-descent API for accelerated Collatz.

Prerequisites: canonical `acceleratedOrbit` in `CollatzNonDescentRigidity`, and
`FirstDescentSearch.lean`.  No numeric certificate or global descent claim is
introduced here.  The integration header owns the import and options.
-/

namespace CollatzNonDescentRigidity.FirstDescent

/-- First strict descent below the accelerated-orbit starting value. -/
abbrev IsFirstAcceleratedDescent (n j : ℕ) : Prop :=
  IsFirstDescent (acceleratedOrbit n) j

/-- Bounded chronological search on an accelerated orbit. -/
abbrev firstAcceleratedDescent (n fuel : ℕ) : Option ℕ :=
  search (acceleratedOrbit n) fuel

/-- Unfolded form of the accelerated first-descent predicate. -/
theorem isFirstAcceleratedDescent_iff (n j : ℕ) :
    IsFirstAcceleratedDescent n j ↔
      1 ≤ j ∧ acceleratedOrbit n j < n ∧
        ∀ i, 1 ≤ i → i < j → ¬(acceleratedOrbit n i < n) := Iff.rfl

/-- The abstract uniqueness theorem, specialized to accelerated orbits. -/
theorem isFirstAcceleratedDescent_unique {n j k : ℕ}
    (hj : IsFirstAcceleratedDescent n j) (hk : IsFirstAcceleratedDescent n k) : j = k := by
  exact isFirstDescent_unique hj hk

/-- Soundness and firstness of the accelerated bounded search. -/
theorem firstAcceleratedDescent_sound {n fuel j : ℕ}
    (h : firstAcceleratedDescent n fuel = some j) :
    j ≤ fuel ∧ IsFirstAcceleratedDescent n j := by
  exact search_sound h

/-- Exact existence characterization of the accelerated bounded search. -/
theorem firstAcceleratedDescent_exists_some_iff (n fuel : ℕ) :
    (∃ j, firstAcceleratedDescent n fuel = some j) ↔
      ∃ d, 1 ≤ d ∧ d ≤ fuel ∧ acceleratedOrbit n d < n := by
  exact search_exists_some_iff (acceleratedOrbit n) fuel

/-- Exact `none` characterization of the accelerated bounded search. -/
theorem firstAcceleratedDescent_eq_none_iff (n fuel : ℕ) :
    firstAcceleratedDescent n fuel = none ↔
      ∀ d, 1 ≤ d → d ≤ fuel → ¬(acceleratedOrbit n d < n) := by
  exact search_eq_none_iff (acceleratedOrbit n) fuel

/-- A bounded result is the global first descent whenever the latter exists. -/
theorem firstAcceleratedDescent_some_eq_of_isFirst {n fuel j k : ℕ}
    (hj : firstAcceleratedDescent n fuel = some j)
    (hk : IsFirstAcceleratedDescent n k) : j = k := by
  exact search_some_eq_of_isFirstDescent hj hk

end CollatzNonDescentRigidity.FirstDescent
