import Mathlib

/-!
# Abstract first-descent specifications and bounded search

The sequence `o : ℕ → ℕ` is arbitrary.  A first descent is a positive time at
which `o j < o 0`, with no strictly earlier positive descent.  The ascending
search inspects times `1, ..., b`; it is proved sound and complete, including
the exact characterization of the `none` case.  No convergence assertion is
made about any sequence.
-/

namespace CollatzNonDescentRigidity.FirstDescent

set_option warningAsError true
set_option autoImplicit false

/-- A positive strict descent with no earlier positive strict descent. -/
def IsFirstDescent (o : ℕ → ℕ) (j : ℕ) : Prop :=
  1 ≤ j ∧ o j < o 0 ∧ ∀ i, 1 ≤ i → i < j → ¬(o i < o 0)

/-- Any two first-descent times for the same sequence coincide. -/
theorem isFirstDescent_unique {o : ℕ → ℕ} {j k : ℕ}
    (hj : IsFirstDescent o j) (hk : IsFirstDescent o k) : j = k := by
  by_cases hjk : j < k
  · have hn := hk.2.2 j hj.1 hjk
    exact (hn hj.2.1).elim
  by_cases hkj : k < j
  · have hn := hj.2.2 k hk.1 hkj
    exact (hn hk.2.1).elim
  omega

/-- A strict positive descent exists exactly when a first descent exists. -/
theorem exists_isFirstDescent_iff (o : ℕ → ℕ) :
    (∃ j, IsFirstDescent o j) ↔ ∃ j, 1 ≤ j ∧ o j < o 0 := by
  classical
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, hj.1, hj.2.1⟩
  · rintro ⟨j, hj, hdrop⟩
    let p : ℕ → Prop := fun t => 1 ≤ t ∧ o t < o 0
    have hex : ∃ t, p t := ⟨j, hj, hdrop⟩
    let m : ℕ := Nat.find hex
    have hm : p m := Nat.find_spec hex
    refine ⟨m, hm.1, hm.2, ?_⟩
    intro i hi him hidrop
    have hip : p i := ⟨hi, hidrop⟩
    have hle : m ≤ i := by
      exact Nat.find_le hip
    omega

/-- The least descent inherits every bound satisfied by one descent witness. -/
theorem exists_isFirstDescent_le_of_descent {o : ℕ → ℕ} {b d : ℕ}
    (hd : 1 ≤ d) (hdb : d ≤ b) (hdrop : o d < o 0) :
    ∃ j, j ≤ b ∧ IsFirstDescent o j := by
  obtain ⟨j, hj⟩ := (exists_isFirstDescent_iff o).mpr ⟨d, hd, hdrop⟩
  refine ⟨j, ?_, hj⟩
  by_contra hjb
  have hbj : b < j := Nat.lt_of_not_ge hjb
  have hdj : d < j := lt_of_le_of_lt hdb hbj
  have hn := hj.2.2 d hd hdj
  exact hn hdrop

/-- Ascending search from `start`, consuming one unit of fuel per candidate. -/
def searchFrom (o : ℕ → ℕ) (start : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
      if o start < o 0 then some start else searchFrom o (start + 1) fuel

/-- Search the positive candidates `1, ..., b` in chronological order. -/
def search (o : ℕ → ℕ) (b : ℕ) : Option ℕ := searchFrom o 1 b

/-- A search result is in the searched interval, is a descent, and has no
skipped descent between `start` and the result. -/
theorem searchFrom_sound {o : ℕ → ℕ} {start fuel j : ℕ}
    (h : searchFrom o start fuel = some j) :
    start ≤ j ∧ j < start + fuel ∧ o j < o 0 ∧
      ∀ i, start ≤ i → i < j → ¬(o i < o 0) := by
  induction fuel generalizing start with
  | zero => simp [searchFrom] at h
  | succ fuel ih =>
      rw [searchFrom] at h
      by_cases hd : o start < o 0
      · rw [if_pos hd] at h
        cases h
        exact ⟨by omega, by omega, hd, by omega⟩
      · rw [if_neg hd] at h
        obtain ⟨hsj, hjf, hjdrop, hfirst⟩ := ih h
        refine ⟨by omega, by omega, hjdrop, ?_⟩
        intro i hi hij
        by_cases his : i = start
        · subst i
          exact hd
        · exact hfirst i (by omega) hij

/-- Any descent in the searched interval makes the search return a result. -/
theorem searchFrom_complete {o : ℕ → ℕ} {start fuel d : ℕ}
    (hsd : start ≤ d) (hdf : d < start + fuel) (hd : o d < o 0) :
    ∃ j, searchFrom o start fuel = some j := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
      by_cases hstart : o start < o 0
      · refine ⟨start, ?_⟩
        rw [searchFrom, if_pos hstart]
      · have hne : d ≠ start := by
          intro hdeq
          subst d
          exact hstart hd
        have hsd' : start + 1 ≤ d := by omega
        have hdf' : d < start + 1 + fuel := by omega
        obtain ⟨j, hj⟩ := ih (start := start + 1) hsd' hdf'
        refine ⟨j, ?_⟩
        rw [searchFrom, if_neg hstart]
        exact hj

/-- Soundness and firstness for the positive bounded search. -/
theorem search_sound {o : ℕ → ℕ} {b j : ℕ}
    (h : search o b = some j) : j ≤ b ∧ IsFirstDescent o j := by
  obtain ⟨h1j, hjb, hjdrop, hfirst⟩ := searchFrom_sound h
  have hjle : j ≤ b := by omega
  refine ⟨hjle, h1j, hjdrop, ?_⟩
  intro i hi hij
  exact hfirst i hi hij

/-- Completeness for the positive bounded search. -/
theorem search_complete {o : ℕ → ℕ} {b d : ℕ}
    (hd : 1 ≤ d) (hdb : d ≤ b) (hdrop : o d < o 0) :
    ∃ j, search o b = some j := by
  exact searchFrom_complete (o := o) (start := 1) (fuel := b) (d := d)
    hd (by omega) hdrop

/-- Exact existence characterization for the bounded search. -/
theorem search_exists_some_iff (o : ℕ → ℕ) (b : ℕ) :
    (∃ j, search o b = some j) ↔ ∃ d, 1 ≤ d ∧ d ≤ b ∧ o d < o 0 := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨hjb, hfirst⟩ := search_sound hj
    exact ⟨j, hfirst.1, hjb, hfirst.2.1⟩
  · rintro ⟨d, hd, hdb, hdrop⟩
    exact search_complete hd hdb hdrop

/-- The search returns `none` exactly when no searched candidate descends. -/
theorem search_eq_none_iff (o : ℕ → ℕ) (b : ℕ) :
    search o b = none ↔ ∀ d, 1 ≤ d → d ≤ b → ¬(o d < o 0) := by
  constructor
  · intro hs d hd hdb hdrop
    obtain ⟨j, hj⟩ := search_complete (o := o) (b := b) (d := d) hd hdb hdrop
    rw [hs] at hj
    contradiction
  · intro hno
    cases hs : search o b with
    | none => rfl
    | some j =>
        obtain ⟨hjb, hfirst⟩ := search_sound hs
        have hn := hno j hfirst.1 hjb
        exact (hn hfirst.2.1).elim

/-- A bounded result agrees with the global first descent, if one is supplied. -/
theorem search_some_eq_of_isFirstDescent {o : ℕ → ℕ} {b j k : ℕ}
    (hj : search o b = some j) (hk : IsFirstDescent o k) : j = k := by
  obtain ⟨_hjb, hfirst⟩ := search_sound hj
  exact isFirstDescent_unique hfirst hk

end CollatzNonDescentRigidity.FirstDescent
