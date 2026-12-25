namespace CollatzContradictionClosure

theorem reachesOne_iff_exists (n : ℕ) :
    ReachesOne n ↔ ∃ k : ℕ, acceleratedOrbit n k = 1 := Iff.rfl

theorem neverReachesOne_iff_forall_orbit_ne_one (n : ℕ) :
    NeverReachesOne n ↔ ∀ k : ℕ, acceleratedOrbit n k ≠ 1 := by
  constructor
  · intro h k hk
    exact h ⟨k, hk⟩
  · intro h hr
    obtain ⟨k, hk⟩ := hr
    exact h k hk

theorem neverReachesOne_zero : NeverReachesOne 0 := by
  rw [neverReachesOne_iff_forall_orbit_ne_one]
  intro k
  rw [acceleratedOrbit_zero_start]
  norm_num

theorem reachesOne_of_orbit_eq_one {n k : ℕ}
    (h : acceleratedOrbit n k = 1) : ReachesOne n := ⟨k, h⟩

/-- If a tail reaches one, then so does the original orbit. -/
theorem reachesOne_of_tail {n k : ℕ}
    (h : ReachesOne (acceleratedOrbit n k)) : ReachesOne n := by
  obtain ⟨j, hj⟩ := h
  exact ⟨k + j, (acceleratedOrbit_add n k j).trans hj⟩

/-- A tail of a nonreaching orbit is nonreaching. -/
theorem neverReachesOne_tail {n : ℕ} (h : NeverReachesOne n) (k : ℕ) :
    NeverReachesOne (acceleratedOrbit n k) := by
  intro htail
  exact h (reachesOne_of_tail htail)

theorem neverReachesOne_of_orbit_eq {n k m : ℕ}
    (h : NeverReachesOne n) (hm : acceleratedOrbit n k = m) :
    NeverReachesOne m := by
  subst m
  exact neverReachesOne_tail h k

theorem reachesOne_one : ReachesOne 1 := ⟨0, acceleratedOrbit_zero 1⟩

theorem reachesOne_two : ReachesOne 2 := ⟨1, acceleratedOrbit_two_one⟩

/-- Reaching one is preserved by one forward accelerated step.  The time-zero
case uses the genuine cycle `1 ↦ 2 ↦ 1`. -/
theorem reachesOne_step {n : ℕ} (h : ReachesOne n) :
    ReachesOne (acceleratedStep n) := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero =>
      have hn : n = 1 := by simpa using hj
      subst n
      simpa only [acceleratedStep_one] using reachesOne_two
  | succ j =>
      refine ⟨j, ?_⟩
      rw [← acceleratedOrbit_succ_apply]
      exact hj

/-- Reaching one is preserved by every forward tail. -/
theorem reachesOne_orbit {n : ℕ} (h : ReachesOne n) (k : ℕ) :
    ReachesOne (acceleratedOrbit n k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact reachesOne_step ih

/-- Reaching one is invariant under taking any finite tail. -/
theorem reachesOne_tail_iff (n k : ℕ) :
    ReachesOne (acceleratedOrbit n k) ↔ ReachesOne n := by
  constructor
  · exact reachesOne_of_tail
  · intro h
    exact reachesOne_orbit h k

/-- Nonreaching is invariant under taking any finite tail. -/
theorem neverReachesOne_tail_iff (n k : ℕ) :
    NeverReachesOne (acceleratedOrbit n k) ↔ NeverReachesOne n := by
  unfold NeverReachesOne
  exact not_congr (reachesOne_tail_iff n k)

theorem reachesOne_of_orbit_eq_two {n k : ℕ}
    (h : acceleratedOrbit n k = 2) : ReachesOne n := by
  refine ⟨k + 1, ?_⟩
  rw [acceleratedOrbit_succ, h, acceleratedStep_two]

theorem reachesOne_of_orbit_eq_one_or_two {n k : ℕ}
    (h : acceleratedOrbit n k = 1 ∨ acceleratedOrbit n k = 2) : ReachesOne n := by
  cases h with
  | inl h1 => exact reachesOne_of_orbit_eq_one h1
  | inr h2 => exact reachesOne_of_orbit_eq_two h2

/-- A positive orbit value below three is one or two, and hence reaches one. -/
theorem reachesOne_of_orbit_lt_three {n k : ℕ} (hn : 0 < n)
    (h : acceleratedOrbit n k < 3) : ReachesOne n := by
  have hkpos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
  have hk12 : acceleratedOrbit n k = 1 ∨ acceleratedOrbit n k = 2 := by omega
  exact reachesOne_of_orbit_eq_one_or_two hk12

/-- For an initial value at least three, reaching one supplies a drop at a
strictly positive time. -/
theorem exists_pos_orbit_lt_of_reachesOne {n : ℕ} (hn : 3 ≤ n)
    (h : ReachesOne n) : ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n := by
  obtain ⟨k, hk⟩ := h
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, by omega⟩

/-- Positive-time non-drop rules out reaching one for an initial value at least
three.  The converse is not asserted: a nonreaching orbit may enter another
nontrivial cycle after dropping below its initial value. -/
theorem neverReachesOne_of_forall_le_orbit {n : ℕ} (hn : 3 ≤ n)
    (hnd : ∀ k : ℕ, 1 ≤ k → n ≤ acceleratedOrbit n k) : NeverReachesOne n := by
  intro hr
  obtain ⟨k, hk, hdrop⟩ := exists_pos_orbit_lt_of_reachesOne hn hr
  have hle := hnd k hk
  omega

end CollatzContradictionClosure
