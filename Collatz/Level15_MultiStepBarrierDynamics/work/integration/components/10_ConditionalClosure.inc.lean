/-! Integrated from member m1's conditionally proved closure component.
    The global bounded-drop proposition remains a premise throughout. -/
/-- The ordinary Collatz map. -/
def standardStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/-- The ordinary orbit, based at time zero. -/
def standardOrbit (n m : ℕ) : ℕ := standardStep^[m] n

/-- Finite accelerated convergence to the distinguished state `1`. -/
def AcceleratedConverges (n : ℕ) : Prop :=
  ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Finite standard convergence to `1`. -/
def StandardConverges (n : ℕ) : Prop :=
  ∃ m : ℕ, standardOrbit n m = 1

/-- Reachability in finitely many ordinary steps. -/
def StandardReaches (n m : ℕ) : Prop :=
  ∃ k : ℕ, standardOrbit n k = m

/-- The accelerated Collatz conjecture, stated only for positive inputs. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → AcceleratedConverges n

/-- The standard Collatz conjecture, stated only for positive inputs. -/
def StandardCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → StandardConverges n

/-- A global positive-time barrier-potential drop within `c * size n`
accelerated steps. This predicate is not asserted for any `c` here. -/
def BoundedBarrierPotentialDrop (c : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ,
    1 ≤ k ∧ k ≤ c * Nat.size n ∧
      barrierPotential (acceleratedOrbit n k) < barrierPotential n

/-- The barrier-potential drift interface. This is deliberately distinct from
Level 12's weighted `BitPotentialDriftHypothesis`. The existential includes the
global quantifier over all `n ≥ 3`; a finite-range audit cannot inhabit it. -/
def BarrierPotentialDriftHypothesis : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ BoundedBarrierPotentialDrop c

/-- Package an explicitly supplied global bounded-drop premise as the local
bit-potential drift interface. -/
theorem barrierPotentialDriftHypothesis_of_boundedBarrierPotentialDrop
    (c : ℕ) (hc : 1 ≤ c) (h : BoundedBarrierPotentialDrop c) :
    BarrierPotentialDriftHypothesis :=
  ⟨c, hc, h⟩

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

@[simp] theorem standardOrbit_zero (n : ℕ) : standardOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem acceleratedOrbit_add (n k l : ℕ) :
    acceleratedOrbit n (k + l) = acceleratedOrbit (acceleratedOrbit n k) l := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep l k n

theorem standardOrbit_add (n k l : ℕ) :
    standardOrbit n (k + l) = standardOrbit (standardOrbit n k) l := by
  simpa only [standardOrbit, Nat.add_comm] using
    Function.iterate_add_apply standardStep l k n

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Positivity is preserved by an accelerated step. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with heven
  · have hdvd : 2 ∣ n := by
      rcases heven with ⟨r, hr⟩
      exact ⟨r, by omega⟩
    exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (by decide)
  · exact Nat.div_pos (by omega) (by decide)

/-- Positivity is inherited by every accelerated iterate. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

theorem standardReaches_refl (n : ℕ) : StandardReaches n n := ⟨0, rfl⟩

theorem standardReaches_trans {a b c : ℕ}
    (hab : StandardReaches a b) (hbc : StandardReaches b c) :
    StandardReaches a c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  exact ⟨k + l, by rw [standardOrbit_add, hk, hl]⟩

/-- Every accelerated step is exactly one standard step in the even case and
exactly two standard steps in the odd case. -/
theorem standardReaches_acceleratedStep (n : ℕ) :
    StandardReaches n (acceleratedStep n) := by
  by_cases heven : Even n
  · exact ⟨1, by simp [standardOrbit, standardStep, acceleratedStep, heven]⟩
  · have hodd : n % 2 = 1 :=
      Nat.odd_iff.mp (Nat.not_even_iff_odd.mp heven)
    have heven' : Even (3 * n + 1) := Nat.even_iff.mpr (by omega)
    exact ⟨2, by
      simp [standardOrbit, Function.iterate_succ_apply, standardStep,
        acceleratedStep, heven, heven']⟩

/-- Every point of the accelerated orbit occurs at an exact standard-orbit
time. -/
theorem standardReaches_acceleratedOrbit (n : ℕ) (k : ℕ) :
    StandardReaches n (acceleratedOrbit n k) := by
  induction k with
  | zero => exact standardReaches_refl n
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact standardReaches_trans ih (standardReaches_acceleratedStep _)

/-- Accelerated convergence implies standard convergence by exact simulation. -/
theorem standardConverges_of_acceleratedConverges {n : ℕ}
    (h : AcceleratedConverges n) : StandardConverges n := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := standardReaches_acceleratedOrbit n k
  exact ⟨l, hl.trans hk⟩

/-- A global bounded drop of the natural-valued barrier potential gives
accelerated convergence. Well-founded induction is on the potential, not on `n`. -/
theorem acceleratedCollatzConjecture_of_boundedBarrierPotentialDrop
    (c : ℕ) (hdrift : BoundedBarrierPotentialDrop c) :
    AcceleratedCollatzConjecture := by
  suffices h : ∀ q n : ℕ, barrierPotential n = q → 1 ≤ n →
      AcceleratedConverges n by
    intro n hn
    exact h (barrierPotential n) n rfl hn
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
      intro n hpotential hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      by_cases hn2 : n = 2
      · subst n
        exact ⟨1, acceleratedStep_two⟩
      have hn3 : 3 ≤ n := by omega
      obtain ⟨k, _hk, _hkbound, hdecrease⟩ := hdrift n hn3
      have horbit_pos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
      obtain ⟨l, hl⟩ :=
        ih (barrierPotential (acceleratedOrbit n k)) (by omega)
          (acceleratedOrbit n k) rfl horbit_pos
      exact ⟨k + l, by rw [acceleratedOrbit_add, hl]⟩

/-- The drift predicate gives accelerated convergence. Its global premise is
consumed, never proved. -/
theorem acceleratedCollatzConjecture_of_barrierPotentialDrift
    (h : BarrierPotentialDriftHypothesis) : AcceleratedCollatzConjecture := by
  obtain ⟨c, _hc, hdrift⟩ := h
  exact acceleratedCollatzConjecture_of_boundedBarrierPotentialDrop c hdrift

/-- Accelerated convergence gives standard convergence for every positive
input. -/
theorem standardCollatzConjecture_of_acceleratedCollatz
    (h : AcceleratedCollatzConjecture) : StandardCollatzConjecture := by
  intro n hn
  exact standardConverges_of_acceleratedConverges (h n hn)

/-- Standard convergence from the explicitly assumed drift predicate. -/
theorem standardCollatzConjecture_of_barrierPotentialDrift
    (h : BarrierPotentialDriftHypothesis) : StandardCollatzConjecture :=
  standardCollatzConjecture_of_acceleratedCollatz
    (acceleratedCollatzConjecture_of_barrierPotentialDrift h)

/-- Both Collatz formulations follow from one explicitly supplied global
bounded-drop premise. -/
theorem collatzConjectures_of_boundedBarrierPotentialDrop
    (c : ℕ) (hc : 1 ≤ c) (h : BoundedBarrierPotentialDrop c) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture := by
  have hdrift : BarrierPotentialDriftHypothesis :=
    barrierPotentialDriftHypothesis_of_boundedBarrierPotentialDrop c hc h
  exact ⟨acceleratedCollatzConjecture_of_barrierPotentialDrift hdrift,
    standardCollatzConjecture_of_barrierPotentialDrift hdrift⟩

/-- Both Collatz formulations follow from the local drift interface. -/
theorem collatzConjectures_of_barrierPotentialDrift
    (h : BarrierPotentialDriftHypothesis) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture :=
  ⟨acceleratedCollatzConjecture_of_barrierPotentialDrift h,
    standardCollatzConjecture_of_barrierPotentialDrift h⟩

#print axioms CollatzBarrierDynamics.standardReaches_acceleratedOrbit
#print axioms CollatzBarrierDynamics.acceleratedCollatzConjecture_of_boundedBarrierPotentialDrop
#print axioms CollatzBarrierDynamics.acceleratedCollatzConjecture_of_barrierPotentialDrift
#print axioms CollatzBarrierDynamics.standardCollatzConjecture_of_barrierPotentialDrift
#print axioms CollatzBarrierDynamics.collatzConjectures_of_boundedBarrierPotentialDrop
#print axioms CollatzBarrierDynamics.collatzConjectures_of_barrierPotentialDrift
