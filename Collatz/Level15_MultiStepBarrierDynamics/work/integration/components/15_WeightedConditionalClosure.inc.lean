/-! ## Exact Level-12-style weighted drift interface

This is separate from `BarrierPotentialDriftHypothesis`.  No global implication
between the two drift predicates is asserted. -/

/-- Level 12's additive binary-size/popcount potential. -/
def bitPotential (α β n : Nat) : Nat := α * Nat.size n + β * Nat.popCount n

/-- The exact local shape of Level 12's weighted drift hypothesis. -/
def BitPotentialDriftHypothesis : Prop :=
  ∃ α β c : Nat, 1 ≤ α ∧ 1 ≤ β ∧ 1 ≤ c ∧ ∀ n : Nat, 3 ≤ n → ∃ k : Nat,
    1 ≤ k ∧ k ≤ c * Nat.size n ∧
      bitPotential α β (acceleratedOrbit n k) < bitPotential α β n

/-- A barrier-potential witness cannot in general be reused at the same time
for the weighted predicate: at `27`, time three, every weighting with `β ≥ 1`
increases although the barrier potential decreases. -/
theorem barrier_drop_same_time_weighted_counterexample :
    barrierPotential (acceleratedOrbit 27 3) < barrierPotential 27 ∧
      ∀ α β : Nat, 1 ≤ β →
        ¬ bitPotential α β (acceleratedOrbit 27 3) < bitPotential α β 27 := by
  constructor
  · decide
  · intro α β hβ
    have horbit : acceleratedOrbit 27 3 = 31 := by decide
    have hsize27 : Nat.size 27 = 5 := by decide
    have hsize31 : Nat.size 31 = 5 := by decide
    have hpc27 : Nat.popCount 27 = 4 := by decide
    have hpc31 : Nat.popCount 31 = 5 := by decide
    unfold bitPotential
    rw [horbit, hsize27, hsize31, hpc27, hpc31]
    omega

/-- The exact weighted drift hypothesis gives accelerated convergence.  The
induction is on the weighted potential, not on the input value. -/
theorem acceleratedCollatzConjecture_of_bitPotentialDrift
    (h : BitPotentialDriftHypothesis) : AcceleratedCollatzConjecture := by
  obtain ⟨α, β, c, _hα, _hβ, _hc, hdrift⟩ := h
  intro n hn
  induction hp : bitPotential α β n using Nat.strong_induction_on generalizing n with
  | h p ih =>
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      by_cases hn2 : n = 2
      · subst n
        exact ⟨1, acceleratedStep_two⟩
      obtain ⟨k, _hkpos, _hkbound, hdrop⟩ := hdrift n (by omega)
      let x := acceleratedOrbit n k
      have hxpos : 0 < x := acceleratedOrbit_pos (by omega) k
      have hxdrop : bitPotential α β x < p := by
        rw [← hp]
        exact hdrop
      by_cases hx1 : x = 1
      · exact ⟨k, hx1⟩
      by_cases hx2 : x = 2
      · refine ⟨k + 1, ?_⟩
        rw [acceleratedOrbit_succ]
        change acceleratedStep x = 1
        rw [hx2, acceleratedStep_two]
      obtain ⟨j, hj⟩ := ih (bitPotential α β x) hxdrop x (by omega) rfl
      refine ⟨k + j, ?_⟩
      rw [acceleratedOrbit_add]
      exact hj

/-- Standard convergence from the exact weighted drift interface. -/
theorem standardCollatzConjecture_of_bitPotentialDrift
    (h : BitPotentialDriftHypothesis) : StandardCollatzConjecture :=
  standardCollatzConjecture_of_acceleratedCollatz
    (acceleratedCollatzConjecture_of_bitPotentialDrift h)

/-- Both convergence statements from the exact weighted drift interface. -/
theorem collatzConjectures_of_bitPotentialDrift
    (h : BitPotentialDriftHypothesis) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture :=
  ⟨acceleratedCollatzConjecture_of_bitPotentialDrift h,
    standardCollatzConjecture_of_bitPotentialDrift h⟩

#print axioms CollatzBarrierDynamics.barrier_drop_same_time_weighted_counterexample
#print axioms CollatzBarrierDynamics.acceleratedCollatzConjecture_of_bitPotentialDrift
#print axioms CollatzBarrierDynamics.standardCollatzConjecture_of_bitPotentialDrift
#print axioms CollatzBarrierDynamics.collatzConjectures_of_bitPotentialDrift
