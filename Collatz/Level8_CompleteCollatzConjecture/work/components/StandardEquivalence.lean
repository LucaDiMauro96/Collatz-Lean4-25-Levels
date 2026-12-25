import Mathlib

/-!
# Exact equivalence of standard and accelerated Collatz statements

An even accelerated step is one standard step.  An odd accelerated step is a
pair of standard steps.  For the converse, `StandardView` records whether a
standard trajectory is on an accelerated state or in the intermediate state
immediately after an odd standard step.  Positivity is used only in the final
statement domains, not to justify the orbit identities.
-/

namespace CollatzMaster

set_option warningAsError true

/-- The classical Collatz map, with no acceleration of odd steps. -/
def standardStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Terras accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Standard orbit, based at time zero. -/
def standardOrbit (n m : ℕ) : ℕ := standardStep^[m] n

/-- Accelerated orbit, based at time zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem standardOrbit_zero (n : ℕ) : standardOrbit n 0 = n := rfl

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem standardOrbit_succ (n m : ℕ) :
    standardOrbit n (m + 1) = standardStep (standardOrbit n m) := by
  exact Function.iterate_succ_apply' standardStep m n

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Every accelerated state occurs in the standard trajectory. -/
theorem exists_standard_orbit_eq_accelerated (n k : ℕ) :
    ∃ m : ℕ, standardOrbit n m = acceleratedOrbit n k := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases heven : acceleratedOrbit n k % 2 = 0
      · refine ⟨m + 1, ?_⟩
        rw [standardOrbit_succ, hm, acceleratedOrbit_succ]
        simp [standardStep, acceleratedStep, heven]
      · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
        have h3even : (3 * acceleratedOrbit n k + 1) % 2 = 0 := by omega
        refine ⟨m + 2, ?_⟩
        rw [show m + 2 = (m + 1) + 1 by omega]
        rw [standardOrbit_succ, standardOrbit_succ, hm, acceleratedOrbit_succ]
        simp [standardStep, acceleratedStep, hodd, h3even]

/-- A standard state is either an accelerated state or the intermediate state
just after an odd standard step.  The parity premise in the second branch is
essential: it makes the following standard step a halving. -/
def StandardView (n m k : ℕ) : Prop :=
  standardOrbit n m = acceleratedOrbit n k ∨
    (acceleratedOrbit n k % 2 = 1 ∧
      standardOrbit n m = 3 * acceleratedOrbit n k + 1)

/-- The two-state view holds at every standard time. -/
theorem exists_standardView (n m : ℕ) : ∃ k : ℕ, StandardView n m k := by
  induction m with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      rcases hk with hk | hk
      · by_cases heven : acceleratedOrbit n k % 2 = 0
        · refine ⟨k + 1, Or.inl ?_⟩
          rw [standardOrbit_succ, hk, acceleratedOrbit_succ]
          simp [standardStep, acceleratedStep, heven]
        · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
          refine ⟨k, Or.inr ⟨hodd, ?_⟩⟩
          rw [standardOrbit_succ, hk]
          simp [standardStep, hodd]
      · rcases hk with ⟨hodd, hk⟩
        refine ⟨k + 1, Or.inl ?_⟩
        have h3even : (3 * acceleratedOrbit n k + 1) % 2 = 0 := by omega
        rw [standardOrbit_succ, acceleratedOrbit_succ, hk]
        simp [standardStep, acceleratedStep, hodd, h3even]

/-- If a standard trajectory reaches one, the accelerated trajectory reaches
one too.  The intermediate branch is impossible by natural arithmetic. -/
theorem exists_accelerated_orbit_eq_one_of_standard {n m : ℕ}
    (hm : standardOrbit n m = 1) : ∃ k : ℕ, acceleratedOrbit n k = 1 := by
  obtain ⟨k, hk | hk⟩ := exists_standardView n m
  · exact ⟨k, hk.symm.trans hm⟩
  · rw [hk.2] at hm
    omega

/-- Canonical accelerated statement. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Canonical standard statement. -/
def StandardCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, standardStep^[m] n = 1

/-- Exact ZFC equivalence of the two formulations. -/
theorem acceleratedCollatz_iff_standardCollatz :
    AcceleratedCollatzConjecture ↔ StandardCollatzConjecture := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    obtain ⟨m, hm⟩ := exists_standard_orbit_eq_accelerated n k
    exact ⟨m, hm.trans hk⟩
  · intro h n hn
    obtain ⟨m, hm⟩ := h n hn
    exact exists_accelerated_orbit_eq_one_of_standard hm

/-- Off-by-one anchors: three takes seven standard steps and five accelerated
steps to reach one. -/
theorem orbit_three_anchor :
    standardOrbit 3 7 = 1 ∧ acceleratedOrbit 3 5 = 1 := by
  decide

/-- The trivial cycle takes three standard steps and two accelerated steps. -/
theorem orbit_one_two_anchor :
    standardOrbit 1 3 = 1 ∧ acceleratedOrbit 1 2 = 1 := by
  decide

end CollatzMaster

#print axioms CollatzMaster.exists_standard_orbit_eq_accelerated
#print axioms CollatzMaster.exists_standardView
#print axioms CollatzMaster.exists_accelerated_orbit_eq_one_of_standard
#print axioms CollatzMaster.acceleratedCollatz_iff_standardCollatz
#print axioms CollatzMaster.orbit_three_anchor
