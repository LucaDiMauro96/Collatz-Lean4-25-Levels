import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 10000

/-!
# Multi-step barrier dynamics: checked core and literal-goal audit

This module is deliberately standalone: its only import is `Mathlib`.  It does
not assert Collatz convergence, uniform drift, or a global bounded-drop
hypothesis.  The predicates below name the literal requests that are refuted;
they are assumptions used in negated statements, not new axioms.
-/

namespace Nat

/-- Number of one-bits in the canonical little-endian bit list. -/
def popCount (n : ℕ) : ℕ := n.bits.count true

end Nat

namespace CollatzBarrierDynamics

/-- The XOR transition count. -/
def bitIslands (n : ℕ) : ℕ := Nat.popCount (n ^^^ (n >>> 1))

/-- The exact potential used in this audit. -/
def barrierPotential (n : ℕ) : ℕ :=
  Nat.size n + Nat.popCount n + bitIslands n

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with the starting value at index zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The requested universal even-step island invariance. -/
def RequestedEvenIslandInvariance : Prop :=
  ∀ n : ℕ, Even n → bitIslands (acceleratedStep n) = bitIslands n

/-- The requested universal positive even-step potential drop of exactly one. -/
def RequestedEvenPotentialDropOne : Prop :=
  ∀ n : ℕ, 3 ≤ n → Even n →
    barrierPotential n = barrierPotential (acceleratedStep n) + 1

/-- The requested `+2` odd-run formula, including the edge case `m = 1`. -/
def RequestedOddRunPlusTwo : Prop :=
  ∀ r m : ℕ, 1 ≤ r → Odd m →
    bitIslands (2 ^ r * m - 1) = bitIslands (m - 1) + 2

/-- The requested finite `c = 12` statement on `3 ≤ n < 65536`. -/
def RequestedC12 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < 65536 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 * Nat.size n ∧
      barrierPotential (acceleratedOrbit n k) < barrierPotential n

/-- The small even counterexample, including the actual drop of two. -/
theorem even_counterexample_at_two :
    Even 2 ∧ bitIslands 2 = 2 ∧ bitIslands (acceleratedStep 2) = 1 ∧
      barrierPotential 2 = 5 ∧ barrierPotential (acceleratedStep 2) = 3 := by
  decide

/-- A positive-range counterexample, with the actual drop again equal to two. -/
theorem even_counterexample_at_six :
    3 ≤ 6 ∧ Even 6 ∧ bitIslands 6 = 2 ∧
      bitIslands (acceleratedStep 6) = 1 ∧ barrierPotential 6 = 7 ∧
      barrierPotential (acceleratedStep 6) = 5 := by
  decide

/-- The literal universal even-step island invariance is false. -/
theorem requestedEvenIslandInvariance_refuted :
    ¬ RequestedEvenIslandInvariance := by
  intro h
  have htwo := h 2 (by decide)
  have hfalse : bitIslands (acceleratedStep 2) ≠ bitIslands 2 := by decide
  exact hfalse htwo

/-- The literal universal positive even-step drop-one law is false. -/
theorem requestedEvenPotentialDropOne_refuted :
    ¬ RequestedEvenPotentialDropOne := by
  intro h
  have hsix := h 6 (by decide) (by decide)
  have hfalse : barrierPotential 6 ≠ barrierPotential (acceleratedStep 6) + 1 := by
    decide
  exact hfalse hsix

/-- Already `(r,m) = (1,1)` refutes the requested odd-run `+2` law. -/
theorem requestedOddRunPlusTwo_refuted : ¬ RequestedOddRunPlusTwo := by
  intro h
  have hone := h 1 1 (by decide) (by decide)
  have hfalse : bitIslands (2 ^ 1 * 1 - 1) ≠ bitIslands (1 - 1) + 2 := by decide
  exact hfalse hone

/-- There is no strict potential drop for start `31` at times `1,…,61`. -/
theorem no_drop_31_through_61 :
    ¬ ∃ k ∈ Finset.Icc 1 61,
      barrierPotential (acceleratedOrbit 31 k) < barrierPotential 31 := by
  decide

/-- The earliest drop for start `31` is exactly time `62`, at value `10`. -/
theorem earliest_drop_31 :
    Nat.size 31 = 5 ∧ barrierPotential 31 = 11 ∧
      acceleratedOrbit 31 62 = 10 ∧ barrierPotential 10 = 10 ∧
      barrierPotential (acceleratedOrbit 31 62) < barrierPotential 31 := by
  decide

/-- The literal finite `c = 12` request is false at `n = 31`. -/
theorem requestedC12_refuted : ¬ RequestedC12 := by
  intro h
  obtain ⟨k, hkpos, hkbound, hkdrop⟩ := h 31 (by decide) (by decide)
  apply no_drop_31_through_61
  refine ⟨k, Finset.mem_Icc.mpr ⟨hkpos, ?_⟩, hkdrop⟩
  have hsize : Nat.size 31 = 5 := by decide
  omega

/-- The three central literal requests cannot be packaged as a proved goal. -/
theorem literal_core_objective_refuted :
    ¬ (RequestedEvenIslandInvariance ∧ RequestedOddRunPlusTwo ∧ RequestedC12) := by
  rintro ⟨h_even, _, _⟩
  exact requestedEvenIslandInvariance_refuted h_even

-- @INTEGRATED_COMPONENTS@

end CollatzBarrierDynamics

#print axioms CollatzBarrierDynamics.even_counterexample_at_two
#print axioms CollatzBarrierDynamics.even_counterexample_at_six
#print axioms CollatzBarrierDynamics.requestedEvenIslandInvariance_refuted
#print axioms CollatzBarrierDynamics.requestedEvenPotentialDropOne_refuted
#print axioms CollatzBarrierDynamics.requestedOddRunPlusTwo_refuted
#print axioms CollatzBarrierDynamics.no_drop_31_through_61
#print axioms CollatzBarrierDynamics.earliest_drop_31
#print axioms CollatzBarrierDynamics.requestedC12_refuted
#print axioms CollatzBarrierDynamics.literal_core_objective_refuted
