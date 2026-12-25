/-! Adversarial API edge cases and local regularized certificates.
Integrated selectively from m6's independently compiled direction-F module. -/

namespace CollatzIslandCompensation

/-- Bits `p` and `p+1` are zero; this also sees implicit leading zeros. -/
def hasDoubleZeroAt (n p : ℕ) : Prop := (n / 2 ^ p) % 4 = 0

/-- The internal-double-zero predicate requested in the structural claim. -/
def HasInternalDoubleZero (n : ℕ) : Prop :=
  ∃ p < Nat.size n, (n / 2 ^ p) % 4 = 0

/-- Exact arithmetic characterization of the positional double-zero predicate. -/
theorem hasDoubleZeroAt_iff_testBit (n p : ℕ) :
    hasDoubleZeroAt n p ↔
      n.testBit p = false ∧ n.testBit (p + 1) = false := by
  have modFour (x : ℕ) : x % 4 = 0 ↔ x % 2 = 0 ∧ (x / 2) % 2 = 0 := by omega
  rw [hasDoubleZeroAt, modFour]
  simp only [Nat.mod_two_eq_zero_iff_testBit_zero, Nat.testBit_div_two,
    Nat.testBit_div_two_pow, Nat.zero_add, Nat.add_zero, Nat.add_comm]

/-- At zero, leading double zeros exist at every position but internal ones do not. -/
theorem zero_leading_zero_edge :
    Nat.size 0 = 0 ∧ Nat.popCount 0 = 0 ∧ zeroBits 0 = 0 ∧ bitIslands 0 = 0 ∧
      hasDoubleZeroAt 0 0 ∧ ¬ HasInternalDoubleZero 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num [hasDoubleZeroAt], ?_⟩
  rintro ⟨p, hp, _⟩
  simp at hp

/-- At one, position one is a leading double zero, outside the internal range. -/
theorem one_leading_zero_edge :
    Nat.size 1 = 1 ∧ Nat.popCount 1 = 1 ∧ zeroBits 1 = 0 ∧ bitIslands 1 = 1 ∧
      hasDoubleZeroAt 1 1 ∧ ¬ HasInternalDoubleZero 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by norm_num [hasDoubleZeroAt], ?_⟩
  rintro ⟨p, hp, hz⟩
  have hp0 : p = 0 := by simpa using hp
  subst p
  norm_num at hz

/-- Powers of two and alternating words exercise both parity cases. -/
theorem powers_and_alternating_edge_values :
    (Nat.size 2 = 2 ∧ Nat.popCount 2 = 1 ∧ zeroBits 2 = 1 ∧ bitIslands 2 = 2) ∧
    (Nat.size 4 = 3 ∧ Nat.popCount 4 = 1 ∧ zeroBits 4 = 2 ∧ bitIslands 4 = 2) ∧
    (Nat.size 5 = 3 ∧ Nat.popCount 5 = 2 ∧ zeroBits 5 = 1 ∧ bitIslands 5 = 3) ∧
    (Nat.size 10 = 4 ∧ Nat.popCount 10 = 2 ∧ zeroBits 10 = 2 ∧ bitIslands 10 = 4) := by
  decide

/-- The requested `+2` zero-bit bound cannot be strengthened to zero overhead. -/
theorem bitIslands_le_two_zeroBits_refuted :
    ¬ ∀ n : ℕ, bitIslands n ≤ 2 * zeroBits n := by
  intro h
  exact (by decide : ¬ bitIslands 1 ≤ 2 * zeroBits 1) (h 1)

/-- Internal double zeros do not require the requested strict excess hypothesis. -/
theorem internal_double_zero_without_strict_excess :
    HasInternalDoubleZero 4 ∧ zeroBits 4 = bitIslands 4 ∧
      ¬ zeroBits 4 ≥ bitIslands 4 + 1 := by
  refine ⟨?_, by decide, by decide⟩
  exact ⟨0, by decide, by decide⟩

/-- The converse of the proposed pigeonhole implication is false at nine. -/
theorem internal_double_zero_does_not_imply_zero_dominance :
    HasInternalDoubleZero 9 ∧ zeroBits 9 = 2 ∧ bitIslands 9 = 3 := by
  refine ⟨?_, by decide, by decide⟩
  exact ⟨1, by decide, by decide⟩

/-- The coordinator's `n=31,k=61` regularized witness is independently confirmed. -/
theorem regularized_31_61_witness :
    regPotential 3 31 = 26 ∧ acceleratedOrbit 31 61 = 20 ∧
      Nat.size 20 = 5 ∧ Nat.popCount 20 = 2 ∧ bitIslands 20 = 4 ∧
      regPotential 3 20 = 23 := by
  decide

/-- Dropping the nonzero-quotient premise makes the exact even recurrence false. -/
theorem unguarded_regularized_even_recurrence_refuted :
    ¬ ∀ w n : ℕ, Even n →
      regPotential w (n / 2) + w + (n / 2) % 2 = regPotential w n := by
  intro h
  have hfail := h 3 0 (by decide)
  norm_num [regPotential, bitIslands, Nat.popCount] at hfail

/-- The even-step drop is not generally `w-1`: at two it is exactly `w+1`. -/
theorem regularized_w_sub_one_equality_refuted :
    ¬ ∀ w : ℕ, 3 ≤ w →
      regPotential w (acceleratedStep 2) + (w - 1) = regPotential w 2 := by
  intro h
  have hfail := h 3 (by decide)
  exact (by decide : ¬ regPotential 3 (acceleratedStep 2) + (3 - 1) =
    regPotential 3 2) hfail

/-- A one-step global regularized drop assertion is already false at thirty-five. -/
theorem one_step_regularized_global_drift_refuted :
    ¬ ∀ n : ℕ, 3 ≤ n →
      regPotential 3 (acceleratedStep n) + 2 ≤ regPotential 3 n := by
  intro h
  have hfail := h 35 (by decide)
  exact (by decide : ¬ regPotential 3 (acceleratedStep 35) + 2 ≤
    regPotential 3 35) hfail


end CollatzIslandCompensation
