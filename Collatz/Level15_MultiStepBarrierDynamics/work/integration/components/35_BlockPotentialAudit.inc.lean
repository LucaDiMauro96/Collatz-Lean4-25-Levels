/-! ## Block-potential correction and adversarial premises -/

/-- The one-step potential formula needs a nonzero quotient: zero is a
counterexample when that premise is dropped. -/
theorem unguarded_even_potential_formula_refuted :
    ¬ ∀ n : Nat, Even n →
      barrierPotential (n / 2) + 1 + (n / 2) % 2 = barrierPotential n := by
  intro h
  exact (by decide : barrierPotential (0 / 2) + 1 + (0 / 2) % 2 ≠
    barrierPotential 0) (h 0 (by decide))

/-- The literal unadjusted block-potential request. -/
def RequestedBlockPotentialDrop : Prop :=
  ∀ r m e : Nat, 1 ≤ r → Odd m → 1 ≤ e →
    2 ^ e ∣ (3 ^ r * m - 1) →
      barrierPotential ((3 ^ r * m - 1) / 2 ^ e) + e =
        barrierPotential (3 ^ r * m - 1)

/-- The block form of the unadjusted law fails at `r=m=e=1`. -/
theorem requestedBlockPotentialDrop_refuted : ¬ RequestedBlockPotentialDrop := by
  intro h
  exact (by decide : barrierPotential ((3 ^ 1 * 1 - 1) / 2 ^ 1) + 1 ≠
    barrierPotential (3 ^ 1 * 1 - 1)) (h 1 1 1 (by decide) (by decide)
      (by decide) (by decide))

/-- At that minimal block the orbit formula is correct; only the unadjusted
potential assertion fails. -/
theorem minimal_block_orbit_and_potential_values :
    acceleratedOrbit (2 ^ 1 * 1 - 1) 1 = 3 ^ 1 * 1 - 1 ∧
      acceleratedOrbit (2 ^ 1 * 1 - 1) (1 + 1) = 1 ∧
      barrierPotential 1 + 1 + 1 = barrierPotential 2 := by
  decide

/-- Correct block potential balance: the final quotient's low bit is mandatory. -/
theorem block_potential_corrected {r m e : Nat}
    (hr : 1 ≤ r) (hm : Odd m) (he : 1 ≤ e)
    (hdvd : 2 ^ e ∣ (3 ^ r * m - 1)) :
    barrierPotential ((3 ^ r * m - 1) / 2 ^ e) + e +
        ((3 ^ r * m - 1) / 2 ^ e) % 2 = barrierPotential (3 ^ r * m - 1) := by
  apply barrierPotential_div_two_pow he hdvd
  have hrpow : 3 ≤ 3 ^ r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [pow_succ]
    have hk : 1 ≤ 3 ^ k := pow_pos (by decide : 0 < 3) _
    nlinarith
  have hmone : 1 ≤ m := hm.pos
  have hprod : 3 ≤ 3 ^ r * m := by
    calc
      3 = 3 * 1 := by simp
      _ ≤ 3 ^ r * m := Nat.mul_le_mul hrpow hmone
  have hpos : 0 < 3 ^ r * m - 1 := by omega
  have hle : 2 ^ e ≤ 3 ^ r * m - 1 := Nat.le_of_dvd hpos hdvd
  exact Nat.ne_of_gt (Nat.div_pos hle (Nat.two_pow_pos e))

#print axioms CollatzBarrierDynamics.unguarded_even_potential_formula_refuted
#print axioms CollatzBarrierDynamics.requestedBlockPotentialDrop_refuted
#print axioms CollatzBarrierDynamics.minimal_block_orbit_and_potential_values
#print axioms CollatzBarrierDynamics.block_potential_corrected
