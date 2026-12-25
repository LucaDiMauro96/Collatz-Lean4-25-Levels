/-! Direction D integration: positional double-zero algebra only.
    Leading-zero barriers are distinguished from internal-zero persistence. -/
/-- Bits `p` and `p + 1` of `n` are both zero (including leading zero bits). -/
def hasDoubleZeroAt (n p : Nat) : Prop :=
  (n / 2 ^ p) % 4 = 0

/-- A zero residue modulo four is exactly two zero low bits. -/
theorem mod_four_eq_zero_iff (x : Nat) :
    x % 4 = 0 ↔ x % 2 = 0 ∧ (x / 2) % 2 = 0 := by
  omega

/-- The definition agrees with the two corresponding `Nat.testBit` values. -/
theorem hasDoubleZeroAt_iff_testBit (n p : Nat) :
    hasDoubleZeroAt n p ↔
      n.testBit p = false ∧ n.testBit (p + 1) = false := by
  rw [hasDoubleZeroAt, mod_four_eq_zero_iff]
  simp only [Nat.mod_two_eq_zero_iff_testBit_zero, Nat.testBit_div_two,
    Nat.testBit_div_two_pow, Nat.zero_add, Nat.add_zero, Nat.add_comm]

/-- Halving shifts a barrier at `p + 1` to position `p`, and conversely. -/
theorem hasDoubleZeroAt_div_two (n p : Nat) :
    hasDoubleZeroAt (n / 2) p ↔ hasDoubleZeroAt n (p + 1) := by
  simp [hasDoubleZeroAt, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

/-- The requested shift implication, with its redundant parity hypothesis. -/
theorem hasDoubleZeroAt_shift_of_even {n p : Nat} (_hEven : Even n)
    (h : hasDoubleZeroAt n (p + 1)) : hasDoubleZeroAt (n / 2) p :=
  (hasDoubleZeroAt_div_two n p).2 h

/-- Dividing by `2 ^ q` shifts every barrier down by `q` positions. -/
theorem hasDoubleZeroAt_div_pow (n p q : Nat) :
    hasDoubleZeroAt (n / 2 ^ q) p ↔ hasDoubleZeroAt n (p + q) := by
  simp [hasDoubleZeroAt, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm]

/-- Appending `q` zero low bits lifts a barrier from `p` to `p + q`. -/
theorem hasDoubleZeroAt_mul_two_pow (n p q : Nat) :
    hasDoubleZeroAt (2 ^ q * n) (p + q) ↔ hasDoubleZeroAt n p := by
  unfold hasDoubleZeroAt
  rw [pow_add, Nat.mul_comm (2 ^ q) n,
    Nat.mul_div_mul_right n (2 ^ p) (Nat.two_pow_pos q)]

/-- Power-of-two lifting preserves every existing barrier. -/
theorem hasDoubleZeroAt_mul_two_pow_of_barrier {n p q : Nat}
    (h : hasDoubleZeroAt n p) : hasDoubleZeroAt (2 ^ q * n) (p + q) :=
  (hasDoubleZeroAt_mul_two_pow n p q).2 h

/-- Two adjacent low barriers are equivalent to divisibility by eight. -/
theorem mod_eight_eq_zero_iff (n : Nat) :
    n % 8 = 0 ↔ hasDoubleZeroAt n 0 ∧ hasDoubleZeroAt n 1 := by
  simp only [hasDoubleZeroAt, pow_zero, Nat.div_one, pow_one]
  omega

/-- If `n % 8 = 0`, there are double-zero barriers at positions zero and one. -/
theorem barriers_zero_one_of_mod_eight {n : Nat} (h : n % 8 = 0) :
    hasDoubleZeroAt n 0 ∧ hasDoubleZeroAt n 1 :=
  (mod_eight_eq_zero_iff n).1 h

/-- A sufficiently large power-of-two divisor creates a barrier. -/
theorem hasDoubleZeroAt_of_pow_succ_succ_dvd {n p : Nat}
    (h : 2 ^ (p + 2) ∣ n) : hasDoubleZeroAt n p := by
  rcases h with ⟨k, rfl⟩
  unfold hasDoubleZeroAt
  rw [pow_add, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos p)]
  simp

/-- Beyond the most significant bit, the barrier predicate holds vacuously. -/
theorem hasDoubleZeroAt_of_lt {n p : Nat} (h : n < 2 ^ p) :
    hasDoubleZeroAt n p := by
  simp [hasDoubleZeroAt, Nat.div_eq_of_lt h]

/-- A barrier at position zero implies evenness, but is stronger than it. -/
theorem even_of_hasDoubleZeroAt_zero {n : Nat}
    (h : hasDoubleZeroAt n 0) : Even n := by
  have hmod : n % 4 = 0 := by
    simpa [hasDoubleZeroAt] using h
  exact ⟨n / 2, by omega⟩

/-- Evenness alone does not imply a double-zero barrier at position zero. -/
theorem even_alone_insufficient : Even 2 ∧ ¬hasDoubleZeroAt 2 0 := by
  norm_num [Nat.even_iff, hasDoubleZeroAt]

/-- The parity hypothesis in the shift implication is not necessary. -/
theorem shift_does_not_require_even :
    ∃ n : Nat, ¬Even n ∧ hasDoubleZeroAt n 1 ∧ hasDoubleZeroAt (n / 2) 0 := by
  refine ⟨9, ?_, ?_, ?_⟩ <;> norm_num [Nat.even_iff, hasDoubleZeroAt]

/-- A barrier need not persist at the same position after halving. -/
theorem same_position_halving_persistence_refuted :
    ¬∀ n p : Nat, hasDoubleZeroAt n p → hasDoubleZeroAt (n / 2) p := by
  intro h
  have hfalse := h 4 0 (by norm_num [hasDoubleZeroAt])
  norm_num [hasDoubleZeroAt] at hfalse

/-- Having a barrier at `p` does not imply one at `p + 1`. -/
theorem barrier_position_monotonicity_refuted :
    ¬∀ n p : Nat, hasDoubleZeroAt n p → hasDoubleZeroAt n (p + 1) := by
  intro h
  have hfalse := h 4 0 (by norm_num [hasDoubleZeroAt])
  norm_num [hasDoubleZeroAt] at hfalse

/-- The one-way divisibility theorem cannot be upgraded to an equivalence. -/
theorem divisibility_characterization_refuted :
    ¬∀ n p : Nat, hasDoubleZeroAt n p ↔ 2 ^ (p + 2) ∣ n := by
  intro h
  have hfalse := (h 1 1).1 (by norm_num [hasDoubleZeroAt])
  norm_num at hfalse

#print axioms CollatzBarrierDynamics.mod_four_eq_zero_iff
#print axioms CollatzBarrierDynamics.hasDoubleZeroAt_iff_testBit
#print axioms CollatzBarrierDynamics.hasDoubleZeroAt_div_two
#print axioms CollatzBarrierDynamics.hasDoubleZeroAt_shift_of_even
#print axioms CollatzBarrierDynamics.hasDoubleZeroAt_div_pow
#print axioms CollatzBarrierDynamics.hasDoubleZeroAt_mul_two_pow
#print axioms CollatzBarrierDynamics.hasDoubleZeroAt_mul_two_pow_of_barrier
#print axioms CollatzBarrierDynamics.mod_eight_eq_zero_iff
#print axioms CollatzBarrierDynamics.barriers_zero_one_of_mod_eight
#print axioms CollatzBarrierDynamics.hasDoubleZeroAt_of_pow_succ_succ_dvd
#print axioms CollatzBarrierDynamics.hasDoubleZeroAt_of_lt
#print axioms CollatzBarrierDynamics.even_of_hasDoubleZeroAt_zero
#print axioms CollatzBarrierDynamics.even_alone_insufficient
#print axioms CollatzBarrierDynamics.shift_does_not_require_even
#print axioms CollatzBarrierDynamics.same_position_halving_persistence_refuted
#print axioms CollatzBarrierDynamics.barrier_position_monotonicity_refuted
#print axioms CollatzBarrierDynamics.divisibility_characterization_refuted
