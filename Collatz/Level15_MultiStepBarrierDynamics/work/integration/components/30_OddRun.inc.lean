/-! Direction B integration: odd-run collapse and exact size/popcount balance.
    Shared zero/bit recurrences come from 20_EvenStep.inc.lean. -/
@[simp] theorem barrierPotential_zero : barrierPotential 0 = 0 := rfl

@[simp] theorem popCount_two_mul_add_one (n : ℕ) :
    Nat.popCount (2 * n + 1) = Nat.popCount n + 1 := by
  simpa [Nat.add_comm] using popCount_bit true n

theorem bitIslands_two_mul_add_one (n : ℕ) :
    bitIslands (2 * n + 1) = (!n.bodd).toNat + bitIslands n := by
  simpa using bitIslands_bit true n

@[simp] theorem size_two_mul_add_one (n : ℕ) :
    Nat.size (2 * n + 1) = Nat.size n + 1 := by
  have h : Nat.bit true n ≠ 0 := by simp [Nat.bit]
  simpa [Nat.bit, Nat.add_comm] using Nat.size_bit h

/-- The successor odd-run expression is obtained by appending one low one-bit.
Positivity of `m` is exactly what makes the truncated subtraction identity valid. -/
theorem two_pow_succ_mul_sub_one (r m : ℕ) (hm : 0 < m) :
    2 ^ (r + 1) * m - 1 = 2 * (2 ^ r * m - 1) + 1 := by
  have hpos : 0 < 2 ^ r * m := Nat.mul_pos (Nat.two_pow_pos r) hm
  rw [pow_succ]
  have hrew : 2 ^ r * 2 * m = 2 * (2 ^ r * m) := by ring
  rw [hrew]
  omega

/-- Exact popcount of a number with `r` low one-bits below the bits of `m-1`. -/
theorem popCount_two_pow_mul_sub_one (r m : ℕ) (hm : 0 < m) :
    Nat.popCount (2 ^ r * m - 1) = Nat.popCount (m - 1) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [two_pow_succ_mul_sub_one r m hm, popCount_two_mul_add_one, ih]
      omega

/-- Exact bit length of the same odd-run expression. This also covers `m=1`,
where the high part `m-1` is zero. -/
theorem size_two_pow_mul_sub_one (r m : ℕ) (hm : 0 < m) :
    Nat.size (2 ^ r * m - 1) = Nat.size (m - 1) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [two_pow_succ_mul_sub_one r m hm, size_two_mul_add_one, ih]
      omega

/-- Appending a low one-bit to an even number creates exactly one new island. -/
theorem bitIslands_two_mul_add_one_of_even {n : ℕ} (hn : Even n) :
    bitIslands (2 * n + 1) = bitIslands n + 1 := by
  rw [bitIslands_two_mul_add_one]
  have hmod : n % 2 = 0 := Nat.even_iff.mp hn
  have hb : n.bodd = false := by
    cases hb : n.bodd with
    | false => rfl
    | true =>
        have h := Nat.mod_two_of_bodd n
        simp [hb, hmod] at h
  simp [hb, Nat.add_comm]

/-- Appending a low one-bit to an odd number creates no new island. -/
theorem bitIslands_two_mul_add_one_of_odd {n : ℕ} (hn : Odd n) :
    bitIslands (2 * n + 1) = bitIslands n := by
  rw [bitIslands_two_mul_add_one]
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hb : n.bodd = true := by
    cases hb : n.bodd with
    | false =>
        have h := Nat.mod_two_of_bodd n
        simp [hb, hmod] at h
    | true => rfl
  simp [hb]

/-- **Odd-run collapse, corrected.** For `r ≥ 1` and odd positive `m`, the
number `2^r*m-1` has exactly one more island than `m-1`, not two more.
The first appended one creates the island; all further ones extend its run. -/
theorem bitIslands_two_pow_succ_mul_sub_one (r m : ℕ) (hm : Odd m) :
    bitIslands (2 ^ (r + 1) * m - 1) = bitIslands (m - 1) + 1 := by
  have hmod : m % 2 = 1 := Nat.odd_iff.mp hm
  have hmpos : 0 < m := by omega
  induction r with
  | zero =>
      rw [two_pow_succ_mul_sub_one 0 m hmpos]
      simp only [pow_zero, Nat.one_mul]
      exact bitIslands_two_mul_add_one_of_even (Nat.even_iff.mpr (by omega))
  | succ r ih =>
      rw [two_pow_succ_mul_sub_one (r + 1) m hmpos,
        bitIslands_two_mul_add_one_of_odd]
      · exact ih
      · rw [Nat.odd_iff]
        have hrew := two_pow_succ_mul_sub_one r m hmpos
        have hpos : 0 < 2 ^ (r + 1) * m :=
          Nat.mul_pos (Nat.two_pow_pos (r + 1)) hmpos
        omega

/-- Restatement with the user's `r ≥ 1` quantifier order. -/
theorem bitIslands_odd_run {r m : ℕ} (hr : 1 ≤ r) (hm : Odd m) :
    bitIslands (2 ^ r * m - 1) = bitIslands (m - 1) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  simpa [Nat.add_comm] using bitIslands_two_pow_succ_mul_sub_one k m hm

/-- Exact potential balance across an odd run. -/
theorem barrierPotential_odd_run {r m : ℕ} (hr : 1 ≤ r) (hm : Odd m) :
    barrierPotential (2 ^ r * m - 1) = barrierPotential (m - 1) + 2 * r + 1 := by
  have hmpos : 0 < m := by
    have hmod := Nat.odd_iff.mp hm
    omega
  unfold barrierPotential
  rw [size_two_pow_mul_sub_one r m hmpos, popCount_two_pow_mul_sub_one r m hmpos,
    bitIslands_odd_run hr hm]
  omega

/-- The Mersenne case `m=1` has one island for every positive run length. -/
theorem bitIslands_two_pow_sub_one {r : ℕ} (hr : 1 ≤ r) :
    bitIslands (2 ^ r - 1) = 1 := by
  simpa using bitIslands_odd_run (r := r) (m := 1) hr (by decide)

@[simp] theorem popCount_two_pow_sub_one (r : ℕ) :
    Nat.popCount (2 ^ r - 1) = r := by
  simpa using popCount_two_pow_mul_sub_one r 1 (by omega)

@[simp] theorem size_two_pow_sub_one (r : ℕ) :
    Nat.size (2 ^ r - 1) = r := by
  simpa using size_two_pow_mul_sub_one r 1 (by omega)

theorem barrierPotential_two_pow_sub_one {r : ℕ} (hr : 1 ≤ r) :
    barrierPotential (2 ^ r - 1) = 2 * r + 1 := by
  simpa using barrierPotential_odd_run (r := r) (m := 1) hr (by decide)

/-- The requested `+2` equation is false at every admissible odd run, not just
at isolated numerical examples. -/
theorem bitIslands_odd_run_ne_add_two {r m : ℕ} (hr : 1 ≤ r) (hm : Odd m) :
    bitIslands (2 ^ r * m - 1) ≠ bitIslands (m - 1) + 2 := by
  rw [bitIslands_odd_run hr hm]
  omega

/-- The literal universal `+2` assertion requested for odd runs. -/
def requestedOddRunIslandLaw : Prop :=
  ∀ r m : ℕ, 1 ≤ r → Odd m →
    bitIslands (2 ^ r * m - 1) = bitIslands (m - 1) + 2

/-- The requested law is false already at `(r,m)=(1,1)`. -/
theorem requestedOddRunIslandLaw_refuted : ¬ requestedOddRunIslandLaw := by
  intro h
  have hfail : bitIslands (2 ^ 1 * 1 - 1) ≠ bitIslands (1 - 1) + 2 := by decide
  exact hfail (h 1 1 (by omega) (by decide))

/-- All six independently supplied small counterexamples refute `+2`; ordinary
kernel reduction checks every numeral in this conjunction. -/
theorem confirmed_requested_add_two_failures :
    bitIslands (2 ^ 1 * 1 - 1) ≠ bitIslands (1 - 1) + 2 ∧
    bitIslands (2 ^ 1 * 3 - 1) ≠ bitIslands (3 - 1) + 2 ∧
    bitIslands (2 ^ 2 * 1 - 1) ≠ bitIslands (1 - 1) + 2 ∧
    bitIslands (2 ^ 2 * 3 - 1) ≠ bitIslands (3 - 1) + 2 ∧
    bitIslands (2 ^ 2 * 5 - 1) ≠ bitIslands (5 - 1) + 2 ∧
    bitIslands (2 ^ 3 * 7 - 1) ≠ bitIslands (7 - 1) + 2 := by
  decide

#print axioms CollatzBarrierDynamics.popCount_zero
#print axioms CollatzBarrierDynamics.popCount_bit
#print axioms CollatzBarrierDynamics.xor_shiftRight_one_bit
#print axioms CollatzBarrierDynamics.bitIslands_zero
#print axioms CollatzBarrierDynamics.barrierPotential_zero
#print axioms CollatzBarrierDynamics.bitIslands_bit
#print axioms CollatzBarrierDynamics.popCount_two_mul_add_one
#print axioms CollatzBarrierDynamics.bitIslands_two_mul_add_one
#print axioms CollatzBarrierDynamics.size_two_mul_add_one
#print axioms CollatzBarrierDynamics.two_pow_succ_mul_sub_one
#print axioms CollatzBarrierDynamics.popCount_two_pow_mul_sub_one
#print axioms CollatzBarrierDynamics.size_two_pow_mul_sub_one
#print axioms CollatzBarrierDynamics.bitIslands_two_mul_add_one_of_even
#print axioms CollatzBarrierDynamics.bitIslands_two_mul_add_one_of_odd
#print axioms CollatzBarrierDynamics.bitIslands_two_pow_succ_mul_sub_one
#print axioms CollatzBarrierDynamics.bitIslands_odd_run
#print axioms CollatzBarrierDynamics.bitIslands_odd_run_ne_add_two
#print axioms CollatzBarrierDynamics.barrierPotential_odd_run
#print axioms CollatzBarrierDynamics.bitIslands_two_pow_sub_one
#print axioms CollatzBarrierDynamics.popCount_two_pow_sub_one
#print axioms CollatzBarrierDynamics.size_two_pow_sub_one
#print axioms CollatzBarrierDynamics.barrierPotential_two_pow_sub_one
#print axioms CollatzBarrierDynamics.requestedOddRunIslandLaw_refuted
#print axioms CollatzBarrierDynamics.confirmed_requested_add_two_failures
