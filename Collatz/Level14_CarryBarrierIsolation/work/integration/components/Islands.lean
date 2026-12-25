import Mathlib

set_option warningAsError true

namespace Nat

/-- Number of one-bits, using the canonical little-endian bit list. -/
def popCount (n : ℕ) : ℕ := n.bits.count true

end Nat

namespace CollatzCarryBarrier

/-- The XOR transition count; this is not literally the number of one-runs. -/
def bitIslands (n : ℕ) : ℕ := Nat.popCount (n ^^^ (n >>> 1))

/-- Number of transitions in a finite bit list, including the transition from
its last bit to the implicit leading zero. -/
def transitionCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (bne b bs.headI).toNat + transitionCount bs

/-- Number of runs of `true`, given the bit immediately before the list. -/
def oneRunsFrom (previous : Bool) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b && !previous then 1 else 0) + oneRunsFrom b bs

/-- Number of maximal runs of one-bits in a natural number. -/
def maximalOneRuns (n : ℕ) : ℕ := oneRunsFrom false n.bits

@[simp] theorem popCount_zero : Nat.popCount 0 = 0 := rfl

@[simp] theorem popCount_bit (b : Bool) (n : ℕ) :
    Nat.popCount (Nat.bit b n) = b.toNat + Nat.popCount n := by
  by_cases hn : n = 0
  · subst n
    cases b <;> rfl
  · rw [Nat.popCount, Nat.bits_append_bit _ _ (fun h ↦ (hn h).elim)]
    cases b <;> simp [Nat.popCount, Nat.add_comm]

/-- One-step recurrence for the integer whose bits are the adjacent XORs. -/
theorem xor_shiftRight_one_bit (b : Bool) (n : ℕ) :
    (Nat.bit b n) ^^^ ((Nat.bit b n) >>> 1) =
      Nat.bit (bne b n.bodd) (n ^^^ (n >>> 1)) := by
  induction n using Nat.binaryRec' with
  | zero => cases b <;> rfl
  | bit c n hc ih => simp

@[simp] theorem bitIslands_zero : bitIslands 0 = 0 := rfl

/-- `bitIslands` is precisely the number of list transitions. -/
theorem bitIslands_eq_transitionCount (n : ℕ) :
    bitIslands n = transitionCount n.bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      change Nat.popCount ((Nat.bit b n) ^^^ ((Nat.bit b n) >>> 1)) = _
      rw [xor_shiftRight_one_bit, popCount_bit]
      change Nat.popCount (n ^^^ (n >>> 1)) = transitionCount n.bits at ih
      rw [ih, Nat.bits_append_bit _ _ hn]
      simp [transitionCount, Nat.bodd_eq_bits_head]

/-- Starting with `previous = false` creates one more run than starting with
`previous = true` exactly when the first stored bit is one. -/
theorem oneRunsFrom_false (bs : List Bool) :
    oneRunsFrom false bs = oneRunsFrom true bs + bs.headI.toNat := by
  cases bs with
  | nil => rfl
  | cons b bs => cases b <;> simp [oneRunsFrom, Nat.add_comm]

/-- Every transition is counted exactly once by the two possible initial-state
run counts. -/
theorem transitionCount_eq_two_sided_runs (bs : List Bool) :
    transitionCount bs = oneRunsFrom false bs + oneRunsFrom true bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have h := oneRunsFrom_false bs
      cases b <;> cases hhead : bs.headI <;>
        simp [transitionCount, oneRunsFrom, hhead] at * <;> omega

/-- Exact correction between XOR transitions and maximal one-runs. -/
theorem transitionCount_add_low_bit (n : ℕ) :
    bitIslands n + n.bodd.toNat = 2 * maximalOneRuns n := by
  rw [bitIslands_eq_transitionCount, transitionCount_eq_two_sided_runs,
    maximalOneRuns, Nat.bodd_eq_bits_head]
  have h := oneRunsFrom_false n.bits
  omega

theorem bitIslands_even (n : ℕ) (hn : n.bodd = false) :
    bitIslands n = 2 * maximalOneRuns n := by
  have h := transitionCount_add_low_bit n
  simp [hn] at h
  exact h

theorem bitIslands_odd (n : ℕ) (hn : n.bodd = true) :
    bitIslands n + 1 = 2 * maximalOneRuns n := by
  have h := transitionCount_add_low_bit n
  simpa [hn] using h

/-- Modulo-two form of the exact correction. -/
theorem bitIslands_add_mod_two (n : ℕ) :
    bitIslands n + n % 2 = 2 * maximalOneRuns n := by
  rw [Nat.mod_two_of_bodd]
  exact transitionCount_add_low_bit n

/-- A linear island potential is a doubled run potential up to the exact parity
correction. This is an algebraic identity, not a contraction assertion. -/
theorem weighted_island_potential_correction (a b c n : ℕ) :
    a * Nat.size n + b * Nat.popCount n + c * bitIslands n + c * (n % 2) =
      a * Nat.size n + b * Nat.popCount n + 2 * c * maximalOneRuns n := by
  have h := bitIslands_add_mod_two n
  calc
    a * Nat.size n + b * Nat.popCount n + c * bitIslands n + c * (n % 2) =
        a * Nat.size n + b * Nat.popCount n + c * (bitIslands n + n % 2) := by ring
    _ = a * Nat.size n + b * Nat.popCount n + 2 * c * maximalOneRuns n := by
      rw [h]
      ring

/-- Pointwise, the XOR integer stores precisely the adjacent-bit transitions. -/
theorem testBit_xor_shiftRight_one (n j : ℕ) :
    (n ^^^ (n >>> 1)).testBit j = bne (n.testBit j) (n.testBit (j + 1)) := by
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 j]

/-- Low-bit recurrence, valid even for the noncanonical `Nat.bit false 0`. -/
theorem bitIslands_bit (b : Bool) (n : ℕ) :
    bitIslands (Nat.bit b n) = (bne b n.bodd).toNat + bitIslands n := by
  unfold bitIslands
  rw [xor_shiftRight_one_bit, popCount_bit]

@[simp] theorem popCount_two_mul (n : ℕ) :
    Nat.popCount (2 * n) = Nat.popCount n := by
  simpa using popCount_bit false n

@[simp] theorem popCount_two_mul_add_one (n : ℕ) :
    Nat.popCount (2 * n + 1) = Nat.popCount n + 1 := by
  simpa [Nat.add_comm] using popCount_bit true n

theorem bitIslands_two_mul (n : ℕ) :
    bitIslands (2 * n) = n.bodd.toNat + bitIslands n := by
  simpa using bitIslands_bit false n

theorem bitIslands_two_mul_add_one (n : ℕ) :
    bitIslands (2 * n + 1) = (!n.bodd).toNat + bitIslands n := by
  simpa using bitIslands_bit true n

/-- Appending a zero at the bottom does not change the number of one-runs. -/
theorem maximalOneRuns_two_mul (n : ℕ) :
    maximalOneRuns (2 * n) = maximalOneRuns n := by
  have h := transitionCount_add_low_bit n
  have h2 := transitionCount_add_low_bit (2 * n)
  have ht := bitIslands_two_mul n
  cases hb : n.bodd <;> simp [hb] at h h2 ht <;> omega

/-- Appending a one at the bottom creates a new run exactly when the old low
bit was zero. -/
theorem maximalOneRuns_two_mul_add_one (n : ℕ) :
    maximalOneRuns (2 * n + 1) = maximalOneRuns n + (!n.bodd).toNat := by
  have h := transitionCount_add_low_bit n
  have h2 := transitionCount_add_low_bit (2 * n + 1)
  have ht := bitIslands_two_mul_add_one n
  cases hb : n.bodd <;> simp [hb] at h h2 ht ⊢ <;> omega

theorem maximalOneRuns_pos {n : ℕ} (hn : n ≠ 0) : 0 < maximalOneRuns n := by
  induction n using Nat.binaryRec' with
  | zero => exact (hn rfl).elim
  | bit b n h ih =>
      rw [maximalOneRuns, Nat.bits_append_bit _ _ h]
      cases b with
      | false =>
          have hn' : n ≠ 0 := by
            intro hn0
            have hb := h hn0
            contradiction
          simpa [maximalOneRuns, oneRunsFrom] using ih hn'
      | true => simp [oneRunsFrom]

theorem bitIslands_pos {n : ℕ} (hn : n ≠ 0) : 0 < bitIslands n := by
  have h := transitionCount_add_low_bit n
  have hr := maximalOneRuns_pos hn
  cases hb : n.bodd <;> simp [hb] at h <;> omega

theorem maximalOneRuns_eq_zero_iff (n : ℕ) : maximalOneRuns n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp := maximalOneRuns_pos hn
    omega
  · rintro rfl
    rfl

theorem bitIslands_eq_zero_iff (n : ℕ) : bitIslands n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp := bitIslands_pos hn
    omega
  · rintro rfl
    exact bitIslands_zero

theorem oneRunsFrom_le_count (previous : Bool) (bs : List Bool) :
    oneRunsFrom previous bs ≤ bs.count true := by
  induction bs generalizing previous with
  | nil => simp [oneRunsFrom]
  | cons b bs ih =>
      cases b <;> cases previous <;>
        simp [oneRunsFrom, Nat.add_comm] at * <;> omega

theorem maximalOneRuns_le_popCount (n : ℕ) :
    maximalOneRuns n ≤ Nat.popCount n := by
  exact oneRunsFrom_le_count false n.bits

theorem bitIslands_le_two_popCount (n : ℕ) :
    bitIslands n ≤ 2 * Nat.popCount n := by
  have h := transitionCount_add_low_bit n
  have hp := maximalOneRuns_le_popCount n
  omega

theorem transitionCount_le_length (bs : List Bool) :
    transitionCount bs ≤ bs.length := by
  induction bs with
  | nil => simp [transitionCount]
  | cons b bs ih =>
      cases b <;> cases h : bs.headI <;>
        simp [transitionCount, h] at * <;> omega

theorem bitIslands_le_size (n : ℕ) : bitIslands n ≤ Nat.size n := by
  rw [← Nat.size_eq_bits_len, bitIslands_eq_transitionCount]
  exact transitionCount_le_length n.bits

#print axioms transitionCount_add_low_bit
#print axioms bitIslands_even
#print axioms bitIslands_odd
#print axioms bitIslands_add_mod_two
#print axioms weighted_island_potential_correction
#print axioms testBit_xor_shiftRight_one
#print axioms maximalOneRuns_two_mul
#print axioms maximalOneRuns_two_mul_add_one
#print axioms bitIslands_eq_zero_iff
#print axioms bitIslands_le_two_popCount
#print axioms bitIslands_le_size

end CollatzCarryBarrier
