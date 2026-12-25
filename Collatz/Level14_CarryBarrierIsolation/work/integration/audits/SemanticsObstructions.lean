import Mathlib

set_option warningAsError true

namespace CollatzCarryBarrierAudit

/-- The canonical local population count (this Mathlib has no library version). -/
def Nat.popCount (n : ℕ) : ℕ := n.bits.count true

/-- The proposed XOR transition count. -/
def bitIslands (n : ℕ) : ℕ := Nat.popCount (n ^^^ (n >>> 1))

/-- The accelerated map, with the same parity convention as the specification. -/
def acceleratedStep (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with the starting value at index zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Every nonzero binary representation contains a true bit. -/
theorem true_mem_bits : ∀ n : ℕ, n ≠ 0 → true ∈ n.bits := by
  intro n
  induction n using Nat.binaryRec' with
  | zero =>
      intro hn
      exact (hn rfl).elim
  | bit b n h ih =>
      intro _
      rw [Nat.bits_append_bit _ _ h]
      by_cases hn : n = 0
      · subst n
        have hb : b = true := h rfl
        simp [hb]
      · have hi := ih hn
        cases b <;> simp [hi]

/-- Population count is positive on every positive natural. -/
theorem popCount_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.popCount n := by
  rw [Nat.popCount, List.count_pos_iff]
  exact true_mem_bits n (Nat.ne_of_gt hn)

/-- The XOR transition count is positive on every positive natural. -/
theorem bitIslands_pos {n : ℕ} (hn : 0 < n) : 0 < bitIslands n := by
  apply popCount_pos
  apply Nat.pos_of_ne_zero
  apply Nat.xor_ne_zero_iff.mpr
  intro h
  have hlt : n >>> 1 < n := by
    rw [Nat.shiftRight_one]
    exact Nat.div_lt_self hn (by decide)
  exact (Nat.ne_of_lt hlt) h.symm

/-- The accelerated map preserves positivity. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · apply Nat.div_pos (by
      obtain ⟨m, rfl⟩ := h
      omega) (by decide)
  · apply Nat.div_pos (by omega) (by decide)

/-- Every entry of an accelerated orbit starting at a positive value is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) : ∀ k, 0 < acceleratedOrbit n k := by
  intro k
  induction k with
  | zero => simpa [acceleratedOrbit] using hn
  | succ k ih =>
      rw [acceleratedOrbit, Function.iterate_succ_apply']
      exact acceleratedStep_pos ih

/-- A potential already equal to one cannot strictly decrease along any positive orbit. -/
theorem no_popCount_drop_of_eq_one {n : ℕ} (hn : 0 < n) (hmin : Nat.popCount n = 1) :
    ∀ k, ¬ Nat.popCount (acceleratedOrbit n k) < Nat.popCount n := by
  intro k hlt
  have hp := popCount_pos (acceleratedOrbit_pos hn k)
  rw [hmin] at hlt
  omega

/-- Likewise, the unenriched island potential cannot drop from an initial value one. -/
theorem no_bitIslands_drop_of_eq_one {n : ℕ} (hn : 0 < n) (hmin : bitIslands n = 1) :
    ∀ k, ¬ bitIslands (acceleratedOrbit n k) < bitIslands n := by
  intro k hlt
  have hp := bitIslands_pos (acceleratedOrbit_pos hn k)
  rw [hmin] at hlt
  omega

/-- Exact counterexample to using `bitIslands` alone for the requested finite goal. -/
theorem pure_bitIslands_fails_at_three :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 * Nat.size 3 ∧
      bitIslands (acceleratedOrbit 3 k) < bitIslands 3 := by
  rintro ⟨k, _, _, h⟩
  exact no_bitIslands_drop_of_eq_one (by decide) (by decide) k h

/-- Exact counterexample to using `popCount` alone for the requested finite goal. -/
theorem pure_popCount_fails_at_four :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 * Nat.size 4 ∧
      Nat.popCount (acceleratedOrbit 4 k) < Nat.popCount 4 := by
  rintro ⟨k, _, _, h⟩
  exact no_popCount_drop_of_eq_one (by decide) (by decide) k h

/-- The leading/trailing correction is visible in two small exact evaluations. -/
theorem bitIslands_three_eq_one : bitIslands 3 = 1 := by decide
theorem bitIslands_four_eq_two : bitIslands 4 = 2 := by decide
theorem bitIslands_850_eq_eight : bitIslands 850 = 8 := by decide

end CollatzCarryBarrierAudit

#print axioms CollatzCarryBarrierAudit.true_mem_bits
#print axioms CollatzCarryBarrierAudit.popCount_pos
#print axioms CollatzCarryBarrierAudit.bitIslands_pos
#print axioms CollatzCarryBarrierAudit.acceleratedStep_pos
#print axioms CollatzCarryBarrierAudit.acceleratedOrbit_pos
#print axioms CollatzCarryBarrierAudit.no_popCount_drop_of_eq_one
#print axioms CollatzCarryBarrierAudit.no_bitIslands_drop_of_eq_one
#print axioms CollatzCarryBarrierAudit.pure_bitIslands_fails_at_three
#print axioms CollatzCarryBarrierAudit.pure_popCount_fails_at_four
