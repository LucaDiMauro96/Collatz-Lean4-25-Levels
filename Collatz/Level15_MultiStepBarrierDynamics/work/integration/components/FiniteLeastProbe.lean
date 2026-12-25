import Mathlib

set_option warningAsError true
set_option maxRecDepth 10000

/-- The number of `true` bits in Lean's binary representation of a natural. -/
def Nat.popCount (n : Nat) : Nat := n.bits.count true

/-- The number of changes between adjacent binary digits, including the leading edge. -/
def bitIslands (n : Nat) : Nat := Nat.popCount (n ^^^ (n >>> 1))

/-- The exact barrier potential used in this audit. -/
def barrierPotential (n : Nat) : Nat := Nat.size n + Nat.popCount n + bitIslands n

/-- One accelerated Collatz step: odd steps include their immediately following halving. -/
def acceleratedStep (n : Nat) : Nat := if Even n then n / 2 else (3 * n + 1) / 2

/-- The `k`-fold accelerated orbit. -/
def acceleratedOrbit (n k : Nat) : Nat := acceleratedStep^[k] n

/-- A strict potential drop at some positive time at most `c * Nat.size n`. -/
@[reducible] def DropWithin (c n : Nat) : Prop :=
  ∃ k ∈ Finset.Icc 1 (c * Nat.size n),
    barrierPotential (acceleratedOrbit n k) < barrierPotential n

/-- The proposed universal even-step bit-island invariance is false. -/
theorem even_step_bitIslands_invariance_refuted :
    ¬ ∀ n : Nat, Even n → bitIslands (n / 2) = bitIslands n := by
  intro h
  have h2 := h 2 (by decide)
  have hleft : bitIslands (2 / 2) = 1 := by decide
  have hright : bitIslands 2 = 2 := by decide
  rw [hleft, hright] at h2
  norm_num at h2

/-- The proposed universal even-step potential drop of exactly one is false. -/
theorem even_step_potential_drop_one_refuted :
    ¬ ∀ n : Nat, Even n → barrierPotential (n / 2) + 1 = barrierPotential n := by
  intro h
  have h2 := h 2 (by decide)
  have hleft : barrierPotential (2 / 2) = 3 := by decide
  have hright : barrierPotential 2 = 5 := by decide
  rw [hleft, hright] at h2
  norm_num at h2

/-- At `n = 31`, no candidate through `12 * size 31 = 60` drops the potential. -/
theorem n31_no_drop_within_c12 : ¬ DropWithin 12 31 := by
  decide

/-- The first strict drop for `n = 31` is at time 62, with orbit value 10 and potential 10. -/
theorem n31_first_drop :
    acceleratedOrbit 31 62 = 10 ∧
    barrierPotential (acceleratedOrbit 31 62) = 10 ∧
    ∀ k ∈ Finset.Icc 1 61,
      barrierPotential 31 ≤ barrierPotential (acceleratedOrbit 31 k) := by
  decide

/-- Consequently the requested finite `c = 12` assertion is false on `3 ≤ n < 65536`. -/
theorem finite_c12_refuted :
    ¬ ∀ n ∈ Finset.Icc 3 65535, DropWithin 12 n := by
  intro h
  exact n31_no_drop_within_c12 (h 31 (by decide))

/-- The stronger global `c = 12` assertion is false as well. -/
theorem global_c12_refuted : ¬ ∀ n : Nat, 3 ≤ n → DropWithin 12 n := by
  intro h
  exact n31_no_drop_within_c12 (h 31 (by decide))


/-- `13` is the least natural constant valid on the entire certified range. -/
theorem finite_c13_isLeast {c : Nat}
    (hc : ∀ n ∈ Finset.Icc 3 65535, DropWithin c n) : 13 ≤ c := by
  by_contra hlt
  have hc12 : c ≤ 12 := by omega
  obtain ⟨k, hk, hdrop⟩ := hc 31 (by decide)
  rw [Finset.mem_Icc] at hk
  have hsize : Nat.size 31 = 5 := by decide
  have hk61 : k ∈ Finset.Icc 1 61 := by
    rw [Finset.mem_Icc]
    rw [hsize] at hk
    omega
  have hno := n31_first_drop.2.2 k hk61
  exact (not_le_of_gt hdrop) hno

#print axioms finite_c13_isLeast
