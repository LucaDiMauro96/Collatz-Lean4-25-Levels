import Mathlib

set_option warningAsError true

/-!
Independent reference definitions and a small, composable certificate API.

The checker in this file verifies one row at a time. A chunk contains between
128 and 256 rows and checks contiguous starting values. It does not choose a
potential or assert that a contraction certificate exists.
-/

namespace CollatzCarryBarrier

/-- One accelerated Collatz step. -/
def acceleratedStep (n : Nat) : Nat :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The `k`-th iterate of `acceleratedStep`, starting at `n`. -/
def acceleratedOrbit (n k : Nat) : Nat :=
  acceleratedStep^[k] n

end CollatzCarryBarrier

namespace Nat

/-- Number of one bits, using the canonical LSB-first `Nat.bits` list. -/
def popCount (n : Nat) : Nat :=
  n.bits.count true

end Nat

namespace CollatzCarryBarrier

/-- XOR transition count; the name is inherited from the candidate heuristic. -/
def bitIslands (n : Nat) : Nat :=
  Nat.popCount (n ^^^ (n >>> 1))

@[simp] theorem acceleratedOrbit_zero (n : Nat) :
    acceleratedOrbit n 0 = n := rfl

@[simp] theorem acceleratedOrbit_succ (n k : Nat) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  simp [acceleratedOrbit, Function.iterate_succ_apply']

@[simp] theorem testBit_bitIslands_xor (n j : Nat) :
    (n ^^^ (n >>> 1)).testBit j = (n.testBit j ^^ n.testBit (j + 1)) := by
  simp [Nat.add_comm]

theorem testBit_eq_bits_getI (n j : Nat) :
    n.testBit j = n.bits.getI j := Nat.testBit_eq_inth n j

@[simp] theorem popCount_zero : Nat.popCount 0 = 0 := rfl

@[simp] theorem popCount_bit0 (n : Nat) :
    Nat.popCount (2 * n) = Nat.popCount n := by
  cases n with
  | zero => rfl
  | succ n => simp [Nat.popCount, Nat.bit0_bits _ (Nat.succ_ne_zero _)]

@[simp] theorem popCount_bit1 (n : Nat) :
    Nat.popCount (2 * n + 1) = Nat.popCount n + 1 := by
  simp [Nat.popCount, Nat.bit1_bits]

@[simp] theorem bitIslands_zero : bitIslands 0 = 0 := by
  decide

@[simp] theorem bitIslands_one : bitIslands 1 = 1 := by
  decide

theorem popCount_le_size (n : Nat) : Nat.popCount n ≤ Nat.size n := by
  simpa only [Nat.popCount, Nat.size_eq_bits_len] using
    (List.count_le_length (a := true) (l := n.bits))

/-- A claimed orbit value at an allowed positive time. -/
structure OrbitWitness where
  n : Nat
  k : Nat
  value : Nat
  deriving Repr, DecidableEq

def ValidOrbitWitness (w : OrbitWitness) : Prop :=
  3 ≤ w.n ∧ w.n < 16384 ∧ 1 ≤ w.k ∧ w.k ≤ 15 * Nat.size w.n ∧
    w.value = acceleratedOrbit w.n w.k

/-- Ordinary reduction of a single row, never a whole finite range. -/
def checkOrbitWitness (w : OrbitWitness) : Bool :=
  decide (3 ≤ w.n ∧ w.n < 16384 ∧ 1 ≤ w.k ∧ w.k ≤ 15 * Nat.size w.n ∧
    w.value = acceleratedOrbit w.n w.k)

@[simp] theorem checkOrbitWitness_eq_true (w : OrbitWitness) :
    checkOrbitWitness w = true ↔ ValidOrbitWitness w := by
  simp [checkOrbitWitness, ValidOrbitWitness]

/-- A potential row also asserts strict decrease at its claimed orbit value. -/
def ValidContractionWitness (potential : Nat → Nat) (w : OrbitWitness) : Prop :=
  ValidOrbitWitness w ∧ potential w.value < potential w.n

/-- This is parameterized by the potential; no potential is selected here. -/
def checkContractionWitness (potential : Nat → Nat) (w : OrbitWitness) : Bool :=
  decide ((3 ≤ w.n ∧ w.n < 16384 ∧ 1 ≤ w.k ∧ w.k ≤ 15 * Nat.size w.n ∧
    w.value = acceleratedOrbit w.n w.k) ∧ potential w.value < potential w.n)

@[simp] theorem checkContractionWitness_eq_true (potential : Nat → Nat)
    (w : OrbitWitness) :
    checkContractionWitness potential w = true ↔ ValidContractionWitness potential w := by
  simp [checkContractionWitness, ValidContractionWitness, ValidOrbitWitness]

/-- A balanced contiguous chunk. All row checks are separate ordinary reductions. -/
def checkContractionChunk (potential : Nat → Nat) (start : Nat)
    (ws : List OrbitWitness) : Bool :=
  decide (128 ≤ ws.length ∧ ws.length ≤ 256 ∧
    ws.map OrbitWitness.n = List.range' start ws.length) &&
    ws.all (checkContractionWitness potential)

theorem checkContractionChunk_sound (potential : Nat → Nat) (start : Nat)
    (ws : List OrbitWitness) (h : checkContractionChunk potential start ws = true) :
    (128 ≤ ws.length ∧ ws.length ≤ 256 ∧
      ws.map OrbitWitness.n = List.range' start ws.length) ∧
      ∀ w ∈ ws, ValidContractionWitness potential w := by
  simpa [checkContractionChunk] using h

theorem mem_witness_of_map_eq_range (start : Nat) (ws : List OrbitWitness)
    (hmap : ws.map OrbitWitness.n = List.range' start ws.length)
    {m : Nat} (hm : m ∈ List.range' start ws.length) :
    ∃ w ∈ ws, w.n = m := by
  have hm' : m ∈ ws.map OrbitWitness.n := by rwa [hmap]
  simpa only [List.mem_map] using hm'

/-- Soundness in the exact existential shape needed by the finite goal. -/
theorem checkedChunk_has_decrease (potential : Nat → Nat) (start : Nat)
    (ws : List OrbitWitness) (h : checkContractionChunk potential start ws = true)
    {m : Nat} (hm : m ∈ List.range' start ws.length) :
    ∃ k, 1 ≤ k ∧ k ≤ 15 * Nat.size m ∧
      potential (acceleratedOrbit m k) < potential m := by
  obtain ⟨hcover, hrows⟩ := checkContractionChunk_sound potential start ws h
  obtain ⟨w, hw, rfl⟩ := mem_witness_of_map_eq_range start ws hcover.2.2 hm
  obtain ⟨⟨_, _, hkpos, hkbound, hvalue⟩, hdecrease⟩ := hrows w hw
  exact ⟨w.k, hkpos, hkbound, by rwa [← hvalue]⟩

-- Small closed checks exercise the same definitions as the independent audit.
example : Nat.bits 19 = [true, true, false, false, true] := by decide
example : Nat.size 0 = 0 := by decide
example : Nat.size 19 = 5 := by decide
example : acceleratedOrbit 19 8 = 20 := by decide
example : acceleratedOrbit 35 3 = 40 := by decide
example : acceleratedOrbit 850 3 = 319 := by decide
example : checkContractionWitness (fun _ => 0) ⟨19, 8, 20⟩ = false := by decide

#print axioms acceleratedOrbit_succ
#print axioms testBit_bitIslands_xor
#print axioms popCount_bit0
#print axioms popCount_bit1
#print axioms popCount_le_size
#print axioms checkContractionChunk_sound
#print axioms checkedChunk_has_decrease

#eval (Nat.bits 19, Nat.size 19, Nat.popCount 19, bitIslands 19)
#eval (acceleratedOrbit 19 8, acceleratedOrbit 35 3, acceleratedOrbit 850 3)
#check Nat.testBit_xor
#check Nat.testBit_shiftRight
#check Nat.testBit_eq_inth
#check Nat.shiftRight_eq_div_pow
#check Nat.size_eq_bits_len

end CollatzCarryBarrier
