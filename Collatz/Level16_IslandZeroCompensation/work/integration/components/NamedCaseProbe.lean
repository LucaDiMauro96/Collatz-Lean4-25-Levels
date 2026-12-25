import Mathlib

set_option warningAsError true
set_option autoImplicit false

namespace Nat

def popCount (n : ℕ) : ℕ := n.bits.count true

end Nat

namespace NamedCaseProbe

def zeroBits (n : ℕ) : ℕ := Nat.size n - Nat.popCount n

def bitIslands (n : ℕ) : ℕ := Nat.popCount (n ^^^ (n >>> 1))

def barrierPotential (n : ℕ) : ℕ :=
  Nat.size n + Nat.popCount n + bitIslands n

def regPotential (w n : ℕ) : ℕ :=
  w * Nat.size n + 2 * Nat.popCount n + bitIslands n

def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

theorem named_case_canonical_values :
    acceleratedOrbit 233013 5 = 21845 ∧
    Nat.size 233013 = 18 ∧ Nat.popCount 233013 = 10 ∧
    zeroBits 233013 = 8 ∧ bitIslands 233013 = 9 ∧
    barrierPotential 233013 = 37 ∧ regPotential 3 233013 = 83 ∧
    Nat.size 21845 = 15 ∧ Nat.popCount 21845 = 8 ∧
    zeroBits 21845 = 7 ∧ bitIslands 21845 = 15 ∧
    barrierPotential 21845 = 38 ∧ regPotential 3 21845 = 76 := by
  decide

theorem named_case_coordinator_values_refuted :
    ¬ (bitIslands 233013 = 7 ∧ bitIslands 21845 = 17 ∧
      zeroBits 233013 = 7 ∧ zeroBits 21845 = 9 ∧
      barrierPotential 233013 = 34 ∧ barrierPotential 21845 = 44 ∧
      regPotential 3 233013 = 78 ∧ regPotential 3 21845 = 89) := by
  decide

theorem counterexample_35_canonical_values :
    acceleratedStep 35 = 53 ∧
    bitIslands 35 = 3 ∧ bitIslands 53 = 5 ∧
    zeroBits 35 = 3 ∧ zeroBits 53 = 2 ∧
    barrierPotential 35 = 12 ∧ barrierPotential 53 = 15 ∧
    regPotential 3 35 = 27 ∧ regPotential 3 53 = 31 := by
  decide

#print axioms NamedCaseProbe.named_case_canonical_values
#print axioms NamedCaseProbe.named_case_coordinator_values_refuted
#print axioms NamedCaseProbe.counterexample_35_canonical_values

end NamedCaseProbe
