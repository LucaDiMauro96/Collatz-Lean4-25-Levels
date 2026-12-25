import Mathlib

namespace BitRunSieve

set_option maxRecDepth 1000000

/-- The Terras accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbit, based at time zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The requested bound `k ≤ 60` is false at 27: no time in that range
produces a strict `Nat.size` descent. -/
theorem no_size_descent_27_le_60 :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 60 ∧
      Nat.size (acceleratedOrbit 27 k) < Nat.size 27 := by
  have hcert : ∀ k : Fin 61, Nat.size 27 ≤ Nat.size (acceleratedOrbit 27 k) := by
    decide
  rintro ⟨k, hkpos, hk60, hdesc⟩
  have hle := hcert ⟨k, by omega⟩
  exact (Nat.not_le_of_gt hdesc) hle

/-- The first descent at 27 is at 65, with size 4 below the initial size 5. -/
theorem descent_27_at_65 :
    Nat.size (acceleratedOrbit 27 65) = 4 ∧ Nat.size 27 = 5 := by
  decide

/-- At 2223, time 87 has not yet descended below the initial size 12. -/
theorem no_descent_2223_at_87 :
    Nat.size (acceleratedOrbit 2223 87) = 12 ∧ Nat.size 2223 = 12 := by
  decide

/-- At 2223, time 88 gives a strict descent to size 11. -/
theorem descent_2223_at_88 :
    Nat.size (acceleratedOrbit 2223 88) = 11 ∧ Nat.size 2223 = 12 := by
  decide

end BitRunSieve

#print axioms BitRunSieve.no_size_descent_27_le_60
#print axioms BitRunSieve.descent_27_at_65
#print axioms BitRunSieve.no_descent_2223_at_87
#print axioms BitRunSieve.descent_2223_at_88
