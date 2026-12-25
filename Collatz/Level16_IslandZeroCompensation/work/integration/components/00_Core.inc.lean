/-!
# Island/zero compensation: checked core and release audit

This module is standalone and imports only `Mathlib`.  It does not assert a
global potential drift or Collatz convergence.  Propositions named
`Requested...` are the literal claims being audited, not axioms.
-/

namespace Nat

/-- Number of one-bits in the canonical little-endian bit list. -/
def popCount (n : ℕ) : ℕ := n.bits.count true

end Nat

namespace CollatzIslandCompensation

/-- Zeroes below the most significant one-bit; implicit leading zeroes are
not counted. -/
def zeroBits (n : ℕ) : ℕ := Nat.size n - Nat.popCount n

/-- The XOR transition count, including the top one-to-zero boundary. -/
def bitIslands (n : ℕ) : ℕ := Nat.popCount (n ^^^ (n >>> 1))

/-- The unregularized barrier potential. -/
def barrierPotential (n : ℕ) : ℕ :=
  Nat.size n + Nat.popCount n + bitIslands n

/-- The regularized potential, with coefficient two on population count. -/
def regPotential (w n : ℕ) : ℕ :=
  w * Nat.size n + 2 * Nat.popCount n + bitIslands n

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

end CollatzIslandCompensation
