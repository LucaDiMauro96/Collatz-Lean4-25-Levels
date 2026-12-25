import Mathlib

/-!
# Independent finite audit of the eight-step residue sieve

This file deliberately uses only structural recursion and ordinary `decide`.
It contains numerical certificates and counterexamples, not an unconditional
Collatz assertion. The general affine and modular-invariance theorems belong
to the algebraic component; finite affine checks here are not substituted for
those theorems.
-/

set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace CollatzResidueSieve256Audit

/-- The accelerated Collatz map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Number of odd steps before time `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

/-- Exact additive correction in the accelerated affine identity. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if acceleratedOrbit n k % 2 = 0 then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

/-- The eight-step high-odd-density residue predicate. -/
abbrev Survives8 (r : ℕ) : Prop := 6 ≤ cycleOdds r 8

/-- Independently recomputed exceptional residues modulo 256. -/
def survivorResidues256 : List ℕ :=
  [27, 31, 41, 47, 54, 55, 62, 63, 71, 82, 83, 91, 103, 111,
    121, 126, 127, 137, 155, 159, 167, 169, 191, 206, 207, 222, 223,
    225, 231, 233, 235, 239, 251, 252, 253, 254, 255]

/-- Ordinary-kernel exact survivor-list certificate. -/
theorem survivor_list_certificate :
    (List.range 256).filter (fun r => decide (Survives8 r)) =
      survivorResidues256 := by
  decide

/-- The requested survivor count is correct. -/
theorem survivor_count : survivorResidues256.length = 37 := by
  decide

/-- Exact count of the complementary (good) classes. -/
theorem good_count :
    ((List.range 256).filter (fun r => decide (cycleOdds r 8 < 6))).length =
      219 := by
  decide

/-- The displayed survivor list has no repetitions. -/
theorem survivor_list_nodup : survivorResidues256.Nodup := by
  decide

/-- The coarse universal correction bound behind the requested cutoff 505. -/
theorem universal_correction_bound_certificate :
    (List.range 256).all (fun r => decide (cycleCorrection r 8 < 3 ^ 8)) =
      true := by
  decide

/-- On good classes, the power gap is at least 13. -/
theorem good_power_gap_certificate :
    (List.range 256).all (fun r => decide
      (cycleOdds r 8 < 6 → 13 ≤ 256 - 3 ^ cycleOdds r 8)) = true := by
  decide

/-- Exact sharp correction upper bound, separately for each odd count. -/
theorem correction_bound_by_odds_certificate :
    (List.range 256).all (fun r => decide
      (cycleCorrection r 8 ≤
        2 ^ (8 - cycleOdds r 8) *
          (3 ^ cycleOdds r 8 - 2 ^ cycleOdds r 8))) = true := by
  decide

/-- The extremal correction among good classes occurs at residue 248. -/
theorem sharp_good_correction_witness :
    cycleOdds 248 8 = 5 ∧ cycleCorrection 248 8 = 1688 ∧
      2 ^ (8 - 5) * (3 ^ 5 - 2 ^ 5) = 1688 := by
  decide

/-- Class-wise sufficient cutoff obtained from the exact correction table. -/
def classCutoff (r : ℕ) : ℕ :=
  if cycleOdds r 8 < 6 then
    cycleCorrection r 8 / (256 - 3 ^ cycleOdds r 8) + 1
  else 0

/-- The maximum class-wise cutoff is 130, not 505. -/
theorem maximum_classCutoff :
    (List.range 256).foldr (fun r m => max (classCutoff r) m) 0 = 130 := by
  decide

/-- The coarse and sharp arithmetic cutoffs, exactly as natural numbers. -/
theorem cutoff_arithmetic :
    3 ^ 8 / 13 + 1 = 505 ∧ 1688 / 13 + 1 = 130 := by
  decide

/-- All good-class non-descents below the sharp sufficient cutoff 130. -/
theorem finite_nonDescent_certificate :
    (List.range 130).filter (fun n => decide
      (¬ Survives8 (n % 256) ∧ ¬ acceleratedOrbit n 8 < n)) =
      [0, 1, 2, 7, 9, 18, 19, 25] := by
  decide

/-- The largest good-class non-descent is 25, which grows to 26. -/
theorem sharp_cutoff_counterexample :
    ¬ Survives8 (25 % 256) ∧ acceleratedOrbit 25 8 = 26 := by
  decide

/-- Eight-step parity at time three is not the third input bit. -/
theorem lsb_shortcut_counterexample :
    acceleratedOrbit 2 3 % 2 = 1 ∧ Nat.testBit 2 3 = false := by
  decide

/-- Modulus 128 does not determine an eight-step odd count. -/
theorem modulus_128_insufficient :
    0 % 128 = 128 % 128 ∧ cycleOdds 0 8 = 0 ∧ cycleOdds 128 8 = 1 := by
  decide

/-- Not every large residue class has eight-step numerical descent. -/
theorem survivor_growth_counterexample :
    Survives8 255 ∧ acceleratedOrbit 255 8 = 6560 := by
  decide

/-- Numerical descent at the requested cutoff need not drop binary size. -/
theorem value_descent_does_not_imply_size_descent :
    505 ≤ 505 ∧ ¬ Survives8 (505 % 256) ∧
      acceleratedOrbit 505 8 = 481 ∧ 481 < 505 ∧
      Nat.size (acceleratedOrbit 505 8) = Nat.size 505 := by
  decide

/-- An orbit with eight-step descent can contain a size-increasing first step. -/
theorem descent_orbit_with_initial_growth :
    acceleratedStep 505 = 758 ∧ Nat.size 505 < Nat.size 758 ∧
      acceleratedOrbit 505 8 < 505 := by
  decide

/-- Even a small eight-step descent need not be descent at every step. -/
theorem nonmonotone_descent_counterexample :
    acceleratedOrbit 3 8 = 2 ∧ 3 < acceleratedStep 3 := by
  decide

/-- Finite cross-check of parity/correction invariance and the exact affine
change under `n ↦ n + 256*q`; this is data for the independent audit only. -/
theorem finite_affine_invariance_audit :
    (List.range 256).all (fun r => (List.range 11).all (fun q => decide
      (cycleOdds (r + 256 * q) 8 = cycleOdds r 8 ∧
        cycleCorrection (r + 256 * q) 8 = cycleCorrection r 8 ∧
        acceleratedOrbit (r + 256 * q) 8 =
          acceleratedOrbit r 8 + 3 ^ cycleOdds r 8 * q))) = true := by
  decide


/-- First numerical-descent times for every `n` with `3 ≤ n < 505`.
The entry at index `i` belongs to `n = i + 3`. -/
def smallDescentWitnesses : List ℕ :=
[
    4, 1, 2, 1, 7, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 59, 1, 2, 1, 56, 1, 2, 1,
    4, 1, 2, 1, 8, 1, 2, 1, 5, 1, 2, 1, 54, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1, 54, 1, 2, 1,
    4, 1, 2, 1, 51, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 45, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 42, 1, 2, 1, 5, 1, 2, 1, 31, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1, 15, 1, 2, 1,
    4, 1, 2, 1, 7, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 40, 1, 2, 1, 21, 1, 2, 1,
    4, 1, 2, 1, 29, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1, 13, 1, 2, 1,
    4, 1, 2, 1, 8, 1, 2, 1, 5, 1, 2, 1, 13, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1, 31, 1, 2, 1,
    4, 1, 2, 1, 12, 1, 2, 1, 5, 1, 2, 1, 20, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 27, 1, 2, 1, 13, 1, 2, 1,
    4, 1, 2, 1, 7, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 24, 1, 2, 1, 10, 1, 2, 1,
    4, 1, 2, 1, 8, 1, 2, 1, 5, 1, 2, 1, 13, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1, 21, 1, 2, 1,
    4, 1, 2, 1, 21, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 10, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 16, 1, 2, 1, 5, 1, 2, 1, 10, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1, 12, 1, 2, 1,
    4, 1, 2, 1, 7, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 15, 1, 2, 1, 15, 1, 2, 1,
    4, 1, 2, 1, 10, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 7, 1, 2, 1, 40, 1, 2, 1,
    4, 1, 2, 1, 8, 1, 2, 1, 5, 1, 2, 1, 12, 1, 2, 1,
    4, 1, 2, 1, 5, 1, 2, 1, 8, 1, 2, 1, 16, 1, 2, 1,
    4, 1, 2, 1, 20, 1, 2, 1, 5, 1, 2, 1, 27, 1, 2, 1,
    4, 1, 2, 1, 5, 1,
  ]

/-- Look up the small-input witness with a total fallback. -/
def smallDescentWitness (i : Fin 502) : ℕ :=
  smallDescentWitnesses.getD i.val 1

/-- Ordinary-kernel verification of all 502 small-input witnesses. -/
theorem small_descent_certificate : ∀ i : Fin 502,
    1 ≤ smallDescentWitness i ∧ smallDescentWitness i ≤ 59 ∧
      acceleratedOrbit (i.val + 3) (smallDescentWitness i) < i.val + 3 := by
  decide

/-- [C] Every input below the coarse cutoff has a positive-time numerical
(or binary-size) descent.  This is a proved finite statement, not a residual
Collatz hypothesis. -/
theorem exists_size_or_value_descent_of_small {n : ℕ}
    (hn : 3 ≤ n) (hN : n < 505) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 59 ∧
      (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
        acceleratedOrbit n k < n) := by
  let i : Fin 502 := ⟨n - 3, by omega⟩
  obtain ⟨hk, hk59, hdesc⟩ := small_descent_certificate i
  have hi : i.val + 3 = n := by
    dsimp [i]
    omega
  rw [hi] at hdesc
  exact ⟨smallDescentWitness i, hk, hk59, Or.inr hdesc⟩

/-- The worst small witness is time 59 at input 27. -/
theorem worst_small_descent_witness :
    smallDescentWitness ⟨24, by decide⟩ = 59 ∧
      acceleratedOrbit 27 59 = 23 := by
  decide

#print axioms survivor_list_certificate
#print axioms small_descent_certificate
#print axioms exists_size_or_value_descent_of_small
#print axioms good_count
#print axioms correction_bound_by_odds_certificate
#print axioms finite_nonDescent_certificate
#print axioms value_descent_does_not_imply_size_descent

end CollatzResidueSieve256Audit
