import Mathlib

/-!
# Countermodels for overstrong residue-cage formulations

The model in this file is abstract.  It demonstrates a logical gap, not a
counterexample to the Collatz conjecture: later good blocks and local descent
at those blocks do not imply descent from the original point without an
additional non-growth or cumulative-descent hypothesis.
-/

set_option warningAsError true

namespace CollatzResidueSieve256Audit.Countermodels

/-- A two-point oscillation inside `Nat.size = 3`. -/
def oscillate (n : ℕ) : ℕ := if n = 4 then 5 else if n = 5 then 4 else n

/-- The unique good block value in the model. -/
abbrev Good (n : ℕ) : Prop := n = 5

/-- The good value has exactly the local numerical descent supplied by a
finite residue sieve. -/
theorem local_descent_at_good {n : ℕ} (hn : Good n) : oscillate n < n := by
  unfold Good at hn
  subst n
  decide

/-- Starting at either oscillating value, a good block occurs at a positive
time at most two. -/
theorem bounded_good_event {n : ℕ} (hn : n = 4 ∨ n = 5) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ Good (oscillate^[k] n) := by
  rcases hn with rfl | rfl
  · exact ⟨1, by decide, by decide, rfl⟩
  · exact ⟨2, by decide, by decide, by decide⟩

/-- Exact iterates from four: even times give four and odd times give five. -/
theorem oscillate_iterate_four (k : ℕ) :
    oscillate^[k] 4 = if k % 2 = 0 then 4 else 5 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 = 1 := by omega
        simp [hk, hk1, oscillate]
      · have hk0 : k % 2 = 1 := by omega
        have hk1 : (k + 1) % 2 = 0 := by omega
        simp [hk0, hk1, oscillate]

/-- Every iterate from four stays in the original binary-size band. -/
theorem oscillate_same_size (k : ℕ) :
    Nat.size (oscillate^[k] 4) = Nat.size 4 := by
  rw [oscillate_iterate_four]
  by_cases hk : k % 2 = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    decide

/-- Nevertheless, no positive iterate from four has either branch of the
canonical Level-8 size-or-value descent. -/
theorem no_size_or_value_descent_from_four :
    ¬ ∃ k : ℕ, 1 ≤ k ∧
      (Nat.size (oscillate^[k] 4) < Nat.size 4 ∨ oscillate^[k] 4 < 4) := by
  rintro ⟨k, _hk, hsize | hvalue⟩
  · rw [oscillate_same_size k] at hsize
    exact Nat.lt_irrefl _ hsize
  · rw [oscillate_iterate_four] at hvalue
    by_cases hk : k % 2 = 0 <;> simp [hk] at hvalue

/-- The conjunction packages the precise failed inference. -/
theorem good_blocks_without_carry :
    (∀ n : ℕ, n = 4 ∨ n = 5 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧ Good (oscillate^[k] n)) ∧
    (∀ n : ℕ, Good n → oscillate n < n) ∧
    (∀ k : ℕ, Nat.size (oscillate^[k] 4) = Nat.size 4) ∧
    ¬ ∃ k : ℕ, 1 ≤ k ∧
      (Nat.size (oscillate^[k] 4) < Nat.size 4 ∨ oscillate^[k] 4 < 4) := by
  exact ⟨fun _ hn => bounded_good_event hn, fun _ hn => local_descent_at_good hn,
    oscillate_same_size, no_size_or_value_descent_from_four⟩

#print axioms good_blocks_without_carry

end CollatzResidueSieve256Audit.Countermodels
