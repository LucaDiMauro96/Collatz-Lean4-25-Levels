import Mathlib

set_option warningAsError true

namespace CollatzTransferOperator

/-- The canonical length-`K` binary representative of a natural number whose
binary size is at most `K`.  No remainder operation is needed: `Nat.size_le`
is exactly the required strict bound. -/
def finiteSupport (K n : ℕ) (hK : Nat.size n ≤ K) : Fin (2 ^ K) :=
  ⟨n, Nat.size_le.mp hK⟩

/-- The strict bound behind `finiteSupport`, exposed separately for integration. -/
theorem finiteSupport_bound {K n : ℕ} (hK : Nat.size n ≤ K) : n < 2 ^ K :=
  Nat.size_le.mp hK

@[simp] theorem finiteSupport_val (K n : ℕ) (hK : Nat.size n ≤ K) :
    (finiteSupport K n hK).val = n :=
  rfl

/-- The canonical representative agrees with reduction modulo `2 ^ K`. -/
theorem finiteSupport_val_eq_mod (K n : ℕ) (hK : Nat.size n ≤ K) :
    (finiteSupport K n hK).val = n % 2 ^ K := by
  rw [finiteSupport_val, Nat.mod_eq_of_lt (finiteSupport_bound hK)]

/-- Every bit at or above the binary size vanishes.  This is stronger than the
requested statement, which needs only positions below `K`. -/
theorem finiteSupport_testBit (K n : ℕ) (hK : Nat.size n ≤ K)
    {i : ℕ} (hi : Nat.size n ≤ i) :
    (finiteSupport K n hK).val.testBit i = false := by
  exact Nat.testBit_eq_false_of_lt (Nat.size_le.mp hi)

/-- A `Fin` representative with underlying value `n` is necessarily the
canonical one. -/
theorem finiteSupport_unique (K n : ℕ) (hK : Nat.size n ≤ K)
    {x : Fin (2 ^ K)} (hx : x.val = n) :
    x = finiteSupport K n hK := by
  apply Fin.ext
  simpa only [finiteSupport_val] using hx

/-- Packaged finite-support statement.  Positivity is included exactly as in
the interface, although the construction and all three properties also hold
without it. -/
theorem finiteSupport_exists_unique {K n : ℕ} (_hn : 0 < n)
    (hK : Nat.size n ≤ K) :
    ∃! x : Fin (2 ^ K),
      x.val = n ∧
        ∀ i : ℕ, Nat.size n ≤ i → i < K → x.val.testBit i = false := by
  refine ⟨finiteSupport K n hK, ⟨rfl, ?_⟩, ?_⟩
  · intro i hi _hiK
    exact finiteSupport_testBit K n hK hi
  · intro y hy
    exact finiteSupport_unique K n hK hy.1

end CollatzTransferOperator
#print axioms CollatzTransferOperator.finiteSupport
#print axioms CollatzTransferOperator.finiteSupport_bound
#print axioms CollatzTransferOperator.finiteSupport_val
#print axioms CollatzTransferOperator.finiteSupport_val_eq_mod
#print axioms CollatzTransferOperator.finiteSupport_testBit
#print axioms CollatzTransferOperator.finiteSupport_unique
#print axioms CollatzTransferOperator.finiteSupport_exists_unique
