import Mathlib

set_option warningAsError true
set_option autoImplicit false

/-!
# Exact bit-length dynamics of one accelerated Collatz step

`bitLength` is `Nat.size`, not a logarithm.  The even-step formula includes
zero.  For odd positive inputs the new size is exactly the old size or its
successor, and both alternatives have exact tests in terms of `3 * n + 1`.
No orbit or convergence assertion is made here.
-/

namespace CollatzLevel5BitLength

/-- Binary bit length, characterized by `Nat.size_le` and `Nat.lt_size_self`. -/
abbrev bitLength (n : ℕ) : ℕ := Nat.size n

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Exact doubling equation after an even accelerated step. -/
theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    2 * acceleratedStep n = n := by
  unfold acceleratedStep
  rw [if_pos hn]
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have h := Nat.div_mul_cancel hdiv
  omega

/-- Exact doubling equation after an odd accelerated step. -/
theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    2 * acceleratedStep n = 3 * n + 1 := by
  unfold acceleratedStep
  rw [if_neg (by omega)]
  have hdiv : 2 ∣ 3 * n + 1 := by omega
  have h := Nat.div_mul_cancel hdiv
  omega

/-- Halving an even natural decreases its bit length by exactly one.
At zero both sides are zero because natural subtraction is truncated. -/
theorem size_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    Nat.size (acceleratedStep n) = Nat.size n - 1 := by
  by_cases hzero : n = 0
  · subst n
    decide
  have hnpos : 0 < n := Nat.pos_of_ne_zero hzero
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have htwo : 2 ≤ n := by omega
  have hqpos : 0 < n / 2 := Nat.div_pos htwo (by norm_num)
  have hmul : n / 2 * 2 = n := Nat.div_mul_cancel hdiv
  have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
    calc
      Nat.size n = Nat.size (n / 2 * 2) := congrArg Nat.size hmul.symm
      _ = Nat.size (n / 2) + 1 := by
        simpa [Nat.shiftLeft_eq_mul_pow] using
          (Nat.size_shiftLeft (m := n / 2) (Nat.ne_of_gt hqpos) 1)
  have hstep : acceleratedStep n = n / 2 := by simp [acceleratedStep, hn]
  rw [hstep, hsize]
  omega

/-- An odd accelerated step strictly increases the input. -/
theorem lt_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    n < acceleratedStep n := by
  have hdouble := two_mul_acceleratedStep_of_odd hn
  omega

/-- After an odd step, the old bit length is a lower bound and its successor
is an upper bound.  Positivity is retained as an explicit interface hypothesis,
although oddness already implies it. -/
theorem size_acceleratedStep_bounds_of_odd_pos {n : ℕ} (_hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size n ≤ Nat.size (acceleratedStep n) ∧
      Nat.size (acceleratedStep n) ≤ Nat.size n + 1 := by
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hgrow := lt_acceleratedStep_of_odd hodd
  have hlower : Nat.size n ≤ Nat.size (acceleratedStep n) :=
    Nat.size_le_size (Nat.le_of_lt hgrow)
  have hnlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have hpow : 2 * 2 ^ (Nat.size n + 1) = 4 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hupperlt : acceleratedStep n < 2 ^ (Nat.size n + 1) := by
    omega
  exact ⟨hlower, Nat.size_le.mpr hupperlt⟩

/-- The odd-step size has exactly the two possible values. -/
theorem size_acceleratedStep_eq_or_eq_add_one_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size (acceleratedStep n) = Nat.size n ∨
      Nat.size (acceleratedStep n) = Nat.size n + 1 := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  omega

/-- Exact overflow characterization of the size-increasing odd case. -/
theorem size_acceleratedStep_eq_add_one_iff_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size (acceleratedStep n) = Nat.size n + 1 ↔
      2 ^ (Nat.size n + 1) ≤ 3 * n + 1 := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  constructor
  · intro hsize
    have hlt : Nat.size n < Nat.size (acceleratedStep n) := by omega
    have hle : 2 ^ Nat.size n ≤ acceleratedStep n := Nat.lt_size.mp hlt
    omega
  · intro hoverflow
    have hle : 2 ^ Nat.size n ≤ acceleratedStep n := by omega
    have hlt : Nat.size n < Nat.size (acceleratedStep n) := Nat.lt_size.mpr hle
    omega

/-- Exact non-overflow characterization of the size-preserving odd case. -/
theorem size_acceleratedStep_eq_iff_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size (acceleratedStep n) = Nat.size n ↔
      3 * n + 1 < 2 ^ (Nat.size n + 1) := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  constructor
  · intro hsize
    have hlt : acceleratedStep n < 2 ^ Nat.size n := by
      rw [← hsize]
      exact Nat.lt_size_self _
    omega
  · intro hnonoverflow
    have hlt : acceleratedStep n < 2 ^ Nat.size n := by omega
    have hle : Nat.size (acceleratedStep n) ≤ Nat.size n := Nat.size_le.mpr hlt
    omega

/-- The size increases exactly on overflow and stays fixed exactly otherwise. -/
theorem size_acceleratedStep_cases_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    (2 ^ (Nat.size n + 1) ≤ 3 * n + 1 ∧
        Nat.size (acceleratedStep n) = Nat.size n + 1) ∨
      (3 * n + 1 < 2 ^ (Nat.size n + 1) ∧
        Nat.size (acceleratedStep n) = Nat.size n) := by
  by_cases hoverflow : 2 ^ (Nat.size n + 1) ≤ 3 * n + 1
  · exact Or.inl ⟨hoverflow,
      (size_acceleratedStep_eq_add_one_iff_of_odd_pos hn hodd).mpr hoverflow⟩
  · have hnonoverflow : 3 * n + 1 < 2 ^ (Nat.size n + 1) := by omega
    exact Or.inr ⟨hnonoverflow,
      (size_acceleratedStep_eq_iff_of_odd_pos hn hodd).mpr hnonoverflow⟩

/-! The requested boundary tests, including both odd alternatives and zero. -/

theorem test_zero :
    acceleratedStep 0 = 0 ∧ Nat.size (acceleratedStep 0) = Nat.size 0 - 1 := by
  decide

theorem test_one :
    Nat.size 1 = 1 ∧ Nat.size (acceleratedStep 1) = 2 ∧
      2 ^ (Nat.size 1 + 1) = 3 * 1 + 1 := by
  decide

theorem test_three :
    Nat.size 3 = 2 ∧ Nat.size (acceleratedStep 3) = 3 ∧
      2 ^ (Nat.size 3 + 1) < 3 * 3 + 1 := by
  decide

theorem test_five :
    Nat.size 5 = 3 ∧ Nat.size (acceleratedStep 5) = 4 ∧
      2 ^ (Nat.size 5 + 1) = 3 * 5 + 1 := by
  decide

theorem test_nine :
    Nat.size 9 = 4 ∧ Nat.size (acceleratedStep 9) = 4 ∧
      3 * 9 + 1 < 2 ^ (Nat.size 9 + 1) := by
  decide

#print axioms CollatzLevel5BitLength.size_acceleratedStep_of_even
#print axioms CollatzLevel5BitLength.size_acceleratedStep_bounds_of_odd_pos
#print axioms CollatzLevel5BitLength.size_acceleratedStep_eq_or_eq_add_one_of_odd_pos
#print axioms CollatzLevel5BitLength.size_acceleratedStep_eq_add_one_iff_of_odd_pos
#print axioms CollatzLevel5BitLength.size_acceleratedStep_eq_iff_of_odd_pos
#print axioms CollatzLevel5BitLength.size_acceleratedStep_cases_of_odd_pos
#print axioms CollatzLevel5BitLength.test_zero
#print axioms CollatzLevel5BitLength.test_one
#print axioms CollatzLevel5BitLength.test_three
#print axioms CollatzLevel5BitLength.test_five
#print axioms CollatzLevel5BitLength.test_nine

end CollatzLevel5BitLength
