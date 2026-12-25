import Mathlib

set_option warningAsError true

namespace CollatzCarryBarrier

/-- The carry emitted by the low `p` bits in the map `n ↦ 3*n+1`. -/
def carry (p lo : ℕ) : ℕ := (3 * lo + 1) / 2 ^ p

/-- Division with remainder at a positional cut. -/
theorem positional_cut (n p : ℕ) :
    n = (n / 2 ^ p) * 2 ^ p + n % 2 ^ p := by
  simpa [Nat.mul_comm] using (Nat.div_add_mod n (2 ^ p)).symm

/-- The low-part carry is at most two; no parity hypothesis is needed. -/
theorem carry_le_two {p lo : ℕ} (hlo : lo < 2 ^ p) : carry p lo ≤ 2 := by
  apply (Nat.div_le_iff_le_mul (Nat.two_pow_pos p)).2
  omega

/-- The carry takes only the values zero, one, and two. -/
theorem carry_eq_zero_or_one_or_two {p lo : ℕ} (hlo : lo < 2 ^ p) :
    carry p lo = 0 ∨ carry p lo = 1 ∨ carry p lo = 2 := by
  have h := carry_le_two hlo
  omega

/-- Exact affine formula across a positional cut. -/
theorem three_mul_add_one_positional_cut (n p : ℕ) :
    3 * n + 1 =
      (3 * (n / 2 ^ p) + carry p (n % 2 ^ p)) * 2 ^ p +
        (3 * (n % 2 ^ p) + 1) % 2 ^ p := by
  calc
    3 * n + 1 = 3 * ((n / 2 ^ p) * 2 ^ p + n % 2 ^ p) + 1 :=
      congrArg (fun m : ℕ => 3 * m + 1) (positional_cut n p)
    _ = (3 * (n / 2 ^ p)) * 2 ^ p + (3 * (n % 2 ^ p) + 1) := by ring
    _ = (3 * (n / 2 ^ p)) * 2 ^ p +
        (2 ^ p * carry p (n % 2 ^ p) + (3 * (n % 2 ^ p) + 1) % 2 ^ p) := by
      simp only [carry, Nat.div_add_mod]
    _ = (3 * (n / 2 ^ p) + carry p (n % 2 ^ p)) * 2 ^ p +
        (3 * (n % 2 ^ p) + 1) % 2 ^ p := by ring

/-- The same cut formula with the carry definition unfolded. -/
theorem three_mul_add_one_positional_cut_direct (n p : ℕ) :
    3 * n + 1 =
      (3 * (n / 2 ^ p) + (3 * (n % 2 ^ p) + 1) / 2 ^ p) * 2 ^ p +
        (3 * (n % 2 ^ p) + 1) % 2 ^ p := by
  simpa only [carry] using three_mul_add_one_positional_cut n p

/-- Quotient above a positional cut. -/
theorem three_mul_add_one_div_two_pow (n p : ℕ) :
    (3 * n + 1) / 2 ^ p = 3 * (n / 2 ^ p) + carry p (n % 2 ^ p) := by
  have hrem : (3 * (n % 2 ^ p) + 1) % 2 ^ p < 2 ^ p :=
    Nat.mod_lt _ (Nat.two_pow_pos p)
  calc
    (3 * n + 1) / 2 ^ p =
        ((3 * (n / 2 ^ p) + carry p (n % 2 ^ p)) * 2 ^ p +
          (3 * (n % 2 ^ p) + 1) % 2 ^ p) / 2 ^ p :=
      congrArg (fun m : ℕ => m / 2 ^ p) (three_mul_add_one_positional_cut n p)
    _ = 3 * (n / 2 ^ p) + carry p (n % 2 ^ p) +
        (3 * (n % 2 ^ p) + 1) % 2 ^ p / 2 ^ p := by
      rw [Nat.mul_comm]
      exact Nat.mul_add_div (Nat.two_pow_pos p) _ _
    _ = 3 * (n / 2 ^ p) + carry p (n % 2 ^ p) := by
      rw [Nat.div_eq_of_lt hrem, Nat.add_zero]

/-- Residue below a positional cut. -/
theorem three_mul_add_one_mod_two_pow (n p : ℕ) :
    (3 * n + 1) % 2 ^ p = (3 * (n % 2 ^ p) + 1) % 2 ^ p := by
  have hrem : (3 * (n % 2 ^ p) + 1) % 2 ^ p < 2 ^ p :=
    Nat.mod_lt _ (Nat.two_pow_pos p)
  calc
    (3 * n + 1) % 2 ^ p =
        ((3 * (n / 2 ^ p) + carry p (n % 2 ^ p)) * 2 ^ p +
          (3 * (n % 2 ^ p) + 1) % 2 ^ p) % 2 ^ p :=
      congrArg (fun m : ℕ => m % 2 ^ p) (three_mul_add_one_positional_cut n p)
    _ = ((3 * (n % 2 ^ p) + 1) % 2 ^ p) % 2 ^ p := by
      rw [Nat.add_comm]
      exact Nat.add_mul_mod_self_right _ _ _
    _ = (3 * (n % 2 ^ p) + 1) % 2 ^ p := Nat.mod_eq_of_lt hrem

/-- The carry belongs to the explicit three-element finite set. -/
theorem carry_mem_zero_one_two {p lo : ℕ} (hlo : lo < 2 ^ p) :
    carry p lo ∈ ({0, 1, 2} : Finset ℕ) := by
  simpa only [Finset.mem_insert, Finset.mem_singleton] using
    carry_eq_zero_or_one_or_two hlo

/-- Oddness gives the required bound on the low part, so the general cut formula
has carry at most two. -/
theorem odd_carry_le_two {n p : ℕ} (_hn : Odd n) : carry p (n % 2 ^ p) ≤ 2 :=
  carry_le_two (Nat.mod_lt _ (Nat.two_pow_pos p))

/-- The complete positional-cut package in the odd case.  The formula and the
carry bound are in fact valid without either oddness or `1 ≤ p`. -/
theorem odd_positional_cut {n p : ℕ} (_hp : 1 ≤ p) (_hn : Odd n) :
    n = (n / 2 ^ p) * 2 ^ p + n % 2 ^ p ∧
      3 * n + 1 =
        (3 * (n / 2 ^ p) + carry p (n % 2 ^ p)) * 2 ^ p +
          (3 * (n % 2 ^ p) + 1) % 2 ^ p ∧
      carry p (n % 2 ^ p) ∈ ({0, 1, 2} : Finset ℕ) := by
  exact ⟨positional_cut n p, three_mul_add_one_positional_cut n p,
    carry_mem_zero_one_two (Nat.mod_lt _ (Nat.two_pow_pos p))⟩

/-- At the one-bit cut, oddness forces the carry to be exactly two. -/
theorem carry_eq_two_of_odd_at_one {n : ℕ} (hn : Odd n) : carry 1 (n % 2 ^ 1) = 2 := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  simp [carry, hmod]

end CollatzCarryBarrier

#print axioms CollatzCarryBarrier.positional_cut
#print axioms CollatzCarryBarrier.carry_le_two
#print axioms CollatzCarryBarrier.carry_eq_zero_or_one_or_two
#print axioms CollatzCarryBarrier.three_mul_add_one_positional_cut
#print axioms CollatzCarryBarrier.three_mul_add_one_positional_cut_direct
#print axioms CollatzCarryBarrier.three_mul_add_one_div_two_pow
#print axioms CollatzCarryBarrier.three_mul_add_one_mod_two_pow
#print axioms CollatzCarryBarrier.carry_mem_zero_one_two
#print axioms CollatzCarryBarrier.odd_carry_le_two
#print axioms CollatzCarryBarrier.odd_positional_cut
#print axioms CollatzCarryBarrier.carry_eq_two_of_odd_at_one
