import Mathlib

set_option warningAsError true

/-!
# Level 14: the double-zero carry barrier

This file isolates the one-affine-step high-bit statement. It proves only a
statement about `3 * n + 1`; it does not assert anything about an iterated
accelerated orbit or about Collatz convergence.
-/

namespace Collatz.Level14

/-- The low part of `3 * n + 1` contributes a carry of at most two. -/
theorem affine_carry_le_two (n p : ℕ) :
    (3 * (n % 2 ^ p) + 1) / 2 ^ p ≤ 2 := by
  have hP : 0 < 2 ^ p := Nat.two_pow_pos p
  have hlo : n % 2 ^ p < 2 ^ p := Nat.mod_lt _ hP
  have hnum : 3 * (n % 2 ^ p) + 1 < 3 * 2 ^ p := by omega
  have hlt : (3 * (n % 2 ^ p) + 1) / 2 ^ p < 3 :=
    (Nat.div_lt_iff_lt_mul hP).2 hnum
  omega

/-- The carry and remainder together remain strictly below the `p + 2` cut. -/
theorem affine_low_block_lt (n p : ℕ) :
    (3 * (n % 2 ^ p) + 1) / 2 ^ p * 2 ^ p +
      (3 * (n % 2 ^ p) + 1) % 2 ^ p < 2 ^ (p + 2) := by
  have hP : 0 < 2 ^ p := Nat.two_pow_pos p
  have hr : (3 * (n % 2 ^ p) + 1) % 2 ^ p < 2 ^ p := Nat.mod_lt _ hP
  have hcarry : (3 * (n % 2 ^ p) + 1) / 2 ^ p ≤ 2 := affine_carry_le_two n p
  have hmul : (3 * (n % 2 ^ p) + 1) / 2 ^ p * 2 ^ p ≤ 2 * 2 ^ p :=
    Nat.mul_le_mul_right _ hcarry
  rw [Nat.pow_add]
  norm_num
  omega

/-- Exact positional cut for one affine step. No parity hypothesis is needed. -/
theorem affine_positional_cut (n p : ℕ) :
    3 * n + 1 =
      (3 * (n / 2 ^ p) + (3 * (n % 2 ^ p) + 1) / 2 ^ p) * 2 ^ p +
        (3 * (n % 2 ^ p) + 1) % 2 ^ p := by
  calc
    3 * n + 1 = 3 * (2 ^ p * (n / 2 ^ p) + n % 2 ^ p) + 1 := by
      rw [Nat.div_add_mod]
    _ = 3 * (2 ^ p * (n / 2 ^ p)) + (3 * (n % 2 ^ p) + 1) := by ring
    _ = 3 * (2 ^ p * (n / 2 ^ p)) +
        (2 ^ p * ((3 * (n % 2 ^ p) + 1) / 2 ^ p) +
          (3 * (n % 2 ^ p) + 1) % 2 ^ p) := by
      rw [Nat.div_add_mod]
    _ = (3 * (n / 2 ^ p) + (3 * (n % 2 ^ p) + 1) / 2 ^ p) * 2 ^ p +
        (3 * (n % 2 ^ p) + 1) % 2 ^ p := by ring

/-- Dividing the high part by four discards the carry, which is below four. -/
theorem affine_high_div_four {hi carry : ℕ} (hzero : hi % 4 = 0)
    (hcarry : carry < 4) :
    (3 * hi + carry) / 4 = 3 * (hi / 4) := by
  have hhi : hi = 4 * (hi / 4) := by
    have h := Nat.div_add_mod hi 4
    omega
  have hnormal : 3 * hi + carry = 4 * (3 * (hi / 4)) + carry := by omega
  rw [hnormal, Nat.mul_add_div (by norm_num : 0 < 4),
    Nat.div_eq_of_lt hcarry, Nat.add_zero]

/--
The double-zero condition makes all bits of `3 * n + 1` at positions at least
`p + 2` equal to the corresponding bits of `3 * ((n / 2 ^ p) / 4)`.

The oddness and positivity hypotheses are retained for the Level-14 interface;
the arithmetic in fact needs neither one. In particular this theorem is not a
claim about later accelerated-orbit steps.
-/
theorem double_zero_blocks_carry_cascade {n p : ℕ} (_hn : Odd n) (_hp : 1 ≤ p)
    (hzero : (n / 2 ^ p) % 4 = 0) :
    (3 * (n / 2 ^ p) + (3 * (n % 2 ^ p) + 1) / 2 ^ p) / 4 =
        3 * ((n / 2 ^ p) / 4) ∧
      ∀ j : ℕ, p + 2 ≤ j →
        (3 * n + 1).testBit j =
          (3 * ((n / 2 ^ p) / 4)).testBit (j - (p + 2)) := by
  let hi := n / 2 ^ p
  let carry := (3 * (n % 2 ^ p) + 1) / 2 ^ p
  let r := (3 * (n % 2 ^ p) + 1) % 2 ^ p
  have hcarry : carry ≤ 2 := affine_carry_le_two n p
  have hquot : (3 * hi + carry) / 4 = 3 * (hi / 4) :=
    affine_high_div_four hzero (by omega)
  refine ⟨hquot, ?_⟩
  have hnormal : 3 * n + 1 = 2 ^ (p + 2) * (3 * (hi / 4)) + (carry * 2 ^ p + r) := by
    calc
      3 * n + 1 = (3 * hi + carry) * 2 ^ p + r := affine_positional_cut n p
      _ = (4 * (3 * (hi / 4)) + carry) * 2 ^ p + r := by
        have hhi : hi = 4 * (hi / 4) := by
          have h := Nat.div_add_mod hi 4
          change hi % 4 = 0 at hzero
          omega
        have hnormal' : 3 * hi + carry = 4 * (3 * (hi / 4)) + carry := by omega
        exact congrArg (fun a : ℕ => a * 2 ^ p + r) hnormal'
      _ = 2 ^ (p + 2) * (3 * (hi / 4)) + (carry * 2 ^ p + r) := by
        rw [Nat.pow_add]
        norm_num
        ring
  have hlow : carry * 2 ^ p + r < 2 ^ (p + 2) := affine_low_block_lt n p
  intro j hj
  rw [hnormal, Nat.testBit_two_pow_mul_add _ hlow j, if_neg (Nat.not_lt_of_ge hj)]

/-- The same high-bit formula with the bit index shifted, avoiding subtraction. -/
theorem double_zero_blocks_carry_cascade_shifted {n p : ℕ} (hn : Odd n) (hp : 1 ≤ p)
    (hzero : (n / 2 ^ p) % 4 = 0) (k : ℕ) :
    (3 * n + 1).testBit (k + (p + 2)) =
      (3 * ((n / 2 ^ p) / 4)).testBit k := by
  have h := (double_zero_blocks_carry_cascade hn hp hzero).2 (k + (p + 2)) (by omega)
  simpa using h

/-- At a fixed cut, equal quartered high parts give literally equal high bits. -/
theorem double_zero_high_testBit_independent {n m p j : ℕ}
    (hn : Odd n) (hm : Odd m) (hp : 1 ≤ p)
    (hzeron : (n / 2 ^ p) % 4 = 0) (hzerom : (m / 2 ^ p) % 4 = 0)
    (hq : (n / 2 ^ p) / 4 = (m / 2 ^ p) / 4) (hj : p + 2 ≤ j) :
    (3 * n + 1).testBit j = (3 * m + 1).testBit j := by
  rw [(double_zero_blocks_carry_cascade hn hp hzeron).2 j hj,
    (double_zero_blocks_carry_cascade hm hp hzerom).2 j hj, hq]

end Collatz.Level14

#print axioms Collatz.Level14.affine_carry_le_two
#print axioms Collatz.Level14.affine_low_block_lt
#print axioms Collatz.Level14.affine_positional_cut
#print axioms Collatz.Level14.affine_high_div_four
#print axioms Collatz.Level14.double_zero_blocks_carry_cascade
#print axioms Collatz.Level14.double_zero_blocks_carry_cascade_shifted
#print axioms Collatz.Level14.double_zero_high_testBit_independent
