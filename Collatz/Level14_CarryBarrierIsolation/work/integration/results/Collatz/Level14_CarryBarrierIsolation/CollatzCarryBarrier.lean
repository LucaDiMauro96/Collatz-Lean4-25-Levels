import Mathlib

set_option warningAsError true
-- Needed only for nested ordinary reduction of the 129-entry certificates.
-- This does not alter kernel checking or skip any proof obligation.
set_option maxRecDepth 100000

/-! # Level 14: carry-barrier isolation

This autonomous module combines five independently checked interfaces.  The
finite contraction theorem is restricted to `3 ≤ n < 16384`.  Conditional
closure retains `UniformNegativeDrift` as an explicit premise; neither that
premise nor either Collatz conjecture is asserted unconditionally.
-/


namespace Nat

/-- The number of one bits, using the canonical local definition for this level. -/
def popCount (n : Nat) : Nat := n.bits.count true

end Nat

namespace CollatzCarryBarrier

/-! ## Positional cut and one-affine-step carry barrier

The high-bit theorem concerns `3*n+1` only.  It does not assert an iterated
accelerated-orbit cascade, value descent, uniform drift, or convergence. -/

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

/-- In the odd case, the general carry bound specializes to the low part. -/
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


/-- One accelerated Collatz step. -/
def acceleratedStep (n : Nat) : Nat :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The `k`-th iterate of the accelerated step. -/
def acceleratedOrbit (n k : Nat) : Nat := acceleratedStep^[k] n

/-- Hamming weight of the Gray-code word `n XOR (n >> 1)`. -/
def bitIslands (n : Nat) : Nat := Nat.popCount (n ^^^ (n >>> 1))

/-- The selected finite-range potential; no drift outside the certified range is asserted. -/
def barrierPotential (n : Nat) : Nat :=
  Nat.size n + Nat.popCount n + bitIslands n

/-- A witness for the exact finite contraction goal. -/
def GoodAt (n k : Nat) : Prop :=
  1 ≤ k ∧ k ≤ 15 * Nat.size n ∧
    barrierPotential (acceleratedOrbit n k) < barrierPotential n

instance decidableGoodAt (n k : Nat) : Decidable (GoodAt n k) := by
  unfold GoodAt
  infer_instance

/-- Check one consecutive, explicitly supplied block of at most 129 witnesses. -/
def checkChunk (start : Nat) : List Nat → Bool
  | [] => true
  | k :: ks => decide (GoodAt start k) && checkChunk (start + 1) ks

/-- The mathematical meaning of a checked consecutive block. -/
def ChunkValid (start : Nat) : List Nat → Prop
  | [] => True
  | k :: ks => GoodAt start k ∧ ChunkValid (start + 1) ks

theorem checkChunk_sound : ∀ {start : Nat} {ks : List Nat},
    checkChunk start ks = true → ChunkValid start ks
  | _, [] => fun _ => trivial
  | _, k :: ks => by
      intro h
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1, checkChunk_sound h.2⟩

theorem ChunkValid.in_range {start : Nat} {ks : List Nat}
    (hvalid : ChunkValid start ks) {n : Nat}
    (hlo : start ≤ n) (hhi : n < start + ks.length) : ∃ k, GoodAt n k := by
  induction ks generalizing start with
  | nil =>
      simp only [List.length_nil, Nat.add_zero] at hhi
      omega
  | cons k ks ih =>
      by_cases h : n = start
      · subst n
        exact ⟨k, hvalid.1⟩
      · have hlo' : start + 1 ≤ n := by omega
        have hhi' : n < (start + 1) + ks.length := by
          simp only [List.length_cons] at hhi
          omega
        exact ih hvalid.2 hlo' hhi'

/-- Total number of starts covered by a list of consecutive blocks. -/
def totalLength : List (List Nat) → Nat
  | [] => 0
  | ks :: css => ks.length + totalLength css

/-- All blocks are valid and their starts follow one another without gaps. -/
def ChunksValid (start : Nat) : List (List Nat) → Prop
  | [] => True
  | ks :: css => ChunkValid start ks ∧ ChunksValid (start + ks.length) css

theorem ChunksValid.in_range {start : Nat} {css : List (List Nat)}
    (hvalid : ChunksValid start css) {n : Nat}
    (hlo : start ≤ n) (hhi : n < start + totalLength css) : ∃ k, GoodAt n k := by
  induction css generalizing start with
  | nil =>
      simp only [totalLength, Nat.add_zero] at hhi
      omega
  | cons ks css ih =>
      by_cases h : n < start + ks.length
      · exact ChunkValid.in_range hvalid.1 hlo h
      · have hlo' : start + ks.length ≤ n := by omega
        have hhi' : n < (start + ks.length) + totalLength css := by
          simp only [totalLength] at hhi
          omega
        exact ih hvalid.2 hlo' hhi'

/-
Finite data. There are 125 blocks of 129 entries followed by two blocks of
128 entries. Entry `i` of a block beginning at `s` is the earliest positive
`k` for start `s+i` at which `barrierPotential` strictly decreases. Every
block is checked independently by ordinary kernel reduction; there is no
single enumeration of the whole interval.
-/
def chunk000 : List Nat :=
  [
    5, 1, 1, 1, 9, 1, 2, 1, 6, 1, 3, 1, 8, 1, 5, 1,
    4, 1, 1, 1, 5, 1, 6, 1, 3, 1, 3, 1, 62, 1, 8, 1,
    4, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 55, 1, 3, 1,
    4, 1, 1, 1, 60, 1, 3, 1, 3, 1, 3, 1, 57, 1, 5, 1,
    5, 1, 1, 1, 54, 1, 2, 1, 1, 1, 1, 1, 8, 1, 2, 1,
    4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 11, 1, 64, 1,
    2, 1, 1, 1, 42, 1, 2, 1, 1, 1, 2, 1, 31, 1, 3, 1,
    3, 1, 1, 1, 6, 1, 47, 1, 9, 1, 3, 1, 17, 1, 66, 1,
    6]
theorem chunk000_check : checkChunk 3 chunk000 = true := by
  decide
def chunk001 : List Nat :=
  [
    1, 1, 1, 9, 1, 2, 1, 5, 1, 3, 1, 10, 1, 5, 1, 4,
    1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 21, 1, 2, 1, 3,
    1, 1, 1, 28, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 4,
    1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 14, 1, 8, 1, 5,
    1, 3, 1, 20, 1, 3, 1, 6, 1, 3, 1, 6, 1, 4, 1, 4,
    1, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1, 30, 1, 21, 1, 2,
    1, 3, 1, 10, 1, 3, 1, 1, 1, 2, 1, 19, 1, 3, 1, 4,
    1, 1, 1, 5, 1, 9, 1, 27, 1, 3, 1, 16, 1, 10, 1, 7,
    1]
theorem chunk001_check : checkChunk 132 chunk001 = true := by
  decide
def chunk002 : List Nat :=
  [
    1, 1, 37, 1, 2, 1, 4, 1, 3, 1, 9, 1, 5, 1, 8, 1,
    1, 1, 4, 1, 6, 1, 13, 1, 3, 1, 13, 1, 7, 1, 4, 1,
    1, 1, 8, 1, 2, 1, 1, 1, 1, 1, 1, 1, 5, 1, 5, 1,
    1, 1, 3, 1, 3, 1, 3, 1, 1, 1, 10, 1, 2, 1, 5, 1,
    1, 1, 21, 1, 2, 1, 1, 1, 1, 1, 8, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1,
    1, 1, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 3, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 12, 1, 11, 1, 8, 1,
    3]
theorem chunk002_check : checkChunk 261 chunk002 = true := by
  decide
def chunk003 : List Nat :=
  [
    1, 6, 1, 16, 1, 6, 1, 4, 1, 10, 1, 3, 1, 3, 1, 1,
    1, 5, 1, 7, 1, 3, 1, 3, 1, 15, 1, 7, 1, 3, 1, 1,
    1, 11, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1,
    1, 5, 1, 3, 1, 3, 1, 2, 1, 42, 1, 18, 1, 5, 1, 4,
    1, 2, 1, 3, 1, 3, 1, 4, 1, 10, 1, 3, 1, 2, 1, 1,
    1, 1, 1, 2, 1, 3, 1, 2, 1, 9, 1, 13, 1, 2, 1, 3,
    1, 18, 1, 9, 1, 1, 1, 2, 1, 28, 1, 3, 1, 4, 1, 1,
    1, 7, 1, 6, 1, 6, 1, 3, 1, 20, 1, 13, 1, 10, 1, 1,
    1]
theorem chunk003_check : checkChunk 390 chunk003 = true := by
  decide
def chunk004 : List Nat :=
  [
    18, 1, 2, 1, 8, 1, 3, 1, 36, 1, 6, 1, 5, 1, 1, 1,
    3, 1, 5, 1, 6, 1, 3, 1, 15, 1, 9, 1, 5, 1, 1, 1,
    6, 1, 2, 1, 1, 1, 1, 1, 11, 1, 4, 1, 5, 1, 1, 1,
    5, 1, 3, 1, 3, 1, 3, 1, 11, 1, 6, 1, 5, 1, 2, 1,
    8, 1, 7, 1, 1, 1, 2, 1, 8, 1, 4, 1, 4, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 4, 1, 1, 1,
    4, 1, 1, 1, 1, 1, 1, 1, 11, 1, 3, 1, 3, 1, 1, 1,
    5, 1, 5, 1, 4, 1, 1, 1, 24, 1, 2, 1, 6, 1, 1, 1,
    8]
theorem chunk004_check : checkChunk 519 chunk004 = true := by
  decide
def chunk005 : List Nat :=
  [
    1, 2, 1, 1, 1, 2, 1, 7, 1, 4, 1, 4, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 40, 1, 2, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 2,
    1, 2, 1, 1, 1, 1, 1, 6, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 25,
    1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 1,
    1, 2, 1, 1, 1, 1, 1, 18, 1, 10, 1, 10, 1, 3, 1, 28,
    1]
theorem chunk005_check : checkChunk 648 chunk005 = true := by
  decide
def chunk006 : List Nat :=
  [
    10, 1, 8, 1, 4, 1, 5, 1, 7, 1, 7, 1, 1, 1, 6, 1,
    14, 1, 45, 1, 4, 1, 13, 1, 4, 1, 2, 1, 2, 1, 26, 1,
    3, 1, 1, 1, 1, 1, 5, 1, 3, 1, 4, 1, 1, 1, 6, 1,
    3, 1, 3, 1, 3, 1, 14, 1, 5, 1, 5, 1, 2, 1, 10, 1,
    7, 1, 1, 1, 2, 1, 6, 1, 3, 1, 3, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 35, 1,
    2, 1, 1, 1, 1, 1, 11, 1, 3, 1, 2, 1, 1, 1, 6, 1,
    24, 1, 4, 1, 2, 1, 42, 1, 25, 1, 8, 1, 4, 1, 8, 1,
    15]
theorem chunk006_check : checkChunk 777 chunk006 = true := by
  decide
def chunk007 : List Nat :=
  [
    1, 6, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 3,
    1, 2, 1, 4, 1, 39, 1, 4, 1, 2, 1, 2, 1, 10, 1, 3,
    1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 4, 1, 3,
    1, 3, 1, 2, 1, 10, 1, 13, 1, 5, 1, 4, 1, 11, 1, 3,
    1, 5, 1, 4, 1, 11, 1, 4, 1, 4, 1, 1, 1, 1, 1, 2,
    1, 4, 1, 2, 1, 27, 1, 26, 1, 2, 1, 3, 1, 10, 1, 21,
    1, 1, 1, 2, 1, 39, 1, 3, 1, 4, 1, 1, 1, 6, 1, 8,
    1, 10, 1, 3, 1, 20, 1, 12, 1, 12, 1, 1, 1, 11, 1, 2,
    1]
theorem chunk007_check : checkChunk 906 chunk007 = true := by
  decide
def chunk008 : List Nat :=
  [
    7, 1, 3, 1, 10, 1, 6, 1, 8, 1, 1, 1, 7, 1, 9, 1,
    20, 1, 3, 1, 82, 1, 26, 1, 6, 1, 1, 1, 4, 1, 2, 1,
    1, 1, 1, 1, 16, 1, 6, 1, 5, 1, 1, 1, 5, 1, 3, 1,
    3, 1, 3, 1, 14, 1, 6, 1, 5, 1, 2, 1, 7, 1, 8, 1,
    1, 1, 2, 1, 7, 1, 5, 1, 4, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 8, 1, 10, 1, 3, 1, 1, 1, 18, 1, 2, 1,
    1, 1, 2, 1, 11, 1, 3, 1, 2, 1, 1, 1, 5, 1, 5, 1,
    4, 1, 3, 1, 17, 1, 24, 1, 6, 1, 2, 1, 9, 1, 37, 1,
    6]
theorem chunk008_check : checkChunk 1035 chunk008 = true := by
  decide
def chunk009 : List Nat :=
  [
    1, 3, 1, 7, 1, 5, 1, 4, 1, 1, 1, 1, 1, 2, 1, 4,
    1, 2, 1, 17, 1, 26, 1, 3, 1, 1, 1, 13, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 5, 1, 6, 1, 1, 1, 4, 1, 2, 1, 1,
    1, 1, 1, 6, 1, 2, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 7, 1, 5, 1, 2, 1, 1, 1, 4, 1, 2, 1, 1,
    1, 1, 1, 26, 1, 3, 1, 4, 1, 1, 1, 3, 1, 5, 1, 6,
    1, 1, 1, 10, 1, 2, 1, 6, 1, 1, 1, 12, 1, 2, 1, 1,
    1]
theorem chunk009_check : checkChunk 1164 chunk009 = true := by
  decide
def chunk010 : List Nat :=
  [
    2, 1, 7, 1, 6, 1, 5, 1, 1, 1, 1, 1, 2, 1, 33, 1,
    2, 1, 10, 1, 4, 1, 3, 1, 1, 1, 9, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 5, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    1, 1, 14, 1, 2, 1, 5, 1, 1, 1, 7, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 5, 1, 1, 1, 5, 1, 2, 1, 1, 1,
    2]
theorem chunk010_check : checkChunk 1293 chunk010 = true := by
  decide
def chunk011 : List Nat :=
  [
    1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 7, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 7, 1, 4, 1, 2, 1, 2, 1, 3, 1, 1, 1, 2,
    1, 9, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 10, 1, 2, 1, 1, 1, 11, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 3, 1, 4, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1,
    1, 17, 1, 27, 1, 9, 1, 3, 1, 12, 1, 17, 1, 9, 1, 5,
    1]
theorem chunk011_check : checkChunk 1422 chunk011 = true := by
  decide
def chunk012 : List Nat :=
  [
    13, 1, 6, 1, 11, 1, 1, 1, 7, 1, 10, 1, 16, 1, 4, 1,
    15, 1, 8, 1, 6, 1, 2, 1, 10, 1, 19, 1, 1, 1, 2, 1,
    78, 1, 5, 1, 7, 1, 2, 1, 28, 1, 3, 1, 2, 1, 4, 1,
    12, 1, 8, 1, 3, 1, 4, 1, 15, 1, 3, 1, 5, 1, 3, 1,
    9, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    7, 1, 7, 1, 2, 1, 1, 1, 42, 1, 2, 1, 1, 1, 2, 1,
    9, 1, 3, 1, 3, 1, 1, 1, 6, 1, 6, 1, 7, 1, 3, 1,
    23, 1, 89, 1, 6, 1, 2, 1, 6, 1, 6, 1, 4, 1, 3, 1,
    7]
theorem chunk012_check : checkChunk 1551 chunk012 = true := by
  decide
def chunk013 : List Nat :=
  [
    1, 4, 1, 4, 1, 1, 1, 1, 1, 2, 1, 13, 1, 2, 1, 23,
    1, 7, 1, 2, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 8, 1, 4, 1, 2, 1, 7, 1, 3, 1, 1, 1, 2, 1, 35,
    1, 4, 1, 4, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 10,
    1, 31, 1, 2, 1, 2, 1, 17, 1, 3, 1, 1, 1, 1, 1, 15,
    1, 3, 1, 4, 1, 1, 1, 4, 1, 5, 1, 12, 1, 2, 1, 19,
    1, 9, 1, 11, 1, 4, 1, 11, 1, 24, 1, 8, 1, 4, 1, 7,
    1]
theorem chunk013_check : checkChunk 1680 chunk013 = true := by
  decide
def chunk014 : List Nat :=
  [
    5, 1, 14, 1, 2, 1, 6, 1, 24, 1, 62, 1, 4, 1, 2, 1,
    3, 1, 2, 1, 4, 1, 2, 1, 3, 1, 1, 1, 2, 1, 3, 1,
    3, 1, 3, 1, 2, 1, 5, 1, 3, 1, 2, 1, 4, 1, 12, 1,
    5, 1, 4, 1, 4, 1, 2, 1, 3, 1, 3, 1, 3, 1, 6, 1,
    3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    4, 1, 2, 1, 1, 1, 25, 1, 2, 1, 1, 1, 1, 1, 10, 1,
    3, 1, 2, 1, 1, 1, 5, 1, 5, 1, 4, 1, 2, 1, 9, 1,
    12, 1, 8, 1, 4, 1, 8, 1, 10, 1, 6, 1, 4, 1, 12, 1,
    3]
theorem chunk014_check : checkChunk 1809 chunk014 = true := by
  decide
def chunk015 : List Nat :=
  [
    1, 3, 1, 1, 1, 4, 1, 7, 1, 3, 1, 4, 1, 28, 1, 8,
    1, 3, 1, 2, 1, 27, 1, 3, 1, 1, 1, 1, 1, 1, 1, 5,
    1, 5, 1, 1, 1, 3, 1, 5, 1, 7, 1, 2, 1, 15, 1, 7,
    1, 16, 1, 4, 1, 11, 1, 3, 1, 6, 1, 4, 1, 9, 1, 4,
    1, 4, 1, 1, 1, 1, 1, 2, 1, 9, 1, 2, 1, 13, 1, 17,
    1, 2, 1, 3, 1, 5, 1, 7, 1, 1, 1, 2, 1, 12, 1, 3,
    1, 4, 1, 1, 1, 7, 1, 11, 1, 19, 1, 3, 1, 59, 1, 29,
    1, 11, 1, 1, 1, 10, 1, 2, 1, 8, 1, 3, 1, 11, 1, 8,
    1]
theorem chunk015_check : checkChunk 1938 chunk015 = true := by
  decide
def chunk016 : List Nat :=
  [
    11, 1, 1, 1, 8, 1, 13, 1, 37, 1, 3, 1, 14, 1, 15, 1,
    6, 1, 1, 1, 36, 1, 2, 1, 1, 1, 1, 1, 20, 1, 6, 1,
    7, 1, 1, 1, 21, 1, 8, 1, 9, 1, 3, 1, 81, 1, 8, 1,
    9, 1, 2, 1, 17, 1, 30, 1, 1, 1, 2, 1, 8, 1, 6, 1,
    5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 1, 20, 1,
    5, 1, 1, 1, 47, 1, 2, 1, 1, 1, 2, 1, 6, 1, 3, 1,
    3, 1, 1, 1, 9, 1, 7, 1, 7, 1, 3, 1, 20, 1, 9, 1,
    6, 1, 2, 1, 9, 1, 44, 1, 6, 1, 3, 1, 8, 1, 5, 1,
    9]
theorem chunk016_check : checkChunk 2067 chunk016 = true := by
  decide
def chunk017 : List Nat :=
  [
    1, 1, 1, 1, 1, 2, 1, 4, 1, 2, 1, 29, 1, 8, 1, 4,
    1, 1, 1, 39, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 4,
    1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 12, 1, 7, 1, 10,
    1, 3, 1, 10, 1, 5, 1, 5, 1, 3, 1, 17, 1, 5, 1, 4,
    1, 1, 1, 1, 1, 2, 1, 8, 1, 2, 1, 11, 1, 16, 1, 2,
    1, 3, 1, 4, 1, 3, 1, 1, 1, 2, 1, 40, 1, 3, 1, 4,
    1, 1, 1, 4, 1, 5, 1, 7, 1, 3, 1, 16, 1, 10, 1, 7,
    1, 2, 1, 17, 1, 9, 1, 5, 1, 3, 1, 9, 1, 5, 1, 37,
    1]
theorem chunk017_check : checkChunk 2196 chunk017 = true := by
  decide
def chunk018 : List Nat :=
  [
    1, 1, 5, 1, 6, 1, 12, 1, 3, 1, 10, 1, 7, 1, 4, 1,
    1, 1, 8, 1, 2, 1, 1, 1, 1, 1, 1, 1, 5, 1, 5, 1,
    1, 1, 3, 1, 3, 1, 3, 1, 2, 1, 17, 1, 5, 1, 5, 1,
    1, 1, 67, 1, 2, 1, 1, 1, 1, 1, 9, 1, 2, 1, 3, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 4, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 6, 1,
    1, 1, 5, 1, 2, 1, 4, 1, 3, 1, 6, 1, 5, 1, 4, 1,
    1]
theorem chunk018_check : checkChunk 2325 chunk018 = true := by
  decide
def chunk019 : List Nat :=
  [
    1, 1, 1, 2, 1, 4, 1, 1, 1, 16, 1, 2, 1, 5, 1, 1,
    1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 5, 1, 1,
    1, 1, 1, 2, 1, 1, 1, 1, 1, 16, 1, 5, 1, 6, 1, 3,
    1, 2, 1, 3, 1, 3, 1, 3, 1, 20, 1, 3, 1, 2, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 8, 1, 6, 1, 2, 1, 1,
    1, 9, 1, 2, 1, 1, 1, 1, 1, 21, 1, 3, 1, 4, 1, 1,
    1, 5, 1, 6, 1, 6, 1, 1, 1, 41, 1, 2, 1, 7, 1, 1,
    1, 9, 1, 2, 1, 1, 1, 2, 1, 8, 1, 6, 1, 5, 1, 1,
    1]
theorem chunk019_check : checkChunk 2454 chunk019 = true := by
  decide
def chunk020 : List Nat :=
  [
    1, 1, 2, 1, 4, 1, 2, 1, 13, 1, 9, 1, 6, 1, 1, 1,
    9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 5, 1, 1, 1,
    5, 1, 3, 1, 2, 1, 2, 1, 9, 1, 7, 1, 4, 1, 1, 1,
    5, 1, 2, 1, 1, 1, 1, 1, 6, 1, 2, 1, 3, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1,
    4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1,
    1, 1, 2, 1, 1, 1, 1, 1, 17, 1, 2, 1, 6, 1, 1, 1,
    9, 1, 1, 1, 1, 1, 1, 1, 8, 1, 2, 1, 3, 1, 1, 1,
    1]
theorem chunk020_check : checkChunk 2583 chunk020 = true := by
  decide
def chunk021 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 5, 1, 1, 1, 22,
    1, 2, 1, 1, 1, 2, 1, 4, 1, 4, 1, 4, 1, 1, 1, 1,
    1]
theorem chunk021_check : checkChunk 2712 chunk021 = true := by
  decide
def chunk022 : List Nat :=
  [
    2, 1, 3, 1, 2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 9, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 6, 1, 2, 1, 5, 1, 1, 1, 4, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 17, 1, 5, 1, 2, 1, 7, 1,
    41, 1, 6, 1, 3, 1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 1,
    2]
theorem chunk022_check : checkChunk 2841 chunk022 = true := by
  decide
def chunk023 : List Nat :=
  [
    1, 2, 1, 2, 1, 12, 1, 4, 1, 2, 1, 1, 1, 5, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2,
    1, 1, 1, 1, 1, 1, 1, 7, 1, 5, 1, 2, 1, 9, 1, 3,
    1, 1, 1, 2, 1, 10, 1, 4, 1, 4, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 5, 1, 2, 1, 1, 1, 5, 1, 2,
    1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 1, 1, 2,
    1, 1, 1, 1, 1, 50, 1, 14, 1, 27, 1, 3, 1, 27, 1, 19,
    1, 7, 1, 5, 1, 12, 1, 7, 1, 11, 1, 1, 1, 7, 1, 40,
    1]
theorem chunk023_check : checkChunk 2970 chunk023 = true := by
  decide
def chunk024 : List Nat :=
  [
    38, 1, 9, 1, 19, 1, 14, 1, 7, 1, 2, 1, 12, 1, 12, 1,
    1, 1, 2, 1, 10, 1, 6, 1, 7, 1, 2, 1, 15, 1, 10, 1,
    8, 1, 4, 1, 14, 1, 9, 1, 7, 1, 4, 1, 19, 1, 7, 1,
    4, 1, 3, 1, 9, 1, 5, 1, 19, 1, 1, 1, 1, 1, 2, 1,
    16, 1, 2, 1, 69, 1, 19, 1, 4, 1, 3, 1, 35, 1, 16, 1,
    13, 1, 3, 1, 16, 1, 3, 1, 2, 1, 2, 1, 2, 1, 3, 1,
    3, 1, 4, 1, 21, 1, 28, 1, 5, 1, 4, 1, 8, 1, 19, 1,
    3, 1, 4, 1, 7, 1, 3, 1, 3, 1, 1, 1, 4, 1, 7, 1,
    3]
theorem chunk024_check : checkChunk 3099 chunk024 = true := by
  decide
def chunk025 : List Nat :=
  [
    1, 3, 1, 23, 1, 4, 1, 2, 1, 1, 1, 5, 1, 2, 1, 1,
    1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 1, 1, 2, 1, 1,
    1, 1, 1, 17, 1, 8, 1, 5, 1, 3, 1, 7, 1, 3, 1, 6,
    1, 3, 1, 6, 1, 4, 1, 4, 1, 1, 1, 1, 1, 2, 1, 3,
    1, 2, 1, 7, 1, 16, 1, 2, 1, 3, 1, 6, 1, 3, 1, 1,
    1, 2, 1, 21, 1, 3, 1, 4, 1, 1, 1, 7, 1, 9, 1, 6,
    1, 3, 1, 18, 1, 8, 1, 8, 1, 2, 1, 7, 1, 4, 1, 4,
    1, 3, 1, 5, 1, 6, 1, 5, 1, 1, 1, 3, 1, 5, 1, 8,
    1]
theorem chunk025_check : checkChunk 3228 chunk025 = true := by
  decide
def chunk026 : List Nat :=
  [
    3, 1, 11, 1, 4, 1, 3, 1, 1, 1, 8, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 4, 1, 5, 1, 1, 1, 5, 1, 3, 1, 3, 1,
    2, 1, 23, 1, 5, 1, 5, 1, 1, 1, 6, 1, 2, 1, 1, 1,
    1, 1, 6, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 11, 1, 5, 1, 2, 1, 5, 1, 11, 1, 7, 1,
    3, 1, 8, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 3, 1,
    2]
theorem chunk026_check : checkChunk 3357 chunk026 = true := by
  decide
def chunk027 : List Nat :=
  [
    1, 15, 1, 5, 1, 3, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 3, 1, 4, 1, 1, 1, 5, 1, 3, 1, 3, 1, 1,
    1, 23, 1, 7, 1, 5, 1, 4, 1, 2, 1, 3, 1, 2, 1, 3,
    1, 10, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1,
    1, 8, 1, 4, 1, 2, 1, 2, 1, 13, 1, 3, 1, 1, 1, 1,
    1, 30, 1, 3, 1, 4, 1, 1, 1, 5, 1, 10, 1, 11, 1, 2,
    1, 19, 1, 22, 1, 8, 1, 4, 1, 36, 1, 11, 1, 8, 1, 4,
    1, 10, 1, 6, 1, 10, 1, 2, 1, 7, 1, 11, 1, 16, 1, 4,
    1]
theorem chunk027_check : checkChunk 3486 chunk027 = true := by
  decide
def chunk028 : List Nat :=
  [
    19, 1, 13, 1, 5, 1, 4, 1, 9, 1, 14, 1, 3, 1, 3, 1,
    42, 1, 4, 1, 7, 1, 4, 1, 55, 1, 3, 1, 2, 1, 4, 1,
    2, 1, 4, 1, 2, 1, 5, 1, 2, 1, 3, 1, 3, 1, 4, 1,
    2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1,
    3, 1, 4, 1, 2, 1, 3, 1, 14, 1, 3, 1, 2, 1, 3, 1,
    15, 1, 3, 1, 2, 1, 2, 1, 5, 1, 3, 1, 3, 1, 4, 1,
    59, 1, 6, 1, 5, 1, 4, 1, 8, 1, 20, 1, 4, 1, 4, 1,
    2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 5, 1, 3, 1, 3, 1,
    15]
theorem chunk028_check : checkChunk 3615 chunk028 = true := by
  decide
def chunk029 : List Nat :=
  [
    1, 4, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 7, 1, 4, 1, 2, 1, 7, 1, 3, 1, 1, 1, 2, 1, 7,
    1, 4, 1, 4, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 7,
    1, 12, 1, 2, 1, 2, 1, 20, 1, 3, 1, 1, 1, 1, 1, 21,
    1, 3, 1, 4, 1, 1, 1, 4, 1, 5, 1, 7, 1, 2, 1, 40,
    1, 7, 1, 8, 1, 4, 1, 13, 1, 10, 1, 7, 1, 4, 1, 7,
    1, 5, 1, 11, 1, 2, 1, 6, 1, 13, 1, 23, 1, 4, 1, 11,
    1]
theorem chunk029_check : checkChunk 3744 chunk029 = true := by
  decide
def chunk030 : List Nat :=
  [
    4, 1, 2, 1, 4, 1, 8, 1, 3, 1, 1, 1, 2, 1, 10, 1,
    3, 1, 4, 1, 2, 1, 12, 1, 3, 1, 3, 1, 4, 1, 11, 1,
    5, 1, 5, 1, 4, 1, 7, 1, 8, 1, 4, 1, 3, 1, 8, 1,
    3, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    44, 1, 4, 1, 1, 1, 37, 1, 2, 1, 1, 1, 1, 1, 10, 1,
    3, 1, 4, 1, 1, 1, 5, 1, 5, 1, 4, 1, 2, 1, 14, 1,
    12, 1, 7, 1, 4, 1, 10, 1, 15, 1, 6, 1, 4, 1, 9, 1,
    3, 1, 3, 1, 1, 1, 5, 1, 7, 1, 3, 1, 4, 1, 26, 1,
    10]
theorem chunk030_check : checkChunk 3873 chunk030 = true := by
  decide
def chunk031 : List Nat :=
  [
    1, 3, 1, 2, 1, 15, 1, 3, 1, 1, 1, 1, 1, 1, 1, 5,
    1, 5, 1, 1, 1, 5, 1, 7, 1, 8, 1, 2, 1, 16, 1, 11,
    1, 16, 1, 4, 1, 17, 1, 3, 1, 7, 1, 4, 1, 5, 1, 4,
    1, 4, 1, 1, 1, 1, 1, 2, 1, 6, 1, 2, 1, 7, 1, 54,
    1, 2, 1, 3, 1, 14, 1, 30, 1, 1, 1, 2, 1, 11, 1, 3,
    1, 4, 1, 1, 1, 7, 1, 11, 1, 13, 1, 3, 1, 52, 1, 16,
    1, 29, 1, 1, 1, 11, 1, 2, 1, 10, 1, 3, 1, 9, 1, 8,
    1, 10, 1, 1, 1, 8, 1, 13, 1, 27, 1, 3, 1, 87, 1, 46,
    1]
theorem chunk031_check : checkChunk 4002 chunk031 = true := by
  decide
def chunk032 : List Nat :=
  [
    6, 1, 1, 1, 10, 1, 2, 1, 1, 1, 1, 1, 21, 1, 6, 1,
    8, 1, 1, 1, 14, 1, 11, 1, 8, 1, 3, 1, 13, 1, 13, 1,
    13, 1, 2, 1, 19, 1, 17, 1, 1, 1, 2, 1, 10, 1, 6, 1,
    7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 14, 1, 20, 1,
    5, 1, 1, 1, 15, 1, 2, 1, 1, 1, 2, 1, 32, 1, 3, 1,
    4, 1, 1, 1, 9, 1, 20, 1, 9, 1, 3, 1, 29, 1, 21, 1,
    7, 1, 2, 1, 13, 1, 37, 1, 18, 1, 3, 1, 17, 1, 7, 1,
    8, 1, 1, 1, 1, 1, 2, 1, 4, 1, 2, 1, 86, 1, 5, 1,
    6]
theorem chunk032_check : checkChunk 4131 chunk032 = true := by
  decide
def chunk033 : List Nat :=
  [
    1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 5,
    1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 11, 1, 7, 1, 6,
    1, 3, 1, 16, 1, 7, 1, 4, 1, 3, 1, 47, 1, 6, 1, 5,
    1, 1, 1, 1, 1, 2, 1, 4, 1, 2, 1, 5, 1, 7, 1, 2,
    1, 3, 1, 6, 1, 3, 1, 1, 1, 2, 1, 16, 1, 3, 1, 4,
    1, 1, 1, 5, 1, 7, 1, 7, 1, 3, 1, 20, 1, 10, 1, 10,
    1, 2, 1, 9, 1, 9, 1, 5, 1, 3, 1, 9, 1, 6, 1, 8,
    1, 1, 1, 5, 1, 6, 1, 20, 1, 3, 1, 9, 1, 10, 1, 5,
    1]
theorem chunk033_check : checkChunk 4260 chunk033 = true := by
  decide
def chunk034 : List Nat :=
  [
    1, 1, 8, 1, 2, 1, 1, 1, 1, 1, 1, 1, 6, 1, 5, 1,
    1, 1, 4, 1, 5, 1, 7, 1, 2, 1, 23, 1, 5, 1, 6, 1,
    1, 1, 21, 1, 2, 1, 1, 1, 1, 1, 8, 1, 2, 1, 4, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1,
    1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 11, 1, 9, 1, 7, 1,
    3, 1, 7, 1, 14, 1, 6, 1, 4, 1, 10, 1, 4, 1, 4, 1,
    1, 1, 4, 1, 7, 1, 9, 1, 3, 1, 20, 1, 5, 1, 4, 1,
    1]
theorem chunk034_check : checkChunk 4389 chunk034 = true := by
  decide
def chunk035 : List Nat :=
  [
    1, 7, 1, 2, 1, 1, 1, 1, 1, 1, 1, 4, 1, 5, 1, 1,
    1, 5, 1, 3, 1, 3, 1, 2, 1, 18, 1, 7, 1, 5, 1, 4,
    1, 2, 1, 3, 1, 2, 1, 4, 1, 10, 1, 3, 1, 2, 1, 1,
    1, 1, 1, 2, 1, 3, 1, 2, 1, 41, 1, 4, 1, 2, 1, 3,
    1, 27, 1, 3, 1, 1, 1, 2, 1, 56, 1, 3, 1, 4, 1, 1,
    1, 5, 1, 8, 1, 9, 1, 3, 1, 49, 1, 14, 1, 11, 1, 2,
    1, 17, 1, 7, 1, 6, 1, 3, 1, 18, 1, 6, 1, 5, 1, 1,
    1, 4, 1, 6, 1, 12, 1, 3, 1, 16, 1, 9, 1, 5, 1, 1,
    1]
theorem chunk035_check : checkChunk 4518 chunk035 = true := by
  decide
def chunk036 : List Nat :=
  [
    8, 1, 2, 1, 1, 1, 1, 1, 16, 1, 4, 1, 6, 1, 1, 1,
    6, 1, 3, 1, 3, 1, 3, 1, 10, 1, 7, 1, 5, 1, 3, 1,
    8, 1, 7, 1, 4, 1, 3, 1, 8, 1, 4, 1, 4, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 4, 1, 1, 1,
    4, 1, 2, 1, 1, 1, 1, 1, 6, 1, 3, 1, 3, 1, 1, 1,
    5, 1, 5, 1, 4, 1, 2, 1, 15, 1, 6, 1, 6, 1, 1, 1,
    9, 1, 2, 1, 4, 1, 3, 1, 8, 1, 4, 1, 4, 1, 1, 1,
    1, 1, 2, 1, 4, 1, 1, 1, 14, 1, 2, 1, 2, 1, 1, 1,
    12]
theorem chunk036_check : checkChunk 4647 chunk036 = true := by
  decide
def chunk037 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1, 9,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 4,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 5, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 1, 6, 1, 1, 1, 7,
    1, 2, 1, 4, 1, 3, 1, 4, 1, 6, 1, 5, 1, 1, 1, 3,
    1, 4, 1, 4, 1, 3, 1, 16, 1, 5, 1, 4, 1, 1, 1, 4,
    1]
theorem chunk037_check : checkChunk 4776 chunk037 = true := by
  decide
def chunk038 : List Nat :=
  [
    2, 1, 1, 1, 1, 1, 1, 1, 5, 1, 5, 1, 1, 1, 3, 1,
    4, 1, 4, 1, 1, 1, 14, 1, 2, 1, 6, 1, 1, 1, 4, 1,
    2, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 4, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 15, 1, 15, 1, 6, 1, 3, 1, 7, 1,
    28, 1, 4, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1,
    3, 1, 2, 1, 3, 1, 12, 1, 4, 1, 2, 1, 1, 1, 5, 1,
    2]
theorem chunk038_check : checkChunk 4905 chunk038 = true := by
  decide
def chunk039 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 1, 1, 2,
    1, 1, 1, 1, 1, 18, 1, 7, 1, 5, 1, 3, 1, 6, 1, 3,
    1, 4, 1, 3, 1, 6, 1, 4, 1, 4, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 14, 1, 5, 1, 2, 1, 1, 1, 8, 1, 2,
    1, 1, 1, 1, 1, 11, 1, 3, 1, 4, 1, 1, 1, 5, 1, 9,
    1, 13, 1, 1, 1, 41, 1, 2, 1, 7, 1, 1, 1, 9, 1, 2,
    1, 1, 1, 2, 1, 9, 1, 6, 1, 5, 1, 1, 1, 1, 1, 2,
    1, 38, 1, 2, 1, 33, 1, 15, 1, 7, 1, 1, 1, 3, 1, 1,
    1]
theorem chunk039_check : checkChunk 5034 chunk039 = true := by
  decide
def chunk040 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 6, 1, 5, 1, 1, 1, 4, 1, 5, 1,
    6, 1, 2, 1, 12, 1, 5, 1, 6, 1, 1, 1, 9, 1, 2, 1,
    1, 1, 1, 1, 8, 1, 2, 1, 5, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 10, 1, 4, 1, 1, 1, 19, 1, 2, 1,
    1, 1, 1, 1, 13, 1, 3, 1, 2, 1, 1, 1, 5, 1, 3, 1,
    3, 1, 2, 1, 19, 1, 46, 1, 5, 1, 1, 1, 7, 1, 2, 1,
    6, 1, 3, 1, 4, 1, 4, 1, 4, 1, 1, 1, 1, 1, 2, 1,
    4, 1, 1, 1, 16, 1, 2, 1, 2, 1, 1, 1, 12, 1, 1, 1,
    1]
theorem chunk040_check : checkChunk 5163 chunk040 = true := by
  decide
def chunk041 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 2, 1, 6, 1, 1, 1, 4, 1, 2, 1, 1,
    1, 1, 1, 7, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 25, 1, 2, 1, 1, 1, 28, 1, 2, 1, 1,
    1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 1, 1, 2, 1, 1,
    1, 1, 1, 17, 1, 2, 1, 7, 1, 1, 1, 15, 1, 1, 1, 1,
    1, 1, 1, 9, 1, 2, 1, 5, 1, 1, 1, 1, 1, 2, 1, 4,
    1, 1, 1, 7, 1, 2, 1, 2, 1, 1, 1, 8, 1, 1, 1, 1,
    1]
theorem chunk041_check : checkChunk 5292 chunk041 = true := by
  decide
def chunk042 : List Nat :=
  [
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk042_check : checkChunk 5421 chunk042 = true := by
  decide
def chunk043 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 2, 1, 5, 1, 1, 1, 10, 1, 2, 1, 1, 1, 2,
    1, 20, 1, 5, 1, 17, 1, 1, 1, 1, 1, 2, 1, 19, 1, 2,
    1, 4, 1, 4, 1, 3, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk043_check : checkChunk 5550 chunk043 = true := by
  decide
def chunk044 : List Nat :=
  [
    1, 1, 3, 1, 4, 1, 1, 1, 6, 1, 3, 1, 2, 1, 2, 1,
    2, 1, 4, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1,
    6, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 2, 1, 1, 1, 20, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1,
    38, 1, 2, 1, 6, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1,
    5, 1, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk044_check : checkChunk 5679 chunk044 = true := by
  decide
def chunk045 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 2, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 4, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 8, 1, 5, 1, 2, 1, 10, 1, 23, 1, 6, 1, 3, 1, 6,
    1, 5, 1, 4, 1, 1, 1, 5, 1, 6, 1, 3, 1, 3, 1, 2,
    1, 3, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk045_check : checkChunk 5808 chunk045 = true := by
  decide
def chunk046 : List Nat :=
  [
    3, 1, 3, 1, 1, 1, 5, 1, 3, 1, 2, 1, 2, 1, 11, 1,
    5, 1, 4, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 4, 1,
    2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    19, 1, 7, 1, 2, 1, 7, 1, 9, 1, 6, 1, 3, 1, 10, 1,
    3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1, 14, 1,
    5, 1, 3, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2]
theorem chunk046_check : checkChunk 5937 chunk046 = true := by
  decide
def chunk047 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 5,
    1, 6, 1, 2, 1, 4, 1, 3, 1, 1, 1, 2, 1, 5, 1, 4,
    1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 8,
    1, 2, 1, 1, 1, 5, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3,
    1, 4, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 51, 1, 18,
    1, 13, 1, 3, 1, 13, 1, 19, 1, 8, 1, 5, 1, 20, 1, 9,
    1, 20, 1, 1, 1, 8, 1, 12, 1, 65, 1, 8, 1, 28, 1, 12,
    1, 7, 1, 2, 1, 15, 1, 18, 1, 1, 1, 2, 1, 45, 1, 6,
    1]
theorem chunk047_check : checkChunk 6066 chunk047 = true := by
  decide
def chunk048 : List Nat :=
  [
    40, 1, 2, 1, 20, 1, 8, 1, 9, 1, 8, 1, 18, 1, 8, 1,
    10, 1, 4, 1, 20, 1, 15, 1, 4, 1, 3, 1, 10, 1, 6, 1,
    12, 1, 1, 1, 1, 1, 2, 1, 20, 1, 2, 1, 10, 1, 13, 1,
    6, 1, 3, 1, 18, 1, 11, 1, 15, 1, 3, 1, 17, 1, 3, 1,
    4, 1, 2, 1, 7, 1, 36, 1, 21, 1, 4, 1, 26, 1, 14, 1,
    9, 1, 4, 1, 7, 1, 16, 1, 7, 1, 4, 1, 13, 1, 8, 1,
    6, 1, 1, 1, 3, 1, 6, 1, 11, 1, 3, 1, 24, 1, 13, 1,
    5, 1, 1, 1, 31, 1, 2, 1, 1, 1, 1, 1, 1, 1, 4, 1,
    6]
theorem chunk048_check : checkChunk 6195 chunk048 = true := by
  decide
def chunk049 : List Nat :=
  [
    1, 1, 1, 16, 1, 7, 1, 7, 1, 2, 1, 17, 1, 10, 1, 10,
    1, 4, 1, 9, 1, 5, 1, 7, 1, 4, 1, 35, 1, 5, 1, 9,
    1, 1, 1, 6, 1, 5, 1, 10, 1, 3, 1, 16, 1, 24, 1, 2,
    1, 4, 1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 3, 1, 2,
    1, 2, 1, 7, 1, 3, 1, 3, 1, 4, 1, 21, 1, 10, 1, 5,
    1, 4, 1, 14, 1, 12, 1, 8, 1, 4, 1, 8, 1, 4, 1, 4,
    1, 1, 1, 7, 1, 7, 1, 3, 1, 4, 1, 10, 1, 4, 1, 2,
    1, 3, 1, 8, 1, 3, 1, 1, 1, 1, 1, 5, 1, 3, 1, 4,
    1]
theorem chunk049_check : checkChunk 6324 chunk049 = true := by
  decide
def chunk050 : List Nat :=
  [
    1, 1, 35, 1, 3, 1, 2, 1, 3, 1, 22, 1, 9, 1, 4, 1,
    3, 1, 2, 1, 3, 1, 3, 1, 3, 1, 4, 1, 3, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1,
    1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 3, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 16, 1, 8, 1, 8, 1,
    3, 1, 5, 1, 26, 1, 6, 1, 4, 1, 7, 1, 3, 1, 3, 1,
    1, 1, 5, 1, 7, 1, 3, 1, 3, 1, 13, 1, 6, 1, 3, 1,
    1, 1, 5, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1,
    1]
theorem chunk050_check : checkChunk 6453 chunk050 = true := by
  decide
def chunk051 : List Nat :=
  [
    1, 6, 1, 3, 1, 3, 1, 2, 1, 45, 1, 8, 1, 5, 1, 4,
    1, 2, 1, 3, 1, 3, 1, 4, 1, 7, 1, 3, 1, 2, 1, 1,
    1, 1, 1, 2, 1, 3, 1, 2, 1, 7, 1, 6, 1, 2, 1, 3,
    1, 11, 1, 12, 1, 1, 1, 2, 1, 17, 1, 3, 1, 4, 1, 1,
    1, 6, 1, 6, 1, 5, 1, 3, 1, 26, 1, 38, 1, 8, 1, 2,
    1, 27, 1, 9, 1, 7, 1, 3, 1, 7, 1, 6, 1, 5, 1, 1,
    1, 3, 1, 4, 1, 4, 1, 3, 1, 16, 1, 8, 1, 6, 1, 1,
    1, 9, 1, 2, 1, 1, 1, 1, 1, 18, 1, 5, 1, 5, 1, 1,
    1]
theorem chunk051_check : checkChunk 6582 chunk051 = true := by
  decide
def chunk052 : List Nat :=
  [
    5, 1, 3, 1, 2, 1, 3, 1, 10, 1, 7, 1, 4, 1, 3, 1,
    6, 1, 6, 1, 4, 1, 3, 1, 8, 1, 3, 1, 3, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 7, 1, 3, 1, 1, 1,
    10, 1, 2, 1, 1, 1, 1, 1, 6, 1, 3, 1, 2, 1, 1, 1,
    6, 1, 6, 1, 5, 1, 2, 1, 15, 1, 7, 1, 6, 1, 1, 1,
    7, 1, 2, 1, 5, 1, 3, 1, 6, 1, 3, 1, 3, 1, 1, 1,
    1, 1, 2, 1, 3, 1, 1, 1, 14, 1, 2, 1, 2, 1, 1, 1,
    10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk052_check : checkChunk 6711 chunk052 = true := by
  decide
def chunk053 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 2,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 3, 1, 1, 1, 1,
    1, 2, 1, 1, 1, 1, 1, 1, 1, 8, 1, 5, 1, 2, 1, 27,
    1, 11, 1, 7, 1, 3, 1, 4, 1, 5, 1, 4, 1, 1, 1, 7,
    1, 7, 1, 3, 1, 3, 1, 54, 1, 4, 1, 2, 1, 1, 1, 8,
    1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 6,
    1]
theorem chunk053_check : checkChunk 6840 chunk053 = true := by
  decide
def chunk054 : List Nat :=
  [
    3, 1, 3, 1, 2, 1, 15, 1, 5, 1, 5, 1, 1, 1, 4, 1,
    2, 1, 1, 1, 1, 1, 6, 1, 2, 1, 3, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 6, 1,
    1, 1, 1, 1, 1, 1, 8, 1, 3, 1, 2, 1, 1, 1, 6, 1,
    6, 1, 4, 1, 1, 1, 18, 1, 14, 1, 7, 1, 4, 1, 9, 1,
    21, 1, 6, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1, 4, 1,
    3, 1, 2, 1, 3, 1, 8, 1, 4, 1, 2, 1, 1, 1, 2, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 5, 1,
    3]
theorem chunk054_check : checkChunk 6969 chunk054 = true := by
  decide
def chunk055 : List Nat :=
  [
    1, 2, 1, 1, 1, 14, 1, 8, 1, 4, 1, 4, 1, 2, 1, 3,
    1, 3, 1, 3, 1, 13, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2,
    1, 4, 1, 1, 1, 17, 1, 12, 1, 2, 1, 2, 1, 11, 1, 3,
    1, 1, 1, 1, 1, 11, 1, 3, 1, 4, 1, 1, 1, 5, 1, 14,
    1, 11, 1, 2, 1, 33, 1, 24, 1, 22, 1, 4, 1, 21, 1, 20,
    1, 7, 1, 4, 1, 8, 1, 9, 1, 12, 1, 2, 1, 8, 1, 10,
    1, 21, 1, 8, 1, 19, 1, 12, 1, 6, 1, 4, 1, 10, 1, 11,
    1, 8, 1, 3, 1, 12, 1, 6, 1, 7, 1, 4, 1, 11, 1, 3,
    1]
theorem chunk055_check : checkChunk 7098 chunk055 = true := by
  decide
def chunk056 : List Nat :=
  [
    3, 1, 4, 1, 18, 1, 9, 1, 5, 1, 5, 1, 13, 1, 34, 1,
    4, 1, 4, 1, 8, 1, 5, 1, 4, 1, 1, 1, 7, 1, 7, 1,
    3, 1, 3, 1, 38, 1, 24, 1, 3, 1, 4, 1, 20, 1, 16, 1,
    3, 1, 4, 1, 74, 1, 3, 1, 2, 1, 4, 1, 2, 1, 3, 1,
    2, 1, 4, 1, 2, 1, 4, 1, 3, 1, 5, 1, 2, 1, 3, 1,
    2, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1, 3, 1,
    2, 1, 4, 1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 3, 1,
    1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 2, 1, 3, 1,
    2]
theorem chunk056_check : checkChunk 7227 chunk056 = true := by
  decide
def chunk057 : List Nat :=
  [
    1, 2, 1, 3, 1, 5, 1, 4, 1, 4, 1, 2, 1, 3, 1, 3,
    1, 4, 1, 14, 1, 3, 1, 2, 1, 1, 1, 2, 1, 3, 1, 2,
    1, 3, 1, 13, 1, 4, 1, 2, 1, 4, 1, 2, 1, 3, 1, 2,
    1, 3, 1, 16, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 1, 3,
    1, 4, 1, 38, 1, 12, 1, 5, 1, 4, 1, 10, 1, 4, 1, 4,
    1, 4, 1, 8, 1, 5, 1, 4, 1, 1, 1, 3, 1, 4, 1, 3,
    1, 4, 1, 2, 1, 3, 1, 2, 1, 3, 1, 9, 1, 3, 1, 1,
    1, 1, 1, 3, 1, 3, 1, 4, 1, 1, 1, 5, 1, 3, 1, 2,
    1]
theorem chunk057_check : checkChunk 7356 chunk057 = true := by
  decide
def chunk058 : List Nat :=
  [
    3, 1, 14, 1, 5, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 1,
    3, 1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 8, 1, 5, 1, 2, 1, 8, 1, 9, 1, 5, 1,
    3, 1, 8, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 3, 1,
    2, 1, 17, 1, 5, 1, 3, 1, 1, 1, 4, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 3, 1, 3, 1, 3, 1,
    1]
theorem chunk058_check : checkChunk 7485 chunk058 = true := by
  decide
def chunk059 : List Nat :=
  [
    1, 16, 1, 6, 1, 5, 1, 4, 1, 2, 1, 3, 1, 2, 1, 3,
    1, 13, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1,
    1, 16, 1, 4, 1, 2, 1, 2, 1, 10, 1, 3, 1, 1, 1, 1,
    1, 27, 1, 3, 1, 4, 1, 1, 1, 5, 1, 12, 1, 11, 1, 2,
    1, 40, 1, 23, 1, 8, 1, 4, 1, 7, 1, 9, 1, 7, 1, 4,
    1, 8, 1, 6, 1, 9, 1, 2, 1, 7, 1, 10, 1, 20, 1, 4,
    1, 20, 1, 10, 1, 5, 1, 4, 1, 7, 1, 37, 1, 3, 1, 3,
    1, 30, 1, 4, 1, 7, 1, 4, 1, 22, 1, 3, 1, 2, 1, 4,
    1]
theorem chunk059_check : checkChunk 7614 chunk059 = true := by
  decide
def chunk060 : List Nat :=
  [
    11, 1, 6, 1, 3, 1, 5, 1, 12, 1, 3, 1, 4, 1, 4, 1,
    8, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1,
    9, 1, 10, 1, 2, 1, 3, 1, 10, 1, 21, 1, 3, 1, 3, 1,
    9, 1, 3, 1, 3, 1, 2, 1, 6, 1, 11, 1, 7, 1, 4, 1,
    20, 1, 16, 1, 6, 1, 4, 1, 9, 1, 20, 1, 4, 1, 4, 1,
    8, 1, 4, 1, 4, 1, 1, 1, 3, 1, 6, 1, 9, 1, 3, 1,
    24, 1, 11, 1, 2, 1, 1, 1, 11, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1,
    1]
theorem chunk060_check : checkChunk 7743 chunk060 = true := by
  decide
def chunk061 : List Nat :=
  [
    1, 7, 1, 5, 1, 2, 1, 8, 1, 7, 1, 1, 1, 2, 1, 31,
    1, 5, 1, 5, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 11,
    1, 5, 1, 2, 1, 2, 1, 7, 1, 3, 1, 1, 1, 1, 1, 15,
    1, 4, 1, 5, 1, 1, 1, 3, 1, 5, 1, 11, 1, 2, 1, 40,
    1, 10, 1, 12, 1, 4, 1, 11, 1, 20, 1, 6, 1, 4, 1, 10,
    1, 6, 1, 8, 1, 2, 1, 5, 1, 6, 1, 72, 1, 4, 1, 14,
    1, 4, 1, 2, 1, 4, 1, 12, 1, 3, 1, 1, 1, 2, 1, 10,
    1, 3, 1, 4, 1, 2, 1, 6, 1, 3, 1, 3, 1, 4, 1, 12,
    1]
theorem chunk061_check : checkChunk 7872 chunk061 = true := by
  decide
def chunk062 : List Nat :=
  [
    5, 1, 5, 1, 4, 1, 12, 1, 10, 1, 4, 1, 3, 1, 11, 1,
    3, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    14, 1, 4, 1, 1, 1, 20, 1, 2, 1, 1, 1, 1, 1, 9, 1,
    3, 1, 4, 1, 1, 1, 8, 1, 11, 1, 8, 1, 2, 1, 16, 1,
    13, 1, 8, 1, 4, 1, 9, 1, 23, 1, 12, 1, 4, 1, 18, 1,
    3, 1, 3, 1, 1, 1, 7, 1, 7, 1, 3, 1, 4, 1, 16, 1,
    7, 1, 3, 1, 2, 1, 5, 1, 3, 1, 1, 1, 1, 1, 1, 1,
    5, 1, 5, 1, 1, 1, 5, 1, 6, 1, 7, 1, 2, 1, 19, 1,
    10]
theorem chunk062_check : checkChunk 8001 chunk062 = true := by
  decide
def chunk063 : List Nat :=
  [
    1, 45, 1, 4, 1, 14, 1, 3, 1, 7, 1, 4, 1, 6, 1, 4,
    1, 4, 1, 1, 1, 1, 1, 2, 1, 6, 1, 2, 1, 7, 1, 61,
    1, 2, 1, 3, 1, 11, 1, 10, 1, 1, 1, 2, 1, 11, 1, 3,
    1, 4, 1, 1, 1, 7, 1, 18, 1, 18, 1, 3, 1, 52, 1, 20,
    1, 15, 1, 1, 1, 15, 1, 2, 1, 10, 1, 3, 1, 11, 1, 8,
    1, 14, 1, 1, 1, 9, 1, 22, 1, 34, 1, 3, 1, 38, 1, 14,
    1, 6, 1, 1, 1, 14, 1, 2, 1, 1, 1, 1, 1, 25, 1, 6,
    1, 13, 1, 1, 1, 20, 1, 11, 1, 13, 1, 3, 1, 61, 1, 43,
    1]
theorem chunk063_check : checkChunk 8130 chunk063 = true := by
  decide
def chunk064 : List Nat :=
  [
    43, 1, 2, 1, 22, 1, 22, 1, 1, 1, 2, 1, 11, 1, 10, 1,
    20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 21, 1, 19, 1,
    5, 1, 1, 1, 39, 1, 2, 1, 1, 1, 2, 1, 40, 1, 3, 1,
    4, 1, 1, 1, 8, 1, 24, 1, 13, 1, 3, 1, 20, 1, 15, 1,
    9, 1, 2, 1, 12, 1, 20, 1, 13, 1, 3, 1, 18, 1, 17, 1,
    14, 1, 1, 1, 1, 1, 2, 1, 18, 1, 2, 1, 56, 1, 38, 1,
    6, 1, 1, 1, 49, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1,
    5, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 16, 1, 10, 1,
    10]
theorem chunk064_check : checkChunk 8259 chunk064 = true := by
  decide
def chunk065 : List Nat :=
  [
    1, 3, 1, 9, 1, 5, 1, 7, 1, 3, 1, 14, 1, 8, 1, 10,
    1, 1, 1, 1, 1, 2, 1, 8, 1, 2, 1, 33, 1, 21, 1, 2,
    1, 3, 1, 13, 1, 20, 1, 1, 1, 2, 1, 18, 1, 5, 1, 19,
    1, 1, 1, 9, 1, 24, 1, 28, 1, 3, 1, 28, 1, 22, 1, 12,
    1, 2, 1, 43, 1, 11, 1, 6, 1, 3, 1, 10, 1, 8, 1, 37,
    1, 1, 1, 7, 1, 14, 1, 28, 1, 3, 1, 11, 1, 9, 1, 6,
    1, 1, 1, 20, 1, 2, 1, 1, 1, 1, 1, 1, 1, 7, 1, 5,
    1, 1, 1, 3, 1, 4, 1, 4, 1, 2, 1, 79, 1, 5, 1, 6,
    1]
theorem chunk065_check : checkChunk 8388 chunk065 = true := by
  decide
def chunk066 : List Nat :=
  [
    1, 1, 19, 1, 2, 1, 1, 1, 1, 1, 8, 1, 2, 1, 5, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 4, 1,
    1, 1, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 5, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 11, 1, 11, 1, 6, 1,
    3, 1, 10, 1, 18, 1, 5, 1, 4, 1, 10, 1, 5, 1, 6, 1,
    1, 1, 3, 1, 6, 1, 19, 1, 3, 1, 20, 1, 5, 1, 6, 1,
    1, 1, 11, 1, 2, 1, 1, 1, 1, 1, 1, 1, 6, 1, 5, 1,
    1, 1, 4, 1, 9, 1, 8, 1, 2, 1, 37, 1, 7, 1, 6, 1,
    4]
theorem chunk066_check : checkChunk 8517 chunk066 = true := by
  decide
def chunk067 : List Nat :=
  [
    1, 2, 1, 3, 1, 3, 1, 4, 1, 7, 1, 3, 1, 2, 1, 1,
    1, 1, 1, 2, 1, 3, 1, 2, 1, 7, 1, 8, 1, 2, 1, 3,
    1, 9, 1, 6, 1, 1, 1, 2, 1, 23, 1, 3, 1, 4, 1, 1,
    1, 8, 1, 6, 1, 6, 1, 3, 1, 35, 1, 11, 1, 10, 1, 2,
    1, 9, 1, 7, 1, 9, 1, 3, 1, 10, 1, 6, 1, 5, 1, 1,
    1, 4, 1, 6, 1, 6, 1, 3, 1, 14, 1, 9, 1, 6, 1, 1,
    1, 7, 1, 2, 1, 1, 1, 1, 1, 7, 1, 5, 1, 6, 1, 1,
    1, 18, 1, 3, 1, 3, 1, 3, 1, 8, 1, 7, 1, 5, 1, 3,
    1]
theorem chunk067_check : checkChunk 8646 chunk067 = true := by
  decide
def chunk068 : List Nat :=
  [
    8, 1, 8, 1, 4, 1, 3, 1, 7, 1, 5, 1, 4, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 5, 1, 1, 1,
    4, 1, 2, 1, 1, 1, 1, 1, 6, 1, 3, 1, 4, 1, 1, 1,
    6, 1, 8, 1, 4, 1, 2, 1, 24, 1, 8, 1, 6, 1, 1, 1,
    9, 1, 2, 1, 5, 1, 3, 1, 8, 1, 5, 1, 4, 1, 1, 1,
    1, 1, 2, 1, 24, 1, 1, 1, 16, 1, 2, 1, 3, 1, 1, 1,
    7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1,
    6]
theorem chunk068_check : checkChunk 8775 chunk068 = true := by
  decide
def chunk069 : List Nat :=
  [
    1, 2, 1, 1, 1, 1, 1, 5, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 16, 1, 2, 1, 1, 1, 28,
    1, 2, 1, 1, 1, 1, 1, 1, 1, 4, 1, 6, 1, 1, 1, 1,
    1, 2, 1, 1, 1, 1, 1, 9, 1, 10, 1, 7, 1, 3, 1, 13,
    1, 14, 1, 6, 1, 4, 1, 6, 1, 6, 1, 11, 1, 1, 1, 5,
    1, 6, 1, 22, 1, 4, 1, 8, 1, 4, 1, 3, 1, 2, 1, 9,
    1, 3, 1, 1, 1, 1, 1, 9, 1, 4, 1, 7, 1, 1, 1, 9,
    1, 8, 1, 6, 1, 3, 1, 20, 1, 5, 1, 6, 1, 2, 1, 24,
    1]
theorem chunk069_check : checkChunk 8904 chunk069 = true := by
  decide
def chunk070 : List Nat :=
  [
    8, 1, 1, 1, 2, 1, 7, 1, 4, 1, 4, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 12, 1, 3, 1, 1, 1, 18, 1,
    2, 1, 1, 1, 1, 1, 11, 1, 3, 1, 3, 1, 1, 1, 6, 1,
    32, 1, 4, 1, 2, 1, 16, 1, 15, 1, 7, 1, 4, 1, 9, 1,
    14, 1, 6, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1,
    3, 1, 2, 1, 4, 1, 11, 1, 4, 1, 2, 1, 2, 1, 2, 1,
    3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 3, 1,
    3, 1, 2, 1, 2, 1, 19, 1, 7, 1, 4, 1, 4, 1, 2, 1,
    3]
theorem chunk070_check : checkChunk 9033 chunk070 = true := by
  decide
def chunk071 : List Nat :=
  [
    1, 3, 1, 4, 1, 26, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2,
    1, 4, 1, 2, 1, 7, 1, 17, 1, 2, 1, 3, 1, 7, 1, 3,
    1, 1, 1, 2, 1, 10, 1, 3, 1, 4, 1, 1, 1, 5, 1, 8,
    1, 12, 1, 3, 1, 50, 1, 11, 1, 14, 1, 2, 1, 13, 1, 29,
    1, 9, 1, 3, 1, 10, 1, 6, 1, 8, 1, 1, 1, 6, 1, 9,
    1, 23, 1, 3, 1, 29, 1, 17, 1, 6, 1, 1, 1, 4, 1, 2,
    1, 1, 1, 1, 1, 12, 1, 6, 1, 5, 1, 1, 1, 5, 1, 3,
    1, 3, 1, 3, 1, 13, 1, 7, 1, 5, 1, 3, 1, 24, 1, 12,
    1]
theorem chunk071_check : checkChunk 9162 chunk071 = true := by
  decide
def chunk072 : List Nat :=
  [
    4, 1, 3, 1, 7, 1, 5, 1, 4, 1, 1, 1, 1, 1, 2, 1,
    3, 1, 1, 1, 8, 1, 11, 1, 3, 1, 2, 1, 15, 1, 8, 1,
    3, 1, 3, 1, 16, 1, 3, 1, 2, 1, 1, 1, 5, 1, 5, 1,
    9, 1, 3, 1, 18, 1, 44, 1, 6, 1, 3, 1, 8, 1, 8, 1,
    6, 1, 4, 1, 7, 1, 5, 1, 4, 1, 1, 1, 3, 1, 4, 1,
    4, 1, 3, 1, 10, 1, 14, 1, 3, 1, 1, 1, 8, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 5, 1, 6, 1, 2, 1, 4, 1, 6, 1,
    1]
theorem chunk072_check : checkChunk 9291 chunk072 = true := by
  decide
def chunk073 : List Nat :=
  [
    1, 2, 1, 11, 1, 5, 1, 5, 1, 1, 1, 1, 1, 2, 1, 4,
    1, 1, 1, 5, 1, 5, 1, 2, 1, 2, 1, 4, 1, 3, 1, 1,
    1, 1, 1, 19, 1, 3, 1, 4, 1, 1, 1, 3, 1, 5, 1, 29,
    1, 2, 1, 16, 1, 10, 1, 6, 1, 1, 1, 17, 1, 2, 1, 4,
    1, 3, 1, 9, 1, 6, 1, 5, 1, 1, 1, 3, 1, 5, 1, 24,
    1, 3, 1, 11, 1, 4, 1, 3, 1, 1, 1, 8, 1, 2, 1, 1,
    1, 1, 1, 1, 1, 4, 1, 5, 1, 1, 1, 4, 1, 3, 1, 3,
    1, 1, 1, 13, 1, 2, 1, 5, 1, 1, 1, 14, 1, 2, 1, 1,
    1]
theorem chunk073_check : checkChunk 9420 chunk073 = true := by
  decide
def chunk074 : List Nat :=
  [
    1, 1, 6, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 6, 1, 1, 1, 5, 1, 1, 1, 1, 1,
    1, 1, 7, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 5, 1, 1, 1, 3, 1, 2, 1, 1, 1,
    1]
theorem chunk074_check : checkChunk 9549 chunk074 = true := by
  decide
def chunk075 : List Nat :=
  [
    1, 10, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 2, 1, 4, 1, 1, 1, 11, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 2, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 6, 1, 6, 1, 1, 1, 6, 1, 2, 1, 4, 1, 3,
    1, 6, 1, 6, 1, 5, 1, 1, 1, 3, 1, 4, 1, 4, 1, 3,
    1, 4, 1, 6, 1, 7, 1, 1, 1, 3, 1, 2, 1, 1, 1, 1,
    1, 3, 1, 6, 1, 5, 1, 1, 1, 3, 1, 3, 1, 3, 1, 3,
    1, 15, 1, 5, 1, 5, 1, 2, 1, 4, 1, 4, 1, 1, 1, 2,
    1]
theorem chunk075_check : checkChunk 9678 chunk075 = true := by
  decide
def chunk076 : List Nat :=
  [
    6, 1, 4, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 5, 1, 4, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1,
    9, 1, 3, 1, 4, 1, 1, 1, 4, 1, 4, 1, 4, 1, 1, 1,
    31, 1, 2, 1, 6, 1, 1, 1, 4, 1, 2, 1, 1, 1, 2, 1,
    5, 1, 5, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    43, 1, 2, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 5, 1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1,
    5]
theorem chunk076_check : checkChunk 9807 chunk076 = true := by
  decide
def chunk077 : List Nat :=
  [
    1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 5, 1, 2, 1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 4, 1, 5, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 23,
    1, 8, 1, 7, 1, 3, 1, 14, 1, 4, 1, 4, 1, 4, 1, 6,
    1, 6, 1, 5, 1, 1, 1, 3, 1, 4, 1, 4, 1, 4, 1, 2,
    1, 3, 1, 2, 1, 2, 1, 2, 1, 3, 1, 1, 1, 1, 1, 3,
    1, 3, 1, 3, 1, 1, 1, 4, 1, 3, 1, 2, 1, 3, 1, 13,
    1, 5, 1, 4, 1, 2, 1, 2, 1, 3, 1, 1, 1, 2, 1, 4,
    1]
theorem chunk077_check : checkChunk 9936 chunk077 = true := by
  decide
def chunk078 : List Nat :=
  [
    3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 2, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 18, 1,
    7, 1, 7, 1, 3, 1, 5, 1, 6, 1, 6, 1, 4, 1, 6, 1,
    3, 1, 3, 1, 1, 1, 3, 1, 6, 1, 3, 1, 3, 1, 19, 1,
    5, 1, 3, 1, 1, 1, 5, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 5, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 13, 1,
    5, 1, 6, 1, 3, 1, 4, 1, 3, 1, 4, 1, 3, 1, 6, 1,
    4]
theorem chunk078_check : checkChunk 10065 chunk078 = true := by
  decide
def chunk079 : List Nat :=
  [
    1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 12, 1, 17,
    1, 2, 1, 1, 1, 5, 1, 2, 1, 1, 1, 1, 1, 13, 1, 3,
    1, 4, 1, 1, 1, 5, 1, 13, 1, 9, 1, 1, 1, 34, 1, 2,
    1, 7, 1, 1, 1, 8, 1, 2, 1, 1, 1, 2, 1, 9, 1, 6,
    1, 8, 1, 1, 1, 1, 1, 2, 1, 10, 1, 2, 1, 12, 1, 12,
    1, 7, 1, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6,
    1, 6, 1, 1, 1, 28, 1, 5, 1, 8, 1, 2, 1, 32, 1, 6,
    1, 9, 1, 1, 1, 12, 1, 2, 1, 1, 1, 1, 1, 6, 1, 2,
    1]
theorem chunk079_check : checkChunk 10194 chunk079 = true := by
  decide
def chunk080 : List Nat :=
  [
    5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 10, 1,
    6, 1, 1, 1, 23, 1, 2, 1, 1, 1, 1, 1, 32, 1, 3, 1,
    4, 1, 1, 1, 5, 1, 5, 1, 9, 1, 2, 1, 47, 1, 12, 1,
    6, 1, 1, 1, 8, 1, 2, 1, 5, 1, 3, 1, 8, 1, 6, 1,
    5, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 19, 1, 2, 1,
    5, 1, 1, 1, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 7, 1,
    6, 1, 2, 1, 10, 1, 5, 1, 1, 1, 2, 1, 11, 1, 5, 1,
    5]
theorem chunk080_check : checkChunk 10323 chunk080 = true := by
  decide
def chunk081 : List Nat :=
  [
    1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 9, 1, 30, 1, 2,
    1, 2, 1, 2, 1, 3, 1, 1, 1, 1, 1, 20, 1, 3, 1, 3,
    1, 1, 1, 5, 1, 3, 1, 3, 1, 2, 1, 13, 1, 9, 1, 5,
    1, 1, 1, 14, 1, 2, 1, 6, 1, 3, 1, 6, 1, 5, 1, 4,
    1, 1, 1, 6, 1, 7, 1, 3, 1, 3, 1, 10, 1, 4, 1, 3,
    1, 1, 1, 7, 1, 2, 1, 1, 1, 1, 1, 1, 1, 4, 1, 5,
    1, 1, 1, 4, 1, 3, 1, 3, 1, 1, 1, 17, 1, 2, 1, 5,
    1, 1, 1, 6, 1, 2, 1, 1, 1, 1, 1, 6, 1, 2, 1, 1,
    1]
theorem chunk081_check : checkChunk 10452 chunk081 = true := by
  decide
def chunk082 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 6, 1,
    1, 1, 6, 1, 2, 1, 1, 1, 2, 1, 10, 1, 4, 1, 4, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13, 1, 2, 1, 4, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 6, 1, 5, 1,
    2, 1, 2, 1, 3, 1, 1, 1, 2, 1, 9, 1, 3, 1, 2, 1,
    1]
theorem chunk082_check : checkChunk 10581 chunk082 = true := by
  decide
def chunk083 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1,
    1, 10, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1,
    1, 1, 1, 2, 1, 1, 1, 1, 1, 30, 1, 2, 1, 9, 1, 1,
    1, 13, 1, 1, 1, 1, 1, 1, 1, 8, 1, 2, 1, 5, 1, 1,
    1, 1, 1, 2, 1, 4, 1, 1, 1, 12, 1, 2, 1, 5, 1, 1,
    1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 5, 1, 1,
    1, 4, 1, 3, 1, 2, 1, 1, 1, 6, 1, 2, 1, 3, 1, 1,
    1, 6, 1, 2, 1, 1, 1, 1, 1, 7, 1, 2, 1, 1, 1, 1,
    1]
theorem chunk083_check : checkChunk 10710 chunk083 = true := by
  decide
def chunk084 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1,
    1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 1,
    8, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk084_check : checkChunk 10839 chunk084 = true := by
  decide
def chunk085 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk085_check : checkChunk 10968 chunk085 = true := by
  decide
def chunk086 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk086_check : checkChunk 11097 chunk086 = true := by
  decide
def chunk087 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 2, 1, 5, 1, 1, 1, 13, 1, 2,
    1, 1, 1, 2, 1, 8, 1, 5, 1, 11, 1, 1, 1, 1, 1, 2,
    1, 73, 1, 2, 1, 20, 1, 16, 1, 5, 1, 1, 1, 10, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 4, 1, 7, 1, 1, 1, 18, 1, 3,
    1, 2, 1, 2, 1, 4, 1, 9, 1, 4, 1, 1, 1, 5, 1, 2,
    1, 1, 1, 1, 1, 6, 1, 2, 1, 3, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk087_check : checkChunk 11226 chunk087 = true := by
  decide
def chunk088 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 11, 1, 2, 1, 1, 1, 5, 1, 2, 1,
    1, 1, 1, 1, 5, 1, 3, 1, 2, 1, 1, 1, 2, 1, 3, 1,
    2, 1, 2, 1, 2, 1, 4, 1, 4, 1, 1, 1, 6, 1, 2, 1,
    3, 1, 3, 1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1,
    3, 1, 1, 1, 14, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 2, 1, 5, 1, 1, 1, 2, 1, 2, 1,
    1, 1, 1, 1, 15, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk088_check : checkChunk 11355 chunk088 = true := by
  decide
def chunk089 : List Nat :=
  [
    1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 8, 1, 2, 1, 1,
    1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 1, 1, 2, 1, 1,
    1, 1, 1, 36, 1, 2, 1, 7, 1, 1, 1, 7, 1, 1, 1, 1,
    1, 1, 1, 4, 1, 2, 1, 5, 1, 1, 1, 1, 1, 2, 1, 4,
    1, 1, 1, 7, 1, 2, 1, 2, 1, 1, 1, 4, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 4, 1, 1, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk089_check : checkChunk 11484 chunk089 = true := by
  decide
def chunk090 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 5, 1, 1, 1, 5, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 7, 1, 4, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk090_check : checkChunk 11613 chunk090 = true := by
  decide
def chunk091 : List Nat :=
  [
    1, 1, 1, 4, 1, 2, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 20, 1, 5, 1, 2, 1, 10, 1, 11, 1, 7, 1, 3,
    1, 8, 1, 6, 1, 10, 1, 1, 1, 6, 1, 10, 1, 21, 1, 3,
    1, 16, 1, 8, 1, 4, 1, 1, 1, 9, 1, 2, 1, 1, 1, 1,
    1, 8, 1, 3, 1, 4, 1, 1, 1, 28, 1, 3, 1, 2, 1, 3,
    1, 2, 1, 4, 1, 2, 1, 3, 1, 2, 1, 3, 1, 3, 1, 3,
    1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk091_check : checkChunk 11742 chunk091 = true := by
  decide
def chunk092 : List Nat :=
  [
    1, 1, 4, 1, 2, 1, 1, 1, 14, 1, 2, 1, 1, 1, 1, 1,
    8, 1, 3, 1, 2, 1, 1, 1, 6, 1, 3, 1, 3, 1, 2, 1,
    30, 1, 18, 1, 5, 1, 1, 1, 8, 1, 2, 1, 4, 1, 3, 1,
    2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1,
    4, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 4, 1, 1, 1, 7, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk092_check : checkChunk 11871 chunk092 = true := by
  decide
def chunk093 : List Nat :=
  [
    1, 5, 1, 2, 1, 1, 1, 15, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 3, 1, 4, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 7, 1, 8, 1, 2, 1, 7, 1, 26, 1, 6, 1, 3, 1, 6,
    1, 5, 1, 9, 1, 1, 1, 5, 1, 6, 1, 18, 1, 3, 1, 9,
    1, 4, 1, 2, 1, 1, 1, 8, 1, 2, 1, 1, 1, 1, 1, 1,
    1, 3, 1, 4, 1, 1, 1, 6, 1, 3, 1, 3, 1, 2, 1, 13,
    1, 5, 1, 5, 1, 1, 1, 11, 1, 2, 1, 1, 1, 1, 1, 5,
    1, 2, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk093_check : checkChunk 12000 chunk093 = true := by
  decide
def chunk094 : List Nat :=
  [
    2, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    3, 1, 4, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    6, 1, 6, 1, 2, 1, 5, 1, 4, 1, 4, 1, 3, 1, 5, 1,
    3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1, 17, 1,
    5, 1, 3, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    6, 1, 6, 1, 2, 1, 6, 1, 3, 1, 1, 1, 2, 1, 4, 1,
    4, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    28]
theorem chunk094_check : checkChunk 12129 chunk094 = true := by
  decide
def chunk095 : List Nat :=
  [
    1, 2, 1, 1, 1, 9, 1, 2, 1, 1, 1, 1, 1, 1, 1, 3,
    1, 4, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 42, 1, 14,
    1, 17, 1, 3, 1, 16, 1, 16, 1, 10, 1, 5, 1, 13, 1, 9,
    1, 12, 1, 1, 1, 8, 1, 10, 1, 25, 1, 9, 1, 19, 1, 17,
    1, 8, 1, 2, 1, 23, 1, 31, 1, 1, 1, 2, 1, 27, 1, 6,
    1, 8, 1, 2, 1, 59, 1, 13, 1, 8, 1, 7, 1, 17, 1, 12,
    1, 9, 1, 4, 1, 24, 1, 15, 1, 4, 1, 3, 1, 16, 1, 10,
    1, 15, 1, 1, 1, 1, 1, 2, 1, 18, 1, 2, 1, 26, 1, 36,
    1]
theorem chunk095_check : checkChunk 12258 chunk095 = true := by
  decide
def chunk096 : List Nat :=
  [
    6, 1, 3, 1, 17, 1, 10, 1, 18, 1, 3, 1, 75, 1, 4, 1,
    9, 1, 2, 1, 9, 1, 27, 1, 8, 1, 19, 1, 16, 1, 15, 1,
    8, 1, 4, 1, 33, 1, 19, 1, 15, 1, 5, 1, 20, 1, 7, 1,
    9, 1, 1, 1, 3, 1, 5, 1, 36, 1, 3, 1, 46, 1, 16, 1,
    6, 1, 1, 1, 32, 1, 2, 1, 1, 1, 1, 1, 1, 1, 6, 1,
    5, 1, 1, 1, 10, 1, 9, 1, 8, 1, 2, 1, 11, 1, 13, 1,
    12, 1, 4, 1, 42, 1, 5, 1, 7, 1, 6, 1, 19, 1, 8, 1,
    10, 1, 1, 1, 10, 1, 6, 1, 8, 1, 3, 1, 17, 1, 29, 1,
    2]
theorem chunk096_check : checkChunk 12387 chunk096 = true := by
  decide
def chunk097 : List Nat :=
  [
    1, 4, 1, 15, 1, 3, 1, 3, 1, 3, 1, 34, 1, 4, 1, 25,
    1, 2, 1, 10, 1, 21, 1, 47, 1, 4, 1, 26, 1, 8, 1, 8,
    1, 4, 1, 7, 1, 12, 1, 7, 1, 4, 1, 6, 1, 9, 1, 7,
    1, 1, 1, 8, 1, 7, 1, 12, 1, 4, 1, 15, 1, 6, 1, 6,
    1, 3, 1, 19, 1, 7, 1, 1, 1, 1, 1, 3, 1, 6, 1, 5,
    1, 1, 1, 5, 1, 7, 1, 5, 1, 3, 1, 23, 1, 7, 1, 8,
    1, 3, 1, 17, 1, 6, 1, 4, 1, 3, 1, 32, 1, 5, 1, 4,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 6, 1, 3,
    1]
theorem chunk097_check : checkChunk 12516 chunk097 = true := by
  decide
def chunk098 : List Nat :=
  [
    1, 1, 14, 1, 2, 1, 1, 1, 1, 1, 9, 1, 3, 1, 4, 1,
    1, 1, 6, 1, 26, 1, 4, 1, 2, 1, 13, 1, 8, 1, 8, 1,
    4, 1, 9, 1, 14, 1, 34, 1, 4, 1, 9, 1, 5, 1, 4, 1,
    1, 1, 6, 1, 7, 1, 14, 1, 7, 1, 70, 1, 19, 1, 5, 1,
    2, 1, 12, 1, 15, 1, 1, 1, 1, 1, 10, 1, 5, 1, 5, 1,
    1, 1, 9, 1, 6, 1, 7, 1, 3, 1, 27, 1, 25, 1, 24, 1,
    5, 1, 2, 1, 3, 1, 2, 1, 4, 1, 2, 1, 3, 1, 2, 1,
    1, 1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 1,
    4]
theorem chunk098_check : checkChunk 12645 chunk098 = true := by
  decide
def chunk099 : List Nat :=
  [
    1, 17, 1, 3, 1, 2, 1, 3, 1, 23, 1, 3, 1, 2, 1, 2,
    1, 7, 1, 3, 1, 3, 1, 4, 1, 19, 1, 16, 1, 5, 1, 4,
    1, 26, 1, 7, 1, 9, 1, 4, 1, 15, 1, 5, 1, 12, 1, 1,
    1, 7, 1, 9, 1, 14, 1, 4, 1, 16, 1, 4, 1, 3, 1, 3,
    1, 10, 1, 3, 1, 2, 1, 3, 1, 17, 1, 3, 1, 4, 1, 3,
    1, 6, 1, 3, 1, 2, 1, 4, 1, 10, 1, 9, 1, 3, 1, 4,
    1, 10, 1, 3, 1, 4, 1, 4, 1, 8, 1, 3, 1, 2, 1, 1,
    1, 1, 1, 2, 1, 3, 1, 1, 1, 12, 1, 11, 1, 2, 1, 2,
    1]
theorem chunk099_check : checkChunk 12774 chunk099 = true := by
  decide
def chunk100 : List Nat :=
  [
    14, 1, 12, 1, 3, 1, 3, 1, 16, 1, 3, 1, 2, 1, 1, 1,
    6, 1, 3, 1, 3, 1, 3, 1, 25, 1, 21, 1, 5, 1, 3, 1,
    8, 1, 22, 1, 7, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1,
    5, 1, 7, 1, 3, 1, 3, 1, 4, 1, 4, 1, 2, 1, 1, 1,
    2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1,
    2, 1, 2, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1,
    18]
theorem chunk100_check : checkChunk 12903 chunk100 = true := by
  decide
def chunk101 : List Nat :=
  [
    1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 1,
    1, 2, 1, 1, 1, 1, 1, 26, 1, 7, 1, 8, 1, 3, 1, 8,
    1, 8, 1, 7, 1, 4, 1, 4, 1, 7, 1, 7, 1, 1, 1, 6,
    1, 7, 1, 6, 1, 4, 1, 17, 1, 4, 1, 2, 1, 2, 1, 7,
    1, 3, 1, 1, 1, 1, 1, 5, 1, 3, 1, 4, 1, 1, 1, 6,
    1, 3, 1, 3, 1, 3, 1, 12, 1, 6, 1, 5, 1, 2, 1, 6,
    1, 6, 1, 1, 1, 2, 1, 4, 1, 3, 1, 3, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 5,
    1]
theorem chunk101_check : checkChunk 13032 chunk101 = true := by
  decide
def chunk102 : List Nat :=
  [
    2, 1, 1, 1, 1, 1, 5, 1, 3, 1, 2, 1, 1, 1, 6, 1,
    6, 1, 6, 1, 2, 1, 45, 1, 13, 1, 9, 1, 4, 1, 6, 1,
    15, 1, 7, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1, 4, 1,
    3, 1, 2, 1, 4, 1, 5, 1, 4, 1, 2, 1, 2, 1, 5, 1,
    3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 7, 1,
    3, 1, 3, 1, 2, 1, 21, 1, 8, 1, 5, 1, 4, 1, 6, 1,
    3, 1, 7, 1, 4, 1, 6, 1, 4, 1, 4, 1, 1, 1, 1, 1,
    2, 1, 4, 1, 2, 1, 18, 1, 24, 1, 2, 1, 3, 1, 11, 1,
    23]
theorem chunk102_check : checkChunk 13161 chunk102 = true := by
  decide
def chunk103 : List Nat :=
  [
    1, 1, 1, 2, 1, 14, 1, 3, 1, 4, 1, 1, 1, 6, 1, 6,
    1, 6, 1, 3, 1, 26, 1, 11, 1, 9, 1, 2, 1, 12, 1, 16,
    1, 7, 1, 3, 1, 8, 1, 8, 1, 8, 1, 1, 1, 8, 1, 7,
    1, 19, 1, 3, 1, 25, 1, 8, 1, 7, 1, 1, 1, 3, 1, 2,
    1, 1, 1, 1, 1, 3, 1, 6, 1, 5, 1, 1, 1, 4, 1, 5,
    1, 5, 1, 3, 1, 13, 1, 5, 1, 6, 1, 3, 1, 12, 1, 7,
    1, 4, 1, 3, 1, 8, 1, 5, 1, 5, 1, 1, 1, 1, 1, 2,
    1, 5, 1, 1, 1, 17, 1, 15, 1, 4, 1, 2, 1, 31, 1, 6,
    1]
theorem chunk103_check : checkChunk 13290 chunk103 = true := by
  decide
def chunk104 : List Nat :=
  [
    5, 1, 3, 1, 43, 1, 3, 1, 2, 1, 1, 1, 5, 1, 3, 1,
    3, 1, 3, 1, 8, 1, 14, 1, 5, 1, 3, 1, 7, 1, 105, 1,
    6, 1, 4, 1, 6, 1, 4, 1, 4, 1, 1, 1, 3, 1, 4, 1,
    4, 1, 3, 1, 14, 1, 7, 1, 2, 1, 1, 1, 13, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1,
    1, 1, 1, 1, 1, 1, 6, 1, 6, 1, 2, 1, 8, 1, 5, 1,
    1, 1, 2, 1, 7, 1, 5, 1, 4, 1, 1, 1, 1, 1, 2, 1,
    8, 1, 1, 1, 6, 1, 21, 1, 2, 1, 2, 1, 10, 1, 3, 1,
    1]
theorem chunk104_check : checkChunk 13419 chunk104 = true := by
  decide
def chunk105 : List Nat :=
  [
    1, 1, 1, 65, 1, 3, 1, 4, 1, 1, 1, 5, 1, 6, 1, 5,
    1, 2, 1, 15, 1, 7, 1, 8, 1, 1, 1, 7, 1, 2, 1, 4,
    1, 3, 1, 6, 1, 5, 1, 7, 1, 1, 1, 4, 1, 6, 1, 15,
    1, 3, 1, 11, 1, 4, 1, 2, 1, 1, 1, 9, 1, 2, 1, 1,
    1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 5, 1, 3, 1, 2,
    1, 1, 1, 15, 1, 2, 1, 4, 1, 1, 1, 2, 1, 2, 1, 1,
    1, 1, 1, 6, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1]
theorem chunk105_check : checkChunk 13548 chunk105 = true := by
  decide
def chunk106 : List Nat :=
  [
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 5, 1, 1, 1, 1, 1,
    1]
theorem chunk106_check : checkChunk 13677 chunk106 = true := by
  decide
def chunk107 : List Nat :=
  [
    1, 1, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1,
    1, 1, 1, 15, 1, 5, 1, 2, 1, 12, 1, 10, 1, 7, 1, 3,
    1, 8, 1, 7, 1, 7, 1, 1, 1, 7, 1, 10, 1, 13, 1, 3,
    1, 16, 1, 7, 1, 4, 1, 1, 1, 9, 1, 2, 1, 1, 1, 1,
    1, 26, 1, 3, 1, 4, 1, 1, 1, 21, 1, 3, 1, 2, 1, 3,
    1, 54, 1, 8, 1, 3, 1, 3, 1, 11, 1, 3, 1, 4, 1, 3,
    1, 7, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 7, 1, 2, 1, 1, 1, 15, 1, 2, 1, 1, 1, 1,
    1]
theorem chunk107_check : checkChunk 13806 chunk107 = true := by
  decide
def chunk108 : List Nat :=
  [
    9, 1, 3, 1, 3, 1, 1, 1, 6, 1, 12, 1, 7, 1, 2, 1,
    16, 1, 32, 1, 6, 1, 1, 1, 4, 1, 2, 1, 4, 1, 3, 1,
    6, 1, 4, 1, 4, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1,
    32, 1, 2, 1, 2, 1, 1, 1, 4, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 7, 1, 4, 1, 1, 1, 7, 1, 2, 1, 1, 1, 1, 1,
    7, 1, 2, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    7, 1, 15, 1, 2, 1, 1, 1, 26, 1, 2, 1, 1, 1, 1, 1,
    5]
theorem chunk108_check : checkChunk 13935 chunk108 = true := by
  decide
def chunk109 : List Nat :=
  [
    1, 3, 1, 4, 1, 1, 1, 3, 1, 5, 1, 7, 1, 1, 1, 17,
    1, 10, 1, 10, 1, 4, 1, 14, 1, 21, 1, 6, 1, 4, 1, 8,
    1, 5, 1, 15, 1, 1, 1, 5, 1, 6, 1, 35, 1, 4, 1, 2,
    1, 3, 1, 2, 1, 3, 1, 2, 1, 3, 1, 1, 1, 1, 1, 11,
    1, 3, 1, 2, 1, 1, 1, 2, 1, 3, 1, 2, 1, 3, 1, 9,
    1, 6, 1, 3, 1, 3, 1, 2, 1, 3, 1, 3, 1, 3, 1, 2,
    1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 4, 1, 2, 1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 22,
    1]
theorem chunk109_check : checkChunk 14064 chunk109 = true := by
  decide
def chunk110 : List Nat :=
  [
    3, 1, 2, 1, 1, 1, 6, 1, 3, 1, 3, 1, 1, 1, 15, 1,
    11, 1, 5, 1, 4, 1, 7, 1, 12, 1, 7, 1, 4, 1, 2, 1,
    3, 1, 2, 1, 1, 1, 5, 1, 7, 1, 3, 1, 3, 1, 16, 1,
    8, 1, 2, 1, 1, 1, 5, 1, 2, 1, 1, 1, 1, 1, 1, 1,
    4, 1, 5, 1, 1, 1, 3, 1, 3, 1, 3, 1, 1, 1, 15, 1,
    6, 1, 5, 1, 4, 1, 2, 1, 3, 1, 3, 1, 3, 1, 10, 1,
    3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 12, 1,
    18, 1, 2, 1, 2, 1, 13, 1, 3, 1, 1, 1, 1, 1, 11, 1,
    3]
theorem chunk110_check : checkChunk 14193 chunk110 = true := by
  decide
def chunk111 : List Nat :=
  [
    1, 4, 1, 1, 1, 5, 1, 10, 1, 13, 1, 2, 1, 32, 1, 18,
    1, 16, 1, 4, 1, 15, 1, 22, 1, 10, 1, 4, 1, 20, 1, 10,
    1, 20, 1, 2, 1, 8, 1, 7, 1, 82, 1, 7, 1, 20, 1, 13,
    1, 6, 1, 4, 1, 46, 1, 15, 1, 6, 1, 3, 1, 8, 1, 6,
    1, 11, 1, 4, 1, 20, 1, 11, 1, 10, 1, 7, 1, 19, 1, 13,
    1, 9, 1, 5, 1, 16, 1, 22, 1, 4, 1, 5, 1, 11, 1, 6,
    1, 10, 1, 1, 1, 6, 1, 6, 1, 29, 1, 3, 1, 11, 1, 12,
    1, 5, 1, 4, 1, 15, 1, 11, 1, 10, 1, 4, 1, 36, 1, 3,
    1]
theorem chunk111_check : checkChunk 14322 chunk111 = true := by
  decide
def chunk112 : List Nat :=
  [
    3, 1, 4, 1, 8, 1, 23, 1, 38, 1, 4, 1, 22, 1, 12, 1,
    9, 1, 5, 1, 8, 1, 23, 1, 10, 1, 4, 1, 12, 1, 5, 1,
    8, 1, 1, 1, 3, 1, 6, 1, 11, 1, 4, 1, 59, 1, 12, 1,
    4, 1, 3, 1, 9, 1, 21, 1, 1, 1, 1, 1, 14, 1, 3, 1,
    4, 1, 1, 1, 9, 1, 7, 1, 7, 1, 3, 1, 12, 1, 16, 1,
    12, 1, 5, 1, 13, 1, 5, 1, 7, 1, 4, 1, 19, 1, 5, 1,
    4, 1, 1, 1, 6, 1, 5, 1, 10, 1, 4, 1, 58, 1, 63, 1,
    2, 1, 5, 1, 2, 1, 3, 1, 2, 1, 4, 1, 2, 1, 3, 1,
    2]
theorem chunk112_check : checkChunk 14451 chunk112 = true := by
  decide
def chunk113 : List Nat :=
  [
    1, 4, 1, 2, 1, 3, 1, 2, 1, 4, 1, 2, 1, 4, 1, 3,
    1, 5, 1, 14, 1, 4, 1, 3, 1, 4, 1, 2, 1, 3, 1, 2,
    1, 3, 1, 3, 1, 3, 1, 2, 1, 4, 1, 2, 1, 3, 1, 2,
    1, 4, 1, 2, 1, 3, 1, 2, 1, 3, 1, 3, 1, 3, 1, 3,
    1, 3, 1, 3, 1, 3, 1, 2, 1, 4, 1, 2, 1, 4, 1, 2,
    1, 4, 1, 2, 1, 3, 1, 2, 1, 4, 1, 2, 1, 3, 1, 2,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2,
    1, 1, 1, 4, 1, 2, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2,
    1]
theorem chunk113_check : checkChunk 14580 chunk113 = true := by
  decide
def chunk114 : List Nat :=
  [
    1, 1, 3, 1, 3, 1, 3, 1, 2, 1, 3, 1, 6, 1, 5, 1,
    4, 1, 8, 1, 20, 1, 4, 1, 4, 1, 2, 1, 3, 1, 2, 1,
    1, 1, 3, 1, 3, 1, 2, 1, 4, 1, 22, 1, 4, 1, 2, 1,
    2, 1, 8, 1, 3, 1, 1, 1, 1, 1, 2, 1, 3, 1, 3, 1,
    1, 1, 4, 1, 3, 1, 2, 1, 3, 1, 27, 1, 7, 1, 3, 1,
    5, 1, 2, 1, 3, 1, 2, 1, 4, 1, 2, 1, 3, 1, 2, 1,
    1, 1, 2, 1, 3, 1, 2, 1, 3, 1, 17, 1, 4, 1, 2, 1,
    4, 1, 13, 1, 3, 1, 3, 1, 3, 1, 42, 1, 3, 1, 3, 1,
    2]
theorem chunk114_check : checkChunk 14709 chunk114 = true := by
  decide
def chunk115 : List Nat :=
  [
    1, 5, 1, 3, 1, 3, 1, 4, 1, 41, 1, 42, 1, 5, 1, 4,
    1, 27, 1, 9, 1, 6, 1, 4, 1, 11, 1, 6, 1, 5, 1, 1,
    1, 3, 1, 4, 1, 4, 1, 4, 1, 11, 1, 9, 1, 4, 1, 3,
    1, 4, 1, 4, 1, 2, 1, 3, 1, 3, 1, 3, 1, 4, 1, 3,
    1, 4, 1, 3, 1, 2, 1, 4, 1, 2, 1, 4, 1, 2, 1, 4,
    1, 2, 1, 3, 1, 3, 1, 4, 1, 10, 1, 3, 1, 2, 1, 1,
    1, 1, 1, 2, 1, 2, 1, 1, 1, 3, 1, 5, 1, 2, 1, 2,
    1, 20, 1, 3, 1, 2, 1, 3, 1, 29, 1, 3, 1, 2, 1, 1,
    1]
theorem chunk115_check : checkChunk 14838 chunk115 = true := by
  decide
def chunk116 : List Nat :=
  [
    2, 1, 3, 1, 3, 1, 3, 1, 22, 1, 24, 1, 5, 1, 3, 1,
    8, 1, 9, 1, 3, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1,
    3, 1, 3, 1, 2, 1, 3, 1, 2, 1, 3, 1, 2, 1, 1, 1,
    2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 1, 1, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 3, 1, 1, 1,
    1]
theorem chunk116_check : checkChunk 14967 chunk116 = true := by
  decide
def chunk117 : List Nat :=
  [
    1, 2, 1, 1, 1, 1, 1, 1, 1, 11, 1, 5, 1, 2, 1, 8,
    1, 7, 1, 6, 1, 3, 1, 7, 1, 5, 1, 4, 1, 1, 1, 4,
    1, 6, 1, 3, 1, 3, 1, 27, 1, 4, 1, 2, 1, 1, 1, 6,
    1, 2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 5,
    1, 3, 1, 3, 1, 2, 1, 17, 1, 5, 1, 5, 1, 1, 1, 3,
    1, 2, 1, 1, 1, 1, 1, 6, 1, 2, 1, 3, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 1, 2, 1, 1, 1, 4,
    1, 1, 1, 1, 1, 1, 1, 11, 1, 3, 1, 2, 1, 1, 1, 5,
    1]
theorem chunk117_check : checkChunk 15096 chunk117 = true := by
  decide
def chunk118 : List Nat :=
  [
    5, 1, 4, 1, 1, 1, 15, 1, 9, 1, 6, 1, 4, 1, 10, 1,
    7, 1, 4, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 1, 3, 1,
    3, 1, 2, 1, 3, 1, 12, 1, 4, 1, 2, 1, 1, 1, 2, 1,
    2, 1, 1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 3, 1,
    3, 1, 2, 1, 1, 1, 12, 1, 7, 1, 4, 1, 4, 1, 2, 1,
    3, 1, 3, 1, 3, 1, 11, 1, 3, 1, 3, 1, 1, 1, 1, 1,
    2, 1, 4, 1, 1, 1, 10, 1, 13, 1, 2, 1, 2, 1, 12, 1,
    3, 1, 1, 1, 1, 1, 8, 1, 3, 1, 4, 1, 1, 1, 5, 1,
    8]
theorem chunk118_check : checkChunk 15225 chunk118 = true := by
  decide
def chunk119 : List Nat :=
  [
    1, 7, 1, 2, 1, 32, 1, 13, 1, 12, 1, 4, 1, 12, 1, 11,
    1, 7, 1, 4, 1, 7, 1, 9, 1, 8, 1, 2, 1, 8, 1, 9,
    1, 38, 1, 7, 1, 34, 1, 8, 1, 6, 1, 4, 1, 13, 1, 9,
    1, 6, 1, 3, 1, 9, 1, 6, 1, 7, 1, 4, 1, 11, 1, 3,
    1, 3, 1, 4, 1, 12, 1, 9, 1, 5, 1, 5, 1, 10, 1, 10,
    1, 4, 1, 4, 1, 7, 1, 5, 1, 4, 1, 1, 1, 7, 1, 7,
    1, 3, 1, 3, 1, 10, 1, 12, 1, 3, 1, 4, 1, 9, 1, 10,
    1, 3, 1, 4, 1, 31, 1, 3, 1, 2, 1, 4, 1, 2, 1, 3,
    1]
theorem chunk119_check : checkChunk 15354 chunk119 = true := by
  decide
def chunk120 : List Nat :=
  [
    3, 1, 4, 1, 22, 1, 11, 1, 5, 1, 5, 1, 12, 1, 53, 1,
    3, 1, 4, 1, 12, 1, 3, 1, 3, 1, 1, 1, 3, 1, 5, 1,
    3, 1, 4, 1, 50, 1, 4, 1, 2, 1, 3, 1, 23, 1, 3, 1,
    1, 1, 1, 1, 1, 1, 3, 1, 4, 1, 1, 1, 5, 1, 3, 1,
    3, 1, 2, 1, 45, 1, 7, 1, 5, 1, 4, 1, 12, 1, 3, 1,
    5, 1, 4, 1, 10, 1, 4, 1, 4, 1, 1, 1, 6, 1, 5, 1,
    3, 1, 3, 1, 10, 1, 12, 1, 2, 1, 4, 1, 11, 1, 3, 1,
    3, 1, 3, 1, 17, 1, 3, 1, 4, 1, 2, 1, 5, 1, 8, 1,
    9]
theorem chunk120_check : checkChunk 15483 chunk120 = true := by
  decide
def chunk121 : List Nat :=
  [
    1, 4, 1, 19, 1, 14, 1, 14, 1, 4, 1, 52, 1, 4, 1, 4,
    1, 4, 1, 9, 1, 6, 1, 5, 1, 1, 1, 3, 1, 5, 1, 6,
    1, 4, 1, 10, 1, 4, 1, 3, 1, 3, 1, 8, 1, 3, 1, 1,
    1, 1, 1, 3, 1, 4, 1, 5, 1, 1, 1, 5, 1, 3, 1, 3,
    1, 3, 1, 24, 1, 5, 1, 5, 1, 3, 1, 13, 1, 3, 1, 4,
    1, 3, 1, 8, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 1,
    1]
theorem chunk121_check : checkChunk 15612 chunk121 = true := by
  decide
def chunk122 : List Nat :=
  [
    1, 1, 1, 1, 15, 1, 7, 1, 2, 1, 7, 1, 11, 1, 6, 1,
    3, 1, 8, 1, 5, 1, 4, 1, 1, 1, 1, 1, 2, 1, 11, 1,
    2, 1, 19, 1, 5, 1, 5, 1, 1, 1, 3, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 5, 1, 5, 1, 1, 1, 3, 1, 5, 1, 4, 1,
    1, 1, 18, 1, 5, 1, 6, 1, 4, 1, 2, 1, 3, 1, 3, 1,
    3, 1, 8, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 1, 4, 1,
    1, 1, 8, 1, 10, 1, 3, 1, 2, 1, 10, 1, 10, 1, 1, 1,
    1, 1, 7, 1, 4, 1, 5, 1, 1, 1, 5, 1, 9, 1, 8, 1,
    2]
theorem chunk122_check : checkChunk 15741 chunk122 = true := by
  decide
def chunk123 : List Nat :=
  [
    1, 32, 1, 23, 1, 9, 1, 4, 1, 12, 1, 12, 1, 9, 1, 6,
    1, 10, 1, 6, 1, 20, 1, 2, 1, 6, 1, 11, 1, 36, 1, 8,
    1, 29, 1, 15, 1, 6, 1, 4, 1, 6, 1, 13, 1, 7, 1, 3,
    1, 16, 1, 6, 1, 6, 1, 4, 1, 13, 1, 3, 1, 2, 1, 4,
    1, 14, 1, 7, 1, 3, 1, 5, 1, 11, 1, 3, 1, 4, 1, 4,
    1, 9, 1, 3, 1, 2, 1, 1, 1, 1, 1, 2, 1, 3, 1, 2,
    1, 9, 1, 10, 1, 2, 1, 3, 1, 19, 1, 25, 1, 3, 1, 3,
    1, 12, 1, 3, 1, 3, 1, 2, 1, 6, 1, 13, 1, 8, 1, 4,
    1]
theorem chunk123_check : checkChunk 15870 chunk123 = true := by
  decide
def chunk124 : List Nat :=
  [
    26, 1, 14, 1, 6, 1, 4, 1, 8, 1, 19, 1, 5, 1, 4, 1,
    11, 1, 4, 1, 4, 1, 1, 1, 3, 1, 6, 1, 14, 1, 3, 1,
    20, 1, 10, 1, 2, 1, 1, 1, 13, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1,
    1, 1, 9, 1, 5, 1, 2, 1, 8, 1, 7, 1, 1, 1, 2, 1,
    20, 1, 5, 1, 5, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1,
    9, 1, 12, 1, 2, 1, 2, 1, 12, 1, 3, 1, 1, 1, 1, 1,
    25, 1, 4, 1, 6, 1, 1, 1, 5, 1, 7, 1, 10, 1, 2, 1,
    29]
theorem chunk124_check : checkChunk 15999 chunk124 = true := by
  decide
def chunk125 : List Nat :=
  [
    1, 9, 1, 12, 1, 4, 1, 11, 1, 36, 1, 8, 1, 4, 1, 9,
    1, 8, 1, 21, 1, 2, 1, 7, 1, 23, 1, 45, 1, 4, 1, 20,
    1, 4, 1, 2, 1, 4, 1, 12, 1, 3, 1, 1, 1, 2, 1, 10,
    1, 3, 1, 4, 1, 2, 1, 6, 1, 3, 1, 3, 1, 4, 1, 16,
    1, 7, 1, 5, 1, 4, 1, 6, 1, 5, 1, 6, 1, 3, 1, 4,
    1, 3, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 15, 1, 4, 1, 1, 1, 26, 1, 2, 1, 1, 1, 1, 1, 13,
    1, 3, 1, 4, 1, 1, 1, 6, 1, 7, 1, 6, 1, 2, 1, 19]
theorem chunk125_check : checkChunk 16128 chunk125 = true := by
  decide
def chunk126 : List Nat :=
  [
    1, 14, 1, 8, 1, 4, 1, 8, 1, 20, 1, 7, 1, 4, 1, 7,
    1, 3, 1, 3, 1, 1, 1, 7, 1, 7, 1, 3, 1, 4, 1, 13,
    1, 8, 1, 3, 1, 2, 1, 13, 1, 3, 1, 1, 1, 1, 1, 1,
    1, 5, 1, 5, 1, 1, 1, 5, 1, 7, 1, 8, 1, 2, 1, 18,
    1, 9, 1, 61, 1, 4, 1, 14, 1, 3, 1, 7, 1, 4, 1, 6,
    1, 4, 1, 4, 1, 1, 1, 1, 1, 2, 1, 7, 1, 2, 1, 11,
    1, 19, 1, 2, 1, 3, 1, 11, 1, 13, 1, 1, 1, 2, 1, 11,
    1, 3, 1, 4, 1, 1, 1, 7, 1, 25, 1, 55, 1, 3, 1, 45]
theorem chunk126_check : checkChunk 16256 chunk126 = true := by
  decide
def allChunks : List (List Nat) :=
  [
    chunk000,
    chunk001,
    chunk002,
    chunk003,
    chunk004,
    chunk005,
    chunk006,
    chunk007,
    chunk008,
    chunk009,
    chunk010,
    chunk011,
    chunk012,
    chunk013,
    chunk014,
    chunk015,
    chunk016,
    chunk017,
    chunk018,
    chunk019,
    chunk020,
    chunk021,
    chunk022,
    chunk023,
    chunk024,
    chunk025,
    chunk026,
    chunk027,
    chunk028,
    chunk029,
    chunk030,
    chunk031,
    chunk032,
    chunk033,
    chunk034,
    chunk035,
    chunk036,
    chunk037,
    chunk038,
    chunk039,
    chunk040,
    chunk041,
    chunk042,
    chunk043,
    chunk044,
    chunk045,
    chunk046,
    chunk047,
    chunk048,
    chunk049,
    chunk050,
    chunk051,
    chunk052,
    chunk053,
    chunk054,
    chunk055,
    chunk056,
    chunk057,
    chunk058,
    chunk059,
    chunk060,
    chunk061,
    chunk062,
    chunk063,
    chunk064,
    chunk065,
    chunk066,
    chunk067,
    chunk068,
    chunk069,
    chunk070,
    chunk071,
    chunk072,
    chunk073,
    chunk074,
    chunk075,
    chunk076,
    chunk077,
    chunk078,
    chunk079,
    chunk080,
    chunk081,
    chunk082,
    chunk083,
    chunk084,
    chunk085,
    chunk086,
    chunk087,
    chunk088,
    chunk089,
    chunk090,
    chunk091,
    chunk092,
    chunk093,
    chunk094,
    chunk095,
    chunk096,
    chunk097,
    chunk098,
    chunk099,
    chunk100,
    chunk101,
    chunk102,
    chunk103,
    chunk104,
    chunk105,
    chunk106,
    chunk107,
    chunk108,
    chunk109,
    chunk110,
    chunk111,
    chunk112,
    chunk113,
    chunk114,
    chunk115,
    chunk116,
    chunk117,
    chunk118,
    chunk119,
    chunk120,
    chunk121,
    chunk122,
    chunk123,
    chunk124,
    chunk125,
    chunk126
  ]

theorem all_chunks_valid : ChunksValid 3 allChunks := by
  refine ⟨checkChunk_sound chunk000_check, ?_⟩
  refine ⟨checkChunk_sound chunk001_check, ?_⟩
  refine ⟨checkChunk_sound chunk002_check, ?_⟩
  refine ⟨checkChunk_sound chunk003_check, ?_⟩
  refine ⟨checkChunk_sound chunk004_check, ?_⟩
  refine ⟨checkChunk_sound chunk005_check, ?_⟩
  refine ⟨checkChunk_sound chunk006_check, ?_⟩
  refine ⟨checkChunk_sound chunk007_check, ?_⟩
  refine ⟨checkChunk_sound chunk008_check, ?_⟩
  refine ⟨checkChunk_sound chunk009_check, ?_⟩
  refine ⟨checkChunk_sound chunk010_check, ?_⟩
  refine ⟨checkChunk_sound chunk011_check, ?_⟩
  refine ⟨checkChunk_sound chunk012_check, ?_⟩
  refine ⟨checkChunk_sound chunk013_check, ?_⟩
  refine ⟨checkChunk_sound chunk014_check, ?_⟩
  refine ⟨checkChunk_sound chunk015_check, ?_⟩
  refine ⟨checkChunk_sound chunk016_check, ?_⟩
  refine ⟨checkChunk_sound chunk017_check, ?_⟩
  refine ⟨checkChunk_sound chunk018_check, ?_⟩
  refine ⟨checkChunk_sound chunk019_check, ?_⟩
  refine ⟨checkChunk_sound chunk020_check, ?_⟩
  refine ⟨checkChunk_sound chunk021_check, ?_⟩
  refine ⟨checkChunk_sound chunk022_check, ?_⟩
  refine ⟨checkChunk_sound chunk023_check, ?_⟩
  refine ⟨checkChunk_sound chunk024_check, ?_⟩
  refine ⟨checkChunk_sound chunk025_check, ?_⟩
  refine ⟨checkChunk_sound chunk026_check, ?_⟩
  refine ⟨checkChunk_sound chunk027_check, ?_⟩
  refine ⟨checkChunk_sound chunk028_check, ?_⟩
  refine ⟨checkChunk_sound chunk029_check, ?_⟩
  refine ⟨checkChunk_sound chunk030_check, ?_⟩
  refine ⟨checkChunk_sound chunk031_check, ?_⟩
  refine ⟨checkChunk_sound chunk032_check, ?_⟩
  refine ⟨checkChunk_sound chunk033_check, ?_⟩
  refine ⟨checkChunk_sound chunk034_check, ?_⟩
  refine ⟨checkChunk_sound chunk035_check, ?_⟩
  refine ⟨checkChunk_sound chunk036_check, ?_⟩
  refine ⟨checkChunk_sound chunk037_check, ?_⟩
  refine ⟨checkChunk_sound chunk038_check, ?_⟩
  refine ⟨checkChunk_sound chunk039_check, ?_⟩
  refine ⟨checkChunk_sound chunk040_check, ?_⟩
  refine ⟨checkChunk_sound chunk041_check, ?_⟩
  refine ⟨checkChunk_sound chunk042_check, ?_⟩
  refine ⟨checkChunk_sound chunk043_check, ?_⟩
  refine ⟨checkChunk_sound chunk044_check, ?_⟩
  refine ⟨checkChunk_sound chunk045_check, ?_⟩
  refine ⟨checkChunk_sound chunk046_check, ?_⟩
  refine ⟨checkChunk_sound chunk047_check, ?_⟩
  refine ⟨checkChunk_sound chunk048_check, ?_⟩
  refine ⟨checkChunk_sound chunk049_check, ?_⟩
  refine ⟨checkChunk_sound chunk050_check, ?_⟩
  refine ⟨checkChunk_sound chunk051_check, ?_⟩
  refine ⟨checkChunk_sound chunk052_check, ?_⟩
  refine ⟨checkChunk_sound chunk053_check, ?_⟩
  refine ⟨checkChunk_sound chunk054_check, ?_⟩
  refine ⟨checkChunk_sound chunk055_check, ?_⟩
  refine ⟨checkChunk_sound chunk056_check, ?_⟩
  refine ⟨checkChunk_sound chunk057_check, ?_⟩
  refine ⟨checkChunk_sound chunk058_check, ?_⟩
  refine ⟨checkChunk_sound chunk059_check, ?_⟩
  refine ⟨checkChunk_sound chunk060_check, ?_⟩
  refine ⟨checkChunk_sound chunk061_check, ?_⟩
  refine ⟨checkChunk_sound chunk062_check, ?_⟩
  refine ⟨checkChunk_sound chunk063_check, ?_⟩
  refine ⟨checkChunk_sound chunk064_check, ?_⟩
  refine ⟨checkChunk_sound chunk065_check, ?_⟩
  refine ⟨checkChunk_sound chunk066_check, ?_⟩
  refine ⟨checkChunk_sound chunk067_check, ?_⟩
  refine ⟨checkChunk_sound chunk068_check, ?_⟩
  refine ⟨checkChunk_sound chunk069_check, ?_⟩
  refine ⟨checkChunk_sound chunk070_check, ?_⟩
  refine ⟨checkChunk_sound chunk071_check, ?_⟩
  refine ⟨checkChunk_sound chunk072_check, ?_⟩
  refine ⟨checkChunk_sound chunk073_check, ?_⟩
  refine ⟨checkChunk_sound chunk074_check, ?_⟩
  refine ⟨checkChunk_sound chunk075_check, ?_⟩
  refine ⟨checkChunk_sound chunk076_check, ?_⟩
  refine ⟨checkChunk_sound chunk077_check, ?_⟩
  refine ⟨checkChunk_sound chunk078_check, ?_⟩
  refine ⟨checkChunk_sound chunk079_check, ?_⟩
  refine ⟨checkChunk_sound chunk080_check, ?_⟩
  refine ⟨checkChunk_sound chunk081_check, ?_⟩
  refine ⟨checkChunk_sound chunk082_check, ?_⟩
  refine ⟨checkChunk_sound chunk083_check, ?_⟩
  refine ⟨checkChunk_sound chunk084_check, ?_⟩
  refine ⟨checkChunk_sound chunk085_check, ?_⟩
  refine ⟨checkChunk_sound chunk086_check, ?_⟩
  refine ⟨checkChunk_sound chunk087_check, ?_⟩
  refine ⟨checkChunk_sound chunk088_check, ?_⟩
  refine ⟨checkChunk_sound chunk089_check, ?_⟩
  refine ⟨checkChunk_sound chunk090_check, ?_⟩
  refine ⟨checkChunk_sound chunk091_check, ?_⟩
  refine ⟨checkChunk_sound chunk092_check, ?_⟩
  refine ⟨checkChunk_sound chunk093_check, ?_⟩
  refine ⟨checkChunk_sound chunk094_check, ?_⟩
  refine ⟨checkChunk_sound chunk095_check, ?_⟩
  refine ⟨checkChunk_sound chunk096_check, ?_⟩
  refine ⟨checkChunk_sound chunk097_check, ?_⟩
  refine ⟨checkChunk_sound chunk098_check, ?_⟩
  refine ⟨checkChunk_sound chunk099_check, ?_⟩
  refine ⟨checkChunk_sound chunk100_check, ?_⟩
  refine ⟨checkChunk_sound chunk101_check, ?_⟩
  refine ⟨checkChunk_sound chunk102_check, ?_⟩
  refine ⟨checkChunk_sound chunk103_check, ?_⟩
  refine ⟨checkChunk_sound chunk104_check, ?_⟩
  refine ⟨checkChunk_sound chunk105_check, ?_⟩
  refine ⟨checkChunk_sound chunk106_check, ?_⟩
  refine ⟨checkChunk_sound chunk107_check, ?_⟩
  refine ⟨checkChunk_sound chunk108_check, ?_⟩
  refine ⟨checkChunk_sound chunk109_check, ?_⟩
  refine ⟨checkChunk_sound chunk110_check, ?_⟩
  refine ⟨checkChunk_sound chunk111_check, ?_⟩
  refine ⟨checkChunk_sound chunk112_check, ?_⟩
  refine ⟨checkChunk_sound chunk113_check, ?_⟩
  refine ⟨checkChunk_sound chunk114_check, ?_⟩
  refine ⟨checkChunk_sound chunk115_check, ?_⟩
  refine ⟨checkChunk_sound chunk116_check, ?_⟩
  refine ⟨checkChunk_sound chunk117_check, ?_⟩
  refine ⟨checkChunk_sound chunk118_check, ?_⟩
  refine ⟨checkChunk_sound chunk119_check, ?_⟩
  refine ⟨checkChunk_sound chunk120_check, ?_⟩
  refine ⟨checkChunk_sound chunk121_check, ?_⟩
  refine ⟨checkChunk_sound chunk122_check, ?_⟩
  refine ⟨checkChunk_sound chunk123_check, ?_⟩
  refine ⟨checkChunk_sound chunk124_check, ?_⟩
  refine ⟨checkChunk_sound chunk125_check, ?_⟩
  refine ⟨checkChunk_sound chunk126_check, ?_⟩
  trivial

theorem totalLength_allChunks : totalLength allChunks = 16381 := by
  rfl

/-- Every start in the stated finite range has an in-window strict drop of
`barrierPotential`. This is a finite theorem, not a uniform drift theorem. -/
theorem finite_barrier_contraction_below_16384 (n : Nat)
    (hn : 3 ≤ n) (hN : n < 16384) :
    ∃ k, 1 ≤ k ∧ k ≤ 15 * Nat.size n ∧
      barrierPotential (acceleratedOrbit n k) < barrierPotential n := by
  apply ChunksValid.in_range all_chunks_valid hn
  rw [totalLength_allChunks]
  omega

/-- Mandatory explicit test: earliest drop for `19`, with all numerical values. -/
theorem test_19 :
    GoodAt 19 4 ∧ acceleratedOrbit 19 4 = 11 ∧
      barrierPotential 19 = 11 ∧ barrierPotential 11 = 10 := by
  decide

/-- Mandatory explicit test: earliest drop for `27`, despite value growth to `31`. -/
theorem test_27 :
    GoodAt 27 3 ∧ acceleratedOrbit 27 3 = 31 ∧
      barrierPotential 27 = 12 ∧ barrierPotential 31 = 11 := by
  decide

/-- Mandatory explicit test: earliest drop for `850`, with all numerical values. -/
theorem test_850 :
    GoodAt 850 1 ∧ acceleratedOrbit 850 1 = 425 ∧
      barrierPotential 850 = 23 ∧ barrierPotential 425 = 21 := by
  decide

/-- The warned-about later time for `19` is neither a value drop nor a potential drop. -/
theorem warning_19_k8 :
    acceleratedOrbit 19 8 = 20 ∧ 19 < 20 ∧
      barrierPotential 20 = barrierPotential 19 := by
  decide

/-- The warned-about time for `35` is neither a value drop nor a potential drop. -/
theorem warning_35_k3 :
    acceleratedOrbit 35 3 = 40 ∧ 35 < 40 ∧
      barrierPotential 40 = barrierPotential 35 := by
  decide

/-- Exact data at the warned-about later time for `850`; it is not the chosen witness. -/
theorem warning_850_k3 :
    acceleratedOrbit 850 3 = 319 ∧
      barrierPotential 850 = 23 ∧ barrierPotential 319 = 19 := by
  decide


/-! ## Exact XOR-transition semantics and conditional closure -/

/-- Number of transitions in a finite bit list, including the transition from
its last bit to the implicit leading zero. -/
def transitionCount : List Bool → ℕ
  | [] => 0
  | b :: bs => (bne b bs.headI).toNat + transitionCount bs

/-- Number of runs of `true`, given the bit immediately before the list. -/
def oneRunsFrom (previous : Bool) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b && !previous then 1 else 0) + oneRunsFrom b bs

/-- Number of maximal runs of one-bits in a natural number. -/
def maximalOneRuns (n : ℕ) : ℕ := oneRunsFrom false n.bits

@[simp] theorem popCount_zero : Nat.popCount 0 = 0 := rfl

@[simp] theorem popCount_bit (b : Bool) (n : ℕ) :
    Nat.popCount (Nat.bit b n) = b.toNat + Nat.popCount n := by
  by_cases hn : n = 0
  · subst n
    cases b <;> rfl
  · rw [Nat.popCount, Nat.bits_append_bit _ _ (fun h ↦ (hn h).elim)]
    cases b <;> simp [Nat.popCount, Nat.add_comm]

/-- One-step recurrence for the integer whose bits are the adjacent XORs. -/
theorem xor_shiftRight_one_bit (b : Bool) (n : ℕ) :
    (Nat.bit b n) ^^^ ((Nat.bit b n) >>> 1) =
      Nat.bit (bne b n.bodd) (n ^^^ (n >>> 1)) := by
  induction n using Nat.binaryRec' with
  | zero => cases b <;> rfl
  | bit c n hc ih => simp

@[simp] theorem bitIslands_zero : bitIslands 0 = 0 := rfl

/-- `bitIslands` is precisely the number of list transitions. -/
theorem bitIslands_eq_transitionCount (n : ℕ) :
    bitIslands n = transitionCount n.bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      change Nat.popCount ((Nat.bit b n) ^^^ ((Nat.bit b n) >>> 1)) = _
      rw [xor_shiftRight_one_bit, popCount_bit]
      change Nat.popCount (n ^^^ (n >>> 1)) = transitionCount n.bits at ih
      rw [ih, Nat.bits_append_bit _ _ hn]
      simp [transitionCount, Nat.bodd_eq_bits_head]

/-- Starting with `previous = false` creates one more run than starting with
`previous = true` exactly when the first stored bit is one. -/
theorem oneRunsFrom_false (bs : List Bool) :
    oneRunsFrom false bs = oneRunsFrom true bs + bs.headI.toNat := by
  cases bs with
  | nil => rfl
  | cons b bs => cases b <;> simp [oneRunsFrom, Nat.add_comm]

/-- Every transition is counted exactly once by the two possible initial-state
run counts. -/
theorem transitionCount_eq_two_sided_runs (bs : List Bool) :
    transitionCount bs = oneRunsFrom false bs + oneRunsFrom true bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have h := oneRunsFrom_false bs
      cases b <;> cases hhead : bs.headI <;>
        simp [transitionCount, oneRunsFrom, hhead] at * <;> omega

/-- Exact correction between XOR transitions and maximal one-runs. -/
theorem transitionCount_add_low_bit (n : ℕ) :
    bitIslands n + n.bodd.toNat = 2 * maximalOneRuns n := by
  rw [bitIslands_eq_transitionCount, transitionCount_eq_two_sided_runs,
    maximalOneRuns, Nat.bodd_eq_bits_head]
  have h := oneRunsFrom_false n.bits
  omega

theorem bitIslands_even (n : ℕ) (hn : n.bodd = false) :
    bitIslands n = 2 * maximalOneRuns n := by
  have h := transitionCount_add_low_bit n
  simp [hn] at h
  exact h

theorem bitIslands_odd (n : ℕ) (hn : n.bodd = true) :
    bitIslands n + 1 = 2 * maximalOneRuns n := by
  have h := transitionCount_add_low_bit n
  simpa [hn] using h

/-- Modulo-two form of the exact correction. -/
theorem bitIslands_add_mod_two (n : ℕ) :
    bitIslands n + n % 2 = 2 * maximalOneRuns n := by
  rw [Nat.mod_two_of_bodd]
  exact transitionCount_add_low_bit n

/-- A linear island potential is a doubled run potential up to the exact parity
correction. This is an algebraic identity, not a contraction assertion. -/
theorem weighted_island_potential_correction (a b c n : ℕ) :
    a * Nat.size n + b * Nat.popCount n + c * bitIslands n + c * (n % 2) =
      a * Nat.size n + b * Nat.popCount n + 2 * c * maximalOneRuns n := by
  have h := bitIslands_add_mod_two n
  calc
    a * Nat.size n + b * Nat.popCount n + c * bitIslands n + c * (n % 2) =
        a * Nat.size n + b * Nat.popCount n + c * (bitIslands n + n % 2) := by ring
    _ = a * Nat.size n + b * Nat.popCount n + 2 * c * maximalOneRuns n := by
      rw [h]
      ring

/-- Pointwise, the XOR integer stores precisely the adjacent-bit transitions. -/
theorem testBit_xor_shiftRight_one (n j : ℕ) :
    (n ^^^ (n >>> 1)).testBit j = bne (n.testBit j) (n.testBit (j + 1)) := by
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1 j]

/-- Low-bit recurrence, valid even for the noncanonical `Nat.bit false 0`. -/
theorem bitIslands_bit (b : Bool) (n : ℕ) :
    bitIslands (Nat.bit b n) = (bne b n.bodd).toNat + bitIslands n := by
  unfold bitIslands
  rw [xor_shiftRight_one_bit, popCount_bit]

@[simp] theorem popCount_two_mul (n : ℕ) :
    Nat.popCount (2 * n) = Nat.popCount n := by
  simpa using popCount_bit false n

@[simp] theorem popCount_two_mul_add_one (n : ℕ) :
    Nat.popCount (2 * n + 1) = Nat.popCount n + 1 := by
  simpa [Nat.add_comm] using popCount_bit true n

theorem bitIslands_two_mul (n : ℕ) :
    bitIslands (2 * n) = n.bodd.toNat + bitIslands n := by
  simpa using bitIslands_bit false n

theorem bitIslands_two_mul_add_one (n : ℕ) :
    bitIslands (2 * n + 1) = (!n.bodd).toNat + bitIslands n := by
  simpa using bitIslands_bit true n

/-- Appending a zero at the bottom does not change the number of one-runs. -/
theorem maximalOneRuns_two_mul (n : ℕ) :
    maximalOneRuns (2 * n) = maximalOneRuns n := by
  have h := transitionCount_add_low_bit n
  have h2 := transitionCount_add_low_bit (2 * n)
  have ht := bitIslands_two_mul n
  cases hb : n.bodd <;> simp [hb] at h h2 ht <;> omega

/-- Appending a one at the bottom creates a new run exactly when the old low
bit was zero. -/
theorem maximalOneRuns_two_mul_add_one (n : ℕ) :
    maximalOneRuns (2 * n + 1) = maximalOneRuns n + (!n.bodd).toNat := by
  have h := transitionCount_add_low_bit n
  have h2 := transitionCount_add_low_bit (2 * n + 1)
  have ht := bitIslands_two_mul_add_one n
  cases hb : n.bodd <;> simp [hb] at h h2 ht ⊢ <;> omega

theorem maximalOneRuns_pos {n : ℕ} (hn : n ≠ 0) : 0 < maximalOneRuns n := by
  induction n using Nat.binaryRec' with
  | zero => exact (hn rfl).elim
  | bit b n h ih =>
      rw [maximalOneRuns, Nat.bits_append_bit _ _ h]
      cases b with
      | false =>
          have hn' : n ≠ 0 := by
            intro hn0
            have hb := h hn0
            contradiction
          simpa [maximalOneRuns, oneRunsFrom] using ih hn'
      | true => simp [oneRunsFrom]

theorem bitIslands_pos {n : ℕ} (hn : n ≠ 0) : 0 < bitIslands n := by
  have h := transitionCount_add_low_bit n
  have hr := maximalOneRuns_pos hn
  cases hb : n.bodd <;> simp [hb] at h <;> omega

theorem maximalOneRuns_eq_zero_iff (n : ℕ) : maximalOneRuns n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp := maximalOneRuns_pos hn
    omega
  · rintro rfl
    rfl

theorem bitIslands_eq_zero_iff (n : ℕ) : bitIslands n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp := bitIslands_pos hn
    omega
  · rintro rfl
    exact bitIslands_zero

theorem oneRunsFrom_le_count (previous : Bool) (bs : List Bool) :
    oneRunsFrom previous bs ≤ bs.count true := by
  induction bs generalizing previous with
  | nil => simp [oneRunsFrom]
  | cons b bs ih =>
      cases b <;> cases previous <;>
        simp [oneRunsFrom, Nat.add_comm] at * <;> omega

theorem maximalOneRuns_le_popCount (n : ℕ) :
    maximalOneRuns n ≤ Nat.popCount n := by
  exact oneRunsFrom_le_count false n.bits

theorem bitIslands_le_two_popCount (n : ℕ) :
    bitIslands n ≤ 2 * Nat.popCount n := by
  have h := transitionCount_add_low_bit n
  have hp := maximalOneRuns_le_popCount n
  omega

theorem transitionCount_le_length (bs : List Bool) :
    transitionCount bs ≤ bs.length := by
  induction bs with
  | nil => simp [transitionCount]
  | cons b bs ih =>
      cases b <;> cases h : bs.headI <;>
        simp [transitionCount, h] at * <;> omega

theorem bitIslands_le_size (n : ℕ) : bitIslands n ≤ Nat.size n := by
  rw [← Nat.size_eq_bits_len, bitIslands_eq_transitionCount]
  exact transitionCount_le_length n.bits

/-- The unaccelerated (standard) Collatz map. -/
def standardStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

/-- The `k`-th point of the standard orbit. -/
def standardOrbit (n : ℕ) (k : ℕ) : ℕ :=
  standardStep^[k] n

/-- Convergence means hitting `1` at a finite, explicitly witnessed time. -/
def AcceleratedConverges (n : ℕ) : Prop :=
  ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Standard convergence, again defined by hitting `1`, not by an arbitrary
cycle or by a scalar drift condition. -/
def StandardConverges (n : ℕ) : Prop :=
  ∃ k : ℕ, standardOrbit n k = 1

/-- Reachability in finitely many standard steps. -/
def StandardReaches (n m : ℕ) : Prop :=
  ∃ k : ℕ, standardOrbit n k = m

/-- The accelerated conjecture is stated only for positive inputs. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → AcceleratedConverges n

/-- The standard conjecture is stated independently, for positive inputs. -/
def StandardCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → StandardConverges n

/-- The exact bounded negative-drift interface used for conditional closure.
No part of this definition is asserted as a theorem. -/
def UniformNegativeDrift (potential : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 * Nat.size n ∧
      potential (acceleratedOrbit n k) < potential n

lemma acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := by
  rfl

lemma acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

lemma acceleratedOrbit_add (n : ℕ) (k l : ℕ) :
    acceleratedOrbit n (k + l) =
      acceleratedOrbit (acceleratedOrbit n k) l := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep l k n

lemma standardOrbit_zero (n : ℕ) : standardOrbit n 0 = n := by
  rfl

lemma standardOrbit_add (n : ℕ) (k l : ℕ) :
    standardOrbit n (k + l) = standardOrbit (standardOrbit n k) l := by
  simpa only [standardOrbit, Nat.add_comm] using
    Function.iterate_add_apply standardStep l k n

lemma acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with heven
  · have hdvd : 2 ∣ n := by
      rcases heven with ⟨r, hr⟩
      exact ⟨r, by omega⟩
    exact Nat.div_pos (Nat.le_of_dvd hn hdvd) (by decide)
  · exact Nat.div_pos (by omega) (by decide)

lemma acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

lemma standardReaches_refl (n : ℕ) : StandardReaches n n := by
  exact ⟨0, rfl⟩

lemma standardReaches_trans {a b c : ℕ}
    (hab : StandardReaches a b) (hbc : StandardReaches b c) :
    StandardReaches a c := by
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  exact ⟨k + l, by rw [standardOrbit_add, hk, hl]⟩

/-- Every accelerated step is reachable by one standard step in the even
case and by two standard steps in the odd case. -/
lemma standardReaches_acceleratedStep (n : ℕ) :
    StandardReaches n (acceleratedStep n) := by
  by_cases heven : Even n
  · exact ⟨1, by simp [standardOrbit, standardStep, acceleratedStep, heven]⟩
  · have hodd : n % 2 = 1 :=
      Nat.odd_iff.mp (Nat.not_even_iff_odd.mp heven)
    have heven' : Even (3 * n + 1) :=
      Nat.even_iff.mpr (by omega)
    exact ⟨2, by
      simp [standardOrbit, Function.iterate_succ_apply, standardStep,
        acceleratedStep, heven, heven']⟩

/-- The standard orbit reaches every point of the accelerated orbit. -/
lemma standardReaches_acceleratedOrbit (n : ℕ) (k : ℕ) :
    StandardReaches n (acceleratedOrbit n k) := by
  induction k with
  | zero => exact standardReaches_refl n
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact standardReaches_trans ih (standardReaches_acceleratedStep _)

/-- Accelerated convergence implies standard convergence by exact orbit
simulation; no drift hypothesis is involved in this implication. -/
theorem standardConverges_of_acceleratedConverges {n : ℕ}
    (h : AcceleratedConverges n) : StandardConverges n := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨l, hl⟩ := standardReaches_acceleratedOrbit n k
  exact ⟨l, hl.trans hk⟩

/-- Bounded uniform negative drift of a natural-valued potential gives
accelerated convergence on every positive input.  The proof is well-founded
induction on the potential, with explicit base cases `n = 1` and `n = 2`. -/
theorem acceleratedCollatzConjecture_of_uniformNegativeDrift
    (potential : ℕ → ℕ) (hdrift : UniformNegativeDrift potential) :
    AcceleratedCollatzConjecture := by
  suffices h : ∀ q n : ℕ, potential n = q → 1 ≤ n → AcceleratedConverges n by
    intro n hn
    exact h (potential n) n rfl hn
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
      intro n hpotential hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      by_cases hn2 : n = 2
      · subst n
        exact ⟨1, by norm_num [acceleratedOrbit, acceleratedStep]⟩
      have hn3 : 3 ≤ n := by omega
      obtain ⟨k, hk, _hkbound, hdecrease⟩ := hdrift n hn3
      have horbit_pos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
      obtain ⟨l, hl⟩ :=
        ih (potential (acceleratedOrbit n k)) (by omega)
          (acceleratedOrbit n k) rfl horbit_pos
      exact ⟨k + l, by rw [acceleratedOrbit_add, hl]⟩

/-- Conditional closure for both formulations.  In particular, this theorem
does not prove either Collatz conjecture without the explicit drift premise. -/
theorem collatzConjectures_of_uniformNegativeDrift
    (potential : ℕ → ℕ) (hdrift : UniformNegativeDrift potential) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture := by
  have haccelerated := acceleratedCollatzConjecture_of_uniformNegativeDrift
    potential hdrift
  refine ⟨haccelerated, ?_⟩
  intro n hn
  exact standardConverges_of_acceleratedConverges (haccelerated n hn)


/-- Conditional closure specialized to the selected barrier potential.  The
uniform global drift premise is not supplied by the finite-range certificate. -/
theorem collatzConjectures_of_barrierPotentialDrift
    (hdrift : UniformNegativeDrift barrierPotential) :
    AcceleratedCollatzConjecture ∧ StandardCollatzConjecture :=
  collatzConjectures_of_uniformNegativeDrift barrierPotential hdrift

#print axioms carry_le_two
#print axioms double_zero_blocks_carry_cascade
#print axioms transitionCount_add_low_bit
#print axioms weighted_island_potential_correction
#print axioms bitIslands_le_size
#print axioms all_chunks_valid
#print axioms collatzConjectures_of_barrierPotentialDrift
#print axioms finite_barrier_contraction_below_16384

end CollatzCarryBarrier
