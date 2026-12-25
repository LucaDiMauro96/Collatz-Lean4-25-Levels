namespace CollatzGaussEulerAssault

/-- A positive power-of-two multiple, diminished by one, is odd. -/
theorem odd_three_pow_mul_two_pow_succ_sub_one (j r : ℕ) :
    Odd (3 ^ j * 2 ^ (r + 1) - 1) := by
  have hfactor : 3 ^ j * 2 ^ (r + 1) =
      2 * (3 ^ j * 2 ^ r) := by
    rw [pow_succ]
    ring
  rw [hfactor, Nat.odd_iff]
  have hpos : 0 < 3 ^ j * 2 ^ r := by positivity
  omega

/-- The all-odd accelerated orbit in coordinates with no truncated time
subtraction: after `j` steps the remaining power of two has exponent `r`. -/
theorem acceleratedOrbit_two_pow_add_sub_one (j r : ℕ) :
    acceleratedOrbit (2 ^ (j + r) - 1) j = 3 ^ j * 2 ^ r - 1 := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
      rw [show j + 1 + r = j + (r + 1) by omega]
      rw [acceleratedOrbit_succ, ih (r + 1)]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [two_mul_acceleratedStep_of_odd
        (odd_three_pow_mul_two_pow_succ_sub_one j r)]
      have hposleft : 0 < 3 ^ (j + 1) * 2 ^ r := by positivity
      have hposright : 0 < 3 ^ j * 2 ^ (r + 1) := by positivity
      have hpow : 2 * (3 ^ (j + 1) * 2 ^ r) =
          3 * (3 ^ j * 2 ^ (r + 1)) := by
        rw [pow_succ, pow_succ]
        ring
      omega

/-- Closed form of the accelerated orbit from `2^k-1`, valid through time
`k`; at the terminal time the right side is `3^k-1`. -/
theorem uniform_acceleratedOrbit_two_pow_sub_one {k j : ℕ} (hj : j ≤ k) :
    acceleratedOrbit (2 ^ k - 1) j = 3 ^ j * 2 ^ (k - j) - 1 := by
  simpa only [Nat.add_sub_of_le hj] using
    (acceleratedOrbit_two_pow_add_sub_one j (k - j))

/-- Every input before time `k` is odd, so the first `k` parities from
`2^k-1` are all `true`. -/
theorem parityWord_two_pow_sub_one (k : ℕ) :
    parityWord (2 ^ k - 1) k = List.replicate k true := by
  unfold parityWord
  rw [← List.ofFn_const k true]
  apply congrArg (fun f : Fin k → Bool => List.ofFn f)
  funext j
  have hj : j.val ≤ k := Nat.le_of_lt j.isLt
  have hpos : 0 < k - j.val := Nat.sub_pos_of_lt j.isLt
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hodd : Odd (acceleratedOrbit (2 ^ k - 1) j.val) := by
    rw [uniform_acceleratedOrbit_two_pow_sub_one hj, hr]
    exact odd_three_pow_mul_two_pow_succ_sub_one j.val r
  exact parityBit_of_odd hodd

/-- Gauss reconstruction evaluates the all-`true` word to the maximal
canonical residue, including the empty word at depth zero. -/
@[simp] theorem gaussCanonicalResidue_replicate_true (k : ℕ) :
    gaussCanonicalResidue (List.replicate k true) = 2 ^ k - 1 := by
  have hp : 0 < 2 ^ k := by positivity
  have hlt : 2 ^ k - 1 < 2 ^ k := by omega
  have hsize : Nat.size (2 ^ k - 1) ≤ k := Nat.size_le.mpr hlt
  have hrecon := gaussCanonicalResidue_parityWord
    (n := 2 ^ k - 1) (k := k) hsize
  rwa [parityWord_two_pow_sub_one k] at hrecon

/-- A word of length at least `L+1` consisting entirely of `true` bits
cannot occur for an input of binary size `L`. -/
theorem uniform_all_true_escape_for_any_L {n L k : ℕ}
    (hsize : Nat.size n = L) (hL : 2 ≤ L) (hk : L + 1 ≤ k) :
    parityWord n k ≠ List.replicate k true := by
  intro hword
  have hnk : Nat.size n ≤ k := by omega
  have hrecon := gaussCanonicalResidue_parityWord (n := n) (k := k) hnk
  rw [hword, gaussCanonicalResidue_replicate_true k] at hrecon
  have hnlt : n < 2 ^ L := (size_bounds hsize (by omega)).2
  have hpow : 2 ^ (L + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) hk
  have hsucc : 2 ^ (L + 1) = 2 * 2 ^ L := by
    rw [pow_succ]
    ring
  have hp : 0 < 2 ^ L := by positivity
  omega

end CollatzGaussEulerAssault
