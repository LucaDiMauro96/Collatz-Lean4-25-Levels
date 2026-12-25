import Collatz.Level3_DiophantineRigidity.CollatzDiophantineRigidity

namespace CollatzDiophantineRigidity

/-- A prefix with an odd step has strictly positive correction. -/
theorem cycleCorrection_pos_of_cycleOdds_pos {n k : ℕ}
    (hS : 0 < cycleOdds n k) : 0 < cycleCorrection n k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleCorrection_succ_of_odd h]
        positivity

/-- A simple explicit linear bound on the recursive correction. -/
theorem cycleCorrection_le (n : ℕ) (k : ℕ) :
    cycleCorrection n k ≤ (3 ^ cycleOdds n k - 1) * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrection_succ_of_even h, cycleOdds_succ_of_even h]
        have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        exact ih.trans (Nat.mul_le_mul_left _ hpow)
      · rw [cycleCorrection_succ_of_odd h, cycleOdds_succ_of_odd h]
        have h3 : 0 < 3 ^ cycleOdds n k := pow_pos (by norm_num) _
        have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
        calc
          3 * cycleCorrection n k + 2 ^ k ≤
              3 * ((3 ^ cycleOdds n k - 1) * 2 ^ k) + 2 ^ k :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 3 ih) _
          _ = (3 ^ (cycleOdds n k + 1) - 2) * 2 ^ k := by
            rw [pow_succ]
            have h32 : 2 ≤ 3 ^ cycleOdds n k * 3 := by nlinarith
            zify [h3, h32]
            ring
          _ ≤ (3 ^ (cycleOdds n k + 1) - 1) * 2 ^ (k + 1) := by
            have hA : (3 ^ (cycleOdds n k + 1) - 2) * 2 ^ k ≤
                (3 ^ (cycleOdds n k + 1) - 1) * 2 ^ k :=
              Nat.mul_le_mul_right _ (by omega)
            exact hA.trans (Nat.mul_le_mul_left _ hpow)

/-- The correction of a single-odd-step prefix is a power of two with the
exponent given by the time of that step. -/
theorem exists_correction_eq_two_pow_of_cycleOdds_eq_one {n k : ℕ}
    (hS : cycleOdds n k = 1) :
    ∃ i : ℕ, i < k ∧ cycleCorrection n k = 2 ^ i := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h] at hS
        obtain ⟨i, hi, hc⟩ := ih hS
        exact ⟨i, by omega, by rwa [cycleCorrection_succ_of_even h]⟩
      · rw [cycleOdds_succ_of_odd h] at hS
        have hprev : cycleOdds n k = 0 := by omega
        have hc : cycleCorrection n k = 0 :=
          cycleCorrection_eq_zero_of_cycleOdds_eq_zero hprev
        refine ⟨k, by omega, ?_⟩
        rw [cycleCorrection_succ_of_odd h, hc]
        simp

/-- Classification of all single-odd-step closed orbits. -/
theorem single_odd_cycle_classify {n k : ℕ} (_hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : cycleOdds n k = 1) :
    ∃ i : ℕ, i < k ∧ cycleCorrection n k = 2 ^ i ∧
      (2 ^ k - 3) * n = 2 ^ i := by
  obtain ⟨i, hi, hc⟩ := exists_correction_eq_two_pow_of_cycleOdds_eq_one hS
  have heq := cycle_eq_sub hcycle
  rw [hS, hc] at heq
  exact ⟨i, hi, hc, heq⟩

/-- All single-odd-step closed orbits are the two trivial witnesses. -/
theorem single_odd_cycle_values {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : cycleOdds n k = 1) :
    ∃ i : ℕ, i < k ∧ ((n = 1 ∧ i = 0) ∨ (n = 2 ∧ i = 1)) := by
  obtain ⟨i, hi, hc, heq⟩ := single_odd_cycle_classify hn hk hcycle hS
  have hk2 : 2 ≤ k := by
    by_contra hnot
    have hk1 : k = 1 := by omega
    subst k
    have hpos : 0 < 2 ^ i := pow_pos (by norm_num) _
    omega
  have hdvd : (2 ^ k - 3) ∣ 2 ^ i := ⟨n, heq.symm⟩
  obtain ⟨r, hr, hpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hodd : ¬ Even (2 ^ r) := by
    rw [← hpow]
    have hkpow : 2 ^ k % 2 = 0 := by
      exact Nat.even_iff.mp (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    have h2k : 2 ^ k % 2 = 0 := hkpow
    have h3odd : (2 ^ k - 3) % 2 = 1 := by
      have hge : 4 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (n := 2) (by norm_num) hk2
        norm_num at this
        exact this
      omega
    simp [h3odd, Nat.odd_iff]
  have hr0 : r = 0 := by
    by_contra hr
    exact hodd (Nat.even_pow.mpr ⟨even_two, hr⟩)
  subst r
  simp at hpow
  have hkval : 2 ^ k = 4 := by omega
  have hk' : k = 2 := by
    exact Nat.pow_right_injective (by norm_num) hkval
  subst k
  have hi' : i = 0 ∨ i = 1 := by omega
  refine ⟨i, hi, ?_⟩
  have hnval : n = 2 ^ i := by
    norm_num at heq
    exact heq
  rcases hi' with rfl | rfl
  · left
    norm_num at hnval
    exact ⟨hnval, rfl⟩
  · right
    norm_num at hnval
    exact ⟨hnval, rfl⟩


/-- Oddness selects the unique single-odd-step witness `n = 1`. -/
theorem single_odd_cycle_eq_one_of_odd {n k : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : cycleOdds n k = 1) : n = 1 := by
  obtain ⟨i, hi, hvalues⟩ := single_odd_cycle_values hn hk hcycle hS
  rcases hvalues with h1 | h2
  · exact h1.1
  · norm_num [h2.1] at hodd

/-- The positive Diophantine denominator associated with a closed orbit. -/
def diophantineLambda (k S : ℕ) : ℤ := (2 : ℤ) ^ k - (3 : ℤ) ^ S

/-- With at least one odd step, the denominator is a strictly positive integer. -/
theorem diophantineLambda_pos {n k : ℕ} (hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    1 ≤ diophantineLambda k (cycleOdds n k) := by
  have hc : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hgap : (3 : ℝ) ^ cycleOdds n k < (2 : ℝ) ^ k :=
    (cycleCorrection_pos_iff_gap_pos hn hcycle).mp hc
  have hgapZ : (3 : ℤ) ^ cycleOdds n k < (2 : ℤ) ^ k := by
    exact_mod_cast hgap
  unfold diophantineLambda
  omega

/-- Explicit upper bound for the starting point of a closed orbit. -/
theorem cycle_le_correction_ratio {n k : ℕ} (hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) ≤ (((3 ^ cycleOdds n k - 1) * 2 ^ k : ℕ) : ℝ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have hcpos : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ cycleOdds n k :=
    sub_pos.mpr ((cycleCorrection_pos_iff_gap_pos hn hcycle).mp hcpos)
  have heq := cycle_eq_sub_real hcycle
  have hc : cycleCorrection n k ≤ (3 ^ cycleOdds n k - 1) * 2 ^ k :=
    cycleCorrection_le n k
  have hcR : (cycleCorrection n k : ℝ) ≤
      (((3 ^ cycleOdds n k - 1) * 2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hdiv : (n : ℝ) = (cycleCorrection n k : ℝ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  rw [hdiv]
  exact div_le_div_of_nonneg_right hcR hgap.le

end CollatzDiophantineRigidity
