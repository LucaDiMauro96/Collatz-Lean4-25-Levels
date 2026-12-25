import Mathlib

/-!
# Level 6: continued fractions, exact cycle bounds and carry balance

This autonomous module distinguishes proved arithmetic [P], conditional
closures [C], and open interfaces [H]. It makes no unconditional Collatz
claim. Correction factors and subcritical cases remain explicit.
-/

set_option warningAsError true


namespace CollatzDiophantineRigidity
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- The number of odd steps before time `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

/-- The exact additive correction, initially in the integers.  At an odd step
at time `k`, the new summand is `2^k`, not `2^(k-1)` or `2^(k+1)`. -/
def cycleCorrectionZ (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 =>
      if acceleratedOrbit n k % 2 = 0 then cycleCorrectionZ n k
      else 3 * cycleCorrectionZ n k + 2 ^ k

@[simp] theorem cycleCorrectionZ_zero (n : ℕ) : cycleCorrectionZ n 0 = 0 := rfl

theorem cycleCorrectionZ_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleCorrectionZ n (k + 1) = cycleCorrectionZ n k := by
  simp [cycleCorrectionZ, h]

theorem cycleCorrectionZ_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleCorrectionZ n (k + 1) = 3 * cycleCorrectionZ n k + 2 ^ k := by
  simp [cycleCorrectionZ, h]

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

/-- The fundamental exact identity in `ℤ`. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ (n : ℕ) :
    ∀ k : ℕ, (2 : ℤ) ^ k * (acceleratedOrbit n k : ℤ) =
      3 ^ (cycleOdds n k) * (n : ℤ) + cycleCorrectionZ n k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · have hdivZ : (2 : ℤ) ∣ (acceleratedOrbit n k : ℤ) := by
          apply Int.dvd_of_emod_eq_zero
          exact_mod_cast h
        have hstepZ : (acceleratedStep (acceleratedOrbit n k) : ℤ) =
            (acceleratedOrbit n k : ℤ) / 2 := by
          simp only [acceleratedStep, h, ↓reduceIte]
          exact Int.natCast_div _ _
        have htwo : 2 * ((acceleratedOrbit n k : ℤ) / 2) =
            (acceleratedOrbit n k : ℤ) := Int.mul_ediv_cancel' hdivZ
        rw [acceleratedOrbit_succ, hstepZ, cycleOdds_succ_of_even h,
          cycleCorrectionZ_succ_of_even h]
        calc
          (2 : ℤ) ^ (k + 1) * ((acceleratedOrbit n k : ℤ) / 2) =
              2 ^ k * (2 * ((acceleratedOrbit n k : ℤ) / 2)) := by ring
          _ = 2 ^ k * (acceleratedOrbit n k : ℤ) := by rw [htwo]
          _ = 3 ^ cycleOdds n k * (n : ℤ) + cycleCorrectionZ n k := ih
      · have hdiv : 2 ∣ 3 * acceleratedOrbit n k + 1 := by omega
        have hdivZ : (2 : ℤ) ∣ 3 * (acceleratedOrbit n k : ℤ) + 1 := by
          exact_mod_cast hdiv
        have hstepZ : (acceleratedStep (acceleratedOrbit n k) : ℤ) =
            (3 * (acceleratedOrbit n k : ℤ) + 1) / 2 := by
          simp only [acceleratedStep, h, ↓reduceIte]
          rw [Int.natCast_div]
          norm_cast
        have htwo : 2 * ((3 * (acceleratedOrbit n k : ℤ) + 1) / 2) =
            3 * (acceleratedOrbit n k : ℤ) + 1 := Int.mul_ediv_cancel' hdivZ
        rw [acceleratedOrbit_succ, hstepZ, cycleOdds_succ_of_odd h,
          cycleCorrectionZ_succ_of_odd h]
        calc
          (2 : ℤ) ^ (k + 1) * ((3 * (acceleratedOrbit n k : ℤ) + 1) / 2) =
              2 ^ k * (2 * ((3 * (acceleratedOrbit n k : ℤ) + 1) / 2)) := by ring
          _ = 2 ^ k * (3 * (acceleratedOrbit n k : ℤ) + 1) := by rw [htwo]
          _ = 3 * (2 ^ k * (acceleratedOrbit n k : ℤ)) + 2 ^ k := by ring
          _ = 3 * (3 ^ cycleOdds n k * (n : ℤ) + cycleCorrectionZ n k) + 2 ^ k := by
            rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * (n : ℤ) +
              (3 * cycleCorrectionZ n k + 2 ^ k) := by ring

/-- The same correction as a natural number.  Its recursion is proved to
agree with the integer recursion by casting; no subtraction is involved. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if acceleratedOrbit n k % 2 = 0 then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleCorrection_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleCorrection n (k + 1) = cycleCorrection n k := by
  simp [cycleCorrection, h]

theorem cycleCorrection_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 ≠ 0) :
    cycleCorrection n (k + 1) = 3 * cycleCorrection n k + 2 ^ k := by
  simp [cycleCorrection, h]

@[simp] theorem natCast_cycleCorrection (n : ℕ) (k : ℕ) :
    (cycleCorrection n k : ℤ) = cycleCorrectionZ n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · simp [cycleCorrection, cycleCorrectionZ, h, ih]
      · simp [cycleCorrection, cycleCorrectionZ, h, ih]

/-- The integer correction is nonnegative. -/
theorem cycleCorrectionZ_nonneg (n : ℕ) (k : ℕ) : 0 ≤ cycleCorrectionZ n k := by
  rw [← natCast_cycleCorrection]
  exact Int.natCast_nonneg _

/-- There are at most `k` odd steps among the first `k` steps. -/
theorem cycleOdds_le (n : ℕ) (k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h]
        exact ih.trans (Nat.le_succ k)
      · rw [cycleOdds_succ_of_odd h]
        exact Nat.succ_le_succ ih

/-- Positive inputs stay positive under the accelerated map. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h <;> omega

/-- Every iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- If a prefix has no odd steps, its correction vanishes. -/
theorem cycleCorrectionZ_eq_zero_of_cycleOdds_eq_zero {n k : ℕ}
    (hS : cycleOdds n k = 0) : cycleCorrectionZ n k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrectionZ_succ_of_even h]
        apply ih
        simpa [cycleOdds_succ_of_even h] using hS
      · rw [cycleOdds_succ_of_odd h] at hS
        omega

/-- Nat form of the correction-vanishing lemma. -/
theorem cycleCorrection_eq_zero_of_cycleOdds_eq_zero {n k : ℕ}
    (hS : cycleOdds n k = 0) : cycleCorrection n k = 0 := by
  have h := cycleCorrectionZ_eq_zero_of_cycleOdds_eq_zero (n := n) hS
  rw [← natCast_cycleCorrection] at h
  exact_mod_cast h

/-- The additive cycle equation in `ℤ`. -/
theorem cycle_eq_addZ {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    (2 : ℤ) ^ k * (n : ℤ) =
      3 ^ (cycleOdds n k) * (n : ℤ) + cycleCorrectionZ n k := by
  simpa [hcycle] using two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ n k

/-- The difference equation is derived in `ℤ`, where subtraction is exact. -/
theorem cycle_eq_subZ {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    ((2 : ℤ) ^ k - 3 ^ (cycleOdds n k)) * (n : ℤ) = cycleCorrectionZ n k := by
  have h := cycle_eq_addZ hcycle
  linear_combination h

/-- The additive cycle equation in `ℕ`. -/
theorem cycle_eq_add {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    2 ^ k * n = 3 ^ (cycleOdds n k) * n + cycleCorrection n k := by
  have h := cycle_eq_addZ hcycle
  rw [← natCast_cycleCorrection] at h
  exact_mod_cast h

/-- Nat subtraction occurs only after the exact integer difference equation
has been proved.  Distributivity of truncated subtraction makes the resulting
identity unconditional. -/
theorem cycle_eq_sub {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    (2 ^ k - 3 ^ (cycleOdds n k)) * n = cycleCorrection n k := by
  have h := cycle_eq_add hcycle
  rw [Nat.sub_mul]
  omega

/-- The real additive cycle equation. -/
theorem cycle_eq_add_real {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    (2 : ℝ) ^ k * (n : ℝ) =
      3 ^ (cycleOdds n k) * (n : ℝ) + (cycleCorrection n k : ℝ) := by
  exact_mod_cast cycle_eq_add hcycle

/-- The real difference cycle equation. -/
theorem cycle_eq_sub_real {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    ((2 : ℝ) ^ k - 3 ^ (cycleOdds n k)) * (n : ℝ) =
      (cycleCorrection n k : ℝ) := by
  have h := cycle_eq_add_real hcycle
  linear_combination h

/-- A positive closed orbit has nonnegative exponential gap. -/
theorem three_pow_le_two_pow_of_cycle {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) : 3 ^ cycleOdds n k ≤ 2 ^ k := by
  have hnonneg : (0 : ℤ) ≤ (2 : ℤ) ^ k - 3 ^ cycleOdds n k := by
    by_contra! hneg
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    have hprod : ((2 : ℤ) ^ k - 3 ^ cycleOdds n k) * (n : ℤ) < 0 :=
      mul_neg_of_neg_of_pos hneg hnZ
    rw [cycle_eq_subZ hcycle] at hprod
    exact (not_lt_of_ge (cycleCorrectionZ_nonneg n k)) hprod
  exact_mod_cast (sub_nonneg.mp hnonneg)

/-- For a positive closed orbit, positivity of the correction is equivalent
to strict positivity of the exponential gap. -/
theorem cycleCorrection_pos_iff_gap_pos {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) :
    0 < cycleCorrection n k ↔ (3 : ℝ) ^ cycleOdds n k < (2 : ℝ) ^ k := by
  have hgap : (0 : ℝ) ≤ (2 : ℝ) ^ k - 3 ^ cycleOdds n k := by
    have h := three_pow_le_two_pow_of_cycle hn hcycle
    have hR : (3 : ℝ) ^ cycleOdds n k ≤ (2 : ℝ) ^ k := by exact_mod_cast h
    exact sub_nonneg.mpr hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heq := cycle_eq_sub_real hcycle
  constructor
  · intro hc
    have hcR : (0 : ℝ) < cycleCorrection n k := by exact_mod_cast hc
    by_contra! hnot
    have hz : (2 : ℝ) ^ k - 3 ^ cycleOdds n k = 0 :=
      le_antisymm (sub_nonpos.mpr hnot) hgap
    rw [hz, zero_mul] at heq
    exact (ne_of_gt hcR) heq.symm
  · intro hpos
    have hprod : (0 : ℝ) < ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) * (n : ℝ) :=
      mul_pos (sub_pos.mpr hpos) hnR
    rw [heq] at hprod
    exact_mod_cast hprod

/-- On a positive closed orbit, the exponential ratio is exactly one plus
the normalized correction.  This version also covers the zero-gap case. -/
theorem cycle_exp_ratio {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) :
    (2 : ℝ) ^ k / 3 ^ cycleOdds n k =
      1 + (cycleCorrection n k : ℝ) / ((n : ℝ) * 3 ^ cycleOdds n k) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have h3 : (3 : ℝ) ^ cycleOdds n k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h := cycle_eq_add_real hcycle
  field_simp
  nlinarith

/-- The logarithmic form of the exact cycle equation.  No small-gap or
positivity assumption on the correction is needed for this equality. -/
theorem cycle_log_gap {n k : ℕ} (hn : 0 < n)
    (hcycle : acceleratedOrbit n k = n) :
    (k : ℝ) * Real.log 2 - (cycleOdds n k : ℝ) * Real.log 3 =
      Real.log (1 + (cycleCorrection n k : ℝ) /
        ((n : ℝ) * 3 ^ cycleOdds n k)) := by
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : (3 : ℝ) ^ cycleOdds n k ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (k : ℝ) * Real.log 2 - (cycleOdds n k : ℝ) * Real.log 3 =
        Real.log ((2 : ℝ) ^ k) - Real.log ((3 : ℝ) ^ cycleOdds n k) := by
      rw [Real.log_pow, Real.log_pow]
    _ = Real.log ((2 : ℝ) ^ k / 3 ^ cycleOdds n k) :=
      (Real.log_div h2 h3).symm
    _ = Real.log (1 + (cycleCorrection n k : ℝ) /
        ((n : ℝ) * 3 ^ cycleOdds n k)) := by rw [cycle_exp_ratio hn hcycle]

/-- A positive nontrivial closed orbit must contain an odd step. -/
theorem cycleOdds_pos_of_cycle {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) : 0 < cycleOdds n k := by
  by_contra! hS
  have hS0 : cycleOdds n k = 0 := by omega
  have hc := cycleCorrection_eq_zero_of_cycleOdds_eq_zero hS0
  have heq := cycle_eq_add hcycle
  rw [hS0, pow_zero, one_mul, hc, add_zero] at heq
  have hpow : 1 < 2 ^ k := by
    exact Nat.one_lt_pow (Nat.ne_of_gt hk) (by norm_num)
  have hlt : n < 2 ^ k * n := by
    simpa using Nat.mul_lt_mul_of_pos_right hpow hn
  omega

/-- Both hypotheses in `cycleOdds_pos_of_cycle` are necessary: time zero is
closed with no odd step for every starting value. -/
theorem zero_time_closed_and_cycleOdds_zero (n : ℕ) :
    acceleratedOrbit n 0 = n ∧ cycleOdds n 0 = 0 := ⟨rfl, rfl⟩

/-- The zero orbit is a closed no-odd-step orbit of every positive length. -/
theorem zero_orbit_closed_and_cycleOdds_zero (k : ℕ) :
    acceleratedOrbit 0 k = 0 ∧ cycleOdds 0 k = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      have hstep : acceleratedStep 0 = 0 := by norm_num [acceleratedStep]
      have hpar : acceleratedOrbit 0 k % 2 = 0 := by simp [ih.1]
      constructor
      · rw [acceleratedOrbit_succ, ih.1, hstep]
      · rw [cycleOdds_succ_of_even hpar, ih.2]

/-- Cast of an even accelerated step to `ℤ`. -/
theorem acceleratedStep_castZ_of_even {n : ℕ} (h : n % 2 = 0) :
    (acceleratedStep n : ℤ) = (n : ℤ) / 2 := by
  simp only [acceleratedStep, h, ↓reduceIte]
  exact Int.natCast_div _ _

/-- Cast of an odd accelerated step to `ℤ`. -/
theorem acceleratedStep_castZ_of_odd {n : ℕ} (h : n % 2 ≠ 0) :
    (acceleratedStep n : ℤ) = (3 * (n : ℤ) + 1) / 2 := by
  simp only [acceleratedStep, h, ↓reduceIte]
  rw [Int.natCast_div]
  norm_cast

/-- Exact integer doubling equation for an even accelerated step. -/
theorem two_mul_acceleratedStep_castZ_of_even {n : ℕ} (h : n % 2 = 0) :
    2 * (acceleratedStep n : ℤ) = (n : ℤ) := by
  rw [acceleratedStep_castZ_of_even h]
  apply Int.mul_ediv_cancel'
  apply Int.dvd_of_emod_eq_zero
  exact_mod_cast h

/-- Exact integer doubling equation for an odd accelerated step. -/
theorem two_mul_acceleratedStep_castZ_of_odd {n : ℕ} (h : n % 2 ≠ 0) :
    2 * (acceleratedStep n : ℤ) = 3 * (n : ℤ) + 1 := by
  rw [acceleratedStep_castZ_of_odd h]
  apply Int.mul_ediv_cancel'
  have hdiv : 2 ∣ 3 * n + 1 := by omega
  exact_mod_cast hdiv

/-- The odd step of the trivial cycle based at `1` occurs at time zero. -/
theorem trivial_cycle_one_odd_step_at_zero :
    acceleratedOrbit 1 0 = 1 ∧ acceleratedOrbit 1 0 % 2 ≠ 0 ∧
      cycleCorrectionZ 1 1 = 3 * cycleCorrectionZ 1 0 + 2 ^ 0 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleCorrectionZ]

/-- After starting the same cycle at `2`, its odd step occurs at time one. -/
theorem trivial_cycle_two_odd_step_at_one :
    acceleratedOrbit 2 1 = 1 ∧ acceleratedOrbit 2 1 % 2 ≠ 0 ∧
      cycleCorrectionZ 2 2 = 3 * cycleCorrectionZ 2 1 + 2 ^ 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleCorrectionZ]

/-- Exact values on the trivial cycle starting at its odd point. -/
theorem trivial_cycle_from_one :
    acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1 ∧ cycleCorrection 1 2 = 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]

/-- Exact values on the same cycle starting at its even point. -/
theorem trivial_cycle_from_two :
    acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1 ∧ cycleCorrection 2 2 = 2 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]

def oddCount (n k : ℕ) : ℕ := cycleOdds n k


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


/-- Sharp subtraction-free bound for the actual accelerated-orbit correction. -/
theorem cycleCorrection_scaled_bound (n : ℕ) (k : ℕ) :
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
      3 ^ cycleOdds n k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleOdds_succ_of_even h, cycleCorrection_succ_of_even h]
        calc
          2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ (k + 1)) ≤
              2 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            nlinarith [Nat.zero_le (2 ^ cycleOdds n k * cycleCorrection n k)]
          _ ≤ 2 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ cycleOdds n k * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring
      · rw [cycleOdds_succ_of_odd h, cycleCorrection_succ_of_odd h]
        calc
          2 ^ (cycleOdds n k + 1) *
                (3 * cycleCorrection n k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k)) := by
            simp only [pow_succ]
            ring
          _ ≤ 6 * (3 ^ cycleOdds n k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (cycleOdds n k + 1) * 2 ^ (k + 1) := by
            simp only [pow_succ]
            ring

/-- Conventional form of the sharp correction bound, with `S ≤ k` discharged. -/
theorem cycleCorrection_bound (n : ℕ) (k : ℕ) :
    cycleCorrection n k + 2 ^ k ≤
      3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ cycleOdds n k) _ (by positivity)
  calc
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
        3 ^ cycleOdds n k * 2 ^ k := cycleCorrection_scaled_bound n k
    _ = 2 ^ cycleOdds n k *
        (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k)) := by
      have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- Sharp upper bound for a closed orbit, using the positive Diophantine gap. -/
theorem cycle_le_sharp_correction_ratio {n k : ℕ} (hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) ≤ (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have hcpos : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ cycleOdds n k :=
    sub_pos.mpr ((cycleCorrection_pos_iff_gap_pos hn hcycle).mp hcpos)
  have heq := cycle_eq_sub_real hcycle
  have hc := cycleCorrection_bound n k
  have hcR : (cycleCorrection n k : ℝ) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hdiv : (n : ℝ) = (cycleCorrection n k : ℝ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  rw [hdiv]
  have hle : (cycleCorrection n k : ℝ) ≤
      (((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ)) := by
    have hnonneg : 0 ≤ (2 : ℝ) ^ k := by positivity
    linarith
  exact div_le_div_of_nonneg_right hle hgap.le
end CollatzDiophantineRigidity

namespace CollatzLevel6Integration
/-!
# Level 6 integration helpers: rational slopes and logarithmic cycle errors

This autonomous component uses only Mathlib. It proves reductions from an
integer cycle equation; it does not assert the Collatz conjecture. The
numerator-one estimate is explicitly conditional on `C ≤ 3^S`.
-/



noncomputable section

/-- The real ratio usually denoted `log 2 / log 3`. -/
def logTwoOverLogThree : ℝ := Real.log 2 / Real.log 3

/-- The signed logarithmic gap associated with exponents `k` and `S`. -/
def cycleLogGap (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

/-- The rational slope `S / k`, before casting it to a real number. -/
def rationalSlope (S k : ℕ) : ℚ := (S : ℚ) / (k : ℚ)

@[simp] theorem ratCast_rationalSlope (S k : ℕ) :
    ((rationalSlope S k : ℚ) : ℝ) = (S : ℝ) / (k : ℝ) := by
  norm_num [rationalSlope]

/-- Reduction can only decrease the denominator of the presentation `S / k`. -/
theorem rationalSlope_den_dvd (S k : ℕ) : (rationalSlope S k).den ∣ k := by
  have h := Rat.den_dvd (S : ℤ) (k : ℤ)
  rw [Rat.divInt_eq_div] at h
  apply Int.ofNat_dvd.mp
  simpa only [Int.cast_natCast, rationalSlope] using h

theorem rationalSlope_den_le (S k : ℕ) (hk : 0 < k) :
    (rationalSlope S k).den ≤ k :=
  Nat.le_of_dvd hk (rationalSlope_den_dvd S k)

/-- For a coprime presentation, the reduced denominator is exactly `k`. -/
theorem rationalSlope_den_eq_of_coprime {S k : ℕ} (hk : 0 < k)
    (hcoprime : Nat.Coprime S k) : (rationalSlope S k).den = k := by
  have h := Rat.den_div_eq_of_coprime (a := (S : ℤ)) (b := (k : ℤ))
    (by exact_mod_cast hk) (by simpa using hcoprime)
  apply Nat.cast_injective (R := ℤ)
  simpa only [Int.cast_natCast, rationalSlope] using h

/-- Positivity of the denominator logarithm, in a reusable form. -/
theorem logThree_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem logThree_ne_zero : Real.log 3 ≠ 0 := ne_of_gt logThree_pos

/-- Expand the gap as the logarithm of the exact power ratio. -/
theorem cycleLogGap_eq_log_div (k S : ℕ) :
    cycleLogGap k S = Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rfl

/-- Exact rational-slope error formula; no correction bound is needed. -/
theorem logRatio_sub_slope (k S : ℕ) (hk : 0 < k) :
    logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ) =
      cycleLogGap k S / ((k : ℝ) * Real.log 3) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [ratCast_rationalSlope]
  unfold logTwoOverLogThree cycleLogGap
  field_simp [ne_of_gt hkR, logThree_ne_zero]

/-- A strict power inequality is exactly the sign input for the logarithmic
gap. -/
theorem cycleLogGap_pos_of_power_lt {k S : ℕ}
    (hpow : (3 : ℝ) ^ S < (2 : ℝ) ^ k) : 0 < cycleLogGap k S := by
  rw [cycleLogGap_eq_log_div]
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ S)]
  simpa using hpow

/-- From `3^S < 2^k`, the rational slope is strictly below `log 2 / log 3`. -/
theorem slope_lt_logRatio_of_power_lt {k S : ℕ} (hk : 0 < k)
    (hpow : (3 : ℝ) ^ S < (2 : ℝ) ^ k) :
    ((rationalSlope S k : ℚ) : ℝ) < logTwoOverLogThree := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have heq := logRatio_sub_slope k S hk
  have hpos : 0 < cycleLogGap k S / ((k : ℝ) * Real.log 3) :=
    div_pos (cycleLogGap_pos_of_power_lt hpow) (mul_pos hkR logThree_pos)
  linarith

/-- The Level 3 logarithmic consequence of the integer cycle equation,
restated with the local gap definition. -/
theorem cycleLogGap_bounds_int {k S n : ℕ} {C : ℤ} (hk : 0 < k) (hn : 0 < n)
    (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    0 < cycleLogGap k S ∧
      cycleLogGap k S < (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hB : (0 : ℝ) < (3 : ℝ) ^ S := by positivity
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hCR : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hne : (2 : ℕ) ^ k ≠ 3 ^ S := by
    intro h
    have hmod := congrArg (· % 2) h
    simp [Nat.pow_mod, Nat.ne_of_gt hk] at hmod
  have hneR : (2 : ℝ) ^ k ≠ (3 : ℝ) ^ S := by
    exact_mod_cast hne
  have hBA_le : (3 : ℝ) ^ S ≤ (2 : ℝ) ^ k := by
    apply le_of_mul_le_mul_right _ hnR
    rw [hcycleR]
    exact le_add_of_nonneg_right hCR
  have hBA : (3 : ℝ) ^ S < (2 : ℝ) ^ k :=
    lt_of_le_of_ne hBA_le (Ne.symm hneR)
  have hx : (1 : ℝ) < (2 : ℝ) ^ k / (3 : ℝ) ^ S := by
    rw [lt_div_iff₀ hB]
    simpa using hBA
  have hlog := Real.log_lt_sub_one_of_pos
    (div_pos hA hB) (ne_of_gt hx)
  have hratio : (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) =
      (2 : ℝ) ^ k / (3 : ℝ) ^ S - 1 := by
    field_simp
    nlinarith
  have hlogform : Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ S) =
      cycleLogGap k S := by
    symm
    exact cycleLogGap_eq_log_div k S
  rw [hratio, ← hlogform]
  exact ⟨Real.log_pos hx, hlog⟩

/-- The integer cycle equation puts the rational slope strictly below
`log 2 / log 3`. -/
theorem cycle_slope_lt_logRatio_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    ((rationalSlope S k : ℚ) : ℝ) < logTwoOverLogThree := by
  obtain ⟨hgap, _⟩ := cycleLogGap_bounds_int hk hn hC hcycle
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < cycleLogGap k S / ((k : ℝ) * Real.log 3) :=
    div_pos hgap (mul_pos hkR logThree_pos)
  have heq := logRatio_sub_slope k S hk
  linarith

/-- Exact absolute-error formula, including its sign. -/
theorem cycle_abs_logRatio_sub_slope_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| =
      cycleLogGap k S / ((k : ℝ) * Real.log 3) := by
  obtain ⟨hgap, _⟩ := cycleLogGap_bounds_int hk hn hC hcycle
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [logRatio_sub_slope k S hk,
    abs_of_pos (div_pos hgap (mul_pos hkR logThree_pos))]

/-- The valid correction-dependent error estimate. -/
theorem cycle_logRatio_error_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      (C : ℝ) / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3)) := by
  obtain ⟨hgap, hbound⟩ := cycleLogGap_bounds_int hk hn hC hcycle
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [cycle_abs_logRatio_sub_slope_int hk hn hC hcycle]
  calc
    cycleLogGap k S / ((k : ℝ) * Real.log 3) <
        ((C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S)) /
          ((k : ℝ) * Real.log 3) :=
      div_lt_div_of_pos_right hbound (mul_pos hkR logThree_pos)
    _ = (C : ℝ) / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3)) := by
      rw [div_div]

/-- A denominator-free sufficient condition for the Legendre target. It keeps
the correction factor and is equivalent, after positive cross multiplication,
to `n > 2*k*C / (3^S*log 3)`. -/
theorem logRatio_error_lt_legendre_of_threshold {k S n : ℕ} {C : ℝ}
    (hk : 0 < k) (hn : 0 < n)
    (hthreshold : 2 * (k : ℝ) * C <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3)
    (herror : |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      C / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3))) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hleft : 0 < ((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3) := by
    positivity
  have hright : 0 < 2 * (k : ℝ) ^ 2 := by positivity
  apply herror.trans
  rw [div_lt_div_iff₀ hleft hright]
  have hmul := mul_lt_mul_of_pos_left hthreshold hkR
  nlinarith

/-- The general correction-dependent Legendre error reduction. -/
theorem cycle_legendre_error_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hthreshold : 2 * (k : ℝ) * (C : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
  exact logRatio_error_lt_legendre_of_threshold hk hn hthreshold
    (cycle_logRatio_error_int hk hn hC hcycle)

/-- Conditional numerator-one estimate. The extra hypothesis `C ≤ 3^S` is
not derived from the sharp Level 3 correction bound. -/
theorem cycle_logRatio_error_lt_one_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / ((n : ℝ) * (k : ℝ) * Real.log 3) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (cycle_logRatio_error_int hk hn hC hcycle).trans_le
  have hleft : 0 < ((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3) := by
    positivity
  have hright : 0 < (n : ℝ) * (k : ℝ) * Real.log 3 := by positivity
  rw [div_le_div_iff₀ hleft hright]
  have hmul := mul_le_mul_of_nonneg_left hsmall hright.le
  nlinarith

/-- Under `C ≤ 3^S`, the familiar threshold `n > 2*k/log 3` is sufficient for
Legendre's approximation hypothesis. -/
theorem cycle_legendre_error_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hnlarge : 2 * (k : ℝ) / Real.log 3 < (n : ℝ)) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
  apply cycle_legendre_error_int hk hn hC hcycle
  have hbase : 2 * (k : ℝ) < (n : ℝ) * Real.log 3 :=
    (div_lt_iff₀ logThree_pos).mp hnlarge
  have hmul := mul_lt_mul_of_pos_right hbase (show (0 : ℝ) < 3 ^ S by positivity)
  have hsmallmul := mul_le_mul_of_nonneg_left hsmall
    (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
  nlinarith

/-- Pass from the natural presentation denominator `k` to the denominator of
the reduced rational. No coprimality hypothesis is needed. -/
theorem logRatio_legendre_error_reduced_denominator {k S : ℕ} (hk : 0 < k)
    (herror : |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2)) :
    |logTwoOverLogThree - ((rationalSlope S k : ℚ) : ℝ)| <
      1 / (2 * ((rationalSlope S k).den : ℝ) ^ 2) := by
  apply herror.trans_le
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hdR : (0 : ℝ) < (rationalSlope S k).den := by
    exact_mod_cast (rationalSlope S k).den_pos
  have hdk : ((rationalSlope S k).den : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast rationalSlope_den_le S k hk
  have hsquares : 2 * ((rationalSlope S k).den : ℝ) ^ 2 ≤
      2 * (k : ℝ) ^ 2 := by
    gcongr
  rw [div_le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ) ^ 2)
    (by positivity : 0 < 2 * ((rationalSlope S k).den : ℝ) ^ 2)]
  nlinarith

/-- Direct application of the installed `Real.exists_convs_eq_rat` API, with
the fully correction-dependent threshold. -/
theorem cycle_exists_convs_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hthreshold : 2 * (k : ℝ) * (C : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of logTwoOverLogThree).convs j =
      ((rationalSlope S k : ℚ) : ℝ) := by
  apply Real.exists_convs_eq_rat
  exact logRatio_legendre_error_reduced_denominator hk
    (cycle_legendre_error_int hk hn hC hcycle hthreshold)

/-- Numerator-one special case of the same convergent reduction. -/
theorem cycle_exists_convs_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hnlarge : 2 * (k : ℝ) / Real.log 3 < (n : ℝ)) :
    ∃ j, (GenContFract.of logTwoOverLogThree).convs j =
      ((rationalSlope S k : ℚ) : ℝ) := by
  apply Real.exists_convs_eq_rat
  exact logRatio_legendre_error_reduced_denominator hk
    (cycle_legendre_error_of_correction_le hk hn hC hcycle hsmall hnlarge)

end
end CollatzLevel6Integration

namespace CollatzLevel6
/-!
Autonomous continued-fraction certificates for `log 2 / log 3`.
No Collatz cycle exclusion is asserted here.
-/

set_option exponentiation.threshold 60000
set_option maxRecDepth 1000000


/-- The logarithmic ratio occurring in the cycle equation. -/
noncomputable def logRatio : ℝ := Real.log 2 / Real.log 3

/-- A finite certified prefix of the regular continued-fraction algorithm.
The integer at each stage is the floor; the next stage is the reciprocal of
the fractional part. -/
inductive CFPrefix : ℝ → List ℤ → Prop
  | nil (x : ℝ) : CFPrefix x []
  | cons {x : ℝ} {a : ℤ} {l : List ℤ} :
      ⌊x⌋ = a → CFPrefix (Int.fract x)⁻¹ l → CFPrefix x (a :: l)

/-- Evaluate a finite regular continued fraction, with empty tail equal to zero. -/
def cfValue : List ℤ → ℚ
  | [] => 0
  | a :: l => (a : ℚ) + (cfValue l)⁻¹

namespace CFPrefix

theorem head_floor {x : ℝ} {a : ℤ} {l : List ℤ} (h : CFPrefix x (a :: l)) :
    ⌊x⌋ = a := by
  cases h with
  | cons ha _ => exact ha

theorem tail {x : ℝ} {a : ℤ} {l : List ℤ} (h : CFPrefix x (a :: l)) :
    CFPrefix (Int.fract x)⁻¹ l := by
  cases h with
  | cons _ htail => exact htail

theorem take {x : ℝ} {l : List ℤ} (h : CFPrefix x l) (n : ℕ) :
    CFPrefix x (l.take n) := by
  induction h generalizing n with
  | nil x => simpa using nil x
  | cons ha htail ih =>
      cases n with
      | zero => exact nil _
      | succ n => exact cons ha (ih n)

end CFPrefix

/-- A certified `(n+1)`-term prefix determines the `n`th rational convergent. -/
theorem convergent_eq_cfValue {x : ℝ} {a : ℤ} {l : List ℤ}
    (h : CFPrefix x (a :: l)) : x.convergent l.length = cfValue (a :: l) := by
  induction l generalizing x a with
  | nil =>
      cases h with
      | cons ha _ => simp [cfValue, ha]
  | cons b l ih =>
      cases h with
      | cons ha htail =>
          rw [List.length_cons, Real.convergent_succ, ha]
          have hnext := ih htail
          rw [hnext]
          rfl

/-- Positive coefficients after the head. This excludes artificial zero
continuations after a rational number has terminated. -/
def PositiveTail : List ℤ → Prop
  | [] => True
  | _ :: l => ∀ a ∈ l, 1 ≤ a

/-- Two real numbers with the same positive continued-fraction prefix transfer
that prefix to every intermediate real number. -/
theorem cfPrefix_of_between : ∀ {l : List ℤ}, PositiveTail l →
    ∀ {x y z : ℝ}, x ≤ y → y ≤ z → CFPrefix x l → CFPrefix z l → CFPrefix y l := by
  intro l
  induction l with
  | nil =>
      intro _ x y z _ _ _ _
      exact CFPrefix.nil y
  | cons a l ih =>
      intro hpos x y z hxy hyz hx hz
      have hax := hx.head_floor
      have haz := hz.head_floor
      have hlow : (a : ℝ) ≤ y := by
        calc
          (a : ℝ) ≤ x := by simpa [hax] using Int.floor_le x
          _ ≤ y := hxy
      have hupp : y < (a : ℝ) + 1 := by
        calc
          y ≤ z := hyz
          _ < (a : ℝ) + 1 := by simpa [haz] using Int.lt_floor_add_one z
      refine CFPrefix.cons (Int.floor_eq_iff.mpr ⟨hlow, hupp⟩) ?_
      cases l with
      | nil => exact CFPrefix.nil _
      | cons b m =>
          have hb : 1 ≤ b := hpos b (by simp)
          have hxb := hx.tail.head_floor
          have hzb := hz.tail.head_floor
          have hbx : (b : ℝ) ≤ (Int.fract x)⁻¹ := by
            simpa [hxb] using Int.floor_le (Int.fract x)⁻¹
          have hbz : (b : ℝ) ≤ (Int.fract z)⁻¹ := by
            simpa [hzb] using Int.floor_le (Int.fract z)⁻¹
          have hbR : (0 : ℝ) < b := by exact_mod_cast (lt_of_lt_of_le Int.zero_lt_one hb)
          have htx : 0 < (Int.fract x)⁻¹ := lt_of_lt_of_le hbR hbx
          have htz : 0 < (Int.fract z)⁻¹ := lt_of_lt_of_le hbR hbz
          have hfx : 0 < Int.fract x := inv_pos.mp htx
          have hfz : 0 < Int.fract z := inv_pos.mp htz
          have hfxy : Int.fract x ≤ Int.fract y := by
            simp only [Int.fract, hax, Int.floor_eq_iff.mpr ⟨hlow, hupp⟩]
            exact sub_le_sub_right hxy _
          have hfyz : Int.fract y ≤ Int.fract z := by
            simp only [Int.fract, Int.floor_eq_iff.mpr ⟨hlow, hupp⟩, haz]
            exact sub_le_sub_right hyz _
          have hfy : 0 < Int.fract y := lt_of_lt_of_le hfx hfxy
          have hzy : (Int.fract z)⁻¹ ≤ (Int.fract y)⁻¹ :=
            inv_le_inv₀ hfz hfy |>.mpr hfyz
          have hyx : (Int.fract y)⁻¹ ≤ (Int.fract x)⁻¹ :=
            inv_le_inv₀ hfy hfx |>.mpr hfxy
          exact ih (fun c hc => hpos c (by simp [hc])) hzy hyx hz.tail hx.tail

/-- The first eleven partial quotients of `log 2 / log 3`. -/
def logPrefix : List ℤ := [0, 1, 1, 1, 2, 2, 3, 1, 5, 2, 23]

/-- The lower bracket has the desired finite continued-fraction prefix. -/
theorem cfPrefix_lower : CFPrefix (15601 / 24727 : ℝ) logPrefix := by
  unfold logPrefix
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  exact CFPrefix.nil _

/-- The upper rational bracket has the same certified finite prefix. -/
theorem cfPrefix_upper : CFPrefix (31867 / 50508 : ℝ) logPrefix := by
  unfold logPrefix
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  apply CFPrefix.cons (by norm_num [Int.floor_eq_iff, Int.fract])
  exact CFPrefix.nil _

/-- Exact integer power comparisons imply lower rational bounds on the logarithmic ratio. -/
theorem logRatio_gt_of_threePow_lt_twoPow {p q : ℕ} (hq : 0 < q)
    (h : 3 ^ p < 2 ^ q) : (p : ℝ) / q < logRatio := by
  have hR : (3 : ℝ) ^ p < (2 : ℝ) ^ q := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ p) hR
  rw [Real.log_pow, Real.log_pow] at hl
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  unfold logRatio
  rw [div_lt_div_iff₀ hqR hlog3]
  nlinarith

/-- Exact integer power comparisons imply upper rational bounds on the logarithmic ratio. -/
theorem logRatio_lt_of_twoPow_lt_threePow {p q : ℕ} (hq : 0 < q)
    (h : 2 ^ q < 3 ^ p) : logRatio < (p : ℝ) / q := by
  have hR : (2 : ℝ) ^ q < (3 : ℝ) ^ p := by exact_mod_cast h
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ q) hR
  rw [Real.log_pow, Real.log_pow] at hl
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  unfold logRatio
  rw [div_lt_div_iff₀ hlog3 hqR]
  nlinarith

theorem logRatio_lower_bracket : (15601 : ℝ) / 24727 < logRatio := by
  apply logRatio_gt_of_threePow_lt_twoPow (by norm_num)
  decide

theorem logRatio_upper_bracket : logRatio < (31867 : ℝ) / 50508 := by
  apply logRatio_lt_of_twoPow_lt_threePow (by norm_num)
  decide

/-- The eleven requested partial quotients are certified for `GenContFract.of`. -/
theorem cfPrefix_logRatio : CFPrefix logRatio logPrefix := by
  exact cfPrefix_of_between (l := logPrefix) (x := (15601 : ℝ) / 24727)
    (y := logRatio) (z := (31867 : ℝ) / 50508)
    (by norm_num [PositiveTail, logPrefix])
    logRatio_lower_bracket.le logRatio_upper_bracket.le cfPrefix_lower cfPrefix_upper

/-- Transfer a certified prefix to Mathlib's `GenContFract.of` convergents. -/
theorem convs_eq_cfValue {x : ℝ} {a : ℤ} {l : List ℤ}
    (h : CFPrefix x (a :: l)) :
    (GenContFract.of x).convs l.length = (cfValue (a :: l) : ℝ) := by
  rw [Real.convs_eq_convergent, convergent_eq_cfValue h]

/-- The requested convergents, in Mathlib's indexing (the head has index zero). -/
theorem convs_logRatio_0 :
    (GenContFract.of logRatio).convs 0 = ((0 / 1 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 1) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_1 :
    (GenContFract.of logRatio).convs 1 = ((1 / 1 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 2) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_2 :
    (GenContFract.of logRatio).convs 2 = ((1 / 2 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 3) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_3 :
    (GenContFract.of logRatio).convs 3 = ((2 / 3 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 4) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_4 :
    (GenContFract.of logRatio).convs 4 = ((5 / 8 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 5) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_5 :
    (GenContFract.of logRatio).convs 5 = ((12 / 19 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 6) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_6 :
    (GenContFract.of logRatio).convs 6 = ((41 / 65 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 7) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_7 :
    (GenContFract.of logRatio).convs 7 = ((53 / 84 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 8) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_8 :
    (GenContFract.of logRatio).convs 8 = ((306 / 485 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 9) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_9 :
    (GenContFract.of logRatio).convs 9 = ((665 / 1054 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 10) using 1 <;>
    norm_num [logPrefix, cfValue]

theorem convs_logRatio_10 :
    (GenContFract.of logRatio).convs 10 = ((15601 / 24727 : ℚ) : ℝ) := by
  convert convs_eq_cfValue (cfPrefix_logRatio.take 11) using 1 <;>
    norm_num [logPrefix, cfValue]

/-- The reduced denominator of a natural-number quotient divides the original
positive denominator; no coprimality assumption is needed. -/
theorem den_natCast_div_dvd (S k : ℕ) : ((S : ℚ) / (k : ℚ)).den ∣ k := by
  have h : ((Rat.divInt (S : ℤ) (k : ℤ)).den : ℤ) ∣ (k : ℤ) := Rat.den_dvd _ _
  have hn : (Rat.divInt (S : ℤ) (k : ℤ)).den ∣ k := by exact_mod_cast h
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hn

/-- Legendre's theorem for an unreduced natural-number quotient. A bound using
`k` is stronger than the installed theorem's bound using `q.den`. -/
theorem exists_convs_eq_natCast_div {ξ : ℝ} (S k : ℕ) (hk : 0 < k)
    (h : |ξ - (((S : ℚ) / (k : ℚ)) : ℝ)| < 1 / (2 * (k : ℝ) ^ 2)) :
    ∃ n, (GenContFract.of ξ).convs n = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  have h' : |ξ - ((((S : ℚ) / (k : ℚ)) : ℚ) : ℝ)| <
      1 / (2 * (k : ℝ) ^ 2) := by
    simpa only [Rat.cast_div, Rat.cast_natCast] using h
  have hd : ((S : ℚ) / (k : ℚ)).den ∣ k := den_natCast_div_dvd S k
  have hdle : ((S : ℚ) / (k : ℚ)).den ≤ k := Nat.le_of_dvd hk hd
  have hdpos : (0 : ℝ) < ((S : ℚ) / (k : ℚ)).den := by
    exact_mod_cast ((S : ℚ) / (k : ℚ)).den_pos
  have hdleR : (((S : ℚ) / (k : ℚ)).den : ℝ) ≤ k := by exact_mod_cast hdle
  have hsq : 2 * (((S : ℚ) / (k : ℚ)).den : ℝ) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by
    nlinarith
  have hfrac : 1 / (2 * (k : ℝ) ^ 2) ≤
      1 / (2 * (((S : ℚ) / (k : ℚ)).den : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hsq
  obtain ⟨n, hn⟩ := Real.exists_convs_eq_rat (ξ := ξ)
    (q := (S : ℚ) / (k : ℚ)) (lt_of_lt_of_le h' hfrac)
  refine ⟨n, ?_⟩
  simpa only [Rat.cast_div, Rat.cast_natCast] using hn

/-- Exact division identity for the logarithmic error. -/
theorem logRatio_sub_natCast_div {S k : ℕ} (hk : 0 < k) :
    logRatio - (S : ℝ) / (k : ℝ) =
      ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) /
        ((k : ℝ) * Real.log 3) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hlog3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold logRatio
  field_simp

/-- Conditional Legendre reduction from the exact Level 3 logarithmic gap.
The scale hypothesis is equivalent to comparing the correction-factor error
with `1 / (2*k^2)`; it deliberately retains `C` and `3^S`. -/
theorem exists_convs_of_log_gap_of_scale {S k n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n)
    (hgap0 : 0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3)
    (hgap : (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
      (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S))
    (hscale : 2 * (C : ℝ) * (k : ℝ) ≤
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of logRatio).convs j = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  apply exists_convs_eq_natCast_div S k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < (k : ℝ) * Real.log 3 := mul_pos hkR hlog3
  rw [show (((S : ℚ) / (k : ℚ)) : ℝ) = (S : ℝ) / (k : ℝ) by
    simp only [Rat.cast_natCast]]
  rw [logRatio_sub_natCast_div hk, abs_of_pos (div_pos hgap0 hden)]
  calc
    ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) /
          ((k : ℝ) * Real.log 3) <
        ((C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S)) /
          ((k : ℝ) * Real.log 3) :=
      div_lt_div_of_pos_right hgap hden
    _ = (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S * ((k : ℝ) * Real.log 3)) :=
      div_div _ _ _
    _ ≤ 1 / (2 * (k : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hs := mul_le_mul_of_nonneg_right hscale hkR.le
      nlinarith

/-- The simplified threshold is valid only with an independent correction
comparison `C ≤ 3^S`. The weaker, commonly quoted `n*log 3 > 2*k` implies the
non-strict scale hypothesis used here. -/
theorem exists_convs_of_log_gap_of_correction_le {S k n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n)
    (hgap0 : 0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3)
    (hgap : (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
      (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S))
    (hC : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hthreshold : 2 * (k : ℝ) ≤ (n : ℝ) * Real.log 3) :
    ∃ j, (GenContFract.of logRatio).convs j = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  apply exists_convs_of_log_gap_of_scale hk hn hgap0 hgap
  have h₁ := mul_le_mul_of_nonneg_right hC
    (show (0 : ℝ) ≤ 2 * (k : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hthreshold
    (show (0 : ℝ) ≤ (3 : ℝ) ^ S by positivity)
  nlinarith
end CollatzLevel6

namespace CollatzLevel6LiteratureAudit
/-!
# Level 6 literature/API audit

This autonomous file checks the installed Legendre API and formalizes the
fourfold trivial-cycle counterexample to inferring `Δ < 1 / n` from minimality
of the starting value alone.  It makes no assertion about nontrivial cycles.
-/




/-- The exact installed Legendre interface, restated as a checked alias. -/
theorem legendre_of_exact_hypothesis {ξ : ℝ} {q : ℚ}
    (h : |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2)) :
    ∃ j, (GenContFract.of ξ).convs j = (q : ℝ) :=
  Real.exists_convs_eq_rat h

/-- Local copy of the Terras accelerated map, used only for the counterexample. -/
def auditStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Local accelerated orbit, with time zero equal to the starting point. -/
def auditOrbit (n : ℕ) (k : ℕ) : ℕ := auditStep^[k] n

/-- Number of odd steps in the audited prefix. -/
def auditOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => auditOdds n k + if auditOrbit n k % 2 = 0 then 0 else 1

/-- Integer-free natural correction, with the same recurrence as Level 3. -/
def auditCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if auditOrbit n k % 2 = 0 then auditCorrection n k
      else 3 * auditCorrection n k + 2 ^ k

theorem auditOrbit_succ (n k : ℕ) :
    auditOrbit n (k + 1) = auditStep (auditOrbit n k) := by
  exact Function.iterate_succ_apply' auditStep k n

/-- The fourfold trivial orbit is closed, has four odd steps and correction 175. -/
theorem fourfold_trivial_cycle_data :
    auditOrbit 1 8 = 1 ∧ auditOdds 1 8 = 4 ∧ auditCorrection 1 8 = 175 := by
  norm_num [auditOrbit_succ, auditOrbit, auditOdds, auditCorrection, auditStep]

/-- The starting value 1 is the minimum of this closed-orbit prefix. -/
theorem one_le_fourfold_trivial_prefix {j : ℕ} (hj : j < 8) :
    1 ≤ auditOrbit 1 j := by
  interval_cases j <;>
    norm_num [auditOrbit_succ, auditOrbit, auditStep]

/-- The unit-numerator estimate fails even at the global minimum: here `1/n = 1`. -/
theorem fourfold_trivial_gap_gt_one :
    1 < (8 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3 := by
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- The same counterexample after dividing by `k * log 3`: the proposed
unit-numerator error estimate is strictly reversed. -/
theorem fourfold_trivial_scaled_error_gt_unit :
    1 / ((1 : ℝ) * 8 * Real.log 3) <
      Real.log 2 / Real.log 3 - (4 : ℝ) / 8 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h := div_lt_div_of_pos_right fourfold_trivial_gap_gt_one
    (show 0 < (8 : ℝ) * Real.log 3 by positivity)
  have hid : Real.log 2 / Real.log 3 - (4 : ℝ) / 8 =
      ((8 : ℝ) * Real.log 2 - (4 : ℝ) * Real.log 3) /
        ((8 : ℝ) * Real.log 3) := by
    field_simp [ne_of_gt hlog3]
  rw [hid]
  simpa using h

/-- The corresponding exact integer cycle equation, `(256 - 81) * 1 = 175`. -/
theorem fourfold_trivial_integer_equation :
    ((2 : ℤ) ^ 8 - 3 ^ 4) * (1 : ℤ) = (175 : ℤ) := by
  norm_num

/-- Sharp correction bound from Level 3, instantiated at the same counterexample. -/
theorem fourfold_trivial_correction_bound :
    auditCorrection 1 8 + 2 ^ 8 ≤ 3 ^ 4 * 2 ^ (8 - 4) := by
  norm_num [auditOrbit_succ, auditOrbit, auditCorrection, auditStep]
end CollatzLevel6LiteratureAudit

namespace CollatzLevel6Correction
/-!
# Sharp correction bounds for accelerated-Collatz parity words

An odd step at time `i` updates the correction by `c ↦ 3 * c + 2 ^ i`;
an even step leaves it unchanged. The scaled Level 3 correction bound is
attained by every word consisting of an even prefix followed by an odd suffix.
Consequently the bound is optimal for every pair `(k, S)` with `S ≤ k`.

The final closed-orbit estimate retains the `+ 2 ^ k` on the left of the
correction bound. Dropping that summand gives a strictly weaker numerator.
No claim about existence or nonexistence of Collatz cycles is made.
-/


/-- Number of odd steps in a finite Boolean parity word. -/
def oddCount (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddCount ω k + if ω k then 1 else 0

/-- The Böhm--Sontacchi additive correction of a finite parity word. -/
def correction (ω : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if ω k then 3 * correction ω k + 2 ^ k else correction ω k

@[simp] theorem oddCount_zero (ω : ℕ → Bool) : oddCount ω 0 = 0 := rfl

@[simp] theorem correction_zero (ω : ℕ → Bool) : correction ω 0 = 0 := rfl

theorem oddCount_succ (ω : ℕ → Bool) (k : ℕ) :
    oddCount ω (k + 1) = oddCount ω k + if ω k then 1 else 0 := rfl

theorem correction_succ (ω : ℕ → Bool) (k : ℕ) :
    correction ω (k + 1) =
      if ω k then 3 * correction ω k + 2 ^ k else correction ω k := rfl

theorem oddCount_succ_of_odd (ω : ℕ → Bool) {k : ℕ} (hk : ω k = true) :
    oddCount ω (k + 1) = oddCount ω k + 1 := by
  simp [oddCount_succ, hk]

theorem oddCount_succ_of_even (ω : ℕ → Bool) {k : ℕ} (hk : ω k = false) :
    oddCount ω (k + 1) = oddCount ω k := by
  simp [oddCount_succ, hk]

theorem correction_succ_of_odd (ω : ℕ → Bool) {k : ℕ} (hk : ω k = true) :
    correction ω (k + 1) = 3 * correction ω k + 2 ^ k := by
  simp [correction_succ, hk]

theorem correction_succ_of_even (ω : ℕ → Bool) {k : ℕ} (hk : ω k = false) :
    correction ω (k + 1) = correction ω k := by
  simp [correction_succ, hk]

theorem oddCount_le_length (ω : ℕ → Bool) (k : ℕ) : oddCount ω k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [oddCount_succ]
      split <;> omega

theorem oddCount_eq_zero_of_all_even (ω : ℕ → Bool) {k : ℕ}
    (h : ∀ i < k, ω i = false) : oddCount ω k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk : ω k = false := h k (Nat.lt_succ_self k)
      have hprev : oddCount ω k = 0 :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      rw [oddCount_succ_of_even ω hk, hprev]

theorem correction_eq_zero_of_all_even (ω : ℕ → Bool) {k : ℕ}
    (h : ∀ i < k, ω i = false) : correction ω k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk : ω k = false := h k (Nat.lt_succ_self k)
      have hprev : correction ω k = 0 :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k)))
      rw [correction_succ_of_even ω hk, hprev]

/-- Every odd entry is followed only by odd entries in the prefix. -/
def OddSuffix (ω : ℕ → Bool) (k : ℕ) : Prop :=
  ∀ {i j : ℕ}, i < j → j < k → ω i = true → ω j = true

theorem all_even_of_oddCount_eq_zero (ω : ℕ → Bool) {k : ℕ}
    (h : oddCount ω k = 0) : ∀ i < k, ω i = false := by
  induction k with
  | zero => intros i hi; omega
  | succ k ih =>
      have hk : ω k = false := by
        apply Bool.eq_false_of_not_eq_true
        intro hktrue
        rw [oddCount_succ_of_odd ω hktrue] at h
        omega
      have hprev : oddCount ω k = 0 := by rwa [oddCount_succ_of_even ω hk] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · exact ih hprev i hik
      · exact hk

theorem correction_pos_of_oddCount_pos (ω : ℕ → Bool) {k : ℕ}
    (hS : 0 < oddCount ω k) : 0 < correction ω k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [correction_succ_of_odd ω hk]
        positivity
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [correction_succ_of_even ω hkfalse]
        apply ih
        rwa [oddCount_succ_of_even ω hkfalse] at hS

theorem oddSuffix_succ_of_odd (ω : ℕ → Bool) {k : ℕ} (hk : ω k = true) :
    OddSuffix ω (k + 1) ↔ OddSuffix ω k := by
  constructor
  · intro h i j hij hjk hwi
    exact h hij (Nat.lt_trans hjk (Nat.lt_succ_self k)) hwi
  · intro h i j hij hjk hwi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hj | rfl
    · exact h hij hj hwi
    · exact hk

theorem oddSuffix_succ_of_even (ω : ℕ → Bool) {k : ℕ} (hk : ω k = false) :
    OddSuffix ω (k + 1) ↔ ∀ i < k, ω i = false := by
  constructor
  · intro h i hi
    apply Bool.eq_false_of_not_eq_true
    intro hwi
    have hlast := h hi (Nat.lt_succ_self k) hwi
    rw [hk] at hlast
    contradiction
  · intro h i j hij hjk hwi
    have hik : i < k := by omega
    have hi := h i hik
    rw [hwi] at hi
    contradiction

/-- The word whose entries from time `d` onwards are odd. -/
def suffixFrom (d : ℕ) (i : ℕ) : Bool := decide (d ≤ i)

@[simp] theorem suffixFrom_apply (d i : ℕ) : suffixFrom d i = decide (d ≤ i) := rfl

theorem oddCount_suffixFrom_self (d : ℕ) : oddCount (suffixFrom d) d = 0 := by
  apply oddCount_eq_zero_of_all_even
  intro i hi
  simp [suffixFrom, Nat.not_le.mpr hi]

theorem correction_suffixFrom_self (d : ℕ) : correction (suffixFrom d) d = 0 := by
  apply correction_eq_zero_of_all_even
  intro i hi
  simp [suffixFrom, Nat.not_le.mpr hi]

/-- Exact correction and odd count for `d` even steps followed by `r` odd steps. -/
theorem suffixFrom_eval (d r : ℕ) :
    oddCount (suffixFrom d) (d + r) = r ∧
      correction (suffixFrom d) (d + r) + 2 ^ (d + r) = 3 ^ r * 2 ^ d := by
  induction r with
  | zero =>
      constructor
      · simpa using oddCount_suffixFrom_self d
      · simp only [Nat.add_zero, pow_zero, one_mul]
        rw [correction_suffixFrom_self]
        simp
  | succ r ih =>
      have hbit : suffixFrom d (d + r) = true := by simp [suffixFrom]
      have hlen : d + (r + 1) = (d + r) + 1 := by omega
      constructor
      · rw [hlen, oddCount_succ_of_odd _ hbit, ih.1]
      · rw [hlen, correction_succ_of_odd _ hbit]
        calc
          3 * correction (suffixFrom d) (d + r) + 2 ^ (d + r) + 2 ^ (d + r + 1) =
              3 * (correction (suffixFrom d) (d + r) + 2 ^ (d + r)) := by
                simp only [pow_succ]
                ring
          _ = 3 * (3 ^ r * 2 ^ d) := by rw [ih.2]
          _ = 3 ^ (r + 1) * 2 ^ d := by simp only [pow_succ]; ring

/-- Subtraction-free scaled correction bound, identical in form to Level 3. -/
theorem correction_scaled_bound (ω : ℕ → Bool) (k : ℕ) :
    2 ^ oddCount ω k * (correction ω k + 2 ^ k) ≤ 3 ^ oddCount ω k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [oddCount_succ_of_odd ω hk, correction_succ_of_odd ω hk]
        calc
          2 ^ (oddCount ω k + 1) *
                (3 * correction ω k + 2 ^ k + 2 ^ (k + 1)) =
              6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                simp only [pow_succ]
                ring
          _ ≤ 6 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 6 ih
          _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := by
                simp only [pow_succ]
                ring
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [oddCount_succ_of_even ω hkfalse, correction_succ_of_even ω hkfalse]
        calc
          2 ^ oddCount ω k * (correction ω k + 2 ^ (k + 1)) ≤
              2 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                simp only [pow_succ]
                nlinarith [Nat.zero_le (2 ^ oddCount ω k * correction ω k)]
          _ ≤ 2 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 2 ih
          _ = 3 ^ oddCount ω k * 2 ^ (k + 1) := by
                simp only [pow_succ]
                ring

/-- Conventional form of the correction bound. -/
theorem correction_bound (ω : ℕ → Bool) (k : ℕ) :
    correction ω k + 2 ^ k ≤ 3 ^ oddCount ω k * 2 ^ (k - oddCount ω k) := by
  have hcount : oddCount ω k ≤ k := oddCount_le_length ω k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ oddCount ω k) _ (by positivity)
  calc
    2 ^ oddCount ω k * (correction ω k + 2 ^ k) ≤ 3 ^ oddCount ω k * 2 ^ k :=
      correction_scaled_bound ω k
    _ = 2 ^ oddCount ω k * (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by
      have hpow : 2 ^ oddCount ω k * 2 ^ (k - oddCount ω k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- Equality in the scaled bound characterizes precisely the words whose odd
entries form a suffix. In particular, an even step after a positive correction
makes the inequality strict. -/
theorem correction_scaled_bound_eq_iff_oddSuffix (ω : ℕ → Bool) (k : ℕ) :
    2 ^ oddCount ω k * (correction ω k + 2 ^ k) = 3 ^ oddCount ω k * 2 ^ k ↔
      OddSuffix ω k := by
  induction k with
  | zero => simp [OddSuffix]
  | succ k ih =>
      by_cases hk : ω k = true
      · rw [oddCount_succ_of_odd ω hk, correction_succ_of_odd ω hk,
          oddSuffix_succ_of_odd ω hk, ← ih]
        constructor
        · intro h
          have hmul :
              6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) =
                6 * (3 ^ oddCount ω k * 2 ^ k) := by
            calc
              6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) =
                  2 ^ (oddCount ω k + 1) *
                    (3 * correction ω k + 2 ^ k + 2 ^ (k + 1)) := by
                      simp only [pow_succ]
                      ring
              _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := h
              _ = 6 * (3 ^ oddCount ω k * 2 ^ k) := by
                      simp only [pow_succ]
                      ring
          omega
        · intro h
          calc
            2 ^ (oddCount ω k + 1) * (3 * correction ω k + 2 ^ k + 2 ^ (k + 1)) =
                6 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                  simp only [pow_succ]
                  ring
            _ = 6 * (3 ^ oddCount ω k * 2 ^ k) := by rw [h]
            _ = 3 ^ (oddCount ω k + 1) * 2 ^ (k + 1) := by
                  simp only [pow_succ]
                  ring
      · have hkfalse : ω k = false := Bool.eq_false_of_not_eq_true hk
        rw [oddCount_succ_of_even ω hkfalse, correction_succ_of_even ω hkfalse,
          oddSuffix_succ_of_even ω hkfalse]
        constructor
        · intro h
          have hcount : oddCount ω k = 0 := by
            by_contra hne
            have hS : 0 < oddCount ω k := Nat.pos_of_ne_zero hne
            have hC : 0 < correction ω k := correction_pos_of_oddCount_pos ω hS
            have hpow : 0 < 2 ^ oddCount ω k := pow_pos (by norm_num) _
            have hprev := correction_scaled_bound ω k
            have hlt : 2 ^ oddCount ω k * (correction ω k + 2 ^ (k + 1)) <
                3 ^ oddCount ω k * 2 ^ (k + 1) := by
              calc
                2 ^ oddCount ω k * (correction ω k + 2 ^ (k + 1)) <
                    2 * (2 ^ oddCount ω k * (correction ω k + 2 ^ k)) := by
                      simp only [pow_succ]
                      nlinarith [Nat.mul_pos hpow hC]
                _ ≤ 2 * (3 ^ oddCount ω k * 2 ^ k) := Nat.mul_le_mul_left 2 hprev
                _ = 3 ^ oddCount ω k * 2 ^ (k + 1) := by
                      simp only [pow_succ]
                      ring
            exact (Nat.ne_of_lt hlt) h
          exact all_even_of_oddCount_eq_zero ω hcount
        · intro h
          have hcount : oddCount ω k = 0 := oddCount_eq_zero_of_all_even ω h
          have hC : correction ω k = 0 := correction_eq_zero_of_all_even ω h
          simp [hcount, hC]

/-- Equality in the conventional bound has the same odd-suffix characterization. -/
theorem correction_bound_eq_iff_oddSuffix (ω : ℕ → Bool) (k : ℕ) :
    correction ω k + 2 ^ k = 3 ^ oddCount ω k * 2 ^ (k - oddCount ω k) ↔
      OddSuffix ω k := by
  have hcount : oddCount ω k ≤ k := oddCount_le_length ω k
  have hpow : 2 ^ oddCount ω k * 2 ^ (k - oddCount ω k) = 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  constructor
  · intro h
    apply (correction_scaled_bound_eq_iff_oddSuffix ω k).mp
    calc
      2 ^ oddCount ω k * (correction ω k + 2 ^ k) =
          2 ^ oddCount ω k * (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by rw [h]
      _ = 3 ^ oddCount ω k * 2 ^ k := by rw [← hpow]; ring
  · intro h
    have hs := (correction_scaled_bound_eq_iff_oddSuffix ω k).mpr h
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ oddCount ω k)
    calc
      2 ^ oddCount ω k * (correction ω k + 2 ^ k) = 3 ^ oddCount ω k * 2 ^ k := hs
      _ = 2 ^ oddCount ω k * (3 ^ oddCount ω k * 2 ^ (k - oddCount ω k)) := by
        rw [← hpow]
        ring

/-- The conventional correction bound is equality for every even-prefix/odd-suffix word. -/
theorem correction_bound_attained (d r : ℕ) :
    correction (suffixFrom d) (d + r) + 2 ^ (d + r) =
      3 ^ oddCount (suffixFrom d) (d + r) *
        2 ^ ((d + r) - oddCount (suffixFrom d) (d + r)) := by
  have h := suffixFrom_eval d r
  rw [h.1]
  simpa using h.2

/-- The scaled bound is likewise attained for every `d` and `r`. -/
theorem correction_scaled_bound_attained (d r : ℕ) :
    2 ^ oddCount (suffixFrom d) (d + r) *
        (correction (suffixFrom d) (d + r) + 2 ^ (d + r)) =
      3 ^ oddCount (suffixFrom d) (d + r) * 2 ^ (d + r) := by
  have h := suffixFrom_eval d r
  rw [h.1, h.2, pow_add]
  ring

/-- An explicit optimality/cancellation witness: `C = 20 > 3 ^ S = 9`. -/
theorem correction_20_gt_three_pow_oddCount :
    correction (suffixFrom 2) 4 = 20 ∧
      oddCount (suffixFrom 2) 4 = 2 ∧
      3 ^ oddCount (suffixFrom 2) 4 < correction (suffixFrom 2) 4 := by
  norm_num [correction, oddCount, suffixFrom]

/-- Positive closed equations inherit the sharper numerator `B - 2 ^ k`.
This is a statement about the supplied equation and correction bound, not an
assertion that any nontrivial closed Collatz orbit exists. -/
theorem closed_eq_sharp_ratio_of_bound {k S n C B : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hcycle : 2 ^ k * n = 3 ^ S * n + C) (hbound : C + 2 ^ k ≤ B) :
    (n : ℝ) ≤ ((B : ℝ) - 2 ^ k) / ((2 : ℝ) ^ k - 3 ^ S) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) = 3 ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hBA : (3 : ℝ) ^ S < (2 : ℝ) ^ k := by
    apply lt_of_mul_lt_mul_right _ hnR.le
    calc
      (3 : ℝ) ^ S * (n : ℝ) < (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) :=
        lt_add_of_pos_right _ hCR
      _ = (2 : ℝ) ^ k * (n : ℝ) := hcycleR.symm
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ S := sub_pos.mpr hBA
  have hdiv : (n : ℝ) = (C : ℝ) / ((2 : ℝ) ^ k - 3 ^ S) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  have hboundR : (C : ℝ) + 2 ^ k ≤ (B : ℝ) := by exact_mod_cast hbound
  rw [hdiv]
  apply div_le_div_of_nonneg_right _ hgap.le
  linarith

/-- Division-free form of the same sharp closed-equation estimate. -/
theorem closed_eq_sharp_mul_of_bound {k S n C B : ℕ}
    (hcycle : 2 ^ k * n = 3 ^ S * n + C) (hbound : C + 2 ^ k ≤ B) :
    (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) + 2 ^ k ≤ (B : ℝ) := by
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) = 3 ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hboundR : (C : ℝ) + 2 ^ k ≤ (B : ℝ) := by exact_mod_cast hbound
  nlinarith
end CollatzLevel6Correction

namespace CollatzDiophantineRigidity
/-!
# A sharper use of the Level 3 correction bound

`cycle_le_sharp_correction_ratio` discards the nonnegative summand `2 ^ k`
when it turns `C + 2 ^ k ≤ B` into `C ≤ B`.  The theorems below retain it.
They are conditional on the same actual closed orbit as in Level 3 and do not
assert any new cycle-exclusion result.
-/


/-- Sharp closed-orbit ratio with the `2 ^ k` correction term retained. -/
theorem cycle_le_sharp_correction_ratio_sub_two_pow {n k : ℕ} (hn : 0 < n) (_hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) ≤
      (((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) - 2 ^ k) /
        ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have hcpos : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hgap : 0 < (2 : ℝ) ^ k - 3 ^ cycleOdds n k :=
    sub_pos.mpr ((cycleCorrection_pos_iff_gap_pos hn hcycle).mp hcpos)
  have heq := cycle_eq_sub_real hcycle
  have hcR : (cycleCorrection n k : ℝ) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
    exact_mod_cast cycleCorrection_bound n k
  have hdiv : (n : ℝ) = (cycleCorrection n k : ℝ) /
      ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
    apply (eq_div_iff (ne_of_gt hgap)).2
    nlinarith
  rw [hdiv]
  apply div_le_div_of_nonneg_right _ hgap.le
  linarith

/-- The retained term is an explicit additive improvement over the original
Level 3 sharp ratio bound. -/
theorem cycle_add_two_pow_div_gap_le_original_ratio {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : acceleratedOrbit n k = n) (hS : 0 < cycleOdds n k) :
    (n : ℝ) + (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) /
        ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by
  have h := cycle_le_sharp_correction_ratio_sub_two_pow hn hk hcycle hS
  calc
    (n : ℝ) + (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) ≤
        (((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) - 2 ^ k) /
            ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) +
          (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := add_le_add_left h _
    _ = ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) /
        ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) := by rw [sub_div]; ring

/-- Division-free sharp form. Positivity is not needed for this algebraic consequence. -/
theorem cycle_mul_gap_add_two_pow_le_sharp {n k : ℕ}
    (hcycle : acceleratedOrbit n k = n) :
    (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ cycleOdds n k) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
  have heq := cycle_eq_sub_real hcycle
  have hcR : (cycleCorrection n k : ℝ) + 2 ^ k ≤
      ((3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) : ℕ) : ℝ) := by
    exact_mod_cast cycleCorrection_bound n k
  nlinarith

/-- The Level 3 bound is attained by an actual orbit prefix, not just an
abstract parity word.  This prefix is not a closed cycle. -/
theorem actual_prefix_correction_bound_attained :
    acceleratedOrbit 12 4 = 8 ∧ cycleOdds 12 4 = 2 ∧ cycleCorrection 12 4 = 20 ∧
      cycleCorrection 12 4 + 2 ^ 4 = 3 ^ cycleOdds 12 4 * 2 ^ (4 - cycleOdds 12 4) ∧
      3 ^ cycleOdds 12 4 < cycleCorrection 12 4 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, cycleOdds, cycleCorrection]
end CollatzDiophantineRigidity

namespace CollatzLevel6BitBalance
/-!
# Exact block bit-length balance for accelerated Collatz steps

For a positive starting value, let `S` be the number of odd steps and let `N`
count the odd steps at which `3*x+1` does **not** reach the next binary
threshold.  The exact invariant proved below is

  `size (orbit n k) + k + N = size n + 2*S`.

There is no subtraction in any statement.  The familiar upper bound, its
all-odd-overflow equality case, and the no-odd-overflow formula are immediate
corollaries.  Nothing here asserts convergence or excludes a Collatz cycle.
-/


/-- The Terras accelerated map, exactly as in Levels 3 and 5. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Number of odd steps before time `k`; this recursion matches Level 3. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

/-- An odd step whose output does not cross the next binary threshold. -/
def IsOddNonoverflow (x : ℕ) : Prop :=
  x % 2 = 1 ∧ 3 * x + 1 < 2 ^ (Nat.size x + 1)

instance isOddNonoverflowDecidable (x : ℕ) : Decidable (IsOddNonoverflow x) := by
  unfold IsOddNonoverflow
  infer_instance

/-- Number of odd nonoverflow steps before time `k`. -/
def oddNonoverflows (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => oddNonoverflows n k + if IsOddNonoverflow (acceleratedOrbit n k) then 1 else 0

@[simp] theorem oddNonoverflows_zero (n : ℕ) : oddNonoverflows n 0 = 0 := rfl

/-- Every odd step in the prefix crosses the next binary threshold. -/
def AllOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → acceleratedOrbit n j % 2 = 1 →
    2 ^ (Nat.size (acceleratedOrbit n j) + 1) ≤ 3 * acceleratedOrbit n j + 1

/-- No odd step in the prefix crosses the next binary threshold. -/
def NoOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → acceleratedOrbit n j % 2 = 1 →
    3 * acceleratedOrbit n j + 1 < 2 ^ (Nat.size (acceleratedOrbit n j) + 1)

/-! ## Positivity and exact one-step size equations -/

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h <;> omega

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    2 * acceleratedStep n = n := by
  unfold acceleratedStep
  rw [if_pos hn]
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have h := Nat.div_mul_cancel hdiv
  omega

theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    2 * acceleratedStep n = 3 * n + 1 := by
  unfold acceleratedStep
  rw [if_neg (by omega)]
  have hdiv : 2 ∣ 3 * n + 1 := by omega
  have h := Nat.div_mul_cancel hdiv
  omega

/-- Positive halving decreases size by one, expressed only with addition. -/
theorem size_acceleratedStep_add_one_of_even_pos {n : ℕ} (hn : 0 < n)
    (heven : n % 2 = 0) :
    Nat.size (acceleratedStep n) + 1 = Nat.size n := by
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
  have htwo : 2 ≤ n := by omega
  have hqpos : 0 < n / 2 := Nat.div_pos htwo (by norm_num)
  have hmul : n / 2 * 2 = n := Nat.div_mul_cancel hdiv
  have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
    calc
      Nat.size n = Nat.size (n / 2 * 2) := congrArg Nat.size hmul.symm
      _ = Nat.size (n / 2) + 1 := by
        simpa [Nat.shiftLeft_eq_mul_pow] using
          (Nat.size_shiftLeft (m := n / 2) (Nat.ne_of_gt hqpos) 1)
  have hstep : acceleratedStep n = n / 2 := by simp [acceleratedStep, heven]
  rw [hstep, hsize]

/-- An odd accelerated step strictly increases its input. -/
theorem lt_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    n < acceleratedStep n := by
  have hdouble := two_mul_acceleratedStep_of_odd hn
  omega

/-- The size after an odd step lies between `L` and `L+1`. -/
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

/-- Overflow is exactly the size-increasing odd alternative. -/
theorem size_acceleratedStep_of_odd_overflow {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) (hoverflow : 2 ^ (Nat.size n + 1) ≤ 3 * n + 1) :
    Nat.size (acceleratedStep n) = Nat.size n + 1 := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hle : 2 ^ Nat.size n ≤ acceleratedStep n := by omega
  have hlt : Nat.size n < Nat.size (acceleratedStep n) := Nat.lt_size.mpr hle
  omega

/-- Nonoverflow is exactly the size-preserving odd alternative. -/
theorem size_acceleratedStep_of_odd_nonoverflow {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) (hnonoverflow : 3 * n + 1 < 2 ^ (Nat.size n + 1)) :
    Nat.size (acceleratedStep n) = Nat.size n := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hlt : acceleratedStep n < 2 ^ Nat.size n := by omega
  have hle : Nat.size (acceleratedStep n) ≤ Nat.size n := Nat.size_le.mpr hlt
  omega

/-! ## Prefix recurrences -/

theorem cycleOdds_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 1) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

theorem oddNonoverflows_succ_of_even {n k : ℕ}
    (h : acceleratedOrbit n k % 2 = 0) :
    oddNonoverflows n (k + 1) = oddNonoverflows n k := by
  have hnot : ¬ IsOddNonoverflow (acceleratedOrbit n k) := by
    rintro ⟨hodd, _⟩
    omega
  simp [oddNonoverflows, hnot]

theorem oddNonoverflows_succ_of_overflow {n k : ℕ}
    (hodd : acceleratedOrbit n k % 2 = 1)
    (hoverflow : 2 ^ (Nat.size (acceleratedOrbit n k) + 1) ≤
      3 * acceleratedOrbit n k + 1) :
    oddNonoverflows n (k + 1) = oddNonoverflows n k := by
  have hnot : ¬ IsOddNonoverflow (acceleratedOrbit n k) := by
    rintro ⟨_, hnonoverflow⟩
    omega
  simp [oddNonoverflows, hnot]

theorem oddNonoverflows_succ_of_nonoverflow {n k : ℕ}
    (hodd : acceleratedOrbit n k % 2 = 1)
    (hnonoverflow : 3 * acceleratedOrbit n k + 1 <
      2 ^ (Nat.size (acceleratedOrbit n k) + 1)) :
    oddNonoverflows n (k + 1) = oddNonoverflows n k + 1 := by
  have h : IsOddNonoverflow (acceleratedOrbit n k) := ⟨hodd, hnonoverflow⟩
  simp [oddNonoverflows, h]

/-! ## The exact block invariant and its consequences -/

/-- Exact block balance.  Each even step is tight, each odd overflow adds one
more bit than the odd-step allowance, and each odd nonoverflow leaves one unit
of deficit `N`. -/
theorem size_orbit_balance {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k + oddNonoverflows n k =
      Nat.size n + 2 * cycleOdds n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkpos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
      by_cases heven : acceleratedOrbit n k % 2 = 0
      · have hsize := size_acceleratedStep_add_one_of_even_pos hkpos heven
        rw [acceleratedOrbit_succ, cycleOdds_succ_of_even heven,
          oddNonoverflows_succ_of_even heven]
        omega
      · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
        by_cases hoverflow : 2 ^ (Nat.size (acceleratedOrbit n k) + 1) ≤
            3 * acceleratedOrbit n k + 1
        · have hsize := size_acceleratedStep_of_odd_overflow hkpos hodd hoverflow
          rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd hodd,
            oddNonoverflows_succ_of_overflow hodd hoverflow]
          omega
        · have hnonoverflow : 3 * acceleratedOrbit n k + 1 <
              2 ^ (Nat.size (acceleratedOrbit n k) + 1) := by omega
          have hsize := size_acceleratedStep_of_odd_nonoverflow hkpos hodd hnonoverflow
          rw [acceleratedOrbit_succ, cycleOdds_succ_of_odd hodd,
            oddNonoverflows_succ_of_nonoverflow hodd hnonoverflow]
          omega

/-- The requested non-truncated block upper bound. -/
theorem size_orbit_add_k_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k := by
  have h := size_orbit_balance hn k
  omega

/-- The nonoverflow count vanishes exactly when every odd prefix step overflows. -/
theorem oddNonoverflows_eq_zero_iff_allOddOverflow (n : ℕ) (k : ℕ) :
    oddNonoverflows n k = 0 ↔ AllOddOverflow n k := by
  induction k with
  | zero =>
      constructor
      · intro _ j hj
        exact (Nat.not_lt_zero j hj).elim
      · intro _
        rfl
  | succ k ih =>
      constructor
      · intro hzero
        have hprefixZero : oddNonoverflows n k = 0 := by
          simp only [oddNonoverflows] at hzero
          omega
        have hprefix : AllOddOverflow n k := ih.mp hprefixZero
        intro j hj hodd
        by_cases hjk : j = k
        · subst j
          by_contra hnot
          have hnonoverflow : 3 * acceleratedOrbit n k + 1 <
              2 ^ (Nat.size (acceleratedOrbit n k) + 1) := by omega
          have hnon : IsOddNonoverflow (acceleratedOrbit n k) := ⟨hodd, hnonoverflow⟩
          simp [oddNonoverflows, hnon] at hzero
        · exact hprefix j (by omega) hodd
      · intro hall
        have hprefix : AllOddOverflow n k := by
          intro j hj
          exact hall j (by omega)
        have hprefixZero : oddNonoverflows n k = 0 := ih.mpr hprefix
        have hnot : ¬ IsOddNonoverflow (acceleratedOrbit n k) := by
          rintro ⟨hodd, hnonoverflow⟩
          have hoverflow := hall k (by omega) hodd
          omega
        simp [oddNonoverflows, hnot, hprefixZero]

/-- Equality in the block bound holds exactly when every odd step overflows. -/
theorem size_orbit_add_k_eq_iff_allOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + 2 * cycleOdds n k ↔
      AllOddOverflow n k := by
  rw [← oddNonoverflows_eq_zero_iff_allOddOverflow]
  have h := size_orbit_balance hn k
  omega

/-- Equality in the block bound under the explicit overflow hypothesis. -/
theorem size_orbit_add_k_eq_of_allOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hoverflow : AllOddOverflow n k) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + 2 * cycleOdds n k :=
  (size_orbit_add_k_eq_iff_allOddOverflow hn k).mpr hoverflow

/-- With no odd overflow, every odd step contributes exactly one to the
nonoverflow count. -/
theorem oddNonoverflows_eq_cycleOdds_of_noOddOverflow (n : ℕ) (k : ℕ)
    (hnonoverflow : NoOddOverflow n k) :
    oddNonoverflows n k = cycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hprefix : NoOddOverflow n k := by
        intro j hj
        exact hnonoverflow j (by omega)
      have hlast := hnonoverflow k (by omega)
      by_cases heven : acceleratedOrbit n k % 2 = 0
      · rw [oddNonoverflows_succ_of_even heven, cycleOdds_succ_of_even heven]
        exact ih hprefix
      · have hodd : acceleratedOrbit n k % 2 = 1 := by omega
        have hno := hlast hodd
        rw [oddNonoverflows_succ_of_nonoverflow hodd hno,
          cycleOdds_succ_of_odd hodd, ih hprefix]

/-- Complementary exact formula when no odd step overflows. -/
theorem size_orbit_add_k_eq_of_noOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hnonoverflow : NoOddOverflow n k) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + cycleOdds n k := by
  have h := size_orbit_balance hn k
  have hcount := oddNonoverflows_eq_cycleOdds_of_noOddOverflow n k hnonoverflow
  omega

/-! ## Concrete boundary and edge-case checks -/

theorem test_zero_time (n : ℕ) :
    Nat.size (acceleratedOrbit n 0) + 0 = Nat.size n + 2 * cycleOdds n 0 ∧
      oddNonoverflows n 0 = 0 ∧ AllOddOverflow n 0 ∧ NoOddOverflow n 0 := by
  refine ⟨by simp, rfl, ?_, ?_⟩
  · intro j hj
    exact (Nat.not_lt_zero j hj).elim
  · intro j hj
    exact (Nat.not_lt_zero j hj).elim

/-- Positivity is necessary: at zero the unguarded one-step block bound fails. -/
theorem test_zero_counterexample :
    ¬ (Nat.size (acceleratedOrbit 0 1) + 1 ≤ Nat.size 0 + 2 * cycleOdds 0 1) ∧
      ¬ (Nat.size (acceleratedOrbit 0 1) + 1 = Nat.size 0 + cycleOdds 0 1) := by
  decide

/-- At `n=1`, the first odd step is an equality-threshold overflow. -/
theorem test_one_allOddOverflow :
    AllOddOverflow 1 1 ∧
      Nat.size (acceleratedOrbit 1 1) + 1 = Nat.size 1 + 2 * cycleOdds 1 1 := by
  constructor
  · intro j hj hodd
    have hj0 : j = 0 := by omega
    subst j
    decide
  · decide

/-- At `n=9`, the first odd step is nonoverflow, and the block bound is strict. -/
theorem test_nine_noOddOverflow :
    NoOddOverflow 9 1 ∧
      Nat.size (acceleratedOrbit 9 1) + 1 = Nat.size 9 + cycleOdds 9 1 ∧
      Nat.size (acceleratedOrbit 9 1) + 1 < Nat.size 9 + 2 * cycleOdds 9 1 := by
  refine ⟨?_, by decide, by decide⟩
  intro j hj hodd
  have hj0 : j = 0 := by omega
  subst j
  decide

/-- A two-step no-overflow prefix includes a following even step. -/
theorem test_nine_two_steps :
    NoOddOverflow 9 2 ∧
      Nat.size (acceleratedOrbit 9 2) + 2 = Nat.size 9 + cycleOdds 9 2 := by
  refine ⟨?_, by decide⟩
  intro j hj hodd
  have hjcases : j = 0 ∨ j = 1 := by omega
  rcases hjcases with rfl | rfl
  · decide
  · have heven : acceleratedOrbit 9 1 % 2 = 0 := by decide
    omega
end CollatzLevel6BitBalance

namespace CollatzLevel78Architecture
/-!
# An honest Level 6 / Level 7 / Level 8 architecture

This file is autonomous and uses only `Mathlib`. It proves a conditional
closure, not the Collatz conjecture. The new Level 6 input contains only
finite-prefix rigidity. The penultimate Level 7 package contains explicit
small-height, large-height convergent, and large-height nonconvergent cycle
exclusions, together with the two complementary Lyapunov inputs.

In particular, convergent-only cycle exclusion is not presented as full cycle
exclusion. Small height means that some forward orbit value is below the given
bound, not that a period is small. It is a separate case even when the cycle
also has a convergent-period ratio. Large-height cycles whose every closed-
period ratio is nonconvergent form the remaining explicit residual.

Likewise, the Lyapunov input has a nonoverflow branch and an overflow fallback.
It would be incorrect to assume that every accelerated orbit is nonoverflow:
the theorem `three_not_noOddOverflowOrbit` below refutes that assertion at 3.
-/



open Filter Function

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ := acceleratedStep^[m] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n m : ℕ) :
    acceleratedOrbit n (m + 1) = acceleratedStep (acceleratedOrbit n m) := by
  exact Function.iterate_succ_apply' acceleratedStep m n

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (acceleratedOrbit n k) = true then 1 else 0

/-- The finite Cesàro mean of accelerated-orbit parity. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic critical frequency. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The upper accelerated odd-parity Cesàro frequency is below `thetaCrit`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < thetaCrit

/-- [H] Finite-prefix rigidity; no inhabitant is constructed here. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n

/-- A natural-valued deterministic orbit has one uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- A positive point having some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point belongs to the trivial two-cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Actual strict descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- Exact absence of overflow at every odd step of one orbit. -/
def NoOddOverflowOrbit (n : ℕ) : Prop :=
  ∀ j : ℕ, acceleratedOrbit n j % 2 = 1 →
    3 * acceleratedOrbit n j + 1 < 2 ^ (Nat.size (acceleratedOrbit n j) + 1)

/-- [H] Complementary Lyapunov obligations. The first field covers orbits
with no odd overflow; the second explicitly covers every other orbit. -/
structure NonoverflowLyapunovInput : Prop where
  nonoverflow_descent : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
    NoOddOverflowOrbit n →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n
  overflow_descent : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
    ¬ NoOddOverflowOrbit n →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- A ratio arising from an actual closed accelerated-orbit period. -/
def ClosedPeriodRatio (n k S : ℕ) : Prop :=
  0 < k ∧ acceleratedOrbit n k = n ∧ S = oddCount n k

/-- Membership of a natural ratio with positive denominator among the
convergents of `log 2 / log 3`. The guard excludes the total-division collapse
`S / 0 = 0` in `ℚ`. -/
def IsLogTwoDivLogThreeConvergent (S k : ℕ) : Prop :=
  0 < k ∧ ∃ j : ℕ, (GenContFract.of thetaCrit).convs j =
    (((S : ℚ) / (k : ℚ) : ℚ) : ℝ)

/-- The point has some actual closed period whose odd-count ratio is a
convergent. Using some (not necessarily minimal) period is intentional. -/
def ConvergentPeriodicPoint (n : ℕ) : Prop :=
  ∃ k S : ℕ, ClosedPeriodRatio n k S ∧ IsLogTwoDivLogThreeConvergent S k

/-- A positive periodic point has height at most `H` when some forward value
is at most `H`. This is cycle height, not a bound on any period. -/
def SmallHeightPeriodicPoint (H n : ℕ) : Prop :=
  PositivePeriodicPoint acceleratedStep n ∧ ∃ j : ℕ, acceleratedOrbit n j ≤ H

/-- [H] Separate small-height residual exclusion, irrespective of whether a
closed-period ratio is convergent. The positive cutoff prevents the degenerate
case `H = 0`, which would hold only because positive orbits never reach zero. -/
def SmallHeightResidualCycleExclusion (H : ℕ) : Prop :=
  0 < H ∧ ∀ n : ℕ, SmallHeightPeriodicPoint H n → n = 1 ∨ n = 2

/-- [H] Exclusion for large-height actual positive cycles with a convergent
period. The large-height premise is explicit so small-height cases cannot be
smuggled into a continued-fraction threshold argument. -/
def ConvergentCycleExclusion (H : ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint acceleratedStep n →
    ¬ SmallHeightPeriodicPoint H n → ConvergentPeriodicPoint n → n = 1 ∨ n = 2

/-- [H] The remaining large-height residual: actual positive cycles none of
whose closed periods has a convergent odd-count ratio. -/
def NonconvergentResidualCycleExclusion (H : ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint acceleratedStep n →
    ¬ SmallHeightPeriodicPoint H n → ¬ ConvergentPeriodicPoint n → n = 1 ∨ n = 2

/-- [H] New Level 6 input. Unlike the old Level 5 package, this structure does
not contain full positive-cycle exclusion or Lyapunov descent. -/
structure Level6_DiophantineContinuedFractionInput : Prop where
  finitePrefixRigidity : DiophantineFinitePrefixRigidity

/-- [H] Penultimate bridge at an explicit small-height cutoff. The three
cycle fields cover small height, large-height convergent, and large-height
nonconvergent cases. Any proposed subcritical residual follows this same case
split; subcriticality is not silently identified with small period. The
overflow field prevents the nonoverflow Lyapunov branch from being used
outside its domain. -/
structure Level7_PenultimateBakerConvergentBridge (H : ℕ) : Prop where
  smallHeightResidualCycleExclusion : SmallHeightResidualCycleExclusion H
  convergentCycleExclusion : ConvergentCycleExclusion H
  nonconvergentResidualCycleExclusion : NonconvergentResidualCycleExclusion H
  nonoverflowLyapunov : NonoverflowLyapunovInput

/-- The final positive Collatz statement. It is not asserted unconditionally. -/
def Level8_CompleteCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Boundedness gives an ordered repetition in a deterministic orbit. -/
theorem exists_lt_iterate_eq_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  obtain ⟨B, hB⟩ := h
  exact Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => T^[k] n) (t := Set.Iic B)
    (fun k => hB k) (Set.finite_Iic B)

/-- A bounded deterministic orbit meets a point of positive period. -/
theorem boundedOrbit_meets_positive_period {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i p : ℕ, 0 < p ∧ T^[p] (T^[i] n) = T^[i] n := by
  obtain ⟨i, j, hij, heq⟩ := exists_lt_iterate_eq_of_boundedOrbit h
  refine ⟨i, j - i, by omega, ?_⟩
  rw [← Function.iterate_add_apply]
  rw [show j - i + i = j by omega, heq]

/-- Boundedness and full positive-cycle exclusion force an initially positive
orbit to reach `1`. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  rcases hcycles (T^[i] n) ⟨hi, p, hp, hper⟩ with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Reaching a point with bounded orbit bounds the whole orbit, including its
finite prefix. -/
theorem boundedOrbit_of_reaches_bounded {T : ℕ → ℕ} {n m : ℕ}
    (hreach : ∃ k : ℕ, T^[k] n = m) (hm : BoundedOrbit T m) :
    BoundedOrbit T n := by
  obtain ⟨k, hk⟩ := hreach
  obtain ⟨B, hB⟩ := hm
  refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
  by_cases hj : j < k
  · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
        (Finset.mem_range.mpr hj)
    omega
  · have hdecomp : j = (j - k) + k := by omega
    rw [hdecomp, Function.iterate_add_apply, hk]
    exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Positive accelerated inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Every accelerated iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < acceleratedOrbit n m := by
  exact iterate_pos (fun _ h => acceleratedStep_pos h) hn m

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Reaching `1` is sufficient for accelerated-orbit boundedness. -/
theorem boundedOrbit_of_reachesOne {n : ℕ}
    (h : ReachesOne acceleratedStep n) : BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_reaches_bounded h accelerated_one_bounded

/-- Well-founded positive-time descent gives boundedness. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Conditional boundedness for the accelerated map from strict descent. -/
theorem collatz_bounded_of_strictDescent (hdesc : StrictDescent acceleratedStep) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded hdesc

/-- The complementary Lyapunov fields combine without any global nonoverflow
assumption. -/
theorem strictDescent_of_level6_and_level7 {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) : StrictDescent acceleratedStep := by
  intro n hn
  have hfreq := h6.finitePrefixRigidity.below_threshold n hn
  by_cases hno : NoOddOverflowOrbit n
  · obtain ⟨N, hN, hdesc⟩ :=
      h7.nonoverflowLyapunov.nonoverflow_descent n hn hfreq hno
    exact ⟨N, by omega, hdesc⟩
  · obtain ⟨N, hN, hdesc⟩ :=
      h7.nonoverflowLyapunov.overflow_descent n hn hfreq hno
    exact ⟨N, by omega, hdesc⟩

/-- Small height, large-height convergent, and large-height nonconvergent
exclusions give full positive-cycle exclusion by an explicit three-way split. -/
theorem onlyTrivialPositiveCycles_of_level7 {H : ℕ}
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro n hn
  by_cases hsmall : SmallHeightPeriodicPoint H n
  · exact h7.smallHeightResidualCycleExclusion.2 n hsmall
  by_cases hconv : ConvergentPeriodicPoint n
  · exact h7.convergentCycleExclusion n hn hsmall hconv
  · exact h7.nonconvergentResidualCycleExclusion n hn hsmall hconv

/-- Boundedness supplied by the new Level 6/7 interface. -/
theorem level6_and_level7_bounded {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    EveryPositiveOrbitBounded acceleratedStep :=
  collatz_bounded_of_strictDescent (strictDescent_of_level6_and_level7 h6 h7)

/-- **Conditional Level 6 and Level 7 imply Level 8.** The proof uses
finite-prefix rigidity, both Lyapunov branches, deterministic finite-orbit
repetition, and all three complementary cycle exclusions. -/
theorem level6_and_level7_implies_level8 {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) (by omega)
    (level6_and_level7_bounded h6 h7 n (by omega))
    (onlyTrivialPositiveCycles_of_level7 h7) acceleratedStep_two

/-- The usual single Lyapunov implication is enough to construct the split
input; this is a convenience theorem, not an assertion that it holds. -/
theorem nonoverflowLyapunovInput_of_full
    (h : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
      ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n) : NonoverflowLyapunovInput := by
  exact ⟨fun n hn hfreq _ => h n hn hfreq,
    fun n hn hfreq _ => h n hn hfreq⟩

/-- Reaching `1` is immediate from `1`, at time zero. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- Reaching `1` from `2` takes one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- The zero orbit is fixed. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

/-- Zero never reaches `1`, so Level 8 must remain positive-only. -/
theorem zero_never_reachesOne : ¬ ReachesOne acceleratedStep 0 := by
  rintro ⟨k, hk⟩
  change acceleratedOrbit 0 k = 1 at hk
  rw [acceleratedOrbit_zero_start] at hk
  norm_num at hk

/-- A global no-odd-overflow premise would be false: the odd step at `3`
already has `3 * 3 + 1 = 10 ≥ 2 ^ (size 3 + 1) = 8`. -/
theorem three_not_noOddOverflowOrbit : ¬ NoOddOverflowOrbit 3 := by
  intro h
  have hodd : acceleratedOrbit 3 0 % 2 = 1 := by decide
  have hbound := h 0 hodd
  have hsize : Nat.size (acceleratedOrbit 3 0) = 2 := by decide
  rw [hsize] at hbound
  norm_num [acceleratedOrbit] at hbound
end CollatzLevel78Architecture

namespace CollatzLevel6SmallPeriod
/-!
# Certified small-period exclusion for the accelerated Collatz map

This file proves a finite theorem only. It does not assert exclusion of cycles of
arbitrary period, and therefore does not assert the Collatz conjecture.
-/


open CollatzDiophantineRigidity


/-- The sharp Level 3 correction-ratio bound gives a uniform bound `n ≤ 150`
for every positive closed orbit whose period is between one and twelve. -/
theorem cycle_le_150_of_period_le_12 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk12 : k ≤ 12) (hcycle : acceleratedOrbit n k = n) : n ≤ 150 := by
  have hS : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hn hk hcycle
  have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
  have hS12 : cycleOdds n k ≤ 12 := hSk.trans hk12
  have hbound := cycle_le_sharp_correction_ratio hn hk hcycle hS
  have hn150R : (n : ℝ) ≤ 150 := by
    interval_cases hSval : cycleOdds n k <;> interval_cases k <;>
      exact hbound.trans (by norm_num)
  exact_mod_cast hn150R

set_option maxRecDepth 100000 in
/-- A finite kernel-checked orbit certificate. `Fin` makes both quantifiers
finite; the proof uses ordinary kernel decision only. -/
theorem smallPeriod_fin_certificate :
    ∀ n : Fin 151, ∀ k : Fin 13,
      3 ≤ n.val → 1 ≤ k.val → acceleratedOrbit n.val k.val ≠ n.val := by
  set_option maxHeartbeats 1000000 in
    decide

/-- No value at least three lies on an accelerated positive cycle of period at
most twelve. The hypothesis is on the actual orbit, not merely on its affine
cycle equation. -/
theorem no_cycle_of_three_le_of_period_le_12 {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hk12 : k ≤ 12) : acceleratedOrbit n k ≠ n := by
  intro hcycle
  have hn150 : n ≤ 150 :=
    cycle_le_150_of_period_le_12 (by omega) (by omega) hk12 hcycle
  have hcert := smallPeriod_fin_certificate
    (⟨n, by omega⟩ : Fin 151) (⟨k, by omega⟩ : Fin 13) hn hk
  exact hcert hcycle

/-- The finite exclusion preserves both one-odd-step representatives of the
trivial accelerated two-cycle. -/
theorem trivial_cycle_witnesses_preserved :
    (acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1) ∧
      (acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1) := by
  exact ⟨⟨trivial_cycle_from_one.1, trivial_cycle_from_one.2.1⟩,
    ⟨trivial_cycle_from_two.1, trivial_cycle_from_two.2.1⟩⟩

/-- The two trivial values are the only positive points having an accelerated
period between one and twelve. This does not exclude longer periods. -/
theorem eq_one_or_two_of_cycle_of_period_le_12 {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hk12 : k ≤ 12) (hcycle : acceleratedOrbit n k = n) :
    n = 1 ∨ n = 2 := by
  by_cases hn3 : 3 ≤ n
  · exact (no_cycle_of_three_le_of_period_le_12 hn3 hk hk12 hcycle).elim
  · omega
end CollatzLevel6SmallPeriod

namespace CollatzL6IndependentAudit
/-! Standalone aggregate of the four independently verified m6 audit modules. -/

/-! ## Source component: `Countermodels.lean` -/


/-!
# Independent Level 6 countermodels

This file is autonomous. It uses the same accelerated map and correction
recursion as Level 3, but in a fresh namespace. The main example is an actual
closed orbit, not merely an abstract Diophantine model.
-/



/-- The Terras accelerated map. -/
def step (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbit, with time zero equal to the input. -/
def orbit (n : ℕ) (k : ℕ) : ℕ := step^[k] n

/-- Number of odd steps in a prefix. -/
def odds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => odds n k + if orbit n k % 2 = 0 then 0 else 1

/-- Exact additive correction from the Level 3 recursion. -/
def correction (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if orbit n k % 2 = 0 then correction n k
      else 3 * correction n k + 2 ^ k

/-- Positivity is preserved by the accelerated map. -/
theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  split_ifs <;> omega

/-- Every iterate of a positive input is positive. -/
theorem orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [show orbit n (k + 1) = step (orbit n k) by
        exact Function.iterate_succ_apply' step k n]
      exact step_pos ih

/-- The length-four return based at `2`, with its exact parity count and
correction. This is the two-fold traversal of the usual trivial cycle. -/
theorem trivial_orbit_length_four :
    orbit 2 4 = 2 ∧ odds 2 4 = 2 ∧ correction 2 4 = 14 := by
  norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']

/-- Four traversals based at the global positive minimum `1`. Even a
minimal-element hypothesis therefore does not make the correction at most
`3 ^ S`. -/
theorem minimal_trivial_orbit_length_eight :
    orbit 1 8 = 1 ∧ odds 1 8 = 4 ∧ correction 1 8 = 175 ∧
    (∀ j, 1 ≤ orbit 1 j) ∧ ¬ 175 ≤ 3 ^ 4 ∧
    175 + 2 ^ 8 ≤ 3 ^ 4 * 2 ^ (8 - 4) := by
  refine ⟨?_, ?_, ?_, fun j => orbit_pos (by omega) j, by norm_num, by norm_num⟩
  · norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']
  · norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']
  · norm_num [orbit, odds, correction, step, Function.iterate_succ_apply']

/-- All the hypotheses of the exact Level 3 logarithmic reduction and of its
sharp correction bound hold in the counterexample. -/
theorem trivial_orbit_level3_data :
    (2 : ℤ) ^ 4 * (2 : ℤ) = (3 : ℤ) ^ 2 * (2 : ℤ) + (14 : ℤ) ∧
    14 + 2 ^ 4 ≤ 3 ^ 2 * 2 ^ (4 - 2) ∧ (3 : ℕ) ^ 2 < 2 ^ 4 := by
  norm_num

/-- The sharp Level 3 inequality does **not** imply `C ≤ 3 ^ S`. -/
theorem sharp_correction_bound_does_not_bound_numerator_by_one :
    14 + 2 ^ 4 ≤ 3 ^ 2 * 2 ^ (4 - 2) ∧ ¬ 14 ≤ 3 ^ 2 := by
  norm_num

/-- Consequently the proposed numerator-one error estimate is false even for
an actual closed accelerated orbit. Here `S / k = 2 / 4` and `n = 2`. -/
theorem numerator_one_error_bound_false_on_actual_closed_orbit :
    ¬ (Real.log 2 / Real.log 3 - (2 : ℝ) / 4 <
      1 / ((2 : ℝ) * 4 * Real.log 3)) := by
  intro h
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hmul := mul_lt_mul_of_pos_right h h3pos
  have hleft :
      (Real.log 2 / Real.log 3 - (2 : ℝ) / 4) * Real.log 3 =
        Real.log 2 - (2 : ℝ) / 4 * Real.log 3 := by
    field_simp
  have hright :
      (1 / ((2 : ℝ) * 4 * Real.log 3)) * Real.log 3 = (1 : ℝ) / 8 := by
    field_simp
    norm_num
  rw [hleft, hright] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- The unmodified correction numerator does give a valid strict bound for
this orbit; only its replacement by `1` is invalid. -/
theorem corrected_error_bound_on_actual_closed_orbit :
    Real.log 2 / Real.log 3 - (2 : ℝ) / 4 <
      14 / ((2 : ℝ) * 4 * (3 : ℝ) ^ 2 * Real.log 3) := by
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  refine lt_of_mul_lt_mul_right (a := Real.log 3) ?_ h3pos.le
  have hleft :
      (Real.log 2 / Real.log 3 - (2 : ℝ) / 4) * Real.log 3 =
        Real.log 2 - (2 : ℝ) / 4 * Real.log 3 := by
    field_simp
  have hright :
      (14 / ((2 : ℝ) * 4 * (3 : ℝ) ^ 2 * Real.log 3)) * Real.log 3 =
        (14 : ℝ) / 72 := by
    field_simp
    norm_num
  rw [hleft, hright]
  norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

/-- The numerator-one estimate remains false when the base point is required
to be the minimum of its positive closed orbit. -/
theorem numerator_one_error_bound_false_on_minimal_closed_orbit :
    ¬ (Real.log 2 / Real.log 3 - (4 : ℝ) / 8 <
      1 / ((1 : ℝ) * 8 * Real.log 3)) := by
  have h := numerator_one_error_bound_false_on_actual_closed_orbit
  norm_num at h ⊢
  exact h



/-! ## Source component: `Thresholds.lean` -/


/-!
# Exact Legendre thresholds and a threshold countermodel

The main algebra is independent of Collatz: the correction-dependent error
bound yields the Legendre right-hand side under `2*k*C < n*3^S*log 3`.
The final examples are abstract Diophantine correction data, not an assertion
that a new Collatz cycle exists.
-/



/-- Cross-multiplied sufficient condition for the correction-dependent error
bound to imply Legendre's hypothesis. The absolute value is discharged by the
separate strict sign hypothesis. -/
theorem legendre_of_correction_error_of_exact_threshold
    {θ : ℝ} {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < θ - (S : ℝ) / k)
    (herror : θ - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hthreshold : 2 * (k : ℝ) * C < (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    |θ - (S : ℝ) / k| < 1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hden : (0 : ℝ) < (n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3 := by
    positivity
  have hcorrected :
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3) <
        1 / (2 * (k : ℝ) ^ 2) := by
    apply (div_lt_div_iff₀ hden (by positivity)).2
    have hmul := mul_lt_mul_of_pos_right hthreshold hkR
    nlinarith [hmul]
  rw [abs_of_pos hpos]
  exact herror.trans hcorrected

/-- Since the correction error estimate itself is strict, it is enough for the
correction upper bound to be **at most** the Legendre right-hand side. This is
the exact non-strict cross-multiplied condition for that comparison. -/
theorem legendre_of_correction_error_of_threshold_le
    {θ : ℝ} {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < θ - (S : ℝ) / k)
    (herror : θ - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hthreshold : 2 * (k : ℝ) * C ≤ (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    |θ - (S : ℝ) / k| < 1 / (2 * (k : ℝ) ^ 2) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have hden : (0 : ℝ) < (n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3 := by
    positivity
  have hcorrected :
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3) ≤
        1 / (2 * (k : ℝ) ^ 2) := by
    apply (div_le_div_iff₀ hden (by positivity)).2
    have hmul := mul_le_mul_of_nonneg_right hthreshold hkR.le
    nlinarith [hmul]
  rw [abs_of_pos hpos]
  exact herror.trans_le hcorrected

/-- On an exact cycle equation, `C = n * (2^k - 3^S)`. Thus the height `n`
cancels from the non-strict Legendre comparison threshold. -/
theorem correction_threshold_le_of_cycle_equation
    {k S n C : ℕ} (hn : 0 < n)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ))
    (hpower : 2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤
      (3 : ℝ) ^ S * Real.log 3) :
    2 * (k : ℝ) * C ≤ (n : ℝ) * (3 : ℝ) ^ S * Real.log 3 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hCeq : (C : ℝ) = (n : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) := by
    nlinarith [hcycleR]
  rw [hCeq]
  have hmul := mul_le_mul_of_nonneg_left hpower hnR.le
  nlinarith [hmul]

/-- Power-only sufficient condition for Legendre, using the exact cycle
equation and the correction-dependent error estimate. No height threshold or
`C ≤ 3^S` hypothesis is needed. -/
theorem legendre_of_correction_error_of_cycle_power_threshold
    {θ : ℝ} {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < θ - (S : ℝ) / k)
    (herror : θ - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ))
    (hpower : 2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤
      (3 : ℝ) ^ S * Real.log 3) :
    |θ - (S : ℝ) / k| < 1 / (2 * (k : ℝ) ^ 2) := by
  exact legendre_of_correction_error_of_threshold_le hk hn hpos herror
    (correction_threshold_le_of_cycle_equation hn hcycle hpower)

/-- The simpler `n > 2*k/log 3` threshold is available after an independent
proof of `C ≤ 3^S`, not from the Level 3 sharp bound alone. -/
theorem exact_threshold_of_correction_le_three_pow
    {k S n C : ℕ} (hk : 0 < k)
    (hC : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hthreshold : 2 * (k : ℝ) < (n : ℝ) * Real.log 3) :
    2 * (k : ℝ) * C < (n : ℝ) * (3 : ℝ) ^ S * Real.log 3 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_left hC (show (0 : ℝ) ≤ 2 * k by positivity)
  have hmul' := mul_lt_mul_of_pos_right hthreshold
    (show (0 : ℝ) < (3 : ℝ) ^ S by positivity)
  nlinarith [hmul, hmul']

/-- Abstract data satisfying the exact integer equation, the sharp Level 3
correction inequality, the power-gap sign, and the proposed C-free threshold.
This is a countermodel to the inference, not a claimed Collatz orbit. -/
theorem abstract_threshold_countermodel_data :
    (2 : ℤ) ^ 5 * (12 : ℤ) = (3 : ℤ) ^ 3 * (12 : ℤ) + (60 : ℤ) ∧
    60 + 2 ^ 5 ≤ 3 ^ 3 * 2 ^ (5 - 3) ∧ (3 : ℕ) ^ 3 < 2 ^ 5 ∧
    2 * (5 : ℝ) < 12 * Real.log 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  linarith [Real.log_three_gt_d9]

/-- The same abstract model satisfies the correct correction-factor error
bound. -/
theorem abstract_threshold_countermodel_correct_error :
    Real.log 2 / Real.log 3 - (3 : ℝ) / 5 <
      60 / ((12 : ℝ) * 5 * (3 : ℝ) ^ 3 * Real.log 3) := by
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  refine lt_of_mul_lt_mul_right (a := Real.log 3) ?_ h3pos.le
  have hleft :
      (Real.log 2 / Real.log 3 - (3 : ℝ) / 5) * Real.log 3 =
        Real.log 2 - (3 : ℝ) / 5 * Real.log 3 := by
    field_simp
  have hright :
      (60 / ((12 : ℝ) * 5 * (3 : ℝ) ^ 3 * Real.log 3)) * Real.log 3 =
        (1 : ℝ) / 27 := by
    field_simp
    norm_num
  rw [hleft, hright]
  norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9]

/-- Despite the proposed `n > 2*k/log 3` threshold, the actual error in this
model fails Legendre's required inequality. -/
theorem abstract_threshold_countermodel_legendre_fails :
    ¬ (|Real.log 2 / Real.log 3 - (3 : ℝ) / 5| <
      1 / (2 * (5 : ℝ) ^ 2)) := by
  have h3pos : 0 < Real.log 3 := by
    linarith [Real.log_three_gt_d9]
  have htheta : (3 : ℝ) / 5 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ h3pos).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [abs_of_pos (sub_pos.mpr htheta)]
  intro h
  have hmul := mul_lt_mul_of_pos_right h h3pos
  have hleft :
      (Real.log 2 / Real.log 3 - (3 : ℝ) / 5) * Real.log 3 =
        Real.log 2 - (3 : ℝ) / 5 * Real.log 3 := by
    field_simp
  rw [hleft] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]



/-! ## Source component: `ConvergentAudit.lean` -/


/-!
# Convergent-list API audit

These are exact numerical checks for `θ = log 2 / log 3`. They show that three
of the requested convergents cannot themselves be certified by the converse
Legendre theorem: its sufficient inequality is false there. Direct evaluation
of `GenContFract.of` is therefore required for the list.
-/



private theorem log_three_pos_audit : 0 < Real.log 3 := by
  linarith [Real.log_three_gt_d9]

/-- `0/1` is an initial convergent, but fails the sufficient Legendre test. -/
theorem zero_initial_convergent_fails_legendre_test :
    ¬ (|Real.log 2 / Real.log 3 - (0 : ℝ) / 1| <
      1 / (2 * (1 : ℝ) ^ 2)) := by
  have hθ : (1 : ℝ) / 2 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ log_three_pos_audit).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  norm_num
  rw [abs_of_pos (by linarith [hθ])]
  exact hθ.le

/-- `1/2` is a convergent, but its error is strictly larger than `1/8`. -/
theorem one_half_convergent_fails_legendre_test :
    ¬ (|Real.log 2 / Real.log 3 - (1 : ℝ) / 2| <
      1 / (2 * (2 : ℝ) ^ 2)) := by
  have hθ : (1 : ℝ) / 2 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ log_three_pos_audit).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [abs_of_pos (sub_pos.mpr hθ)]
  intro h
  have hmul := mul_lt_mul_of_pos_right h log_three_pos_audit
  have hleft :
      (Real.log 2 / Real.log 3 - (1 : ℝ) / 2) * Real.log 3 =
        Real.log 2 - (1 : ℝ) / 2 * Real.log 3 := by
    field_simp
  rw [hleft] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

/-- `41/65` is a convergent, but fails the sufficient Legendre test too. -/
theorem forty_one_over_sixty_five_fails_legendre_test :
    ¬ (|Real.log 2 / Real.log 3 - (41 : ℝ) / 65| <
      1 / (2 * (65 : ℝ) ^ 2)) := by
  have hθ : (41 : ℝ) / 65 < Real.log 2 / Real.log 3 := by
    apply (lt_div_iff₀ log_three_pos_audit).2
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  rw [abs_of_pos (sub_pos.mpr hθ)]
  intro h
  have hmul := mul_lt_mul_of_pos_right h log_three_pos_audit
  have hleft :
      (Real.log 2 / Real.log 3 - (41 : ℝ) / 65) * Real.log 3 =
        Real.log 2 - (41 : ℝ) / 65 * Real.log 3 := by
    field_simp
  rw [hleft] at hmul
  norm_num at hmul
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]



/-! ## Source component: `CandidateAudit.lean` -/


/-!
# Exact arithmetic audit of the requested convergent candidates

Above-ratio candidates contradict the positive cycle equation directly. For
below-ratio candidates, `PowerLegendreCondition` is the sufficient condition
proved in `Thresholds.lean`; this file certifies its numerical status without
asserting any cycle existence or full cycle exclusion.
-/


set_option exponentiation.threshold 60000

/-- The power gap sign forced by a nonnegative correction. -/
theorem threePow_le_twoPow_of_cycle_equation {k S n : ℕ} {C : ℤ}
    (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    3 ^ S ≤ 2 ^ k := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCR : (0 : ℝ) ≤ C := by exact_mod_cast hC
  have hcycleR : (2 : ℝ) ^ k * (n : ℝ) =
      (3 : ℝ) ^ S * (n : ℝ) + (C : ℝ) := by
    exact_mod_cast hcycle
  have hle : (3 : ℝ) ^ S ≤ (2 : ℝ) ^ k := by
    apply le_of_mul_le_mul_right _ hnR
    rw [hcycleR]
    exact le_add_of_nonneg_right hCR
  exact_mod_cast hle

/-- Sufficient power-only comparison used for the correction/Legendre bound. -/
def PowerLegendreCondition (k S : ℕ) : Prop :=
  2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤ (3 : ℝ) ^ S * Real.log 3

/-- The above-ratio convergents have the opposite strict power inequality. -/
theorem above_candidates_power_opposite :
    2 ^ 1 < 3 ^ 1 ∧ 2 ^ 3 < 3 ^ 2 ∧ 2 ^ 19 < 3 ^ 12 ∧
      2 ^ 84 < 3 ^ 53 ∧ 2 ^ 1054 < 3 ^ 665 := by
  decide

/-- No positive cycle equation has `(S,k)=(1,1)`. -/
theorem no_cycle_equation_one_one {n : ℕ} {C : ℤ} (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ 1 * (n : ℤ) = (3 : ℤ) ^ 1 * (n : ℤ) + C) : False := by
  have hle := threePow_le_twoPow_of_cycle_equation hn hC hcycle
  have hopp : 2 ^ 1 < 3 ^ 1 := by decide
  exact (not_le_of_gt hopp) hle

/-- No positive cycle equation has `(S,k)=(665,1054)`. -/
theorem no_cycle_equation_665_1054 {n : ℕ} {C : ℤ} (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ 1054 * (n : ℤ) = (3 : ℤ) ^ 665 * (n : ℤ) + C) : False := by
  have hle := threePow_le_twoPow_of_cycle_equation hn hC hcycle
  have hopp : 2 ^ 1054 < 3 ^ 665 := by decide
  exact (not_le_of_gt hopp) hle

/-- The power-only Legendre comparison succeeds at `5/8`. -/
theorem powerLegendre_5_8 : PowerLegendreCondition 8 5 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_gt_d9]

/-- The power-only Legendre comparison succeeds at `306/485`. -/
theorem powerLegendre_306_485 : PowerLegendreCondition 485 306 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_gt_d9]

/-- The power-only Legendre comparison succeeds at `15601/24727`. -/
theorem powerLegendre_15601_24727 : PowerLegendreCondition 24727 15601 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_gt_d9]

/-- The same sufficient comparison fails at `0/1`. -/
theorem not_powerLegendre_0_1 : ¬ PowerLegendreCondition 1 0 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_lt_d9]

/-- The same sufficient comparison fails at `1/2`. -/
theorem not_powerLegendre_1_2 : ¬ PowerLegendreCondition 2 1 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_lt_d9]

/-- The same sufficient comparison fails at `41/65`. This candidate needs a
separate argument; it cannot be covered by the power-only Legendre test. -/
theorem not_powerLegendre_41_65 : ¬ PowerLegendreCondition 65 41 := by
  unfold PowerLegendreCondition
  norm_num
  linarith [Real.log_three_lt_d9]
end CollatzL6IndependentAudit

namespace CollatzContinuedFractions

/-- The real threshold `log 2 / log 3`. -/
noncomputable abbrev thetaCrit : ℝ := CollatzLevel6Integration.logTwoOverLogThree

/-- The logarithmic gap of a cycle candidate. -/
noncomputable abbrev cycleLogGap (k S : ℕ) : ℝ := CollatzLevel6Integration.cycleLogGap k S

/-- The rational slope `S / k`. -/
abbrev rationalSlope (S k : ℕ) : ℚ := CollatzLevel6Integration.rationalSlope S k

/-- The common accelerated map. -/
abbrev acceleratedStep (n : ℕ) : ℕ := CollatzLevel6BitBalance.acceleratedStep n

/-- The common accelerated orbit. -/
abbrev acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ :=
  CollatzLevel6BitBalance.acceleratedOrbit n m

/-- Odd-step count of a finite accelerated prefix. -/
abbrev cycleOdds (n : ℕ) (k : ℕ) : ℕ := CollatzLevel6BitBalance.cycleOdds n k

/-- Every odd prefix step overflows its next binary threshold. -/
abbrev AllOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  CollatzLevel6BitBalance.AllOddOverflow n k

/-- No odd prefix step overflows its next binary threshold. -/
abbrev NoOddOverflow (n : ℕ) (k : ℕ) : Prop :=
  CollatzLevel6BitBalance.NoOddOverflow n k

/-- [P] Exact block balance with the nonoverflow count exposed. -/
theorem size_orbit_balance {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k + CollatzLevel6BitBalance.oddNonoverflows n k =
      Nat.size n + 2 * cycleOdds n k :=
  CollatzLevel6BitBalance.size_orbit_balance hn k

/-- [P] Non-truncated block upper bound. -/
theorem size_orbit_add_k_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k :=
  CollatzLevel6BitBalance.size_orbit_add_k_le hn k

/-- [P] Equality in the block bound is exactly all-odd-overflow. -/
theorem size_orbit_add_k_eq_iff_allOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + 2 * cycleOdds n k ↔
      AllOddOverflow n k :=
  CollatzLevel6BitBalance.size_orbit_add_k_eq_iff_allOddOverflow hn k

/-- [P] Exact no-odd-overflow block formula. -/
theorem size_orbit_add_k_eq_of_noOddOverflow {n : ℕ} (hn : 0 < n) (k : ℕ)
    (hnonoverflow : NoOddOverflow n k) :
    Nat.size (acceleratedOrbit n k) + k = Nat.size n + cycleOdds n k :=
  CollatzLevel6BitBalance.size_orbit_add_k_eq_of_noOddOverflow hn k hnonoverflow

/-- [P] The installed Legendre theorem, used with its exact denominator. -/
theorem legendre_of_exact_hypothesis {ξ : ℝ} {q : ℚ}
    (h : |ξ - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2)) :
    ∃ j, (GenContFract.of ξ).convs j = (q : ℝ) :=
  Real.exists_convs_eq_rat h

/-- [P] Certified partial quotients of `log 2 / log 3`. -/
theorem cfPrefix_logRatio : CollatzLevel6.CFPrefix thetaCrit CollatzLevel6.logPrefix :=
  CollatzLevel6.cfPrefix_logRatio

/-- [P] All requested convergents, evaluated directly in Mathlib. -/
theorem convs_logRatio_0 :
    (GenContFract.of thetaCrit).convs 0 = ((0 / 1 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_0

theorem convs_logRatio_1 :
    (GenContFract.of thetaCrit).convs 1 = ((1 / 1 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_1

theorem convs_logRatio_2 :
    (GenContFract.of thetaCrit).convs 2 = ((1 / 2 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_2

theorem convs_logRatio_3 :
    (GenContFract.of thetaCrit).convs 3 = ((2 / 3 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_3

theorem convs_logRatio_4 :
    (GenContFract.of thetaCrit).convs 4 = ((5 / 8 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_4

theorem convs_logRatio_5 :
    (GenContFract.of thetaCrit).convs 5 = ((12 / 19 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_5

theorem convs_logRatio_6 :
    (GenContFract.of thetaCrit).convs 6 = ((41 / 65 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_6

theorem convs_logRatio_7 :
    (GenContFract.of thetaCrit).convs 7 = ((53 / 84 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_7

theorem convs_logRatio_8 :
    (GenContFract.of thetaCrit).convs 8 = ((306 / 485 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_8

theorem convs_logRatio_9 :
    (GenContFract.of thetaCrit).convs 9 = ((665 / 1054 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_9

theorem convs_logRatio_10 :
    (GenContFract.of thetaCrit).convs 10 = ((15601 / 24727 : ℚ) : ℝ) :=
  CollatzLevel6.convs_logRatio_10

/-- [P] From a strict power inequality, the slope is below the threshold. -/
theorem slope_lt_logRatio_of_power_lt {k S : ℕ} (hk : 0 < k)
    (hpow : (3 : ℝ) ^ S < (2 : ℝ) ^ k) :
    ((rationalSlope S k : ℚ) : ℝ) < thetaCrit :=
  CollatzLevel6Integration.slope_lt_logRatio_of_power_lt hk hpow

/-- [P] The exact correction-dependent cycle error bound. -/
theorem cycle_logRatio_error_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    |thetaCrit - ((rationalSlope S k : ℚ) : ℝ)| <
      (C : ℝ) / (((n : ℝ) * (3 : ℝ) ^ S) * ((k : ℝ) * Real.log 3)) :=
  CollatzLevel6Integration.cycle_logRatio_error_int hk hn hC hcycle

/-- [P] General correction-dependent convergent reduction. -/
theorem cycle_exists_convs_int {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hthreshold : 2 * (k : ℝ) * (C : ℝ) <
      (n : ℝ) * (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of thetaCrit).convs j = ((rationalSlope S k : ℚ) : ℝ) :=
  CollatzLevel6Integration.cycle_exists_convs_int hk hn hC hcycle hthreshold

/-- [C] Numerator-one convergent reduction, conditional on `C ≤ 3^S`. -/
theorem cycle_exists_convs_of_correction_le {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n) (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hsmall : (C : ℝ) ≤ (3 : ℝ) ^ S)
    (hnlarge : 2 * (k : ℝ) / Real.log 3 < (n : ℝ)) :
    ∃ j, (GenContFract.of thetaCrit).convs j = ((rationalSlope S k : ℚ) : ℝ) :=
  CollatzLevel6Integration.cycle_exists_convs_of_correction_le
    hk hn hC hcycle hsmall hnlarge

/-- [P] The sharp closed-orbit correction bound yields `n ≤ 150` for
periods at most twelve. -/
theorem cycle_le_150_of_period_le_12 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk12 : k ≤ 12) (hcycle : CollatzDiophantineRigidity.acceleratedOrbit n k = n) : n ≤ 150 :=
  CollatzLevel6SmallPeriod.cycle_le_150_of_period_le_12 hn hk hk12 hcycle

/-- [P] No value at least three has an accelerated return time at most twelve. -/
theorem no_cycle_of_three_le_of_period_le_12 {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hk12 : k ≤ 12) : CollatzDiophantineRigidity.acceleratedOrbit n k ≠ n :=
  CollatzLevel6SmallPeriod.no_cycle_of_three_le_of_period_le_12 hn hk hk12

/-- [P] Every positive point with return time at most twelve is trivial. -/
theorem eq_one_or_two_of_cycle_of_period_le_12 {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hk12 : k ≤ 12)
    (hcycle : CollatzDiophantineRigidity.acceleratedOrbit n k = n) : n = 1 ∨ n = 2 :=
  CollatzLevel6SmallPeriod.eq_one_or_two_of_cycle_of_period_le_12 hn hk hk12 hcycle

/-- [P] The retained `2^k/Λ` term strengthens the original sharp ratio. -/
theorem cycle_add_two_pow_div_gap_le_original_ratio {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcycle : CollatzDiophantineRigidity.acceleratedOrbit n k = n)
    (hS : 0 < CollatzDiophantineRigidity.cycleOdds n k) :
    (n : ℝ) + (2 : ℝ) ^ k / ((2 : ℝ) ^ k - 3 ^ CollatzDiophantineRigidity.cycleOdds n k) ≤
      ((3 ^ CollatzDiophantineRigidity.cycleOdds n k * 2 ^ (k - CollatzDiophantineRigidity.cycleOdds n k) : ℕ) : ℝ) /
        ((2 : ℝ) ^ k - 3 ^ CollatzDiophantineRigidity.cycleOdds n k) :=
  CollatzDiophantineRigidity.cycle_add_two_pow_div_gap_le_original_ratio hn hk hcycle hS

/-- [P] Equality in the conventional correction bound is exactly odd-suffix. -/
theorem correction_bound_eq_iff_oddSuffix (ω : ℕ → Bool) (k : ℕ) :
    CollatzLevel6Correction.correction ω k + 2 ^ k =
        3 ^ CollatzLevel6Correction.oddCount ω k * 2 ^ (k - CollatzLevel6Correction.oddCount ω k) ↔
      CollatzLevel6Correction.OddSuffix ω k :=
  CollatzLevel6Correction.correction_bound_eq_iff_oddSuffix ω k

/-- [P] Power-only sufficient condition for a convergent, after cancelling
the height in the exact cycle equation. -/
theorem cycle_exists_convs_of_power_threshold {k S n : ℕ} {C : ℤ}
    (hk : 0 < k) (hn : 0 < n)
    (hpos : 0 < thetaCrit - (S : ℝ) / k)
    (herror : thetaCrit - (S : ℝ) / k <
      (C : ℝ) / ((n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3))
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C)
    (hpower : 2 * (k : ℝ) * ((2 : ℝ) ^ k - 3 ^ S) ≤ (3 : ℝ) ^ S * Real.log 3) :
    ∃ j, (GenContFract.of thetaCrit).convs j = (((S : ℚ) / (k : ℚ)) : ℝ) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) * k * (3 : ℝ) ^ S * Real.log 3 := by
    have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hCR : (0 : ℝ) < C :=
    (div_pos_iff_of_pos_right hden).mp (hpos.trans herror)
  have hC : 0 ≤ C := by exact_mod_cast hCR.le
  lift C to ℕ using hC
  apply CollatzLevel6.exists_convs_eq_natCast_div S k hk
  exact CollatzL6IndependentAudit.legendre_of_correction_error_of_cycle_power_threshold
    hk hn hpos herror hcycle hpower

/-- [H] New Level 6 input containing only finite-prefix rigidity. -/
abbrev Level6_DiophantineContinuedFractionInput : Prop :=
  CollatzLevel78Architecture.Level6_DiophantineContinuedFractionInput

/-- [H] Penultimate convergent bridge at an explicit height cutoff. -/
abbrev Level7_PenultimateBakerConvergentBridge (H : ℕ) : Prop :=
  CollatzLevel78Architecture.Level7_PenultimateBakerConvergentBridge H

/-- The final positive Collatz statement, not asserted without its inputs. -/
abbrev Level8_CompleteCollatzConjecture : Prop :=
  CollatzLevel78Architecture.Level8_CompleteCollatzConjecture

/-- [C] Conditional Level 6 + Level 7 implies Level 8. -/
theorem level6_and_level7_implies_level8 {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    Level8_CompleteCollatzConjecture :=
  CollatzLevel78Architecture.level6_and_level7_implies_level8 h6 h7

end CollatzContinuedFractions
