import Mathlib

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
