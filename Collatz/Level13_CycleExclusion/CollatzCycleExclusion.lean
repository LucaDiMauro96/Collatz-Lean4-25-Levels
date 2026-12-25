import Mathlib

/-!
# Level 13: accelerated-Collatz cycle exclusion and finite descent

This autonomous module proves exact one-peak and general affine identities,
unconditional short-cycle exclusion through length 32, unconditional one-peak
exclusion for odd-run length at most 64, and chunked finite descent below
65536.  The all-`r` one-peak gap is not asserted: the exported general gap
reduction is explicitly separate from the unconditional finite-range theorem.
There is no unconditional Collatz-convergence claim.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

/-!
# Exact accelerated-Collatz cycle equations

The arithmetic in this file is first carried out in `ℤ`.  In particular, no
closed-cycle formula is obtained by truncating subtraction in `ℕ`.
-/


namespace CollatzCycleExclusion

/-- The Terras accelerated map: an odd step is immediately followed by one
halving. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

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
          simp only [acceleratedStep, Nat.even_iff, h, ↓reduceIte]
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
          simp only [acceleratedStep, Nat.even_iff, h, ↓reduceIte]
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
  simp only [Nat.even_iff]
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
      have hstep : acceleratedStep 0 = 0 := by norm_num [acceleratedStep, Nat.even_iff]
      have hpar : acceleratedOrbit 0 k % 2 = 0 := by simp [ih.1]
      constructor
      · rw [acceleratedOrbit_succ, ih.1, hstep]
      · rw [cycleOdds_succ_of_even hpar, ih.2]

/-- Cast of an even accelerated step to `ℤ`. -/
theorem acceleratedStep_castZ_of_even {n : ℕ} (h : n % 2 = 0) :
    (acceleratedStep n : ℤ) = (n : ℤ) / 2 := by
  simp only [acceleratedStep, Nat.even_iff, h, ↓reduceIte]
  exact Int.natCast_div _ _

/-- Cast of an odd accelerated step to `ℤ`. -/
theorem acceleratedStep_castZ_of_odd {n : ℕ} (h : n % 2 ≠ 0) :
    (acceleratedStep n : ℤ) = (3 * (n : ℤ) + 1) / 2 := by
  simp only [acceleratedStep, Nat.even_iff, h, ↓reduceIte]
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
  norm_num [acceleratedOrbit_succ, acceleratedStep, Nat.even_iff, cycleCorrectionZ]

/-- After starting the same cycle at `2`, its odd step occurs at time one. -/
theorem trivial_cycle_two_odd_step_at_one :
    acceleratedOrbit 2 1 = 1 ∧ acceleratedOrbit 2 1 % 2 ≠ 0 ∧
      cycleCorrectionZ 2 2 = 3 * cycleCorrectionZ 2 1 + 2 ^ 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, Nat.even_iff, cycleCorrectionZ]

/-- Exact values on the trivial cycle starting at its odd point. -/
theorem trivial_cycle_from_one :
    acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1 ∧ cycleCorrection 1 2 = 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, Nat.even_iff, cycleOdds, cycleCorrection]

/-- Exact values on the same cycle starting at its even point. -/
theorem trivial_cycle_from_two :
    acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1 ∧ cycleCorrection 2 2 = 2 := by
  norm_num [acceleratedOrbit_succ, acceleratedStep, Nat.even_iff, cycleOdds, cycleCorrection]


/-- A positive odd-step count forces the additive correction to be positive. -/
theorem cycleCorrection_pos_of_cycleOdds_pos {n k : ℕ}
    (hS : 0 < cycleOdds n k) : 0 < cycleCorrection n k := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : acceleratedOrbit n k % 2 = 0
      · rw [cycleCorrection_succ_of_even h]
        apply ih
        rwa [cycleOdds_succ_of_even h] at hS
      · rw [cycleCorrection_succ_of_odd h]
        positivity

/-- Subtraction-free scaled correction bound on an actual orbit. -/
theorem cycleCorrection_scaled_bound_actual (n k : ℕ) :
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

/-- The conventional correction bound.  The exponent subtraction is justified
by `cycleOdds_le`; the stronger scaled form above uses no subtraction. -/
theorem cycleCorrection_bound_actual (n k : ℕ) :
    cycleCorrection n k + 2 ^ k ≤
      3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) := by
  have hcount : cycleOdds n k ≤ k := cycleOdds_le n k
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ cycleOdds n k) _ (by positivity)
  calc
    2 ^ cycleOdds n k * (cycleCorrection n k + 2 ^ k) ≤
        3 ^ cycleOdds n k * 2 ^ k := cycleCorrection_scaled_bound_actual n k
    _ = 2 ^ cycleOdds n k *
        (3 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k)) := by
      have hpow : 2 ^ cycleOdds n k * 2 ^ (k - cycleOdds n k) = 2 ^ k := by
        rw [← pow_add]
        congr 1
        omega
      rw [← hpow]
      ring

/-- A positive-length positive closed orbit has strictly positive correction.
This includes every chain of odd/even blocks, regardless of its peak count. -/
theorem cycleCorrection_pos_of_nontrivial_cycle {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcycle : acceleratedOrbit n k = n) :
    0 < cycleCorrection n k :=
  cycleCorrection_pos_of_cycleOdds_pos (cycleOdds_pos_of_cycle hn hk hcycle)

/-- Every positive-length positive closed orbit has a strictly positive
exponential gap. -/
theorem three_pow_lt_two_pow_of_nontrivial_cycle {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcycle : acceleratedOrbit n k = n) :
    3 ^ cycleOdds n k < 2 ^ k := by
  have hS : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hn hk hcycle
  have hc : 0 < cycleCorrection n k := cycleCorrection_pos_of_cycleOdds_pos hS
  have hR := (cycleCorrection_pos_iff_gap_pos hn hcycle).mp hc
  exact_mod_cast hR

/-- The finite arithmetic table used for short-cycle exclusion.  This is an
ordinary-kernel check over `33 × 33` explicit finite pairs, not a global orbit
enumeration. -/
theorem shortCycle_arithmetic_table :
    ∀ k s : Fin 33, s.val ≤ k.val → 3 ^ s.val < 2 ^ k.val →
      3 ^ s.val * 2 ^ (k.val - s.val) <
        32768 * (2 ^ k.val - 3 ^ s.val) + 2 ^ k.val := by
  decide

/-- A positive-length cycle of at most 32 accelerated steps starts below
`32768`.  In particular there is no division by the exponential gap in this
proof: the finite table cross-multiplies every inequality. -/
theorem shortCycle_start_lt_32768 {n k : ℕ}
    (hn : 0 < n) (hk0 : 0 < k) (hk : k ≤ 32)
    (hcycle : acceleratedOrbit n k = n) : n < 32768 := by
  let s := cycleOdds n k
  have hs : s ≤ k := cycleOdds_le n k
  have hgap : 3 ^ s < 2 ^ k := three_pow_lt_two_pow_of_nontrivial_cycle hn hk0 hcycle
  have htable := shortCycle_arithmetic_table
    ⟨k, by omega⟩ ⟨s, by omega⟩ hs hgap
  have hcorr := cycleCorrection_bound_actual n k
  have heq := cycle_eq_sub hcycle
  have hD : 0 < 2 ^ k - 3 ^ s := by omega
  dsimp only [s] at htable hcorr heq hgap hD ⊢
  have hmul : (2 ^ k - 3 ^ cycleOdds n k) * n <
      (2 ^ k - 3 ^ cycleOdds n k) * 32768 := by
    rw [heq]
    omega
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- On any positive-length positive cycle, the starting point is exactly the
correction divided by the positive exponential gap.  This is the rigorous
natural-number division form of `(2^K - 3^S) * n = C`; no truncated
subtraction is used before the strict gap has been established. -/
theorem cycle_start_eq_correction_div_gap {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcycle : acceleratedOrbit n k = n) :
    n = cycleCorrection n k / (2 ^ k - 3 ^ cycleOdds n k) := by
  have hgap : 3 ^ cycleOdds n k < 2 ^ k :=
    three_pow_lt_two_pow_of_nontrivial_cycle hn hk hcycle
  have hD : 0 < 2 ^ k - 3 ^ cycleOdds n k := by omega
  have heq := cycle_eq_sub hcycle
  calc
    n = (2 ^ k - 3 ^ cycleOdds n k) * n /
        (2 ^ k - 3 ^ cycleOdds n k) := (Nat.mul_div_right n hD).symm
    _ = cycleCorrection n k / (2 ^ k - 3 ^ cycleOdds n k) := by rw [heq]

/-- In particular, a closed orbit is bounded by the displayed correction
quotient.  Equality is available as `cycle_start_eq_correction_div_gap`. -/
theorem cycle_start_le_correction_div_gap {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcycle : acceleratedOrbit n k = n) :
    n ≤ cycleCorrection n k / (2 ^ k - 3 ^ cycleOdds n k) :=
  (cycle_start_eq_correction_div_gap hn hk hcycle).le


/-- Fused search for a return to `target` within the positive time bound
`fuel`.  Each orbit point is computed only once. -/
def shortCycleScan (target : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
      if acceleratedStep x = target then true
      else shortCycleScan target fuel (acceleratedStep x)

@[simp] theorem shortCycleScan_zero (target x : ℕ) :
    shortCycleScan target 0 x = false := rfl

theorem shortCycleScan_succ (target fuel x : ℕ) :
    shortCycleScan target (fuel + 1) x =
      if acceleratedStep x = target then true
      else shortCycleScan target fuel (acceleratedStep x) := rfl

/-- Iteration from the successor state, used by the fused scan induction. -/
theorem acceleratedOrbit_shift (x k : ℕ) :
    acceleratedOrbit x (k + 1) = acceleratedOrbit (acceleratedStep x) k := by
  exact Function.iterate_succ_apply acceleratedStep k x

/-- Soundness of a negative fused scan.  No truncation or bounded-search
assumption is hidden: a return at time `k` is impossible whenever `k ≤ fuel`. -/
theorem ne_orbit_of_shortCycleScan_eq_false {target fuel x : ℕ}
    (h : shortCycleScan target fuel x = false) :
    ∀ k : ℕ, 0 < k → k ≤ fuel → acceleratedOrbit x k ≠ target := by
  induction fuel generalizing x with
  | zero => intro k hk0 hk; omega
  | succ fuel ih =>
      intro k hk0 hk
      by_cases hfirst : acceleratedStep x = target
      · simp [shortCycleScan_succ, hfirst] at h
      · have htail : shortCycleScan target fuel (acceleratedStep x) = false := by
          simpa [shortCycleScan_succ, hfirst] using h
        cases k with
        | zero => omega
        | succ k =>
            rw [acceleratedOrbit_shift]
            cases k with
            | zero => simpa using hfirst
            | succ k =>
                exact ih htail (k + 1) (by omega) (by omega)

/-- Values below three are skipped; every other entry negates the fused scan. -/
def shortCycleEntry (n : ℕ) : Bool :=
  if 3 ≤ n then !shortCycleScan n 32 n else true

/-- A small contiguous certificate chunk. -/
def shortCycleChunk (start : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => shortCycleEntry start && shortCycleChunk (start + 1) count

@[simp] theorem shortCycleChunk_zero (start : ℕ) :
    shortCycleChunk start 0 = true := rfl

theorem shortCycleChunk_succ (start count : ℕ) :
    shortCycleChunk start (count + 1) =
      (shortCycleEntry start && shortCycleChunk (start + 1) count) := rfl

/-- Soundness of chunk membership. -/
theorem shortCycleEntry_eq_true_of_chunk {start count n : ℕ}
    (h : shortCycleChunk start count = true)
    (hl : start ≤ n) (hr : n < start + count) : shortCycleEntry n = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
      have hparts : shortCycleEntry start = true ∧
          shortCycleChunk (start + 1) count = true := by
        simpa [shortCycleChunk_succ] using h
      by_cases hns : n = start
      · simpa [hns] using hparts.1
      · exact ih hparts.2 (by omega) (by omega)

/-- A negative fused scan rules out every positive return time at most 32. -/
theorem no_shortCycle_of_scan {n k : ℕ}
    (h : shortCycleScan n 32 n = false) (hk0 : 0 < k) (hk : k ≤ 32)
    (hcycle : acceleratedOrbit n k = n) : False :=
  ne_orbit_of_shortCycleScan_eq_false h k hk0 hk hcycle

/-- Certificate for starts `0` through `255`. -/
theorem shortCycleChunk_000 : shortCycleChunk 0 256 = true := by
  decide

/-- Certificate for starts `256` through `511`. -/
theorem shortCycleChunk_001 : shortCycleChunk 256 256 = true := by
  decide

/-- Certificate for starts `512` through `767`. -/
theorem shortCycleChunk_002 : shortCycleChunk 512 256 = true := by
  decide

/-- Certificate for starts `768` through `1023`. -/
theorem shortCycleChunk_003 : shortCycleChunk 768 256 = true := by
  decide

/-- Certificate for starts `1024` through `1279`. -/
theorem shortCycleChunk_004 : shortCycleChunk 1024 256 = true := by
  decide

/-- Certificate for starts `1280` through `1535`. -/
theorem shortCycleChunk_005 : shortCycleChunk 1280 256 = true := by
  decide

/-- Certificate for starts `1536` through `1791`. -/
theorem shortCycleChunk_006 : shortCycleChunk 1536 256 = true := by
  decide

/-- Certificate for starts `1792` through `2047`. -/
theorem shortCycleChunk_007 : shortCycleChunk 1792 256 = true := by
  decide

/-- Certificate for starts `2048` through `2303`. -/
theorem shortCycleChunk_008 : shortCycleChunk 2048 256 = true := by
  decide

/-- Certificate for starts `2304` through `2559`. -/
theorem shortCycleChunk_009 : shortCycleChunk 2304 256 = true := by
  decide

/-- Certificate for starts `2560` through `2815`. -/
theorem shortCycleChunk_010 : shortCycleChunk 2560 256 = true := by
  decide

/-- Certificate for starts `2816` through `3071`. -/
theorem shortCycleChunk_011 : shortCycleChunk 2816 256 = true := by
  decide

/-- Certificate for starts `3072` through `3327`. -/
theorem shortCycleChunk_012 : shortCycleChunk 3072 256 = true := by
  decide

/-- Certificate for starts `3328` through `3583`. -/
theorem shortCycleChunk_013 : shortCycleChunk 3328 256 = true := by
  decide

/-- Certificate for starts `3584` through `3839`. -/
theorem shortCycleChunk_014 : shortCycleChunk 3584 256 = true := by
  decide

/-- Certificate for starts `3840` through `4095`. -/
theorem shortCycleChunk_015 : shortCycleChunk 3840 256 = true := by
  decide

/-- Certificate for starts `4096` through `4351`. -/
theorem shortCycleChunk_016 : shortCycleChunk 4096 256 = true := by
  decide

/-- Certificate for starts `4352` through `4607`. -/
theorem shortCycleChunk_017 : shortCycleChunk 4352 256 = true := by
  decide

/-- Certificate for starts `4608` through `4863`. -/
theorem shortCycleChunk_018 : shortCycleChunk 4608 256 = true := by
  decide

/-- Certificate for starts `4864` through `5119`. -/
theorem shortCycleChunk_019 : shortCycleChunk 4864 256 = true := by
  decide

/-- Certificate for starts `5120` through `5375`. -/
theorem shortCycleChunk_020 : shortCycleChunk 5120 256 = true := by
  decide

/-- Certificate for starts `5376` through `5631`. -/
theorem shortCycleChunk_021 : shortCycleChunk 5376 256 = true := by
  decide

/-- Certificate for starts `5632` through `5887`. -/
theorem shortCycleChunk_022 : shortCycleChunk 5632 256 = true := by
  decide

/-- Certificate for starts `5888` through `6143`. -/
theorem shortCycleChunk_023 : shortCycleChunk 5888 256 = true := by
  decide

/-- Certificate for starts `6144` through `6399`. -/
theorem shortCycleChunk_024 : shortCycleChunk 6144 256 = true := by
  decide

/-- Certificate for starts `6400` through `6655`. -/
theorem shortCycleChunk_025 : shortCycleChunk 6400 256 = true := by
  decide

/-- Certificate for starts `6656` through `6911`. -/
theorem shortCycleChunk_026 : shortCycleChunk 6656 256 = true := by
  decide

/-- Certificate for starts `6912` through `7167`. -/
theorem shortCycleChunk_027 : shortCycleChunk 6912 256 = true := by
  decide

/-- Certificate for starts `7168` through `7423`. -/
theorem shortCycleChunk_028 : shortCycleChunk 7168 256 = true := by
  decide

/-- Certificate for starts `7424` through `7679`. -/
theorem shortCycleChunk_029 : shortCycleChunk 7424 256 = true := by
  decide

/-- Certificate for starts `7680` through `7935`. -/
theorem shortCycleChunk_030 : shortCycleChunk 7680 256 = true := by
  decide

/-- Certificate for starts `7936` through `8191`. -/
theorem shortCycleChunk_031 : shortCycleChunk 7936 256 = true := by
  decide

/-- Certificate for starts `8192` through `8447`. -/
theorem shortCycleChunk_032 : shortCycleChunk 8192 256 = true := by
  decide

/-- Certificate for starts `8448` through `8703`. -/
theorem shortCycleChunk_033 : shortCycleChunk 8448 256 = true := by
  decide

/-- Certificate for starts `8704` through `8959`. -/
theorem shortCycleChunk_034 : shortCycleChunk 8704 256 = true := by
  decide

/-- Certificate for starts `8960` through `9215`. -/
theorem shortCycleChunk_035 : shortCycleChunk 8960 256 = true := by
  decide

/-- Certificate for starts `9216` through `9471`. -/
theorem shortCycleChunk_036 : shortCycleChunk 9216 256 = true := by
  decide

/-- Certificate for starts `9472` through `9727`. -/
theorem shortCycleChunk_037 : shortCycleChunk 9472 256 = true := by
  decide

/-- Certificate for starts `9728` through `9983`. -/
theorem shortCycleChunk_038 : shortCycleChunk 9728 256 = true := by
  decide

/-- Certificate for starts `9984` through `10239`. -/
theorem shortCycleChunk_039 : shortCycleChunk 9984 256 = true := by
  decide

/-- Certificate for starts `10240` through `10495`. -/
theorem shortCycleChunk_040 : shortCycleChunk 10240 256 = true := by
  decide

/-- Certificate for starts `10496` through `10751`. -/
theorem shortCycleChunk_041 : shortCycleChunk 10496 256 = true := by
  decide

/-- Certificate for starts `10752` through `11007`. -/
theorem shortCycleChunk_042 : shortCycleChunk 10752 256 = true := by
  decide

/-- Certificate for starts `11008` through `11263`. -/
theorem shortCycleChunk_043 : shortCycleChunk 11008 256 = true := by
  decide

/-- Certificate for starts `11264` through `11519`. -/
theorem shortCycleChunk_044 : shortCycleChunk 11264 256 = true := by
  decide

/-- Certificate for starts `11520` through `11775`. -/
theorem shortCycleChunk_045 : shortCycleChunk 11520 256 = true := by
  decide

/-- Certificate for starts `11776` through `12031`. -/
theorem shortCycleChunk_046 : shortCycleChunk 11776 256 = true := by
  decide

/-- Certificate for starts `12032` through `12287`. -/
theorem shortCycleChunk_047 : shortCycleChunk 12032 256 = true := by
  decide

/-- Certificate for starts `12288` through `12543`. -/
theorem shortCycleChunk_048 : shortCycleChunk 12288 256 = true := by
  decide

/-- Certificate for starts `12544` through `12799`. -/
theorem shortCycleChunk_049 : shortCycleChunk 12544 256 = true := by
  decide

/-- Certificate for starts `12800` through `13055`. -/
theorem shortCycleChunk_050 : shortCycleChunk 12800 256 = true := by
  decide

/-- Certificate for starts `13056` through `13311`. -/
theorem shortCycleChunk_051 : shortCycleChunk 13056 256 = true := by
  decide

/-- Certificate for starts `13312` through `13567`. -/
theorem shortCycleChunk_052 : shortCycleChunk 13312 256 = true := by
  decide

/-- Certificate for starts `13568` through `13823`. -/
theorem shortCycleChunk_053 : shortCycleChunk 13568 256 = true := by
  decide

/-- Certificate for starts `13824` through `14079`. -/
theorem shortCycleChunk_054 : shortCycleChunk 13824 256 = true := by
  decide

/-- Certificate for starts `14080` through `14335`. -/
theorem shortCycleChunk_055 : shortCycleChunk 14080 256 = true := by
  decide

/-- Certificate for starts `14336` through `14591`. -/
theorem shortCycleChunk_056 : shortCycleChunk 14336 256 = true := by
  decide

/-- Certificate for starts `14592` through `14847`. -/
theorem shortCycleChunk_057 : shortCycleChunk 14592 256 = true := by
  decide

/-- Certificate for starts `14848` through `15103`. -/
theorem shortCycleChunk_058 : shortCycleChunk 14848 256 = true := by
  decide

/-- Certificate for starts `15104` through `15359`. -/
theorem shortCycleChunk_059 : shortCycleChunk 15104 256 = true := by
  decide

/-- Certificate for starts `15360` through `15615`. -/
theorem shortCycleChunk_060 : shortCycleChunk 15360 256 = true := by
  decide

/-- Certificate for starts `15616` through `15871`. -/
theorem shortCycleChunk_061 : shortCycleChunk 15616 256 = true := by
  decide

/-- Certificate for starts `15872` through `16127`. -/
theorem shortCycleChunk_062 : shortCycleChunk 15872 256 = true := by
  decide

/-- Certificate for starts `16128` through `16383`. -/
theorem shortCycleChunk_063 : shortCycleChunk 16128 256 = true := by
  decide

/-- Certificate for starts `16384` through `16639`. -/
theorem shortCycleChunk_064 : shortCycleChunk 16384 256 = true := by
  decide

/-- Certificate for starts `16640` through `16895`. -/
theorem shortCycleChunk_065 : shortCycleChunk 16640 256 = true := by
  decide

/-- Certificate for starts `16896` through `17151`. -/
theorem shortCycleChunk_066 : shortCycleChunk 16896 256 = true := by
  decide

/-- Certificate for starts `17152` through `17407`. -/
theorem shortCycleChunk_067 : shortCycleChunk 17152 256 = true := by
  decide

/-- Certificate for starts `17408` through `17663`. -/
theorem shortCycleChunk_068 : shortCycleChunk 17408 256 = true := by
  decide

/-- Certificate for starts `17664` through `17919`. -/
theorem shortCycleChunk_069 : shortCycleChunk 17664 256 = true := by
  decide

/-- Certificate for starts `17920` through `18175`. -/
theorem shortCycleChunk_070 : shortCycleChunk 17920 256 = true := by
  decide

/-- Certificate for starts `18176` through `18431`. -/
theorem shortCycleChunk_071 : shortCycleChunk 18176 256 = true := by
  decide

/-- Certificate for starts `18432` through `18687`. -/
theorem shortCycleChunk_072 : shortCycleChunk 18432 256 = true := by
  decide

/-- Certificate for starts `18688` through `18943`. -/
theorem shortCycleChunk_073 : shortCycleChunk 18688 256 = true := by
  decide

/-- Certificate for starts `18944` through `19199`. -/
theorem shortCycleChunk_074 : shortCycleChunk 18944 256 = true := by
  decide

/-- Certificate for starts `19200` through `19455`. -/
theorem shortCycleChunk_075 : shortCycleChunk 19200 256 = true := by
  decide

/-- Certificate for starts `19456` through `19711`. -/
theorem shortCycleChunk_076 : shortCycleChunk 19456 256 = true := by
  decide

/-- Certificate for starts `19712` through `19967`. -/
theorem shortCycleChunk_077 : shortCycleChunk 19712 256 = true := by
  decide

/-- Certificate for starts `19968` through `20223`. -/
theorem shortCycleChunk_078 : shortCycleChunk 19968 256 = true := by
  decide

/-- Certificate for starts `20224` through `20479`. -/
theorem shortCycleChunk_079 : shortCycleChunk 20224 256 = true := by
  decide

/-- Certificate for starts `20480` through `20735`. -/
theorem shortCycleChunk_080 : shortCycleChunk 20480 256 = true := by
  decide

/-- Certificate for starts `20736` through `20991`. -/
theorem shortCycleChunk_081 : shortCycleChunk 20736 256 = true := by
  decide

/-- Certificate for starts `20992` through `21247`. -/
theorem shortCycleChunk_082 : shortCycleChunk 20992 256 = true := by
  decide

/-- Certificate for starts `21248` through `21503`. -/
theorem shortCycleChunk_083 : shortCycleChunk 21248 256 = true := by
  decide

/-- Certificate for starts `21504` through `21759`. -/
theorem shortCycleChunk_084 : shortCycleChunk 21504 256 = true := by
  decide

/-- Certificate for starts `21760` through `22015`. -/
theorem shortCycleChunk_085 : shortCycleChunk 21760 256 = true := by
  decide

/-- Certificate for starts `22016` through `22271`. -/
theorem shortCycleChunk_086 : shortCycleChunk 22016 256 = true := by
  decide

/-- Certificate for starts `22272` through `22527`. -/
theorem shortCycleChunk_087 : shortCycleChunk 22272 256 = true := by
  decide

/-- Certificate for starts `22528` through `22783`. -/
theorem shortCycleChunk_088 : shortCycleChunk 22528 256 = true := by
  decide

/-- Certificate for starts `22784` through `23039`. -/
theorem shortCycleChunk_089 : shortCycleChunk 22784 256 = true := by
  decide

/-- Certificate for starts `23040` through `23295`. -/
theorem shortCycleChunk_090 : shortCycleChunk 23040 256 = true := by
  decide

/-- Certificate for starts `23296` through `23551`. -/
theorem shortCycleChunk_091 : shortCycleChunk 23296 256 = true := by
  decide

/-- Certificate for starts `23552` through `23807`. -/
theorem shortCycleChunk_092 : shortCycleChunk 23552 256 = true := by
  decide

/-- Certificate for starts `23808` through `24063`. -/
theorem shortCycleChunk_093 : shortCycleChunk 23808 256 = true := by
  decide

/-- Certificate for starts `24064` through `24319`. -/
theorem shortCycleChunk_094 : shortCycleChunk 24064 256 = true := by
  decide

/-- Certificate for starts `24320` through `24575`. -/
theorem shortCycleChunk_095 : shortCycleChunk 24320 256 = true := by
  decide

/-- Certificate for starts `24576` through `24831`. -/
theorem shortCycleChunk_096 : shortCycleChunk 24576 256 = true := by
  decide

/-- Certificate for starts `24832` through `25087`. -/
theorem shortCycleChunk_097 : shortCycleChunk 24832 256 = true := by
  decide

/-- Certificate for starts `25088` through `25343`. -/
theorem shortCycleChunk_098 : shortCycleChunk 25088 256 = true := by
  decide

/-- Certificate for starts `25344` through `25599`. -/
theorem shortCycleChunk_099 : shortCycleChunk 25344 256 = true := by
  decide

/-- Certificate for starts `25600` through `25855`. -/
theorem shortCycleChunk_100 : shortCycleChunk 25600 256 = true := by
  decide

/-- Certificate for starts `25856` through `26111`. -/
theorem shortCycleChunk_101 : shortCycleChunk 25856 256 = true := by
  decide

/-- Certificate for starts `26112` through `26367`. -/
theorem shortCycleChunk_102 : shortCycleChunk 26112 256 = true := by
  decide

/-- Certificate for starts `26368` through `26623`. -/
theorem shortCycleChunk_103 : shortCycleChunk 26368 256 = true := by
  decide

/-- Certificate for starts `26624` through `26879`. -/
theorem shortCycleChunk_104 : shortCycleChunk 26624 256 = true := by
  decide

/-- Certificate for starts `26880` through `27135`. -/
theorem shortCycleChunk_105 : shortCycleChunk 26880 256 = true := by
  decide

/-- Certificate for starts `27136` through `27391`. -/
theorem shortCycleChunk_106 : shortCycleChunk 27136 256 = true := by
  decide

/-- Certificate for starts `27392` through `27647`. -/
theorem shortCycleChunk_107 : shortCycleChunk 27392 256 = true := by
  decide

/-- Certificate for starts `27648` through `27903`. -/
theorem shortCycleChunk_108 : shortCycleChunk 27648 256 = true := by
  decide

/-- Certificate for starts `27904` through `28159`. -/
theorem shortCycleChunk_109 : shortCycleChunk 27904 256 = true := by
  decide

/-- Certificate for starts `28160` through `28415`. -/
theorem shortCycleChunk_110 : shortCycleChunk 28160 256 = true := by
  decide

/-- Certificate for starts `28416` through `28671`. -/
theorem shortCycleChunk_111 : shortCycleChunk 28416 256 = true := by
  decide

/-- Certificate for starts `28672` through `28927`. -/
theorem shortCycleChunk_112 : shortCycleChunk 28672 256 = true := by
  decide

/-- Certificate for starts `28928` through `29183`. -/
theorem shortCycleChunk_113 : shortCycleChunk 28928 256 = true := by
  decide

/-- Certificate for starts `29184` through `29439`. -/
theorem shortCycleChunk_114 : shortCycleChunk 29184 256 = true := by
  decide

/-- Certificate for starts `29440` through `29695`. -/
theorem shortCycleChunk_115 : shortCycleChunk 29440 256 = true := by
  decide

/-- Certificate for starts `29696` through `29951`. -/
theorem shortCycleChunk_116 : shortCycleChunk 29696 256 = true := by
  decide

/-- Certificate for starts `29952` through `30207`. -/
theorem shortCycleChunk_117 : shortCycleChunk 29952 256 = true := by
  decide

/-- Certificate for starts `30208` through `30463`. -/
theorem shortCycleChunk_118 : shortCycleChunk 30208 256 = true := by
  decide

/-- Certificate for starts `30464` through `30719`. -/
theorem shortCycleChunk_119 : shortCycleChunk 30464 256 = true := by
  decide

/-- Certificate for starts `30720` through `30975`. -/
theorem shortCycleChunk_120 : shortCycleChunk 30720 256 = true := by
  decide

/-- Certificate for starts `30976` through `31231`. -/
theorem shortCycleChunk_121 : shortCycleChunk 30976 256 = true := by
  decide

/-- Certificate for starts `31232` through `31487`. -/
theorem shortCycleChunk_122 : shortCycleChunk 31232 256 = true := by
  decide

/-- Certificate for starts `31488` through `31743`. -/
theorem shortCycleChunk_123 : shortCycleChunk 31488 256 = true := by
  decide

/-- Certificate for starts `31744` through `31999`. -/
theorem shortCycleChunk_124 : shortCycleChunk 31744 256 = true := by
  decide

/-- Certificate for starts `32000` through `32255`. -/
theorem shortCycleChunk_125 : shortCycleChunk 32000 256 = true := by
  decide

/-- Certificate for starts `32256` through `32511`. -/
theorem shortCycleChunk_126 : shortCycleChunk 32256 256 = true := by
  decide

/-- Certificate for starts `32512` through `32767`. -/
theorem shortCycleChunk_127 : shortCycleChunk 32512 256 = true := by
  decide

/-- All 128 balanced chunks, dispatched without rerunning their computations. -/
theorem shortCycleChunk_all (i : Fin 128) :
    shortCycleChunk (i.val * 256) 256 = true := by
  fin_cases i
  · exact shortCycleChunk_000
  · exact shortCycleChunk_001
  · exact shortCycleChunk_002
  · exact shortCycleChunk_003
  · exact shortCycleChunk_004
  · exact shortCycleChunk_005
  · exact shortCycleChunk_006
  · exact shortCycleChunk_007
  · exact shortCycleChunk_008
  · exact shortCycleChunk_009
  · exact shortCycleChunk_010
  · exact shortCycleChunk_011
  · exact shortCycleChunk_012
  · exact shortCycleChunk_013
  · exact shortCycleChunk_014
  · exact shortCycleChunk_015
  · exact shortCycleChunk_016
  · exact shortCycleChunk_017
  · exact shortCycleChunk_018
  · exact shortCycleChunk_019
  · exact shortCycleChunk_020
  · exact shortCycleChunk_021
  · exact shortCycleChunk_022
  · exact shortCycleChunk_023
  · exact shortCycleChunk_024
  · exact shortCycleChunk_025
  · exact shortCycleChunk_026
  · exact shortCycleChunk_027
  · exact shortCycleChunk_028
  · exact shortCycleChunk_029
  · exact shortCycleChunk_030
  · exact shortCycleChunk_031
  · exact shortCycleChunk_032
  · exact shortCycleChunk_033
  · exact shortCycleChunk_034
  · exact shortCycleChunk_035
  · exact shortCycleChunk_036
  · exact shortCycleChunk_037
  · exact shortCycleChunk_038
  · exact shortCycleChunk_039
  · exact shortCycleChunk_040
  · exact shortCycleChunk_041
  · exact shortCycleChunk_042
  · exact shortCycleChunk_043
  · exact shortCycleChunk_044
  · exact shortCycleChunk_045
  · exact shortCycleChunk_046
  · exact shortCycleChunk_047
  · exact shortCycleChunk_048
  · exact shortCycleChunk_049
  · exact shortCycleChunk_050
  · exact shortCycleChunk_051
  · exact shortCycleChunk_052
  · exact shortCycleChunk_053
  · exact shortCycleChunk_054
  · exact shortCycleChunk_055
  · exact shortCycleChunk_056
  · exact shortCycleChunk_057
  · exact shortCycleChunk_058
  · exact shortCycleChunk_059
  · exact shortCycleChunk_060
  · exact shortCycleChunk_061
  · exact shortCycleChunk_062
  · exact shortCycleChunk_063
  · exact shortCycleChunk_064
  · exact shortCycleChunk_065
  · exact shortCycleChunk_066
  · exact shortCycleChunk_067
  · exact shortCycleChunk_068
  · exact shortCycleChunk_069
  · exact shortCycleChunk_070
  · exact shortCycleChunk_071
  · exact shortCycleChunk_072
  · exact shortCycleChunk_073
  · exact shortCycleChunk_074
  · exact shortCycleChunk_075
  · exact shortCycleChunk_076
  · exact shortCycleChunk_077
  · exact shortCycleChunk_078
  · exact shortCycleChunk_079
  · exact shortCycleChunk_080
  · exact shortCycleChunk_081
  · exact shortCycleChunk_082
  · exact shortCycleChunk_083
  · exact shortCycleChunk_084
  · exact shortCycleChunk_085
  · exact shortCycleChunk_086
  · exact shortCycleChunk_087
  · exact shortCycleChunk_088
  · exact shortCycleChunk_089
  · exact shortCycleChunk_090
  · exact shortCycleChunk_091
  · exact shortCycleChunk_092
  · exact shortCycleChunk_093
  · exact shortCycleChunk_094
  · exact shortCycleChunk_095
  · exact shortCycleChunk_096
  · exact shortCycleChunk_097
  · exact shortCycleChunk_098
  · exact shortCycleChunk_099
  · exact shortCycleChunk_100
  · exact shortCycleChunk_101
  · exact shortCycleChunk_102
  · exact shortCycleChunk_103
  · exact shortCycleChunk_104
  · exact shortCycleChunk_105
  · exact shortCycleChunk_106
  · exact shortCycleChunk_107
  · exact shortCycleChunk_108
  · exact shortCycleChunk_109
  · exact shortCycleChunk_110
  · exact shortCycleChunk_111
  · exact shortCycleChunk_112
  · exact shortCycleChunk_113
  · exact shortCycleChunk_114
  · exact shortCycleChunk_115
  · exact shortCycleChunk_116
  · exact shortCycleChunk_117
  · exact shortCycleChunk_118
  · exact shortCycleChunk_119
  · exact shortCycleChunk_120
  · exact shortCycleChunk_121
  · exact shortCycleChunk_122
  · exact shortCycleChunk_123
  · exact shortCycleChunk_124
  · exact shortCycleChunk_125
  · exact shortCycleChunk_126
  · exact shortCycleChunk_127

/-- Ordinary-kernel bounded certificate: no input in `[3, 32768)` returns to
itself at a positive time at most 32. -/
theorem no_shortCycle_bounded {n k : ℕ}
    (hn : 3 ≤ n) (hnb : n < 32768) (hk0 : 0 < k) (hk : k ≤ 32)
    (hcycle : acceleratedOrbit n k = n) : False := by
  let i : Fin 128 := ⟨n / 256, by
    apply Nat.div_lt_of_lt_mul
    omega⟩
  have hchunk := shortCycleChunk_all i
  have hmod := Nat.mod_add_div n 256
  have hmodlt := Nat.mod_lt n (by norm_num : 0 < 256)
  have hentry : shortCycleEntry n = true :=
    shortCycleEntry_eq_true_of_chunk hchunk (by dsimp [i]; omega) (by dsimp [i]; omega)
  have hscan : shortCycleScan n 32 n = false := by
    simpa [shortCycleEntry, hn] using hentry
  exact no_shortCycle_of_scan hscan hk0 hk hcycle

/-- Unconditional exclusion of every positive-length accelerated cycle of
length at most 32 based at `n ≥ 3`. -/
theorem no_acceleratedCycle_of_le_32 {n k : ℕ}
    (hn : 3 ≤ n) (hk0 : 0 < k) (hk : k ≤ 32)
    (hcycle : acceleratedOrbit n k = n) : False := by
  have hnb : n < 32768 := shortCycle_start_lt_32768 (by omega) hk0 hk hcycle
  exact no_shortCycle_bounded hn hnb hk0 hk hcycle

/-- Function form of short-cycle exclusion, including fixed points and every
small divisor period through a return at the supplied time `k`. -/
theorem acceleratedOrbit_ne_of_le_32 {n : ℕ} (hn : 3 ≤ n) :
    ∀ k : ℕ, 0 < k → k ≤ 32 → acceleratedOrbit n k ≠ n := by
  intro k hk0 hk hcycle
  exact no_acceleratedCycle_of_le_32 hn hk0 hk hcycle

end CollatzCycleExclusion

namespace CollatzCycleExclusion
theorem acceleratedOrbit_succ_shift (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

@[simp] theorem acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, hn]

@[simp] theorem acceleratedStep_of_odd {n : ℕ} (hn : ¬ Even n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  simp [acceleratedStep, hn]

end CollatzCycleExclusion

namespace CollatzCycleExclusion

/-- If `n + 1 = 2^r*m`, the first `r` steps are odd.  The clean invariant
is subtraction-free: after `r` steps, the orbit plus one is `3^r*m`. -/
theorem acceleratedOrbit_odd_run_add_one (r : ℕ) :
    ∀ n m : ℕ, n + 1 = 2 ^ r * m →
      acceleratedOrbit n r + 1 = 3 ^ r * m := by
  induction r with
  | zero =>
      intro n m hn
      simpa using hn
  | succ r ih =>
      intro n m hn
      have hpow : 2 ^ (r + 1) * m = 2 * (2 ^ r * m) := by
        simp only [pow_succ]
        ring
      have hnnot : ¬ Even n := by
        intro he
        have hmod : n % 2 = 0 := Nat.even_iff.mp he
        have hnext : (n + 1) % 2 = 0 := by
          rw [hn, hpow]
          simp
        omega
      have hnmod : n % 2 = 1 :=
        Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hnnot)
      have hstep : acceleratedStep n + 1 = 2 ^ r * (3 * m) := by
        rw [acceleratedStep_of_odd hnnot]
        calc
          (3 * n + 1) / 2 + 1 = 3 * (2 ^ r * m) := by omega
          _ = 2 ^ r * (3 * m) := by ring
      rw [acceleratedOrbit_succ_shift]
      rw [ih (acceleratedStep n) (3 * m) hstep]
      simp only [pow_succ]
      ring

end CollatzCycleExclusion

namespace CollatzCycleExclusion

/-- On a prefix certified to be even by a power-of-two divisibility
hypothesis, the exact scaled orbit is constant. -/
theorem two_pow_mul_acceleratedOrbit_even_run (a e : ℕ) (hdiv : 2 ^ e ∣ a) :
    ∀ j : ℕ, j ≤ e → 2 ^ j * acceleratedOrbit a j = a := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
      have hje : j ≤ e := by omega
      have hprev := ih hje
      have hnextdvd : 2 ^ (j + 1) ∣ a :=
        dvd_trans (pow_dvd_pow 2 hj) hdiv
      obtain ⟨c, hc⟩ := hnextdvd
      have hstate : acceleratedOrbit a j = 2 * c := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j)
        calc
          2 ^ j * acceleratedOrbit a j = a := hprev
          _ = 2 ^ (j + 1) * c := hc
          _ = 2 ^ j * (2 * c) := by
            simp only [pow_succ]
            ring
      have heven : Even (acceleratedOrbit a j) := by
        refine ⟨c, ?_⟩
        omega
      rw [acceleratedOrbit_succ, acceleratedStep_of_even heven, hstate]
      have hhalf : 2 * c / 2 = c := by omega
      rw [hhalf]
      exact hc.symm

/-- Exact value after an all-even prefix of length `e`. -/
theorem acceleratedOrbit_even_run (a e : ℕ) (hdiv : 2 ^ e ∣ a) :
    acceleratedOrbit a e = a / 2 ^ e := by
  have hscaled := two_pow_mul_acceleratedOrbit_even_run a e hdiv e le_rfl
  calc
    acceleratedOrbit a e = (2 ^ e * acceleratedOrbit a e) / 2 ^ e :=
      (Nat.mul_div_right (acceleratedOrbit a e) (Nat.two_pow_pos e)).symm
    _ = a / 2 ^ e := by rw [hscaled]

theorem acceleratedOrbit_add (n r e : ℕ) :
    acceleratedOrbit n (r + e) = acceleratedOrbit (acceleratedOrbit n r) e := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply acceleratedStep e r n

/-- Exact one-peak orbit formula.  The hypothesis `1 ≤ m` makes every
natural subtraction here non-truncating.  Neither `r ≥ 1` nor oddness of `m`
is needed for this value formula once the equation `n = 2^r*m - 1` is given. -/
theorem acceleratedOrbit_one_peak {n r m e : ℕ} (hm : 1 ≤ m)
    (hn : n = 2 ^ r * m - 1) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    acceleratedOrbit n (r + e) = (3 ^ r * m - 1) / 2 ^ e := by
  have hprod : 1 ≤ 2 ^ r * m := by
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hn1 : n + 1 = 2 ^ r * m := by
    have hsub := Nat.sub_add_cancel hprod
    omega
  have hpeak1 := acceleratedOrbit_odd_run_add_one r n m hn1
  have hpeak : acceleratedOrbit n r = 3 ^ r * m - 1 := by
    omega
  rw [acceleratedOrbit_add, hpeak]
  exact acceleratedOrbit_even_run (3 ^ r * m - 1) e hdiv

end CollatzCycleExclusion

namespace CollatzCycleExclusion

/-- Scaled form of the one-peak formula; unlike the division form, this is
particularly convenient for cycle arithmetic. -/
theorem two_pow_mul_acceleratedOrbit_one_peak {n r m e : ℕ} (hm : 1 ≤ m)
    (hn : n = 2 ^ r * m - 1) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    2 ^ e * acceleratedOrbit n (r + e) = 3 ^ r * m - 1 := by
  have hprod : 1 ≤ 2 ^ r * m := by
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hn1 : n + 1 = 2 ^ r * m := by
    have hsub := Nat.sub_add_cancel hprod
    omega
  have hpeak1 := acceleratedOrbit_odd_run_add_one r n m hn1
  have hpeak : acceleratedOrbit n r = 3 ^ r * m - 1 := by omega
  rw [acceleratedOrbit_add, hpeak]
  exact two_pow_mul_acceleratedOrbit_even_run (3 ^ r * m - 1) e hdiv e le_rfl

/-- The one-peak cycle equation in integers.  No natural subtraction occurs
in the Diophantine expression on the right. -/
theorem one_peak_cycle_diophantine_int {n r m e : ℕ} (hm : 1 ≤ m)
    (hn : n = 2 ^ r * m - 1) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    acceleratedOrbit n (r + e) = n ↔
      ((2 : ℤ) ^ (r + e) - 3 ^ r) * (m : ℤ) = (2 : ℤ) ^ e - 1 := by
  have hprod : 1 ≤ 2 ^ r * m := by
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hprod3 : 1 ≤ 3 ^ r * m := by
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hn1 : n + 1 = 2 ^ r * m := by
    have hsub := Nat.sub_add_cancel hprod
    omega
  have hnZ : (n : ℤ) + 1 = (2 : ℤ) ^ r * (m : ℤ) := by
    exact_mod_cast hn1
  have hscaled := two_pow_mul_acceleratedOrbit_one_peak hm hn hdiv
  constructor
  · intro hcycle
    have hnscaled : 2 ^ e * n = 3 ^ r * m - 1 := by
      simpa [hcycle] using hscaled
    have hcycleNat : 2 ^ e * n + 1 = 3 ^ r * m := by
      have hsub := Nat.sub_add_cancel hprod3
      omega
    have hcycleZ : (2 : ℤ) ^ e * (n : ℤ) + 1 = (3 : ℤ) ^ r * (m : ℤ) := by
      exact_mod_cast hcycleNat
    rw [pow_add]
    linear_combination hcycleZ - (2 : ℤ) ^ e * hnZ
  · intro heq
    have hcycleZ : (2 : ℤ) ^ e * (n : ℤ) + 1 = (3 : ℤ) ^ r * (m : ℤ) := by
      rw [pow_add] at heq
      linear_combination heq + (2 : ℤ) ^ e * hnZ
    have hcycleNat : 2 ^ e * n + 1 = 3 ^ r * m := by
      exact_mod_cast hcycleZ
    have hnscaled : 2 ^ e * n = 3 ^ r * m - 1 := by
      have hsub := Nat.sub_add_cancel hprod3
      omega
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e)
    rw [hscaled, hnscaled]

end CollatzCycleExclusion

namespace CollatzCycleExclusion

/-- Positivity of the coefficient follows from the integer Diophantine
equation, `m ≥ 1`, and `e ≥ 1`. -/
theorem three_pow_lt_two_pow_of_one_peak_diophantine_int {r m e : ℕ}
    (hm : 1 ≤ m) (he : 1 ≤ e)
    (heq : ((2 : ℤ) ^ (r + e) - 3 ^ r) * (m : ℤ) = (2 : ℤ) ^ e - 1) :
    3 ^ r < 2 ^ (r + e) := by
  have hp2 : 2 ≤ 2 ^ e := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  have hp2Z : (2 : ℤ) ≤ (2 : ℤ) ^ e := by exact_mod_cast hp2
  have hright : 0 < (2 : ℤ) ^ e - 1 := by linarith
  have hprod : 0 < ((2 : ℤ) ^ (r + e) - 3 ^ r) * (m : ℤ) := by
    rw [heq]
    exact hright
  have hcoef : 0 < (2 : ℤ) ^ (r + e) - 3 ^ r := by
    rcases mul_pos_iff.mp hprod with h | h
    · exact h.1
    · have hmnonneg : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      linarith
  have hgapZ : (3 : ℤ) ^ r < (2 : ℤ) ^ (r + e) := by linarith
  exact_mod_cast hgapZ

/-- Convert the natural-subtraction form to the subtraction-free integer
form.  The strict power inequality is exactly what licenses casting the
left-hand subtraction. -/
theorem one_peak_diophantine_int_of_nat {r m e : ℕ}
    (hgap : 3 ^ r < 2 ^ (r + e))
    (heq : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1) :
    ((2 : ℤ) ^ (r + e) - 3 ^ r) * (m : ℤ) = (2 : ℤ) ^ e - 1 := by
  have hp2 : 1 ≤ 2 ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hcast := congrArg (fun x : ℕ => (x : ℤ)) heq
  simp only [Nat.cast_mul, Nat.cast_sub hgap.le, Nat.cast_sub hp2,
    Nat.cast_pow, Nat.cast_ofNat] at hcast
  exact hcast

/-- Natural-subtraction version of the one-peak cycle equivalence.  The strict
power inequality is retained explicitly on the right-hand side. -/
theorem one_peak_cycle_diophantine {n r m e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hn : n = 2 ^ r * m - 1) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    acceleratedOrbit n (r + e) = n ↔
      (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1 ∧ 3 ^ r < 2 ^ (r + e) := by
  constructor
  · intro hcycle
    have heq := (one_peak_cycle_diophantine_int hm hn hdiv).mp hcycle
    have hgap := three_pow_lt_two_pow_of_one_peak_diophantine_int hm he heq
    refine ⟨?_, hgap⟩
    apply Int.ofNat.inj
    have hp2 : 1 ≤ 2 ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    change (((2 ^ (r + e) - 3 ^ r) * m : ℕ) : ℤ) = ((2 ^ e - 1 : ℕ) : ℤ)
    simp only [Nat.cast_mul, Nat.cast_sub hgap.le, Nat.cast_sub hp2,
      Nat.cast_pow, Nat.cast_ofNat]
    exact heq
  · rintro ⟨heq, hgap⟩
    exact (one_peak_cycle_diophantine_int hm hn hdiv).mpr
      (one_peak_diophantine_int_of_nat hgap heq)

/-- The Diophantine equation itself supplies the even-tail divisibility.
This is why it is redundant in the reverse (cycle-construction) direction. -/
theorem two_pow_dvd_three_pow_mul_sub_one_of_one_peak_diophantine_int
    {n r m e : ℕ} (hm : 1 ≤ m) (hn : n = 2 ^ r * m - 1)
    (heq : ((2 : ℤ) ^ (r + e) - 3 ^ r) * (m : ℤ) = (2 : ℤ) ^ e - 1) :
    2 ^ e ∣ 3 ^ r * m - 1 := by
  have hprod : 1 ≤ 2 ^ r * m := by
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hprod3 : 1 ≤ 3 ^ r * m := by
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hn1 : n + 1 = 2 ^ r * m := by
    have hsub := Nat.sub_add_cancel hprod
    omega
  have hnZ : (n : ℤ) + 1 = (2 : ℤ) ^ r * (m : ℤ) := by
    exact_mod_cast hn1
  have hcycleZ : (2 : ℤ) ^ e * (n : ℤ) + 1 = (3 : ℤ) ^ r * (m : ℤ) := by
    rw [pow_add] at heq
    linear_combination heq + (2 : ℤ) ^ e * hnZ
  have hcycleNat : 2 ^ e * n + 1 = 3 ^ r * m := by
    exact_mod_cast hcycleZ
  refine ⟨n, ?_⟩
  have hsub := Nat.sub_add_cancel hprod3
  omega

/-- Construct the one-peak cycle directly from the integer equation; no
separate divisibility hypothesis is needed. -/
theorem acceleratedOrbit_one_peak_eq_of_diophantine_int {n r m e : ℕ}
    (hm : 1 ≤ m) (hn : n = 2 ^ r * m - 1)
    (heq : ((2 : ℤ) ^ (r + e) - 3 ^ r) * (m : ℤ) = (2 : ℤ) ^ e - 1) :
    acceleratedOrbit n (r + e) = n := by
  have hdiv := two_pow_dvd_three_pow_mul_sub_one_of_one_peak_diophantine_int hm hn heq
  exact (one_peak_cycle_diophantine_int hm hn hdiv).mpr heq

/-- Natural-equation version of the divisibility-free converse. -/
theorem acceleratedOrbit_one_peak_eq_of_diophantine {n r m e : ℕ}
    (hm : 1 ≤ m) (hn : n = 2 ^ r * m - 1)
    (hgap : 3 ^ r < 2 ^ (r + e))
    (heq : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1) :
    acceleratedOrbit n (r + e) = n := by
  apply acceleratedOrbit_one_peak_eq_of_diophantine_int hm hn
  exact one_peak_diophantine_int_of_nat hgap heq

end CollatzCycleExclusion

namespace CollatzCycleExclusion

/-- Intermediate subtraction-free invariant along the initial odd run. -/
theorem acceleratedOrbit_odd_run_add_one_of_le {n r m j : ℕ} (hj : j ≤ r)
    (hn : n + 1 = 2 ^ r * m) :
    acceleratedOrbit n j + 1 = 3 ^ j * 2 ^ (r - j) * m := by
  have hpow : 2 ^ j * 2 ^ (r - j) = 2 ^ r := by
    rw [← pow_add]
    congr 1
    omega
  have hdecomp : n + 1 = 2 ^ j * (2 ^ (r - j) * m) := by
    calc
      n + 1 = 2 ^ r * m := hn
      _ = (2 ^ j * 2 ^ (r - j)) * m := by rw [hpow]
      _ = 2 ^ j * (2 ^ (r - j) * m) := by ring
  simpa [mul_assoc] using
    acceleratedOrbit_odd_run_add_one j n (2 ^ (r - j) * m) hdecomp

/-- The first `r` states really are odd, not merely algebraically treated as
odd. -/
theorem odd_acceleratedOrbit_of_lt_of_odd_run {n r m j : ℕ} (hj : j < r)
    (hn : n + 1 = 2 ^ r * m) : Odd (acceleratedOrbit n j) := by
  have hval := acceleratedOrbit_odd_run_add_one_of_le (Nat.le_of_lt hj) hn
  have hnext : Even (acceleratedOrbit n j + 1) := by
    rw [hval]
    obtain ⟨c, hc⟩ := dvd_pow_self 2 (show r - j ≠ 0 by omega)
    refine ⟨3 ^ j * c * m, ?_⟩
    rw [hc]
    ring
  have hmod := Nat.even_iff.mp hnext
  rw [Nat.odd_iff]
  omega

/-- Before the certified even run has ended, every state is even. -/
theorem even_acceleratedOrbit_of_lt_of_two_pow_dvd {a e j : ℕ}
    (hdiv : 2 ^ e ∣ a) (hj : j < e) : Even (acceleratedOrbit a j) := by
  have hscaled := two_pow_mul_acceleratedOrbit_even_run a e hdiv j (by omega)
  have hnextdvd : 2 ^ (j + 1) ∣ a :=
    dvd_trans (pow_dvd_pow 2 (by omega)) hdiv
  obtain ⟨c, hc⟩ := hnextdvd
  have hstate : acceleratedOrbit a j = 2 * c := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j)
    calc
      2 ^ j * acceleratedOrbit a j = a := hscaled
      _ = 2 ^ (j + 1) * c := hc
      _ = 2 ^ j * (2 * c) := by
        simp only [pow_succ]
        ring
  exact ⟨c, by omega⟩

/-- Evenness along the tail of a one-peak prefix. -/
theorem even_acceleratedOrbit_one_peak_tail {n r m e j : ℕ} (hm : 1 ≤ m)
    (hn : n = 2 ^ r * m - 1) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) (hj : j < e) :
    Even (acceleratedOrbit n (r + j)) := by
  have hprod : 1 ≤ 2 ^ r * m := by
    exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
  have hn1 : n + 1 = 2 ^ r * m := by
    have hsub := Nat.sub_add_cancel hprod
    omega
  have hpeak1 := acceleratedOrbit_odd_run_add_one r n m hn1
  have hpeak : acceleratedOrbit n r = 3 ^ r * m - 1 := by omega
  rw [acceleratedOrbit_add, hpeak]
  exact even_acceleratedOrbit_of_lt_of_two_pow_dvd hdiv hj

/-- With the strict power inequality supplied separately, the cycle return is
exactly the natural Diophantine equation. -/
theorem one_peak_cycle_diophantine_of_gap {n r m e : ℕ} (hm : 1 ≤ m)
    (hn : n = 2 ^ r * m - 1) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1)
    (hgap : 3 ^ r < 2 ^ (r + e)) :
    acceleratedOrbit n (r + e) = n ↔
      (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1 := by
  constructor
  · intro hcycle
    have heq := (one_peak_cycle_diophantine_int hm hn hdiv).mp hcycle
    apply Int.ofNat.inj
    have hp2 : 1 ≤ 2 ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    change (((2 ^ (r + e) - 3 ^ r) * m : ℕ) : ℤ) = ((2 ^ e - 1 : ℕ) : ℤ)
    simp only [Nat.cast_mul, Nat.cast_sub hgap.le, Nat.cast_sub hp2,
      Nat.cast_pow, Nat.cast_ofNat]
    exact heq
  · intro heq
    exact acceleratedOrbit_one_peak_eq_of_diophantine hm hn hgap heq

/-- The trivial one-peak cycle `1 ↦ 2 ↦ 1`, with `r=e=m=1`. -/
theorem one_peak_cycle_one : acceleratedOrbit 1 (1 + 1) = 1 := by
  apply acceleratedOrbit_one_peak_eq_of_diophantine (n := 1) (r := 1)
    (m := 1) (e := 1) (by norm_num) (by norm_num) (by norm_num)
  norm_num

/-- The return `1` at time four is not a one-peak return with three even
steps: its proposed Diophantine equation is false. -/
theorem one_peak_return_without_even_tail_counterexample :
    acceleratedOrbit 1 (1 + 3) = 1 ∧ ¬ (2 ^ 3 ∣ 3 ^ 1 * 1 - 1) ∧
      (2 ^ (1 + 3) - 3 ^ 1) * 1 ≠ 2 ^ 3 - 1 := by
  norm_num [acceleratedOrbit, acceleratedStep, Function.iterate_succ_apply']

end CollatzCycleExclusion

namespace CollatzCycleExclusion

/-- The even-run length forced by the archimedean window for `3 ^ r`.
For positive `3 ^ r`, `Nat.size (3 ^ r)` is one plus its binary logarithm. -/
def onePeakEvenSteps (r : ℕ) : ℕ := Nat.size (3 ^ r) - r

/-- The positive-gap form is phrased without truncated subtraction on the left.
It is equivalent to `2 ^ e - 1 < 2 ^ (r + e) - 3 ^ r`. -/
def OnePeakGap (r e : ℕ) : Prop := 2 ^ e ≤ 2 ^ (r + e) - 3 ^ r

/-- Positivity of the denominator follows from the Diophantine equation itself. -/
theorem three_pow_lt_two_pow_of_onePeak_equation {r e m : ℕ}
    (he : 1 ≤ e)
    (h : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1) :
    3 ^ r < 2 ^ (r + e) := by
  have hp : 2 ≤ 2 ^ e := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hd : 0 < 2 ^ (r + e) - 3 ^ r := by
    by_contra hn
    have hz : 2 ^ (r + e) - 3 ^ r = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, zero_mul] at h
    omega
  exact Nat.sub_pos_iff_lt.mp hd

/-- The equation forces the denominator to be at most `2 ^ e - 1`. -/
theorem onePeak_denominator_le {r e m : ℕ}
    (hm : 1 ≤ m)
    (h : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1) :
    2 ^ (r + e) - 3 ^ r ≤ 2 ^ e - 1 := by
  calc
    2 ^ (r + e) - 3 ^ r = (2 ^ (r + e) - 3 ^ r) * 1 := by omega
    _ ≤ (2 ^ (r + e) - 3 ^ r) * m := Nat.mul_le_mul_left _ hm
    _ = 2 ^ e - 1 := h

/-- The equation gives both sides of the exact archimedean window.
In particular, no divisibility hypothesis is needed for these inequalities. -/
theorem onePeak_archimedean_window {r e m : ℕ}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : 1 ≤ m)
    (h : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1) :
    2 ^ (r + e - 1) < 3 ^ r ∧ 3 ^ r < 2 ^ (r + e) := by
  have hlt := three_pow_lt_two_pow_of_onePeak_equation he h
  have hd := onePeak_denominator_le hm h
  have hp : 0 < 2 ^ e := pow_pos (by decide) e
  have hadd : (2 ^ (r + e) - 3 ^ r) + 3 ^ r = 2 ^ (r + e) :=
    Nat.sub_add_cancel (Nat.le_of_lt hlt)
  have hhalf : 2 ^ (r + e - 1) + 2 ^ (r + e - 1) = 2 ^ (r + e) := by
    rw [← mul_two, ← pow_succ]
    congr 1
    omega
  have hehalf : 2 ^ e ≤ 2 ^ (r + e - 1) := by
    apply Nat.pow_le_pow_right (by decide)
    omega
  refine ⟨?_, hlt⟩
  omega

/-- The exponent in the archimedean window is unique. -/
theorem onePeak_evenSteps_unique {r e f : ℕ}
    (he : 1 ≤ e) (hf : 1 ≤ f)
    (hel : 2 ^ (r + e - 1) < 3 ^ r) (heu : 3 ^ r < 2 ^ (r + e))
    (hfl : 2 ^ (r + f - 1) < 3 ^ r) (hfu : 3 ^ r < 2 ^ (r + f)) :
    e = f := by
  have key : ∀ a b : ℕ, a < b → 1 ≤ a → 1 ≤ b →
      2 ^ (r + a - 1) < 3 ^ r → 3 ^ r < 2 ^ (r + a) →
      2 ^ (r + b - 1) < 3 ^ r → 3 ^ r < 2 ^ (r + b) → False := by
    intro a b hab ha hb hal hau hbl hbu
    have hexp : r + a ≤ r + b - 1 := by omega
    have hp : 2 ^ (r + a) ≤ 2 ^ (r + b - 1) :=
      Nat.pow_le_pow_right (by decide) hexp
    omega
  rcases lt_trichotomy e f with hef | hef | hef
  · exact False.elim (key e f hef he hf hel heu hfl hfu)
  · exact hef
  · exact False.elim (key f e hef hf he hfl hfu hel heu)

/-- The forced even-run length is computable by `Nat.size`. -/
theorem onePeak_evenSteps_eq {r e m : ℕ}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : 1 ≤ m)
    (h : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1) :
    e = onePeakEvenSteps r := by
  obtain ⟨hl, hu⟩ := onePeak_archimedean_window hr he hm h
  have hle : Nat.size (3 ^ r) ≤ r + e := Nat.size_le.mpr hu
  have hgt : r + e - 1 < Nat.size (3 ^ r) :=
    Nat.lt_size.mpr (Nat.le_of_lt hl)
  unfold onePeakEvenSteps
  omega

/-- A positive gap is incompatible with the one-peak Diophantine equation. -/
theorem no_onePeak_equation_of_gap {r e m : ℕ}
    (hm : 1 ≤ m)
    (h : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1)
    (hgap : OnePeakGap r e) : False := by
  have hd := onePeak_denominator_le hm h
  have hp : 0 < 2 ^ e := pow_pos (by decide) e
  unfold OnePeakGap at hgap
  omega

/-- For `r = 1`, the only positive solution is `e = m = 1`.
This corresponds to `n = 2 ^ r * m - 1 = 1`, not to a cycle at `n ≥ 3`. -/
theorem onePeak_r_one_unique {e m : ℕ}
    (he : 1 ≤ e) (hm : 1 ≤ m)
    (h : (2 ^ (1 + e) - 3 ^ 1) * m = 2 ^ e - 1) :
    e = 1 ∧ m = 1 := by
  have hd := onePeak_denominator_le hm h
  have hp : 0 < 2 ^ e := pow_pos (by decide) e
  have hpow : 2 ^ (1 + e) = 2 * 2 ^ e := by rw [pow_add]; norm_num
  norm_num at h
  have he_le : e ≤ 1 := by
    by_contra hn
    have he2 : 2 ≤ e := by omega
    have hp2 : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
    norm_num at hp2
    omega
  have heq : e = 1 := by omega
  subst e
  norm_num at h
  exact ⟨rfl, h⟩

/-- The gap is exactly the strict inequality with truncated natural subtraction. -/
theorem onePeakGap_iff (r e : ℕ) :
    OnePeakGap r e ↔ 2 ^ e - 1 < 2 ^ (r + e) - 3 ^ r := by
  have hp : 0 < 2 ^ e := pow_pos (by decide) e
  unfold OnePeakGap
  omega

/-- Ordinary-kernel certificate for the positive gap and non-divisibility through
`r = 64`. Each branch after `interval_cases` is a small closed natural-number
computation using only the ordinary kernel; there is no unbounded enumeration. -/
theorem onePeak_certificate_two_to_64 (r : ℕ) (hr2 : 2 ≤ r) (hr64 : r ≤ 64) :
    OnePeakGap r (onePeakEvenSteps r) ∧
      ¬(2 ^ (r + onePeakEvenSteps r) - 3 ^ r) ∣ 2 ^ onePeakEvenSteps r - 1 := by
  unfold OnePeakGap onePeakEvenSteps
  interval_cases r <;> decide

/-- The positive-gap half of the finite certificate. -/
theorem onePeak_gap_two_to_64 (r : ℕ) (hr2 : 2 ≤ r) (hr64 : r ≤ 64) :
    OnePeakGap r (onePeakEvenSteps r) :=
  (onePeak_certificate_two_to_64 r hr2 hr64).1

/-- The non-divisibility half of the finite certificate. -/
theorem onePeak_nondivisibility_two_to_64 (r : ℕ) (hr2 : 2 ≤ r) (hr64 : r ≤ 64) :
    ¬(2 ^ (r + onePeakEvenSteps r) - 3 ^ r) ∣ 2 ^ onePeakEvenSteps r - 1 :=
  (onePeak_certificate_two_to_64 r hr2 hr64).2

/-- Unconditional parameter exclusion for all one-peak equations with `r ≤ 64`.
The only possible parameter triple is the trivial `(1, 1, 1)`. -/
theorem onePeak_parameters_trivial_of_r_le_64 {r e m : ℕ}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : 1 ≤ m) (hr64 : r ≤ 64)
    (h : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1) :
    r = 1 ∧ e = 1 ∧ m = 1 := by
  by_cases hr1 : r = 1
  · subst r
    obtain ⟨he1, hm1⟩ := onePeak_r_one_unique he hm h
    exact ⟨rfl, he1, hm1⟩
  · have hr2 : 2 ≤ r := by omega
    have heq := onePeak_evenSteps_eq hr he hm h
    have hgap := onePeak_gap_two_to_64 r hr2 hr64
    rw [← heq] at hgap
    exact False.elim (no_onePeak_equation_of_gap hm h hgap)

/-- Bounded unconditional exclusion stated at the level of `n = 2 ^ r * m - 1`.
No positivity, divisibility, or convergence assumption is left as a residual cycle
hypothesis; `n ≥ 3` directly contradicts the unique trivial parameter triple. -/
theorem no_nontrivial_onePeak_parameters_of_r_le_64 {n r e m : ℕ}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : 1 ≤ m) (hr64 : r ≤ 64)
    (hn : n = 2 ^ r * m - 1) (hn3 : 3 ≤ n)
    (h : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1) : False := by
  obtain ⟨hr1, he1, hm1⟩ := onePeak_parameters_trivial_of_r_le_64 hr he hm hr64 h
  rw [hr1, hm1] at hn
  norm_num at hn
  omega

/-- General structural reduction, deliberately separated from the finite certificate.
A proof of the gap for every `r ≥ 2` would give the all-`r` conclusion, but no such
unproved gap is asserted here. -/
theorem onePeak_parameters_trivial_of_forall_gap {r e m : ℕ}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : 1 ≤ m)
    (hgap : ∀ q : ℕ, 2 ≤ q → OnePeakGap q (onePeakEvenSteps q))
    (h : (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1) :
    r = 1 ∧ e = 1 ∧ m = 1 := by
  by_cases hr1 : r = 1
  · subst r
    obtain ⟨he1, hm1⟩ := onePeak_r_one_unique he hm h
    exact ⟨rfl, he1, hm1⟩
  · have hr2 : 2 ≤ r := by omega
    have heq := onePeak_evenSteps_eq hr he hm h
    have hg := hgap r hr2
    rw [← heq] at hg
    exact False.elim (no_onePeak_equation_of_gap hm h hg)

end CollatzCycleExclusion

namespace CollatzCycleExclusion

/-- Direct A/B interface: no nontrivial one-peak return with odd-run length at
most 64. The even-tail divisibility is exactly the hypothesis of A's orbit
formula; all remaining hypotheses are explicit. -/
theorem no_nontrivial_one_peak_cycle_of_r_le_64 {n r e m : ℕ}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : 1 ≤ m) (hr64 : r ≤ 64)
    (hn : n = 2 ^ r * m - 1) (hn3 : 3 ≤ n)
    (hdiv : 2 ^ e ∣ 3 ^ r * m - 1)
    (hcycle : acceleratedOrbit n (r + e) = n) : False := by
  have hdioph := (one_peak_cycle_diophantine hm he hn hdiv).mp hcycle
  exact no_nontrivial_onePeak_parameters_of_r_le_64
    hr he hm hr64 hn hn3 hdioph.1

end CollatzCycleExclusion

namespace CollatzCycleExclusion
/-- Fused linear-time search for the first strict descent below the initial value.
The explicit `current` argument avoids recomputing the orbit at every candidate time. -/
def descentSearch (n current elapsed : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
      let next := acceleratedStep current
      if next < n then some (elapsed + 1) else descentSearch n next (elapsed + 1) fuel

/-- Search from time zero with the supplied fuel. -/
def firstDescent (n fuel : ℕ) : Option ℕ := descentSearch n n 0 fuel

/-- Soundness and firstness of the fused search. -/
theorem descentSearch_some {n current elapsed fuel k : ℕ}
    (hc : current = acceleratedOrbit n elapsed)
    (h : descentSearch n current elapsed fuel = some k) :
    elapsed < k ∧ k ≤ elapsed + fuel ∧ acceleratedOrbit n k < n ∧
      ∀ j, elapsed < j → j < k → ¬ acceleratedOrbit n j < n := by
  induction fuel generalizing current elapsed with
  | zero => simp [descentSearch] at h
  | succ fuel ih =>
      rw [descentSearch] at h
      by_cases hd : acceleratedStep current < n
      · simp [hd] at h
        subst k
        have hnext : acceleratedOrbit n (elapsed + 1) = acceleratedStep current := by
          rw [acceleratedOrbit_succ, ← hc]
        exact ⟨by omega, by omega, by simpa [hnext] using hd, by omega⟩
      · have hrec : descentSearch n (acceleratedStep current) (elapsed + 1) fuel = some k := by
          simpa [hd] using h
        have hc' : acceleratedStep current = acceleratedOrbit n (elapsed + 1) := by
          rw [acceleratedOrbit_succ, ← hc]
        obtain ⟨hlo, hhi, hk, hfirst⟩ := ih hc' hrec
        refine ⟨by omega, by omega, hk, ?_⟩
        intro j hj hjk
        by_cases hje : j = elapsed + 1
        · subst j
          simpa [← hc'] using hd
        · exact hfirst j (by omega) hjk

theorem firstDescent_some {n fuel k : ℕ} (h : firstDescent n fuel = some k) :
    1 ≤ k ∧ k ≤ fuel ∧ acceleratedOrbit n k < n ∧
      ∀ j, 1 ≤ j → j < k → ¬ acceleratedOrbit n j < n := by
  obtain ⟨hlo, hhi, hk, hfirst⟩ :=
    descentSearch_some (n := n) (current := n) (elapsed := 0) (fuel := fuel) (k := k)
      (by simp) (by simpa [firstDescent] using h)
  exact ⟨by omega, by omega, hk, fun j hj ↦ hfirst j (by omega)⟩

/-- A chunk certificate checks each input with its own `15 * Nat.size` bound. -/
def descentChunkCertified (start len : ℕ) : Bool :=
  (List.range len).all fun i ↦
    (firstDescent (start + i) (15 * Nat.size (start + i))).isSome

/-- The proposition certified by a Boolean interval check. -/
def DescentCertified (start len : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → n < start + len →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 * Nat.size n ∧ acceleratedOrbit n k < n

theorem descentChunkCertified_sound {start len : ℕ}
    (h : descentChunkCertified start len = true) : DescentCertified start len := by
  intro n hlo hhi
  have hmem : n - start ∈ List.range len := List.mem_range.mpr (by omega)
  have hi := List.all_eq_true.mp h (n - start) hmem
  have hn : start + (n - start) = n := by omega
  rw [hn] at hi
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨hk1, hkbound, hkn, _⟩ := firstDescent_some hk
  exact ⟨k, hk1, hkbound, hkn⟩

theorem descentCertified_union {start left right : ℕ}
    (hl : DescentCertified start left)
    (hr : DescentCertified (start + left) right) :
    DescentCertified start (left + right) := by
  intro n hlo hhi
  by_cases hn : n < start + left
  · exact hl n hlo hn
  · exact hr n (by omega) (by omega)

/-- The sharp first descent at `27`: `59 < 70 < 75 = 15 * Nat.size 27`. -/
theorem firstDescent_27 : firstDescent 27 75 = some 59 := by decide

theorem descent_27 :
    acceleratedOrbit 27 59 = 23 ∧ 59 < 70 ∧ 70 < 15 * Nat.size 27 := by
  decide

/-- [P] Ordinary-kernel certificate for `3 ≤ n < 259`. -/
theorem descent_chunk_000 : descentChunkCertified 3 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `259 ≤ n < 515`. -/
theorem descent_chunk_001 : descentChunkCertified 259 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `515 ≤ n < 771`. -/
theorem descent_chunk_002 : descentChunkCertified 515 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `771 ≤ n < 1027`. -/
theorem descent_chunk_003 : descentChunkCertified 771 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `1027 ≤ n < 1283`. -/
theorem descent_chunk_004 : descentChunkCertified 1027 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `1283 ≤ n < 1539`. -/
theorem descent_chunk_005 : descentChunkCertified 1283 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `1539 ≤ n < 1795`. -/
theorem descent_chunk_006 : descentChunkCertified 1539 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `1795 ≤ n < 2051`. -/
theorem descent_chunk_007 : descentChunkCertified 1795 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `2051 ≤ n < 2307`. -/
theorem descent_chunk_008 : descentChunkCertified 2051 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `2307 ≤ n < 2563`. -/
theorem descent_chunk_009 : descentChunkCertified 2307 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `2563 ≤ n < 2819`. -/
theorem descent_chunk_010 : descentChunkCertified 2563 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `2819 ≤ n < 3075`. -/
theorem descent_chunk_011 : descentChunkCertified 2819 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `3075 ≤ n < 3331`. -/
theorem descent_chunk_012 : descentChunkCertified 3075 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `3331 ≤ n < 3587`. -/
theorem descent_chunk_013 : descentChunkCertified 3331 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `3587 ≤ n < 3843`. -/
theorem descent_chunk_014 : descentChunkCertified 3587 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `3843 ≤ n < 4099`. -/
theorem descent_chunk_015 : descentChunkCertified 3843 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `4099 ≤ n < 4355`. -/
theorem descent_chunk_016 : descentChunkCertified 4099 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `4355 ≤ n < 4611`. -/
theorem descent_chunk_017 : descentChunkCertified 4355 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `4611 ≤ n < 4867`. -/
theorem descent_chunk_018 : descentChunkCertified 4611 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `4867 ≤ n < 5123`. -/
theorem descent_chunk_019 : descentChunkCertified 4867 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `5123 ≤ n < 5379`. -/
theorem descent_chunk_020 : descentChunkCertified 5123 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `5379 ≤ n < 5635`. -/
theorem descent_chunk_021 : descentChunkCertified 5379 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `5635 ≤ n < 5891`. -/
theorem descent_chunk_022 : descentChunkCertified 5635 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `5891 ≤ n < 6147`. -/
theorem descent_chunk_023 : descentChunkCertified 5891 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `6147 ≤ n < 6403`. -/
theorem descent_chunk_024 : descentChunkCertified 6147 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `6403 ≤ n < 6659`. -/
theorem descent_chunk_025 : descentChunkCertified 6403 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `6659 ≤ n < 6915`. -/
theorem descent_chunk_026 : descentChunkCertified 6659 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `6915 ≤ n < 7171`. -/
theorem descent_chunk_027 : descentChunkCertified 6915 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `7171 ≤ n < 7427`. -/
theorem descent_chunk_028 : descentChunkCertified 7171 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `7427 ≤ n < 7683`. -/
theorem descent_chunk_029 : descentChunkCertified 7427 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `7683 ≤ n < 7939`. -/
theorem descent_chunk_030 : descentChunkCertified 7683 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `7939 ≤ n < 8195`. -/
theorem descent_chunk_031 : descentChunkCertified 7939 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `8195 ≤ n < 8451`. -/
theorem descent_chunk_032 : descentChunkCertified 8195 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `8451 ≤ n < 8707`. -/
theorem descent_chunk_033 : descentChunkCertified 8451 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `8707 ≤ n < 8963`. -/
theorem descent_chunk_034 : descentChunkCertified 8707 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `8963 ≤ n < 9219`. -/
theorem descent_chunk_035 : descentChunkCertified 8963 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `9219 ≤ n < 9475`. -/
theorem descent_chunk_036 : descentChunkCertified 9219 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `9475 ≤ n < 9731`. -/
theorem descent_chunk_037 : descentChunkCertified 9475 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `9731 ≤ n < 9987`. -/
theorem descent_chunk_038 : descentChunkCertified 9731 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `9987 ≤ n < 10243`. -/
theorem descent_chunk_039 : descentChunkCertified 9987 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `10243 ≤ n < 10499`. -/
theorem descent_chunk_040 : descentChunkCertified 10243 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `10499 ≤ n < 10755`. -/
theorem descent_chunk_041 : descentChunkCertified 10499 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `10755 ≤ n < 11011`. -/
theorem descent_chunk_042 : descentChunkCertified 10755 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `11011 ≤ n < 11267`. -/
theorem descent_chunk_043 : descentChunkCertified 11011 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `11267 ≤ n < 11523`. -/
theorem descent_chunk_044 : descentChunkCertified 11267 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `11523 ≤ n < 11779`. -/
theorem descent_chunk_045 : descentChunkCertified 11523 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `11779 ≤ n < 12035`. -/
theorem descent_chunk_046 : descentChunkCertified 11779 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `12035 ≤ n < 12291`. -/
theorem descent_chunk_047 : descentChunkCertified 12035 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `12291 ≤ n < 12547`. -/
theorem descent_chunk_048 : descentChunkCertified 12291 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `12547 ≤ n < 12803`. -/
theorem descent_chunk_049 : descentChunkCertified 12547 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `12803 ≤ n < 13059`. -/
theorem descent_chunk_050 : descentChunkCertified 12803 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `13059 ≤ n < 13315`. -/
theorem descent_chunk_051 : descentChunkCertified 13059 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `13315 ≤ n < 13571`. -/
theorem descent_chunk_052 : descentChunkCertified 13315 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `13571 ≤ n < 13827`. -/
theorem descent_chunk_053 : descentChunkCertified 13571 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `13827 ≤ n < 14083`. -/
theorem descent_chunk_054 : descentChunkCertified 13827 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `14083 ≤ n < 14339`. -/
theorem descent_chunk_055 : descentChunkCertified 14083 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `14339 ≤ n < 14595`. -/
theorem descent_chunk_056 : descentChunkCertified 14339 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `14595 ≤ n < 14851`. -/
theorem descent_chunk_057 : descentChunkCertified 14595 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `14851 ≤ n < 15107`. -/
theorem descent_chunk_058 : descentChunkCertified 14851 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `15107 ≤ n < 15363`. -/
theorem descent_chunk_059 : descentChunkCertified 15107 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `15363 ≤ n < 15619`. -/
theorem descent_chunk_060 : descentChunkCertified 15363 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `15619 ≤ n < 15875`. -/
theorem descent_chunk_061 : descentChunkCertified 15619 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `15875 ≤ n < 16131`. -/
theorem descent_chunk_062 : descentChunkCertified 15875 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `16131 ≤ n < 16387`. -/
theorem descent_chunk_063 : descentChunkCertified 16131 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `16387 ≤ n < 16643`. -/
theorem descent_chunk_064 : descentChunkCertified 16387 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `16643 ≤ n < 16899`. -/
theorem descent_chunk_065 : descentChunkCertified 16643 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `16899 ≤ n < 17155`. -/
theorem descent_chunk_066 : descentChunkCertified 16899 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `17155 ≤ n < 17411`. -/
theorem descent_chunk_067 : descentChunkCertified 17155 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `17411 ≤ n < 17667`. -/
theorem descent_chunk_068 : descentChunkCertified 17411 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `17667 ≤ n < 17923`. -/
theorem descent_chunk_069 : descentChunkCertified 17667 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `17923 ≤ n < 18179`. -/
theorem descent_chunk_070 : descentChunkCertified 17923 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `18179 ≤ n < 18435`. -/
theorem descent_chunk_071 : descentChunkCertified 18179 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `18435 ≤ n < 18691`. -/
theorem descent_chunk_072 : descentChunkCertified 18435 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `18691 ≤ n < 18947`. -/
theorem descent_chunk_073 : descentChunkCertified 18691 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `18947 ≤ n < 19203`. -/
theorem descent_chunk_074 : descentChunkCertified 18947 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `19203 ≤ n < 19459`. -/
theorem descent_chunk_075 : descentChunkCertified 19203 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `19459 ≤ n < 19715`. -/
theorem descent_chunk_076 : descentChunkCertified 19459 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `19715 ≤ n < 19971`. -/
theorem descent_chunk_077 : descentChunkCertified 19715 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `19971 ≤ n < 20227`. -/
theorem descent_chunk_078 : descentChunkCertified 19971 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `20227 ≤ n < 20483`. -/
theorem descent_chunk_079 : descentChunkCertified 20227 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `20483 ≤ n < 20739`. -/
theorem descent_chunk_080 : descentChunkCertified 20483 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `20739 ≤ n < 20995`. -/
theorem descent_chunk_081 : descentChunkCertified 20739 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `20995 ≤ n < 21251`. -/
theorem descent_chunk_082 : descentChunkCertified 20995 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `21251 ≤ n < 21507`. -/
theorem descent_chunk_083 : descentChunkCertified 21251 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `21507 ≤ n < 21763`. -/
theorem descent_chunk_084 : descentChunkCertified 21507 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `21763 ≤ n < 22019`. -/
theorem descent_chunk_085 : descentChunkCertified 21763 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `22019 ≤ n < 22275`. -/
theorem descent_chunk_086 : descentChunkCertified 22019 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `22275 ≤ n < 22531`. -/
theorem descent_chunk_087 : descentChunkCertified 22275 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `22531 ≤ n < 22787`. -/
theorem descent_chunk_088 : descentChunkCertified 22531 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `22787 ≤ n < 23043`. -/
theorem descent_chunk_089 : descentChunkCertified 22787 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `23043 ≤ n < 23299`. -/
theorem descent_chunk_090 : descentChunkCertified 23043 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `23299 ≤ n < 23555`. -/
theorem descent_chunk_091 : descentChunkCertified 23299 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `23555 ≤ n < 23811`. -/
theorem descent_chunk_092 : descentChunkCertified 23555 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `23811 ≤ n < 24067`. -/
theorem descent_chunk_093 : descentChunkCertified 23811 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `24067 ≤ n < 24323`. -/
theorem descent_chunk_094 : descentChunkCertified 24067 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `24323 ≤ n < 24579`. -/
theorem descent_chunk_095 : descentChunkCertified 24323 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `24579 ≤ n < 24835`. -/
theorem descent_chunk_096 : descentChunkCertified 24579 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `24835 ≤ n < 25091`. -/
theorem descent_chunk_097 : descentChunkCertified 24835 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `25091 ≤ n < 25347`. -/
theorem descent_chunk_098 : descentChunkCertified 25091 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `25347 ≤ n < 25603`. -/
theorem descent_chunk_099 : descentChunkCertified 25347 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `25603 ≤ n < 25859`. -/
theorem descent_chunk_100 : descentChunkCertified 25603 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `25859 ≤ n < 26115`. -/
theorem descent_chunk_101 : descentChunkCertified 25859 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `26115 ≤ n < 26371`. -/
theorem descent_chunk_102 : descentChunkCertified 26115 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `26371 ≤ n < 26627`. -/
theorem descent_chunk_103 : descentChunkCertified 26371 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `26627 ≤ n < 26883`. -/
theorem descent_chunk_104 : descentChunkCertified 26627 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `26883 ≤ n < 27139`. -/
theorem descent_chunk_105 : descentChunkCertified 26883 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `27139 ≤ n < 27395`. -/
theorem descent_chunk_106 : descentChunkCertified 27139 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `27395 ≤ n < 27651`. -/
theorem descent_chunk_107 : descentChunkCertified 27395 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `27651 ≤ n < 27907`. -/
theorem descent_chunk_108 : descentChunkCertified 27651 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `27907 ≤ n < 28163`. -/
theorem descent_chunk_109 : descentChunkCertified 27907 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `28163 ≤ n < 28419`. -/
theorem descent_chunk_110 : descentChunkCertified 28163 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `28419 ≤ n < 28675`. -/
theorem descent_chunk_111 : descentChunkCertified 28419 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `28675 ≤ n < 28931`. -/
theorem descent_chunk_112 : descentChunkCertified 28675 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `28931 ≤ n < 29187`. -/
theorem descent_chunk_113 : descentChunkCertified 28931 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `29187 ≤ n < 29443`. -/
theorem descent_chunk_114 : descentChunkCertified 29187 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `29443 ≤ n < 29699`. -/
theorem descent_chunk_115 : descentChunkCertified 29443 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `29699 ≤ n < 29955`. -/
theorem descent_chunk_116 : descentChunkCertified 29699 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `29955 ≤ n < 30211`. -/
theorem descent_chunk_117 : descentChunkCertified 29955 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `30211 ≤ n < 30467`. -/
theorem descent_chunk_118 : descentChunkCertified 30211 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `30467 ≤ n < 30723`. -/
theorem descent_chunk_119 : descentChunkCertified 30467 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `30723 ≤ n < 30979`. -/
theorem descent_chunk_120 : descentChunkCertified 30723 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `30979 ≤ n < 31235`. -/
theorem descent_chunk_121 : descentChunkCertified 30979 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `31235 ≤ n < 31491`. -/
theorem descent_chunk_122 : descentChunkCertified 31235 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `31491 ≤ n < 31747`. -/
theorem descent_chunk_123 : descentChunkCertified 31491 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `31747 ≤ n < 32003`. -/
theorem descent_chunk_124 : descentChunkCertified 31747 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `32003 ≤ n < 32259`. -/
theorem descent_chunk_125 : descentChunkCertified 32003 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `32259 ≤ n < 32515`. -/
theorem descent_chunk_126 : descentChunkCertified 32259 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `32515 ≤ n < 32771`. -/
theorem descent_chunk_127 : descentChunkCertified 32515 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `32771 ≤ n < 33027`. -/
theorem descent_chunk_128 : descentChunkCertified 32771 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `33027 ≤ n < 33283`. -/
theorem descent_chunk_129 : descentChunkCertified 33027 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `33283 ≤ n < 33539`. -/
theorem descent_chunk_130 : descentChunkCertified 33283 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `33539 ≤ n < 33795`. -/
theorem descent_chunk_131 : descentChunkCertified 33539 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `33795 ≤ n < 34051`. -/
theorem descent_chunk_132 : descentChunkCertified 33795 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `34051 ≤ n < 34307`. -/
theorem descent_chunk_133 : descentChunkCertified 34051 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `34307 ≤ n < 34563`. -/
theorem descent_chunk_134 : descentChunkCertified 34307 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `34563 ≤ n < 34819`. -/
theorem descent_chunk_135 : descentChunkCertified 34563 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `34819 ≤ n < 35075`. -/
theorem descent_chunk_136 : descentChunkCertified 34819 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `35075 ≤ n < 35331`. -/
theorem descent_chunk_137 : descentChunkCertified 35075 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `35331 ≤ n < 35587`. -/
theorem descent_chunk_138 : descentChunkCertified 35331 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `35587 ≤ n < 35843`. -/
theorem descent_chunk_139 : descentChunkCertified 35587 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `35843 ≤ n < 36099`. -/
theorem descent_chunk_140 : descentChunkCertified 35843 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `36099 ≤ n < 36355`. -/
theorem descent_chunk_141 : descentChunkCertified 36099 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `36355 ≤ n < 36611`. -/
theorem descent_chunk_142 : descentChunkCertified 36355 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `36611 ≤ n < 36867`. -/
theorem descent_chunk_143 : descentChunkCertified 36611 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `36867 ≤ n < 37123`. -/
theorem descent_chunk_144 : descentChunkCertified 36867 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `37123 ≤ n < 37379`. -/
theorem descent_chunk_145 : descentChunkCertified 37123 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `37379 ≤ n < 37635`. -/
theorem descent_chunk_146 : descentChunkCertified 37379 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `37635 ≤ n < 37891`. -/
theorem descent_chunk_147 : descentChunkCertified 37635 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `37891 ≤ n < 38147`. -/
theorem descent_chunk_148 : descentChunkCertified 37891 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `38147 ≤ n < 38403`. -/
theorem descent_chunk_149 : descentChunkCertified 38147 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `38403 ≤ n < 38659`. -/
theorem descent_chunk_150 : descentChunkCertified 38403 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `38659 ≤ n < 38915`. -/
theorem descent_chunk_151 : descentChunkCertified 38659 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `38915 ≤ n < 39171`. -/
theorem descent_chunk_152 : descentChunkCertified 38915 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `39171 ≤ n < 39427`. -/
theorem descent_chunk_153 : descentChunkCertified 39171 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `39427 ≤ n < 39683`. -/
theorem descent_chunk_154 : descentChunkCertified 39427 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `39683 ≤ n < 39939`. -/
theorem descent_chunk_155 : descentChunkCertified 39683 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `39939 ≤ n < 40195`. -/
theorem descent_chunk_156 : descentChunkCertified 39939 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `40195 ≤ n < 40451`. -/
theorem descent_chunk_157 : descentChunkCertified 40195 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `40451 ≤ n < 40707`. -/
theorem descent_chunk_158 : descentChunkCertified 40451 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `40707 ≤ n < 40963`. -/
theorem descent_chunk_159 : descentChunkCertified 40707 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `40963 ≤ n < 41219`. -/
theorem descent_chunk_160 : descentChunkCertified 40963 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `41219 ≤ n < 41475`. -/
theorem descent_chunk_161 : descentChunkCertified 41219 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `41475 ≤ n < 41731`. -/
theorem descent_chunk_162 : descentChunkCertified 41475 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `41731 ≤ n < 41987`. -/
theorem descent_chunk_163 : descentChunkCertified 41731 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `41987 ≤ n < 42243`. -/
theorem descent_chunk_164 : descentChunkCertified 41987 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `42243 ≤ n < 42499`. -/
theorem descent_chunk_165 : descentChunkCertified 42243 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `42499 ≤ n < 42755`. -/
theorem descent_chunk_166 : descentChunkCertified 42499 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `42755 ≤ n < 43011`. -/
theorem descent_chunk_167 : descentChunkCertified 42755 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `43011 ≤ n < 43267`. -/
theorem descent_chunk_168 : descentChunkCertified 43011 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `43267 ≤ n < 43523`. -/
theorem descent_chunk_169 : descentChunkCertified 43267 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `43523 ≤ n < 43779`. -/
theorem descent_chunk_170 : descentChunkCertified 43523 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `43779 ≤ n < 44035`. -/
theorem descent_chunk_171 : descentChunkCertified 43779 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `44035 ≤ n < 44291`. -/
theorem descent_chunk_172 : descentChunkCertified 44035 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `44291 ≤ n < 44547`. -/
theorem descent_chunk_173 : descentChunkCertified 44291 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `44547 ≤ n < 44803`. -/
theorem descent_chunk_174 : descentChunkCertified 44547 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `44803 ≤ n < 45059`. -/
theorem descent_chunk_175 : descentChunkCertified 44803 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `45059 ≤ n < 45315`. -/
theorem descent_chunk_176 : descentChunkCertified 45059 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `45315 ≤ n < 45571`. -/
theorem descent_chunk_177 : descentChunkCertified 45315 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `45571 ≤ n < 45827`. -/
theorem descent_chunk_178 : descentChunkCertified 45571 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `45827 ≤ n < 46083`. -/
theorem descent_chunk_179 : descentChunkCertified 45827 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `46083 ≤ n < 46339`. -/
theorem descent_chunk_180 : descentChunkCertified 46083 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `46339 ≤ n < 46595`. -/
theorem descent_chunk_181 : descentChunkCertified 46339 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `46595 ≤ n < 46851`. -/
theorem descent_chunk_182 : descentChunkCertified 46595 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `46851 ≤ n < 47107`. -/
theorem descent_chunk_183 : descentChunkCertified 46851 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `47107 ≤ n < 47363`. -/
theorem descent_chunk_184 : descentChunkCertified 47107 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `47363 ≤ n < 47619`. -/
theorem descent_chunk_185 : descentChunkCertified 47363 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `47619 ≤ n < 47875`. -/
theorem descent_chunk_186 : descentChunkCertified 47619 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `47875 ≤ n < 48131`. -/
theorem descent_chunk_187 : descentChunkCertified 47875 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `48131 ≤ n < 48387`. -/
theorem descent_chunk_188 : descentChunkCertified 48131 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `48387 ≤ n < 48643`. -/
theorem descent_chunk_189 : descentChunkCertified 48387 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `48643 ≤ n < 48899`. -/
theorem descent_chunk_190 : descentChunkCertified 48643 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `48899 ≤ n < 49155`. -/
theorem descent_chunk_191 : descentChunkCertified 48899 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `49155 ≤ n < 49411`. -/
theorem descent_chunk_192 : descentChunkCertified 49155 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `49411 ≤ n < 49667`. -/
theorem descent_chunk_193 : descentChunkCertified 49411 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `49667 ≤ n < 49923`. -/
theorem descent_chunk_194 : descentChunkCertified 49667 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `49923 ≤ n < 50179`. -/
theorem descent_chunk_195 : descentChunkCertified 49923 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `50179 ≤ n < 50435`. -/
theorem descent_chunk_196 : descentChunkCertified 50179 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `50435 ≤ n < 50691`. -/
theorem descent_chunk_197 : descentChunkCertified 50435 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `50691 ≤ n < 50947`. -/
theorem descent_chunk_198 : descentChunkCertified 50691 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `50947 ≤ n < 51203`. -/
theorem descent_chunk_199 : descentChunkCertified 50947 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `51203 ≤ n < 51459`. -/
theorem descent_chunk_200 : descentChunkCertified 51203 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `51459 ≤ n < 51715`. -/
theorem descent_chunk_201 : descentChunkCertified 51459 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `51715 ≤ n < 51971`. -/
theorem descent_chunk_202 : descentChunkCertified 51715 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `51971 ≤ n < 52227`. -/
theorem descent_chunk_203 : descentChunkCertified 51971 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `52227 ≤ n < 52483`. -/
theorem descent_chunk_204 : descentChunkCertified 52227 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `52483 ≤ n < 52739`. -/
theorem descent_chunk_205 : descentChunkCertified 52483 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `52739 ≤ n < 52995`. -/
theorem descent_chunk_206 : descentChunkCertified 52739 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `52995 ≤ n < 53251`. -/
theorem descent_chunk_207 : descentChunkCertified 52995 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `53251 ≤ n < 53507`. -/
theorem descent_chunk_208 : descentChunkCertified 53251 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `53507 ≤ n < 53763`. -/
theorem descent_chunk_209 : descentChunkCertified 53507 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `53763 ≤ n < 54019`. -/
theorem descent_chunk_210 : descentChunkCertified 53763 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `54019 ≤ n < 54275`. -/
theorem descent_chunk_211 : descentChunkCertified 54019 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `54275 ≤ n < 54531`. -/
theorem descent_chunk_212 : descentChunkCertified 54275 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `54531 ≤ n < 54787`. -/
theorem descent_chunk_213 : descentChunkCertified 54531 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `54787 ≤ n < 55043`. -/
theorem descent_chunk_214 : descentChunkCertified 54787 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `55043 ≤ n < 55299`. -/
theorem descent_chunk_215 : descentChunkCertified 55043 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `55299 ≤ n < 55555`. -/
theorem descent_chunk_216 : descentChunkCertified 55299 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `55555 ≤ n < 55811`. -/
theorem descent_chunk_217 : descentChunkCertified 55555 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `55811 ≤ n < 56067`. -/
theorem descent_chunk_218 : descentChunkCertified 55811 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `56067 ≤ n < 56323`. -/
theorem descent_chunk_219 : descentChunkCertified 56067 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `56323 ≤ n < 56579`. -/
theorem descent_chunk_220 : descentChunkCertified 56323 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `56579 ≤ n < 56835`. -/
theorem descent_chunk_221 : descentChunkCertified 56579 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `56835 ≤ n < 57091`. -/
theorem descent_chunk_222 : descentChunkCertified 56835 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `57091 ≤ n < 57347`. -/
theorem descent_chunk_223 : descentChunkCertified 57091 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `57347 ≤ n < 57603`. -/
theorem descent_chunk_224 : descentChunkCertified 57347 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `57603 ≤ n < 57859`. -/
theorem descent_chunk_225 : descentChunkCertified 57603 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `57859 ≤ n < 58115`. -/
theorem descent_chunk_226 : descentChunkCertified 57859 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `58115 ≤ n < 58371`. -/
theorem descent_chunk_227 : descentChunkCertified 58115 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `58371 ≤ n < 58627`. -/
theorem descent_chunk_228 : descentChunkCertified 58371 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `58627 ≤ n < 58883`. -/
theorem descent_chunk_229 : descentChunkCertified 58627 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `58883 ≤ n < 59139`. -/
theorem descent_chunk_230 : descentChunkCertified 58883 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `59139 ≤ n < 59395`. -/
theorem descent_chunk_231 : descentChunkCertified 59139 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `59395 ≤ n < 59651`. -/
theorem descent_chunk_232 : descentChunkCertified 59395 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `59651 ≤ n < 59907`. -/
theorem descent_chunk_233 : descentChunkCertified 59651 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `59907 ≤ n < 60163`. -/
theorem descent_chunk_234 : descentChunkCertified 59907 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `60163 ≤ n < 60419`. -/
theorem descent_chunk_235 : descentChunkCertified 60163 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `60419 ≤ n < 60675`. -/
theorem descent_chunk_236 : descentChunkCertified 60419 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `60675 ≤ n < 60931`. -/
theorem descent_chunk_237 : descentChunkCertified 60675 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `60931 ≤ n < 61187`. -/
theorem descent_chunk_238 : descentChunkCertified 60931 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `61187 ≤ n < 61443`. -/
theorem descent_chunk_239 : descentChunkCertified 61187 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `61443 ≤ n < 61699`. -/
theorem descent_chunk_240 : descentChunkCertified 61443 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `61699 ≤ n < 61955`. -/
theorem descent_chunk_241 : descentChunkCertified 61699 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `61955 ≤ n < 62211`. -/
theorem descent_chunk_242 : descentChunkCertified 61955 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `62211 ≤ n < 62467`. -/
theorem descent_chunk_243 : descentChunkCertified 62211 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `62467 ≤ n < 62723`. -/
theorem descent_chunk_244 : descentChunkCertified 62467 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `62723 ≤ n < 62979`. -/
theorem descent_chunk_245 : descentChunkCertified 62723 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `62979 ≤ n < 63235`. -/
theorem descent_chunk_246 : descentChunkCertified 62979 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `63235 ≤ n < 63491`. -/
theorem descent_chunk_247 : descentChunkCertified 63235 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `63491 ≤ n < 63747`. -/
theorem descent_chunk_248 : descentChunkCertified 63491 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `63747 ≤ n < 64003`. -/
theorem descent_chunk_249 : descentChunkCertified 63747 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `64003 ≤ n < 64259`. -/
theorem descent_chunk_250 : descentChunkCertified 64003 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `64259 ≤ n < 64515`. -/
theorem descent_chunk_251 : descentChunkCertified 64259 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `64515 ≤ n < 64771`. -/
theorem descent_chunk_252 : descentChunkCertified 64515 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `64771 ≤ n < 65027`. -/
theorem descent_chunk_253 : descentChunkCertified 64771 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `65027 ≤ n < 65283`. -/
theorem descent_chunk_254 : descentChunkCertified 65027 256 = true := by decide

/-- [P] Ordinary-kernel certificate for `65283 ≤ n < 65536`. -/
theorem descent_chunk_255 : descentChunkCertified 65283 253 = true := by decide

/-- [P] Balanced union of sixteen chunk certificates, covering `3 ≤ n < 4099`. -/
theorem descent_group_00 : DescentCertified 3 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_000)
    (descentChunkCertified_sound descent_chunk_001))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_002)
    (descentChunkCertified_sound descent_chunk_003)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_004)
    (descentChunkCertified_sound descent_chunk_005))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_006)
    (descentChunkCertified_sound descent_chunk_007))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_008)
    (descentChunkCertified_sound descent_chunk_009))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_010)
    (descentChunkCertified_sound descent_chunk_011)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_012)
    (descentChunkCertified_sound descent_chunk_013))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_014)
    (descentChunkCertified_sound descent_chunk_015)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `4099 ≤ n < 8195`. -/
theorem descent_group_01 : DescentCertified 4099 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_016)
    (descentChunkCertified_sound descent_chunk_017))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_018)
    (descentChunkCertified_sound descent_chunk_019)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_020)
    (descentChunkCertified_sound descent_chunk_021))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_022)
    (descentChunkCertified_sound descent_chunk_023))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_024)
    (descentChunkCertified_sound descent_chunk_025))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_026)
    (descentChunkCertified_sound descent_chunk_027)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_028)
    (descentChunkCertified_sound descent_chunk_029))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_030)
    (descentChunkCertified_sound descent_chunk_031)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `8195 ≤ n < 12291`. -/
theorem descent_group_02 : DescentCertified 8195 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_032)
    (descentChunkCertified_sound descent_chunk_033))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_034)
    (descentChunkCertified_sound descent_chunk_035)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_036)
    (descentChunkCertified_sound descent_chunk_037))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_038)
    (descentChunkCertified_sound descent_chunk_039))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_040)
    (descentChunkCertified_sound descent_chunk_041))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_042)
    (descentChunkCertified_sound descent_chunk_043)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_044)
    (descentChunkCertified_sound descent_chunk_045))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_046)
    (descentChunkCertified_sound descent_chunk_047)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `12291 ≤ n < 16387`. -/
theorem descent_group_03 : DescentCertified 12291 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_048)
    (descentChunkCertified_sound descent_chunk_049))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_050)
    (descentChunkCertified_sound descent_chunk_051)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_052)
    (descentChunkCertified_sound descent_chunk_053))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_054)
    (descentChunkCertified_sound descent_chunk_055))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_056)
    (descentChunkCertified_sound descent_chunk_057))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_058)
    (descentChunkCertified_sound descent_chunk_059)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_060)
    (descentChunkCertified_sound descent_chunk_061))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_062)
    (descentChunkCertified_sound descent_chunk_063)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `16387 ≤ n < 20483`. -/
theorem descent_group_04 : DescentCertified 16387 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_064)
    (descentChunkCertified_sound descent_chunk_065))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_066)
    (descentChunkCertified_sound descent_chunk_067)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_068)
    (descentChunkCertified_sound descent_chunk_069))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_070)
    (descentChunkCertified_sound descent_chunk_071))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_072)
    (descentChunkCertified_sound descent_chunk_073))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_074)
    (descentChunkCertified_sound descent_chunk_075)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_076)
    (descentChunkCertified_sound descent_chunk_077))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_078)
    (descentChunkCertified_sound descent_chunk_079)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `20483 ≤ n < 24579`. -/
theorem descent_group_05 : DescentCertified 20483 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_080)
    (descentChunkCertified_sound descent_chunk_081))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_082)
    (descentChunkCertified_sound descent_chunk_083)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_084)
    (descentChunkCertified_sound descent_chunk_085))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_086)
    (descentChunkCertified_sound descent_chunk_087))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_088)
    (descentChunkCertified_sound descent_chunk_089))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_090)
    (descentChunkCertified_sound descent_chunk_091)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_092)
    (descentChunkCertified_sound descent_chunk_093))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_094)
    (descentChunkCertified_sound descent_chunk_095)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `24579 ≤ n < 28675`. -/
theorem descent_group_06 : DescentCertified 24579 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_096)
    (descentChunkCertified_sound descent_chunk_097))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_098)
    (descentChunkCertified_sound descent_chunk_099)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_100)
    (descentChunkCertified_sound descent_chunk_101))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_102)
    (descentChunkCertified_sound descent_chunk_103))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_104)
    (descentChunkCertified_sound descent_chunk_105))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_106)
    (descentChunkCertified_sound descent_chunk_107)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_108)
    (descentChunkCertified_sound descent_chunk_109))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_110)
    (descentChunkCertified_sound descent_chunk_111)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `28675 ≤ n < 32771`. -/
theorem descent_group_07 : DescentCertified 28675 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_112)
    (descentChunkCertified_sound descent_chunk_113))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_114)
    (descentChunkCertified_sound descent_chunk_115)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_116)
    (descentChunkCertified_sound descent_chunk_117))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_118)
    (descentChunkCertified_sound descent_chunk_119))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_120)
    (descentChunkCertified_sound descent_chunk_121))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_122)
    (descentChunkCertified_sound descent_chunk_123)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_124)
    (descentChunkCertified_sound descent_chunk_125))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_126)
    (descentChunkCertified_sound descent_chunk_127)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `32771 ≤ n < 36867`. -/
theorem descent_group_08 : DescentCertified 32771 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_128)
    (descentChunkCertified_sound descent_chunk_129))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_130)
    (descentChunkCertified_sound descent_chunk_131)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_132)
    (descentChunkCertified_sound descent_chunk_133))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_134)
    (descentChunkCertified_sound descent_chunk_135))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_136)
    (descentChunkCertified_sound descent_chunk_137))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_138)
    (descentChunkCertified_sound descent_chunk_139)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_140)
    (descentChunkCertified_sound descent_chunk_141))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_142)
    (descentChunkCertified_sound descent_chunk_143)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `36867 ≤ n < 40963`. -/
theorem descent_group_09 : DescentCertified 36867 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_144)
    (descentChunkCertified_sound descent_chunk_145))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_146)
    (descentChunkCertified_sound descent_chunk_147)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_148)
    (descentChunkCertified_sound descent_chunk_149))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_150)
    (descentChunkCertified_sound descent_chunk_151))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_152)
    (descentChunkCertified_sound descent_chunk_153))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_154)
    (descentChunkCertified_sound descent_chunk_155)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_156)
    (descentChunkCertified_sound descent_chunk_157))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_158)
    (descentChunkCertified_sound descent_chunk_159)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `40963 ≤ n < 45059`. -/
theorem descent_group_10 : DescentCertified 40963 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_160)
    (descentChunkCertified_sound descent_chunk_161))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_162)
    (descentChunkCertified_sound descent_chunk_163)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_164)
    (descentChunkCertified_sound descent_chunk_165))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_166)
    (descentChunkCertified_sound descent_chunk_167))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_168)
    (descentChunkCertified_sound descent_chunk_169))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_170)
    (descentChunkCertified_sound descent_chunk_171)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_172)
    (descentChunkCertified_sound descent_chunk_173))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_174)
    (descentChunkCertified_sound descent_chunk_175)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `45059 ≤ n < 49155`. -/
theorem descent_group_11 : DescentCertified 45059 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_176)
    (descentChunkCertified_sound descent_chunk_177))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_178)
    (descentChunkCertified_sound descent_chunk_179)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_180)
    (descentChunkCertified_sound descent_chunk_181))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_182)
    (descentChunkCertified_sound descent_chunk_183))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_184)
    (descentChunkCertified_sound descent_chunk_185))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_186)
    (descentChunkCertified_sound descent_chunk_187)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_188)
    (descentChunkCertified_sound descent_chunk_189))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_190)
    (descentChunkCertified_sound descent_chunk_191)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `49155 ≤ n < 53251`. -/
theorem descent_group_12 : DescentCertified 49155 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_192)
    (descentChunkCertified_sound descent_chunk_193))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_194)
    (descentChunkCertified_sound descent_chunk_195)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_196)
    (descentChunkCertified_sound descent_chunk_197))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_198)
    (descentChunkCertified_sound descent_chunk_199))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_200)
    (descentChunkCertified_sound descent_chunk_201))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_202)
    (descentChunkCertified_sound descent_chunk_203)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_204)
    (descentChunkCertified_sound descent_chunk_205))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_206)
    (descentChunkCertified_sound descent_chunk_207)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `53251 ≤ n < 57347`. -/
theorem descent_group_13 : DescentCertified 53251 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_208)
    (descentChunkCertified_sound descent_chunk_209))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_210)
    (descentChunkCertified_sound descent_chunk_211)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_212)
    (descentChunkCertified_sound descent_chunk_213))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_214)
    (descentChunkCertified_sound descent_chunk_215))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_216)
    (descentChunkCertified_sound descent_chunk_217))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_218)
    (descentChunkCertified_sound descent_chunk_219)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_220)
    (descentChunkCertified_sound descent_chunk_221))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_222)
    (descentChunkCertified_sound descent_chunk_223)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `57347 ≤ n < 61443`. -/
theorem descent_group_14 : DescentCertified 57347 4096 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_224)
    (descentChunkCertified_sound descent_chunk_225))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_226)
    (descentChunkCertified_sound descent_chunk_227)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_228)
    (descentChunkCertified_sound descent_chunk_229))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_230)
    (descentChunkCertified_sound descent_chunk_231))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_232)
    (descentChunkCertified_sound descent_chunk_233))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_234)
    (descentChunkCertified_sound descent_chunk_235)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_236)
    (descentChunkCertified_sound descent_chunk_237))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_238)
    (descentChunkCertified_sound descent_chunk_239)))))

/-- [P] Balanced union of sixteen chunk certificates, covering `61443 ≤ n < 65536`. -/
theorem descent_group_15 : DescentCertified 61443 4093 :=
  (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_240)
    (descentChunkCertified_sound descent_chunk_241))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_242)
    (descentChunkCertified_sound descent_chunk_243)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_244)
    (descentChunkCertified_sound descent_chunk_245))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_246)
    (descentChunkCertified_sound descent_chunk_247))))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_248)
    (descentChunkCertified_sound descent_chunk_249))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_250)
    (descentChunkCertified_sound descent_chunk_251)))
    (descentCertified_union
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_252)
    (descentChunkCertified_sound descent_chunk_253))
    (descentCertified_union
    (descentChunkCertified_sound descent_chunk_254)
    (descentChunkCertified_sound descent_chunk_255)))))

/-- [P] Every input in the stated finite range has a strict descent in its
own linear binary-size window.  This is a finite descent theorem, not a
global Collatz convergence assertion. -/
theorem accelerated_descent_below_65536 :
    ∀ n : ℕ, 3 ≤ n → n < 65536 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 * Nat.size n ∧ acceleratedOrbit n k < n := by
  have h : DescentCertified 3 65533 :=
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    descent_group_00
    descent_group_01)
    (descentCertified_union
    descent_group_02
    descent_group_03))
    (descentCertified_union
    (descentCertified_union
    descent_group_04
    descent_group_05)
    (descentCertified_union
    descent_group_06
    descent_group_07)))
    (descentCertified_union
    (descentCertified_union
    (descentCertified_union
    descent_group_08
    descent_group_09)
    (descentCertified_union
    descent_group_10
    descent_group_11))
    (descentCertified_union
    (descentCertified_union
    descent_group_12
    descent_group_13)
    (descentCertified_union
    descent_group_14
    descent_group_15))))
  intro n hlo hhi
  exact h n hlo (by omega)

/-- Short integration alias for the finite-descent interface. -/
theorem finite_descent_15_size :
    ∀ n : ℕ, 3 ≤ n → n < 65536 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 * Nat.size n ∧ acceleratedOrbit n k < n :=
  accelerated_descent_below_65536

end CollatzCycleExclusion

/-!
# Exact affine composition of odd-run/even-run blocks

This file is deliberately independent of the Collatz map. A `Run` records
the exact integer equations that an actual parity run must satisfy. Thus the
algebra here does not assert parity realization or the existence of a cycle.
-/


namespace CollatzLevel13Affine

/-- A block consisting of `odds` odd steps followed by `evens` even steps. -/
structure Block where
  odds : ℕ
  evens : ℕ

/-- Total accelerated length of a block. -/
def Block.length (b : Block) : ℕ := b.odds + b.evens

/-- An affine equation `den * y = num * x + cor`. -/
structure Affine where
  den : ℤ
  num : ℤ
  cor : ℤ

/-- The equation of one odd-run/even-run block, before any division. -/
def Block.affine (b : Block) : Affine where
  den := (2 : ℤ) ^ b.length
  num := (3 : ℤ) ^ b.odds
  cor := (3 : ℤ) ^ b.odds - (2 : ℤ) ^ b.odds

/-- `later.comp earlier` composes two exact affine equations. -/
def Affine.comp (later earlier : Affine) : Affine where
  den := earlier.den * later.den
  num := earlier.num * later.num
  cor := later.num * earlier.cor + earlier.den * later.cor

/-- The identity affine equation. -/
def Affine.id : Affine := ⟨1, 1, 0⟩

/-- `Holds f x y` says that `y` is the output of the affine equation at `x`. -/
def Affine.Holds (f : Affine) (x y : ℤ) : Prop :=
  f.den * y = f.num * x + f.cor

/-- Composition preserves exact affine semantics. -/
theorem Affine.comp_holds {f g : Affine} {x y z : ℤ}
    (hf : f.Holds x y) (hg : g.Holds y z) : (g.comp f).Holds x z := by
  unfold Affine.Holds at hf hg ⊢
  unfold Affine.comp
  dsimp
  linear_combination f.den * hg + g.num * hf

/-- Total number of odd steps in a list of blocks. -/
def totalOdds (bs : List Block) : ℕ := (bs.map Block.odds).sum

/-- Total accelerated length of a list of blocks. -/
def totalLength (bs : List Block) : ℕ := (bs.map Block.length).sum

/-- Exact closed correction. In the cons term, the first block is weighted
by all later odd multipliers and all later corrections retain their accumulated
prefix denominator. -/
def correction : List Block → ℤ
  | [] => 0
  | b :: bs =>
      (3 : ℤ) ^ totalOdds bs * ((3 : ℤ) ^ b.odds - (2 : ℤ) ^ b.odds) +
        (2 : ℤ) ^ b.length * correction bs

/-- Compose all blocks from left to right. -/
def composeAll : List Block → Affine
  | [] => Affine.id
  | b :: bs => (composeAll bs).comp (Block.affine b)

@[simp] theorem composeAll_den (bs : List Block) :
    (composeAll bs).den = (2 : ℤ) ^ totalLength bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp [composeAll, Affine.comp, Block.affine, Block.length,
        totalLength, ih, pow_add]

@[simp] theorem composeAll_num (bs : List Block) :
    (composeAll bs).num = (3 : ℤ) ^ totalOdds bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp [composeAll, Affine.comp, Block.affine, totalOdds, ih, pow_add]

@[simp] theorem composeAll_cor (bs : List Block) :
    (composeAll bs).cor = correction bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp [composeAll, Affine.comp, Block.affine, correction, ih]

/-- An exact run of block equations, with all intermediate states present. -/
inductive Run : List Block → ℤ → ℤ → Prop where
  | nil (x : ℤ) : Run [] x x
  | cons {b : Block} {bs : List Block} {x y z : ℤ}
      (head : (Block.affine b).Holds x y)
      (tail : Run bs y z) : Run (b :: bs) x z

/-- A run realizes its composed affine equation. -/
theorem run_composeAll_holds {bs : List Block} {x z : ℤ}
    (h : Run bs x z) : (composeAll bs).Holds x z := by
  induction h with
  | nil x => simp [composeAll, Affine.id, Affine.Holds]
  | cons head tail ih =>
      simpa [composeAll] using Affine.comp_holds head ih

/-- Every closed block run gives the exact cycle equation in `ℤ`, with no
truncated subtraction. -/
theorem cycle_equation {bs : List Block} {n : ℤ} (h : Run bs n n) :
    ((2 : ℤ) ^ totalLength bs - (3 : ℤ) ^ totalOdds bs) * n = correction bs := by
  have hh := run_composeAll_holds h
  change (composeAll bs).den * n = (composeAll bs).num * n + (composeAll bs).cor at hh
  rw [composeAll_den, composeAll_num, composeAll_cor] at hh
  linear_combination hh

/-- Block corrections are nonnegative, including blocks with no odd steps. -/
theorem correction_nonneg : ∀ bs : List Block, 0 ≤ correction bs
  | [] => by simp [correction]
  | b :: bs => by
      have hpow : (2 : ℤ) ^ b.odds ≤ (3 : ℤ) ^ b.odds := by
        exact_mod_cast Nat.pow_le_pow_left (by norm_num) b.odds
      have htail : 0 ≤ correction bs := correction_nonneg bs
      exact add_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.mpr hpow))
        (mul_nonneg (by positivity) htail)

/-- A block with at least one odd step makes the whole cons correction
strictly positive. -/
theorem correction_pos_cons {b : Block} {bs : List Block}
    (hb : 0 < b.odds) : 0 < correction (b :: bs) := by
  have hpow : (2 : ℤ) ^ b.odds < (3 : ℤ) ^ b.odds := by
    exact_mod_cast Nat.pow_lt_pow_left (by norm_num) (Nat.ne_of_gt hb)
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by positivity) (sub_pos.mpr hpow))
    (mul_nonneg (by positivity) (correction_nonneg bs))

/-- Consequently a nonempty run whose blocks all contain odd steps has
strictly positive correction. -/
theorem correction_pos {bs : List Block} (hne : bs ≠ [])
    (hall : ∀ b ∈ bs, 0 < b.odds) : 0 < correction bs := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b bs => exact correction_pos_cons (hall b (by simp))

/-- Positive correction and positive starting state force a positive
exponential gap. -/
theorem cycle_gap_pos {bs : List Block} {n : ℤ}
    (hn : 0 < n) (hc : 0 < correction bs) (h : Run bs n n) :
    0 < (2 : ℤ) ^ totalLength bs - (3 : ℤ) ^ totalOdds bs := by
  by_contra! hgap
  have hprod :
      ((2 : ℤ) ^ totalLength bs - (3 : ℤ) ^ totalOdds bs) * n ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hgap hn.le
  rw [cycle_equation h] at hprod
  exact (not_le_of_gt hc) hprod

/-- The power form of the strict cycle gap. -/
theorem three_pow_lt_two_pow_of_cycle {bs : List Block} {n : ℤ}
    (hn : 0 < n) (hc : 0 < correction bs) (h : Run bs n n) :
    (3 : ℤ) ^ totalOdds bs < (2 : ℤ) ^ totalLength bs := by
  have hgap := cycle_gap_pos hn hc h
  omega

end CollatzLevel13Affine

/-!
# Boundaries of the proposed Level-14 reductions

The examples here are abstract affine data, not claimed Collatz orbits. They
show which additional input a finite exponent enumeration would need.
-/


namespace CollatzLevel13AffineAudit

/-- For every `K ≥ 7`, there are positive abstract affine data with `S = 4`,
`n = 3`, the exact cycle equation, and the sharp correction bound. Thus those
ingredients alone cannot give a finite upper bound on `K`. Parity realization
is not asserted for these data. -/
theorem unbounded_abstract_sharp_data (K : ℕ) (hK : 7 ≤ K) :
    let gap : ℤ := (2 : ℤ) ^ K - (3 : ℤ) ^ 4
    let C : ℤ := 3 * gap
    0 < gap ∧ 0 < C ∧ gap * 3 = C ∧
      C + (2 : ℤ) ^ K ≤ (3 : ℤ) ^ 4 * (2 : ℤ) ^ (K - 4) := by
  have hmon : (2 : ℕ) ^ 7 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  have hpowNat : (3 : ℕ) ^ 4 < 2 ^ K := by
    norm_num at hmon ⊢
    omega
  have hpow : (3 : ℤ) ^ 4 < (2 : ℤ) ^ K := by exact_mod_cast hpowNat
  have hgap : 0 < (2 : ℤ) ^ K - (3 : ℤ) ^ 4 := sub_pos.mpr hpow
  have htwo : (2 : ℤ) ^ K = 16 * (2 : ℤ) ^ (K - 4) := by
    calc
      (2 : ℤ) ^ K = (2 : ℤ) ^ (K - 4 + 4) := by congr 1; omega
      _ = (2 : ℤ) ^ (K - 4) * (2 : ℤ) ^ 4 := pow_add _ _ _
      _ = 16 * (2 : ℤ) ^ (K - 4) := by norm_num; ring
  have hbound :
      3 * ((2 : ℤ) ^ K - (3 : ℤ) ^ 4) + (2 : ℤ) ^ K ≤
        (3 : ℤ) ^ 4 * (2 : ℤ) ^ (K - 4) := by
    rw [htwo]
    have hA : (0 : ℤ) < 2 ^ (K - 4) := by positivity
    nlinarith
  dsimp only
  exact ⟨hgap, mul_pos (by norm_num) hgap, by ring, hbound⟩

/-- The power-only Legendre comparison fails on the actual eight-step return
at `1`. The right-hand side is bounded using only `log 3 < 2`; no new cycle or
non-cycle claim is involved. -/
theorem trivial_cycle_fails_power_legendre_comparison :
    ¬ (2 * (8 : ℝ) * ((2 : ℝ) ^ 8 - 3 ^ 4) ≤
      (3 : ℝ) ^ 4 * Real.log 3) := by
  intro h
  have hlog : Real.log 3 < 2 := by
    linarith [Real.log_three_lt_d9]
  norm_num at h
  nlinarith

end CollatzLevel13AffineAudit

namespace CollatzCycleExclusionAudit

/-- The canonical accelerated Collatz map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep, Nat.not_even_iff_odd]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Zero is the unique fixed point; in particular there is no positive fixed point. -/
theorem acceleratedStep_eq_self_iff (n : ℕ) : acceleratedStep n = n ↔ n = 0 := by
  unfold acceleratedStep
  split_ifs with h
  · constructor
    · intro heq
      obtain ⟨k, rfl⟩ := h
      omega
    · rintro rfl
      simp
  · constructor
    · intro heq
      have hodd : Odd n := Nat.not_even_iff_odd.mp h
      obtain ⟨k, rfl⟩ := hodd
      omega
    · rintro rfl
      simp at h

/-- The trivial two-cycle, from each of its two starting points. -/
theorem trivial_two_cycle :
    acceleratedOrbit 1 2 = 1 ∧ acceleratedOrbit 2 2 = 2 := by
  norm_num [acceleratedOrbit_succ, acceleratedOrbit_zero]

/-- Dropping the even-run/divisibility hypothesis breaks the proposed one-peak iff,
already on the trivial cycle: time four is closed, but its putative equation is 13 = 7. -/
theorem one_peak_iff_needs_even_run :
    acceleratedOrbit 1 (1 + 3) = 1 ∧
      (2 ^ (1 + 3) - 3 ^ 1) * 1 ≠ 2 ^ 3 - 1 ∧
      ¬2 ^ 3 ∣ 3 ^ 1 * 1 - 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedOrbit_zero]

/-- The quotient formula itself is not valid without the even-run divisibility hypothesis. -/
theorem one_peak_quotient_needs_divisibility :
    acceleratedOrbit 1 (1 + 2) = 2 ∧
      (3 ^ 1 * 1 - 1) / 2 ^ 2 = 0 ∧
      ¬2 ^ 2 ∣ 3 ^ 1 * 1 - 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedOrbit_zero]

/-- With truncated natural subtraction, `e = 0` gives a spurious right-hand side. -/
theorem one_peak_nat_subtraction_needs_e_pos :
    acceleratedOrbit 1 (1 + 0) ≠ 1 ∧
      (2 ^ (1 + 0) - 3 ^ 1) * 1 = 2 ^ 0 - 1 := by
  norm_num [acceleratedOrbit_succ, acceleratedOrbit_zero]

/-- A valid short witness for the requested finite-descent statement at `n = 27`. -/
theorem descent_27_witness :
    ∃ k, 1 ≤ k ∧ k ≤ 15 * Nat.size 27 ∧ acceleratedOrbit 27 k < 27 := by
  refine ⟨59, by norm_num, by norm_num [show Nat.size 27 = 5 from rfl], ?_⟩
  norm_num [acceleratedOrbit, acceleratedStep, Function.iterate_succ_apply']

end CollatzCycleExclusionAudit

/- Ordinary-kernel certificate primitives used by the independent audit.
   This file is deliberately standalone and does not import any Level 1--12
   source.  It contains no global finite descent claim. -/


namespace CollatzCycleExclusionKernelAudit

/-- The canonical accelerated map, copied definitionally for this audit. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- A compact per-input certificate: the step count is positive, respects the
   prescribed size bound, and the kernel recomputes the descended value. -/
def descentCheck (n d : ℕ) : Bool :=
  Nat.ble 1 d && Nat.ble d (15 * Nat.size n) &&
    Nat.blt (acceleratedOrbit n d) n

theorem descentCheck_sound {n d : ℕ} (h : descentCheck n d = true) :
    1 ≤ d ∧ d ≤ 15 * Nat.size n ∧ acceleratedOrbit n d < n := by
  simpa [descentCheck, Nat.ble_eq, Nat.blt_eq, and_assoc] using h

/-- A list certificate is checked by kernel evaluation of its rows. -/
def descentListCheck (rows : List (ℕ × ℕ)) : Bool :=
  rows.all (fun row => descentCheck row.1 row.2)

theorem descentListCheck_sound {rows : List (ℕ × ℕ)}
    (h : descentListCheck rows = true) {n d : ℕ} (hn : (n, d) ∈ rows) :
    1 ≤ d ∧ d ≤ 15 * Nat.size n ∧ acceleratedOrbit n d < n := by
  have hall : ∀ row ∈ rows, descentCheck row.1 row.2 = true := by
    simpa [descentListCheck] using h
  exact descentCheck_sound (hall (n, d) hn)

/-- The two n=27 witnesses used in the independent numerical audit. -/
theorem descent_27_least_witness :
    1 ≤ 59 ∧ 59 ≤ 15 * Nat.size 27 ∧ acceleratedOrbit 27 59 < 27 := by
  decide

theorem descent_27_alternate_witness :
    1 ≤ 70 ∧ 70 ≤ 15 * Nat.size 27 ∧ acceleratedOrbit 27 70 = 1 := by
  decide

/-- A tiny list example tests the inductive list interface without a global
   finite reduction. -/
def sampleRows : List (ℕ × ℕ) := [(3, 4), (27, 59), (27, 70)]

theorem sampleRows_check : descentListCheck sampleRows = true := by
  decide


end CollatzCycleExclusionKernelAudit
