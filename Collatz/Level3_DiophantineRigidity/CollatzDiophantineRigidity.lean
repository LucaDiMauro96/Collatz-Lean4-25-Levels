import Mathlib

/-!
# Level 3: exact cycle arithmetic, Diophantine hypotheses and modal transfer

This autonomous module separates unconditional arithmetic [P], conditional
consequences [C], and explicit open hypotheses [H]. It does not assert the
Collatz conjecture and uses no meta-theoretic assumption beyond ordinary Lean
and Mathlib.

The primary cycle equation is derived first in the integers. The single-odd-
step classification preserves both trivial witnesses `(1,2,0)` and `(2,2,1)`;
oddness of the starting point is what selects `n = 1`. The dyadic-to-pointwise
direction is not claimed for arbitrary predicates.
-/

namespace CollatzDiophantineRigidity


/-!
# Exact accelerated-Collatz cycle equations

The arithmetic in this file is first carried out in `ℤ`.  In particular, no
closed-cycle formula is obtained by truncating subtraction in `ℕ`.
-/

set_option warningAsError true


/-- The Terras accelerated map: an odd step is immediately followed by one
halving. -/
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

namespace LogReduction
/-!
# Logarithmic form of an accelerated Collatz cycle equation

The main theorem uses the exact integer cycle equation. In particular, it does
not use truncated natural subtraction, an assumption `S ≤ k`, or a case split on
the ratio `2^k / 3^S`.
-/

set_option warningAsError true


/-- The exact cycle equation implies the strict logarithmic gap stated in the
Level 3 brief. The right-hand side is exactly `2^k / 3^S - 1`, so the standard
strict estimate `log x < x - 1` applies uniformly, including at `x = 2, 3, 4`.
The nonzero-period hypothesis is necessary: `k = S = C = 0` satisfies the cycle
equation but not the conclusion. -/
theorem cycle_log_gap_int {k S n : ℕ} {C : ℤ} (hk : 0 < k) (hn : 0 < n)
    (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 ∧
      (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
        (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) := by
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
      (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 := by
    rw [Real.log_div (ne_of_gt hA) (ne_of_gt hB), Real.log_pow, Real.log_pow]
  rw [hratio, ← hlogform]
  exact ⟨Real.log_pos hx, hlog⟩

/-- Natural-correction interface for the same exact logarithmic reduction. -/
theorem cycle_log_gap {k S n C : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + (C : ℤ)) :
    0 < (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 ∧
      (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
        (C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S) := by
  exact cycle_log_gap_int hk hn (by positivity) hcycle

/-- The equivalent denominator-free form used when applying a quantitative
linear-forms-in-logarithms lower bound. -/
theorem cycle_scaled_log_gap_int {k S n : ℕ} {C : ℤ} (hk : 0 < k) (hn : 0 < n)
    (hC : 0 ≤ C)
    (hcycle : (2 : ℤ) ^ k * (n : ℤ) = (3 : ℤ) ^ S * (n : ℤ) + C) :
    0 < ((n : ℝ) * (3 : ℝ) ^ S) *
        ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) ∧
      ((n : ℝ) * (3 : ℝ) ^ S) *
        ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) < (C : ℝ) := by
  obtain ⟨hgap0, hgap⟩ := cycle_log_gap_int hk hn hC hcycle
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) * (3 : ℝ) ^ S := mul_pos hnR (by positivity)
  refine ⟨mul_pos hden hgap0, ?_⟩
  calc
    ((n : ℝ) * (3 : ℝ) ^ S) *
        ((k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3) <
        ((n : ℝ) * (3 : ℝ) ^ S) *
          ((C : ℝ) / ((n : ℝ) * (3 : ℝ) ^ S)) :=
      mul_lt_mul_of_pos_left hgap hden
    _ = (C : ℝ) := by field_simp

/-- The discarded inequality `log x < x / 3` is already false at `x = 2`. -/
theorem two_div_three_lt_log_two : (2 : ℝ) / 3 < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- It is false at `x = 3` as well. -/
theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  linarith [Real.log_three_gt_d9]

/-- And it is false at `x = 4`. -/
theorem four_div_three_lt_log_four : (4 : ℝ) / 3 < Real.log 4 := by
  rw [Real.log_four_eq]
  linarith [Real.log_two_gt_d9]

/-- A single formal counterexample to the naive universal small-gap argument. -/
theorem naive_log_lt_div_three_false :
    ¬ ∀ x : ℝ, 1 < x → Real.log x < x / 3 := by
  intro h
  have htwo := h 2 (by norm_num)
  linarith [two_div_three_lt_log_two]

/-- The zero-period edge case satisfies the integer equation, while both strict
inequalities in the proposed logarithmic conclusion fail. -/
theorem zero_period_cycle_counterexample :
    ((2 : ℤ) ^ 0 * (1 : ℤ) = (3 : ℤ) ^ 0 * (1 : ℤ) + (0 : ℤ)) ∧
      ¬ (0 < (0 : ℝ) * Real.log 2 - (0 : ℝ) * Real.log 3 ∧
        (0 : ℝ) * Real.log 2 - (0 : ℝ) * Real.log 3 <
          (0 : ℝ) / ((1 : ℝ) * (3 : ℝ) ^ 0)) := by
  norm_num
end LogReduction

namespace Modal
/-!
# Level 3: dyadic boxes and pointwise modal transfer

This file is autonomous.  It records the exact dyadic-box conventions of Level 2
and proves the transfer principles which are valid for an arbitrary predicate.
In particular, asymptotic dyadic density one does **not** imply pointwise truth.
The inverse implication is available only through an explicitly named transfer
hypothesis.

No statement in this file asserts the Collatz conjecture or excludes a
nontrivial Collatz cycle.
-/

set_option autoImplicit false


/-- The dyadic block `[2^k, 2^(k+1))`, exactly as in Level 2. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- At least proportion `p` of the length-`k` dyadic block satisfies `P`. -/
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop := by
  classical
  exact p ≤ ((dyadicBlock k).filter P).card / (2 ^ k : ℝ)

/-- Asymptotic dyadic density one of a fixed predicate. -/
def BoxAsDyadic (P : ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p P

/-- Family version for predicates whose finite horizon depends on the box scale. -/
def BoxAsDyadicFamily (P : ℕ → ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p (P k)

/-- Pointwise truth on all positive integers. -/
def BoxPointwise (P : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 1 ≤ n → P n

/-- Every positive accelerated orbit is bounded.  This is the literal
no-divergence hypothesis; it is not a density statement. -/
def NoDivergentOrbitHypothesis : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ B : ℕ, ∀ k : ℕ, acceleratedStep^[k] n ≤ B

/-- An explicitly labelled inverse-transfer interface for one predicate. -/
def BoxPointwiseTransferHypothesis (P : ℕ → Prop) : Prop :=
  BoxAsDyadic P → BoxPointwise P

/-- A quantitative sufficient condition for inverse transfer: any pointwise
failure forces a uniform positive asymptotic density of failures in dyadic
boxes.  Unlike `BoxPointwiseTransferHypothesis`, this condition talks only about
bad-point counts, not about the desired pointwise conclusion. -/
def DyadicFailureDensityHypothesis (P : ℕ → Prop) : Prop := by
  classical
  exact ∀ n : ℕ, 1 ≤ n → ¬ P n →
    ∃ δ : ℝ, 0 < δ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      δ ≤ ((dyadicBlock k).filter (fun m => ¬ P m)).card / (2 ^ k : ℝ)

/-- The dyadic block is the translate of `range (2^k)` by `2^k`. -/
lemma dyadicBlock_eq_image (k : ℕ) :
    dyadicBlock k = (Finset.range (2 ^ k)).image (fun r => 2 ^ k + r) := by
  ext n
  simp only [dyadicBlock, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨n - 2 ^ k, by omega, by omega⟩
  · rintro ⟨r, hr, rfl⟩
    rw [Nat.pow_succ]
    omega

@[simp] theorem card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = 2 ^ k := by
  rw [dyadicBlock_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

lemma one_le_of_mem_dyadicBlock {k n : ℕ} (hn : n ∈ dyadicBlock k) : 1 ≤ n := by
  have hlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
  have hpow : 0 < 2 ^ k := pow_pos (by omega) k
  omega

lemma lower_le_of_mem_dyadicBlock {k n : ℕ} (hn : n ∈ dyadicBlock k) :
    2 ^ k ≤ n :=
  (Finset.mem_Ico.mp hn).1

/-- If a predicate holds throughout a dyadic block, its proportion is one. -/
lemma boxQuantDyadic_of_forall {k : ℕ} {p : ℝ} {P : ℕ → Prop}
    (hp : p ≤ 1) (hP : ∀ n ∈ dyadicBlock k, P n) :
    BoxQuantDyadic k p P := by
  classical
  rw [BoxQuantDyadic, Finset.filter_eq_self.mpr hP, card_dyadicBlock]
  simpa [Nat.cast_pow] using hp

/-- Pointwise truth gives quantitative density one in every dyadic block. -/
theorem boxQuantDyadic_of_boxPointwise {P : ℕ → Prop}
    (hP : BoxPointwise P) {k : ℕ} {p : ℝ} (hp : p ≤ 1) :
    BoxQuantDyadic k p P := by
  apply boxQuantDyadic_of_forall hp
  intro n hn
  exact hP n (one_le_of_mem_dyadicBlock hn)

/-- The valid, immediate direction of modal transfer. -/
theorem boxAsDyadic_of_boxPointwise {P : ℕ → Prop}
    (hP : BoxPointwise P) : BoxAsDyadic P := by
  intro p hp
  exact ⟨0, fun k _ => boxQuantDyadic_of_boxPointwise hP hp.le⟩

/-- Quantitative box bounds are monotone in the predicate. -/
theorem boxQuantDyadic_mono {k : ℕ} {p : ℝ} {P Q : ℕ → Prop}
    (h : BoxQuantDyadic k p P) (hPQ : ∀ n, P n → Q n) :
    BoxQuantDyadic k p Q := by
  classical
  rw [BoxQuantDyadic] at h ⊢
  have hsub : (dyadicBlock k).filter P ⊆ (dyadicBlock k).filter Q := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hPQ n hn.2⟩
  apply h.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card hsub

/-- Asymptotic dyadic density one is monotone in the predicate. -/
theorem boxAsDyadic_mono {P Q : ℕ → Prop}
    (h : BoxAsDyadic P) (hPQ : ∀ n, P n → Q n) : BoxAsDyadic Q := by
  intro p hp
  obtain ⟨k₀, hk₀⟩ := h p hp
  exact ⟨k₀, fun k hk => boxQuantDyadic_mono (hk₀ k hk) hPQ⟩

/-- A family bound implies the same bound for any common consequence. -/
theorem boxAsDyadic_of_family {P : ℕ → ℕ → Prop} {Q : ℕ → Prop}
    (h : BoxAsDyadicFamily P) (hPQ : ∀ k n, P k n → Q n) :
    BoxAsDyadic Q := by
  intro p hp
  obtain ⟨k₀, hk₀⟩ := h p hp
  exact ⟨k₀, fun k hk => boxQuantDyadic_mono (hk₀ k hk) (hPQ k)⟩

/-- In particular, finite-horizon dyadic density implies dyadic density of the
fixed existential predicate.  This is the abstract form of the Level-2 passage
from a horizon `1 ≤ m ≤ k` to `∃ m`. -/
theorem boxAsDyadic_exists_of_family {P : ℕ → ℕ → Prop}
    (h : BoxAsDyadicFamily P) : BoxAsDyadic (fun n => ∃ k, P k n) :=
  boxAsDyadic_of_family h (fun k _n hkn => ⟨k, hkn⟩)

/-- A positive quantitative proportion supplies an actual witness in the box. -/
theorem exists_mem_of_boxQuantDyadic {k : ℕ} {p : ℝ} {P : ℕ → Prop}
    (hp : 0 < p) (h : BoxQuantDyadic k p P) :
    ∃ n ∈ dyadicBlock k, P n := by
  classical
  rw [BoxQuantDyadic] at h
  have hfrac : 0 < ((dyadicBlock k).filter P).card / (2 ^ k : ℝ) :=
    lt_of_lt_of_le hp h
  have hcardReal : 0 < (((dyadicBlock k).filter P).card : ℝ) := by
    by_contra hn
    have hzero : (((dyadicBlock k).filter P).card : ℝ) = 0 :=
      le_antisymm (le_of_not_gt hn) (by positivity)
    rw [hzero] at hfrac
    norm_num at hfrac
  have hcard : 0 < ((dyadicBlock k).filter P).card := by exact_mod_cast hcardReal
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard
  exact ⟨n, (Finset.mem_filter.mp hn).1, (Finset.mem_filter.mp hn).2⟩

/-- Asymptotic density one implies eventual existence in every sufficiently
large dyadic block.  This is an eventual-existential statement, not pointwise
truth at a prescribed integer. -/
theorem eventually_exists_mem_of_boxAsDyadic {P : ℕ → Prop}
    (h : BoxAsDyadic P) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ n ∈ dyadicBlock k, P n := by
  obtain ⟨k₀, hk₀⟩ := h (1 / 2 : ℝ) (by norm_num)
  exact ⟨k₀, fun k hk =>
    exists_mem_of_boxQuantDyadic (by norm_num) (hk₀ k hk)⟩

/-- Inverse transfer remains an explicit hypothesis. -/
theorem boxPointwise_of_boxAsDyadic {P : ℕ → Prop}
    (H : BoxPointwiseTransferHypothesis P) (h : BoxAsDyadic P) :
    BoxPointwise P :=
  H h

/-- The good and bad proportions in a dyadic block add exactly to one. -/
lemma boxQuantDyadic_good_add_bad (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((dyadicBlock k).filter P).card : ℝ) / (2 ^ k : ℝ) +
      (((dyadicBlock k).filter (fun n => ¬ P n)).card : ℝ) / (2 ^ k : ℝ) = 1 := by
  classical
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not,
    card_dyadicBlock]
  norm_num [Nat.cast_pow]

/-- Inverse transfer follows from a positive-density condition on every
pointwise failure.  No-divergence is neither needed nor sufficient for this
purely measure-theoretic implication. -/
theorem boxPointwise_of_boxAsDyadic_of_failureDensity {P : ℕ → Prop}
    (H : DyadicFailureDensityHypothesis P) (h : BoxAsDyadic P) :
    BoxPointwise P := by
  classical
  intro n hn
  by_contra hPn
  obtain ⟨δ, hδ, k₀, hk₀⟩ := H n hn hPn
  obtain ⟨k₁, hk₁⟩ := h (1 - δ / 2) (by linarith)
  let k := max k₀ k₁
  have hbad := hk₀ k (le_max_left k₀ k₁)
  have hgood := hk₁ k (le_max_right k₀ k₁)
  rw [BoxQuantDyadic] at hgood
  have hsum := boxQuantDyadic_good_add_bad k P
  dsimp only [k] at hbad hgood hsum
  linarith

/-- From scale `2` onwards, every member of a dyadic block differs from `2`. -/
lemma ne_two_of_mem_dyadicBlock {k n : ℕ} (hk : 2 ≤ k)
    (hn : n ∈ dyadicBlock k) : n ≠ 2 := by
  have hlo := lower_le_of_mem_dyadicBlock hn
  have hpow : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  norm_num at hpow
  omega

/-- A concrete density-one predicate which is false at the positive integer `2`. -/
theorem boxAsDyadic_ne_two : BoxAsDyadic (fun n => n ≠ 2) := by
  intro p hp
  refine ⟨2, fun k hk => boxQuantDyadic_of_forall hp.le ?_⟩
  intro n hn
  exact ne_two_of_mem_dyadicBlock hk hn

theorem not_boxPointwise_ne_two : ¬ BoxPointwise (fun n => n ≠ 2) := by
  intro h
  exact h 2 (by omega) rfl

/-- The inverse modal transfer is false even if every positive accelerated orbit
is assumed bounded: the arbitrary predicate in the counterexample is independent
of the orbit hypothesis. -/
theorem exists_boxAsDyadic_not_boxPointwise_of_noDivergentOrbit
    (_hD : NoDivergentOrbitHypothesis) :
    ∃ P : ℕ → Prop, BoxAsDyadic P ∧ ¬ BoxPointwise P :=
  ⟨fun n => n ≠ 2, boxAsDyadic_ne_two, not_boxPointwise_ne_two⟩

/-- Consequently there is no universal inverse-transfer theorem. -/
theorem not_universal_boxPointwise_transfer :
    ¬ (∀ P : ℕ → Prop, BoxAsDyadic P → BoxPointwise P) := by
  intro H
  exact not_boxPointwise_ne_two (H _ boxAsDyadic_ne_two)
end Modal

namespace Conditional
set_option warningAsError true

/-!
# Level 3: bounded orbits and effective Diophantine exclusion

This module is autonomous.  It separates three inputs which are sometimes
conflated in informal Collatz arguments:

* boundedness of every positive orbit;
* exclusion of positive periodic points other than `1` and `2`;
* a quantitative lower bound for a nonvanishing two-term logarithmic form.

The first two inputs imply convergence to the accelerated trivial cycle.  A
Baker-type lower bound gives a numerical obstruction to a positive cycle
equation, but is not by itself asserted to solve Collatz.  The additional
correction inequality and the extraction of a cycle equation are explicit.
-/


open Function

/-- A natural-valued deterministic orbit has one uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- A positive point having some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point belongs to the accelerated trivial cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- This is the actual boundedness hypothesis: every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- Positivity is inherited by every iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- A bounded deterministic orbit has a repeated value with ordered times. -/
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

/-- Boundedness and exclusion of nontrivial cycles force the orbit to reach
`1`.  The statement concerns a deterministic map and does not use compactness,
probability, or an unstated finite-verification hypothesis. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  have htriv := hcycles (T^[i] n) ⟨hi, p, hp, hper⟩
  rcases htriv with hone | htwo'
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

/-- Reaching a point already known to have a bounded orbit forces the whole
orbit, including its finite prefix, to be bounded. -/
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

/-- The accelerated Collatz map used in Levels 1 and 2. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbits of positive inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Both points of the accelerated two-cycle are positive periodic points. -/
theorem positivePeriodicPoint_one : PositivePeriodicPoint acceleratedStep 1 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

theorem positivePeriodicPoint_two : PositivePeriodicPoint acceleratedStep 2 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Reaching `1` is sufficient for accelerated-orbit boundedness. -/
theorem boundedOrbit_of_reachesOne {n : ℕ}
    (h : ReachesOne acceleratedStep n) : BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_reaches_bounded h accelerated_one_bounded

/-- The Level 3 no-divergence hypothesis, with no hidden assertion about
cycles and no restriction to almost every input. -/
def NoDivergentOrbitHypothesis : Prop :=
  EveryPositiveOrbitBounded acceleratedStep

/-- Conditional global convergence from boundedness and the trivial-cycle
classification. -/
theorem reachesOne_of_noDivergentOrbitHypothesis
    (hb : NoDivergentOrbitHypothesis)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycles acceleratedStep_two

/-- Under the trivial-cycle classification, global boundedness and global
convergence to `1` are equivalent. -/
theorem noDivergent_iff_reachesOne
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    NoDivergentOrbitHypothesis ↔
      ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  constructor
  · exact fun hb => reachesOne_of_noDivergentOrbitHypothesis hb hcycles
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)

/-- The exact integer cycle-equation interface.  It is deliberately an
addition on `ℕ`, not an equation involving truncated natural subtraction.
This is a purely algebraic predicate: by itself it carries no orbit, periodicity,
odd-count, or correction provenance, and `cycleEquation_scaled` exhibits
spurious solutions.  Only `canonicalCycleEquationExtraction` below ties these
data to an actual accelerated-Collatz orbit. -/
def CycleEquation (n k S c : ℕ) : Prop :=
  2 ^ k * n = 3 ^ S * n + c

/-- Both representatives of the `S = 1` trivial-cycle equation occur. -/
theorem cycleEquation_one : CycleEquation 1 2 1 1 := by
  norm_num [CycleEquation]

theorem cycleEquation_two : CycleEquation 2 2 1 2 := by
  norm_num [CycleEquation]

/-- A positive correction forces the power of two to exceed the power of
three, without assuming `S ≤ k`. -/
theorem pow_two_lt_of_cycleEquation {n k S c : ℕ}
    (_hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    3 ^ S < 2 ^ k := by
  unfold CycleEquation at h
  nlinarith

/-- In particular, `k = 0` is impossible for a positive equation of this
form, including the case `S = 0`. -/
theorem cycleEquation_k_pos {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) : 0 < k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst k
  have hlt := pow_two_lt_of_cycleEquation hn hc h
  simp only [pow_zero] at hlt
  have hge : 1 ≤ 3 ^ S := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- The two-term real logarithmic form attached to a cycle equation. -/
noncomputable def logGap (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

theorem log_two_pow (k : ℕ) :
    Real.log (((2 ^ k : ℕ) : ℝ)) = (k : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Real.log_pow]
  norm_num

theorem log_three_pow (S : ℕ) :
    Real.log (((3 ^ S : ℕ) : ℝ)) = (S : ℝ) * Real.log 3 := by
  rw [Nat.cast_pow, Real.log_pow]
  norm_num

theorem logGap_eq_log_div (k S : ℕ) :
    logGap k S = Real.log (((2 ^ k : ℕ) : ℝ) / ((3 ^ S : ℕ) : ℝ)) := by
  rw [Real.log_div (by positivity) (by positivity), log_two_pow, log_three_pow,
    logGap]

/-- The logarithmic form is positive for every positive cycle equation. -/
theorem logGap_pos_of_cycleEquation {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    0 < logGap k S := by
  have hpow : ((3 ^ S : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast pow_two_lt_of_cycleEquation hn hc h
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < ((3 ^ S : ℕ) : ℝ)) hpow
  rw [log_two_pow, log_three_pow] at hlog
  exact sub_pos.mpr hlog

/-- The exact strict upper bound for the logarithmic gap.  No comparison
`S ≤ k`, small-`Λ` case split, or natural subtraction is used. -/
theorem logGap_lt_of_cycleEquation {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    logGap k S < (c : ℝ) / ((n : ℝ) * ((3 ^ S : ℕ) : ℝ)) := by
  have hA : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hB : (0 : ℝ) < ((3 ^ S : ℕ) : ℝ) := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have heqR : ((2 ^ k : ℕ) : ℝ) * (n : ℝ) =
      ((3 ^ S : ℕ) : ℝ) * (n : ℝ) + (c : ℝ) := by
    exact_mod_cast h
  have hne : ((2 ^ k : ℕ) : ℝ) / ((3 ^ S : ℕ) : ℝ) ≠ 1 := by
    intro hdiv
    have hab := (div_eq_one_iff_eq hB.ne').mp hdiv
    rw [hab] at heqR
    nlinarith
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hA hB) hne
  rw [Real.log_div hA.ne' hB.ne', log_two_pow, log_three_pow] at hlog
  change (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 < _
  calc
    (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
        ((2 ^ k : ℕ) : ℝ) / ((3 ^ S : ℕ) : ℝ) - 1 := hlog
    _ = (c : ℝ) / ((n : ℝ) * ((3 ^ S : ℕ) : ℝ)) := by
      field_simp
      nlinarith

/-- A polynomially effective Baker-type lower bound.  The constants `C` and
`D` are data to the hypothesis; the definition does not claim that any
particular numerical constants have been proved here. -/
def BakerEffectiveGapHypothesis (C : ℝ) (D : ℝ) : Prop :=
  0 < C ∧ ∀ k S : ℕ, 0 < k → 2 ^ k ≠ 3 ^ S →
    C / (((max k S + 1 : ℕ) : ℝ) ^ D) ≤ |logGap k S|

/-- The explicit numerical obstruction imposed by an effective gap on any
positive solution of the exact cycle equation. -/
theorem baker_rigidity_of_cycleEquation {C : ℝ} {D : ℝ}
    (hB : BakerEffectiveGapHypothesis C D) {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    C * (n : ℝ) * ((3 ^ S : ℕ) : ℝ) <
      (c : ℝ) * (((max k S + 1 : ℕ) : ℝ) ^ D) := by
  have hk : 0 < k := cycleEquation_k_pos hn hc h
  have hpow : 3 ^ S < 2 ^ k := pow_two_lt_of_cycleEquation hn hc h
  have hne : 2 ^ k ≠ 3 ^ S := by omega
  have hlow := hB.2 k S hk hne
  rw [abs_of_pos (logGap_pos_of_cycleEquation hn hc h)] at hlow
  have hupper := logGap_lt_of_cycleEquation hn hc h
  have hlt := hlow.trans_lt hupper
  have hM : (0 : ℝ) < (((max k S + 1 : ℕ) : ℝ) ^ D) := by positivity
  have hden : (0 : ℝ) < (n : ℝ) * ((3 ^ S : ℕ) : ℝ) := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hcross := (div_lt_div_iff₀ hM hden).mp hlt
  nlinarith

/-- Equivalently, the effective gap gives an explicit upper bound on the
starting value of a positive cycle equation. -/
theorem baker_upper_bound_of_cycleEquation {C : ℝ} {D : ℝ}
    (hB : BakerEffectiveGapHypothesis C D) {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    (n : ℝ) < (c : ℝ) * (((max k S + 1 : ℕ) : ℝ) ^ D) /
      (C * ((3 ^ S : ℕ) : ℝ)) := by
  have hthree : (0 : ℝ) < ((3 ^ S : ℕ) : ℝ) := by positivity
  apply (lt_div_iff₀ (mul_pos hB.1 hthree)).2
  have hstrict := baker_rigidity_of_cycleEquation hB hn hc h
  nlinarith

/-- A chosen exact cycle-equation witness based at `n`.  Packaging the
indices and correction lets later hypotheses refer to this particular witness,
rather than to every integer solution of the same display equation. -/
structure CycleEquationWitness (n : ℕ) where
  k : ℕ
  S : ℕ
  c : ℕ
  correction_pos : 0 < c
  equation : CycleEquation n k S c

/-- A purely equational extraction interface: every positive periodic point
outside `{1, 2}` yields a chosen positive exact cycle equation.  The interface
itself does not require the returned data to come from the orbit of `T`, so it
is not, by itself, a dynamics-to-arithmetic bridge.  Only
`canonicalCycleEquationExtraction` below selects an actual positive period and
uses its `cycleOdds` and `cycleCorrection`, thereby incorporating the dynamical
provenance.  Such dynamical provenance is not automatic for an arbitrary
extraction or map. -/
def NontrivialCycleEquationExtraction (T : ℕ → ℕ) : Type :=
  ∀ x : ℕ, PositivePeriodicPoint T x → 2 < x → CycleEquationWitness x

/-- A quantitative correction inequality for the canonical witness selected
by `hextract`.  This dependency is essential: quantifying over arbitrary
integer solutions would include spurious dilations of the trivial equation. -/
def NontrivialCycleExclusionBound {T : ℕ → ℕ} (C : ℝ) (D : ℝ)
    (hextract : NontrivialCycleEquationExtraction T) : Prop :=
  ∀ x : ℕ, ∀ hx : PositivePeriodicPoint T x, ∀ hx2 : 2 < x,
    let w := hextract x hx hx2
    (w.c : ℝ) * (((max w.k w.S + 1 : ℕ) : ℝ) ^ D) ≤
      C * (x : ℝ) * ((3 ^ w.S : ℕ) : ℝ)

/-- A single positive cycle equation is incompatible with its reverse
explicit correction bound and the effective gap. -/
theorem no_cycleEquation_of_baker_of_exclusion {C : ℝ} {D : ℝ}
    (hB : BakerEffectiveGapHypothesis C D) {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (heq : CycleEquation n k S c)
    (hbound : (c : ℝ) * (((max k S + 1 : ℕ) : ℝ) ^ D) ≤
      C * (n : ℝ) * ((3 ^ S : ℕ) : ℝ)) : False := by
  have hstrict := baker_rigidity_of_cycleEquation hB hn hc heq
  nlinarith

/-- Conditional no-nontrivial-cycle theorem, using the same extracted
witness in the equation and in the correction bound. -/
theorem onlyTrivialPositiveCycles_of_baker {C : ℝ} {D : ℝ}
    (hB : BakerEffectiveGapHypothesis C D)
    (hextract : NontrivialCycleEquationExtraction acceleratedStep)
    (hexclude : NontrivialCycleExclusionBound C D hextract) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  by_cases hx2 : x ≤ 2
  · have hxpos := hx.1
    omega
  · have hxgt : 2 < x := by omega
    let w := hextract x hx hxgt
    have hstrict := baker_rigidity_of_cycleEquation hB hx.1 w.correction_pos w.equation
    have hbound : (w.c : ℝ) * (((max w.k w.S + 1 : ℕ) : ℝ) ^ D) ≤
        C * (x : ℝ) * ((3 ^ w.S : ℕ) : ℝ) := hexclude x hx hxgt
    nlinarith

/-- Conditional global convergence: bounded positive orbits, the effective
gap, the exact cycle-equation extraction, and its explicit correction
exclusion imply that every positive input reaches `1`. -/
theorem reachesOne_of_noDivergent_and_baker {C : ℝ} {D : ℝ}
    (hb : NoDivergentOrbitHypothesis)
    (hB : BakerEffectiveGapHypothesis C D)
    (hextract : NontrivialCycleEquationExtraction acceleratedStep)
    (hexclude : NontrivialCycleExclusionBound C D hextract) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_noDivergentOrbitHypothesis hb
    (onlyTrivialPositiveCycles_of_baker hB hextract hexclude)

/-- Every `n` is an abstract integer solution with `(k, S, c) = (2, 1, n)`.
Most of these are not accelerated Collatz cycle witnesses. -/
theorem cycleEquation_scaled (n : ℕ) : CycleEquation n 2 1 n := by
  norm_num [CycleEquation]; omega

/-- Restricting a universal exclusion bound to `2 < n` does not repair it:
the scaled abstract solution at `n = 3` already contradicts Baker rigidity.
Thus an exclusion bound must be tied to actual extracted cycle data. -/
theorem baker_incompatible_with_universal_nontrivial_exclusion {C : ℝ} {D : ℝ}
    (hB : BakerEffectiveGapHypothesis C D)
    (hall : ∀ n k S c : ℕ, 0 < n → 0 < c → 2 < n → CycleEquation n k S c →
      (c : ℝ) * (((max k S + 1 : ℕ) : ℝ) ^ D) ≤
        C * (n : ℝ) * ((3 ^ S : ℕ) : ℝ)) : False := by
  exact no_cycleEquation_of_baker_of_exclusion hB
    (by norm_num : 0 < (3 : ℕ)) (by norm_num : 0 < (3 : ℕ))
    (cycleEquation_scaled 3) (hall 3 2 1 3 (by norm_num) (by norm_num) (by norm_num)
      (cycleEquation_scaled 3))

/-- The correction `c` in this module is not a small-period parameter.  In
particular, an assumption `c ≤ 1` cannot be imposed on all trivial-cycle
representatives: the representative based at `2` has correction `2`. -/
theorem cycleEquation_with_correction_two :
    ∃ n k S : ℕ, CycleEquation n k S 2 :=
  ⟨2, 2, 1, cycleEquation_two⟩
end Conditional


/-- Public aliases matching the Level 1/2 conventions. -/
def NoDivergentOrbitHypothesis : Prop := Modal.NoDivergentOrbitHypothesis
def BoxPointwise (P : ℕ → Prop) : Prop := Modal.BoxPointwise P
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop :=
  Modal.BoxQuantDyadic k p P
def BoxAsDyadic (P : ℕ → Prop) : Prop := Modal.BoxAsDyadic P
def BoxAsDyadicFamily (P : ℕ → ℕ → Prop) : Prop :=
  Modal.BoxAsDyadicFamily P
def BoxPointwiseTransferHypothesis (P : ℕ → Prop) : Prop :=
  Modal.BoxPointwiseTransferHypothesis P

/-- Pointwise necessity implies asymptotic dyadic necessity. -/
theorem boxAsDyadic_of_boxPointwise {P : ℕ → Prop}
    (hP : BoxPointwise P) : BoxAsDyadic P :=
  Modal.boxAsDyadic_of_boxPointwise hP

/-- The inverse direction is retained only as an explicit [H] interface. -/
theorem boxPointwise_of_boxAsDyadic {P : ℕ → Prop}
    (H : BoxPointwiseTransferHypothesis P) (h : BoxAsDyadic P) :
    BoxPointwise P :=
  Modal.boxPointwise_of_boxAsDyadic H h

/-- Real-parameter effective Baker hypothesis, with a real power in its bound. -/
def BakerEffectiveGapHypothesis (c κ : ℝ) : Prop :=
  Conditional.BakerEffectiveGapHypothesis c κ

/-- Canonical extraction: period, odd count and exact correction all come from
one and the same periodic point. -/
noncomputable def canonicalCycleEquationExtraction :
    Conditional.NontrivialCycleEquationExtraction Conditional.acceleratedStep := by
  intro x hx _hx2
  let p := Classical.choose hx.2
  have hp : 0 < p := (Classical.choose_spec hx.2).1
  have hper : Conditional.acceleratedStep^[p] x = x :=
    (Classical.choose_spec hx.2).2
  exact {
    k := p
    S := cycleOdds x p
    c := cycleCorrection x p
    correction_pos := cycleCorrection_pos_of_cycleOdds_pos
      (cycleOdds_pos_of_cycle hx.1 hp hper)
    equation := by
      change 2 ^ p * x = 3 ^ cycleOdds x p * x + cycleCorrection x p
      exact cycle_eq_add hper
  }

/-- The open correction-exclusion inequality for the canonical cycle witness. -/
def NontrivialCycleExclusionBound (c κ : ℝ) : Prop :=
  Conditional.NontrivialCycleExclusionBound c κ canonicalCycleEquationExtraction

/-- [C] No positive periodic point outside the trivial two-cycle can satisfy
both the effective Baker gap and the witness-specific correction exclusion. -/
theorem no_nontrivial_cycle_of_diophantine_gap {c κ : ℝ}
    (hB : BakerEffectiveGapHypothesis c κ)
    (hexclude : NontrivialCycleExclusionBound c κ) :
    Conditional.OnlyTrivialPositiveCycles Conditional.acceleratedStep :=
  Conditional.onlyTrivialPositiveCycles_of_baker hB
    canonicalCycleEquationExtraction hexclude

/-- [C] Global convergence from no-divergence and effective Diophantine rigidity. -/
theorem collatz_global_convergence_of_rigidity
    (hb : NoDivergentOrbitHypothesis) {c κ : ℝ}
    (hB : BakerEffectiveGapHypothesis c κ)
    (hexclude : NontrivialCycleExclusionBound c κ) :
    ∀ n : ℕ, 0 < n → Conditional.ReachesOne Conditional.acceleratedStep n := by
  have hb' : Conditional.NoDivergentOrbitHypothesis := by
    intro n hn
    exact hb n hn
  exact Conditional.reachesOne_of_noDivergent_and_baker hb' hB
    canonicalCycleEquationExtraction hexclude


end CollatzDiophantineRigidity

-- Mechanical dependency audit of every public named theorem/lemma.
#print axioms CollatzDiophantineRigidity.acceleratedOrbit_zero
#print axioms CollatzDiophantineRigidity.acceleratedOrbit_succ
#print axioms CollatzDiophantineRigidity.cycleCorrectionZ_zero
#print axioms CollatzDiophantineRigidity.cycleCorrectionZ_succ_of_even
#print axioms CollatzDiophantineRigidity.cycleCorrectionZ_succ_of_odd
#print axioms CollatzDiophantineRigidity.cycleOdds_zero
#print axioms CollatzDiophantineRigidity.cycleOdds_succ_of_even
#print axioms CollatzDiophantineRigidity.cycleOdds_succ_of_odd
#print axioms CollatzDiophantineRigidity.two_pow_mul_orbit_eq_three_pow_mul_add_correctionZ
#print axioms CollatzDiophantineRigidity.cycleCorrection_zero
#print axioms CollatzDiophantineRigidity.cycleCorrection_succ_of_even
#print axioms CollatzDiophantineRigidity.cycleCorrection_succ_of_odd
#print axioms CollatzDiophantineRigidity.natCast_cycleCorrection
#print axioms CollatzDiophantineRigidity.cycleCorrectionZ_nonneg
#print axioms CollatzDiophantineRigidity.cycleOdds_le
#print axioms CollatzDiophantineRigidity.acceleratedStep_pos
#print axioms CollatzDiophantineRigidity.acceleratedOrbit_pos
#print axioms CollatzDiophantineRigidity.cycleCorrectionZ_eq_zero_of_cycleOdds_eq_zero
#print axioms CollatzDiophantineRigidity.cycleCorrection_eq_zero_of_cycleOdds_eq_zero
#print axioms CollatzDiophantineRigidity.cycle_eq_addZ
#print axioms CollatzDiophantineRigidity.cycle_eq_subZ
#print axioms CollatzDiophantineRigidity.cycle_eq_add
#print axioms CollatzDiophantineRigidity.cycle_eq_sub
#print axioms CollatzDiophantineRigidity.cycle_eq_add_real
#print axioms CollatzDiophantineRigidity.cycle_eq_sub_real
#print axioms CollatzDiophantineRigidity.three_pow_le_two_pow_of_cycle
#print axioms CollatzDiophantineRigidity.cycleCorrection_pos_iff_gap_pos
#print axioms CollatzDiophantineRigidity.cycle_exp_ratio
#print axioms CollatzDiophantineRigidity.cycle_log_gap
#print axioms CollatzDiophantineRigidity.cycleOdds_pos_of_cycle
#print axioms CollatzDiophantineRigidity.zero_time_closed_and_cycleOdds_zero
#print axioms CollatzDiophantineRigidity.zero_orbit_closed_and_cycleOdds_zero
#print axioms CollatzDiophantineRigidity.acceleratedStep_castZ_of_even
#print axioms CollatzDiophantineRigidity.acceleratedStep_castZ_of_odd
#print axioms CollatzDiophantineRigidity.two_mul_acceleratedStep_castZ_of_even
#print axioms CollatzDiophantineRigidity.two_mul_acceleratedStep_castZ_of_odd
#print axioms CollatzDiophantineRigidity.trivial_cycle_one_odd_step_at_zero
#print axioms CollatzDiophantineRigidity.trivial_cycle_two_odd_step_at_one
#print axioms CollatzDiophantineRigidity.trivial_cycle_from_one
#print axioms CollatzDiophantineRigidity.trivial_cycle_from_two
#print axioms CollatzDiophantineRigidity.cycleCorrection_pos_of_cycleOdds_pos
#print axioms CollatzDiophantineRigidity.cycleCorrection_le
#print axioms CollatzDiophantineRigidity.exists_correction_eq_two_pow_of_cycleOdds_eq_one
#print axioms CollatzDiophantineRigidity.single_odd_cycle_classify
#print axioms CollatzDiophantineRigidity.single_odd_cycle_values
#print axioms CollatzDiophantineRigidity.single_odd_cycle_eq_one_of_odd
#print axioms CollatzDiophantineRigidity.diophantineLambda_pos
#print axioms CollatzDiophantineRigidity.cycle_le_correction_ratio
#print axioms CollatzDiophantineRigidity.cycleCorrection_scaled_bound
#print axioms CollatzDiophantineRigidity.cycleCorrection_bound
#print axioms CollatzDiophantineRigidity.cycle_le_sharp_correction_ratio
#print axioms CollatzDiophantineRigidity.LogReduction.cycle_log_gap_int
#print axioms CollatzDiophantineRigidity.LogReduction.cycle_log_gap
#print axioms CollatzDiophantineRigidity.LogReduction.cycle_scaled_log_gap_int
#print axioms CollatzDiophantineRigidity.LogReduction.two_div_three_lt_log_two
#print axioms CollatzDiophantineRigidity.LogReduction.one_lt_log_three
#print axioms CollatzDiophantineRigidity.LogReduction.four_div_three_lt_log_four
#print axioms CollatzDiophantineRigidity.LogReduction.naive_log_lt_div_three_false
#print axioms CollatzDiophantineRigidity.LogReduction.zero_period_cycle_counterexample
#print axioms CollatzDiophantineRigidity.Modal.dyadicBlock_eq_image
#print axioms CollatzDiophantineRigidity.Modal.card_dyadicBlock
#print axioms CollatzDiophantineRigidity.Modal.one_le_of_mem_dyadicBlock
#print axioms CollatzDiophantineRigidity.Modal.lower_le_of_mem_dyadicBlock
#print axioms CollatzDiophantineRigidity.Modal.boxQuantDyadic_of_forall
#print axioms CollatzDiophantineRigidity.Modal.boxQuantDyadic_of_boxPointwise
#print axioms CollatzDiophantineRigidity.Modal.boxAsDyadic_of_boxPointwise
#print axioms CollatzDiophantineRigidity.Modal.boxQuantDyadic_mono
#print axioms CollatzDiophantineRigidity.Modal.boxAsDyadic_mono
#print axioms CollatzDiophantineRigidity.Modal.boxAsDyadic_of_family
#print axioms CollatzDiophantineRigidity.Modal.boxAsDyadic_exists_of_family
#print axioms CollatzDiophantineRigidity.Modal.exists_mem_of_boxQuantDyadic
#print axioms CollatzDiophantineRigidity.Modal.eventually_exists_mem_of_boxAsDyadic
#print axioms CollatzDiophantineRigidity.Modal.boxPointwise_of_boxAsDyadic
#print axioms CollatzDiophantineRigidity.Modal.boxQuantDyadic_good_add_bad
#print axioms CollatzDiophantineRigidity.Modal.boxPointwise_of_boxAsDyadic_of_failureDensity
#print axioms CollatzDiophantineRigidity.Modal.ne_two_of_mem_dyadicBlock
#print axioms CollatzDiophantineRigidity.Modal.boxAsDyadic_ne_two
#print axioms CollatzDiophantineRigidity.Modal.not_boxPointwise_ne_two
#print axioms CollatzDiophantineRigidity.Modal.exists_boxAsDyadic_not_boxPointwise_of_noDivergentOrbit
#print axioms CollatzDiophantineRigidity.Modal.not_universal_boxPointwise_transfer
#print axioms CollatzDiophantineRigidity.Conditional.iterate_pos
#print axioms CollatzDiophantineRigidity.Conditional.exists_lt_iterate_eq_of_boundedOrbit
#print axioms CollatzDiophantineRigidity.Conditional.boundedOrbit_meets_positive_period
#print axioms CollatzDiophantineRigidity.Conditional.reachesOne_of_boundedOrbit
#print axioms CollatzDiophantineRigidity.Conditional.boundedOrbit_of_period
#print axioms CollatzDiophantineRigidity.Conditional.boundedOrbit_of_reaches_bounded
#print axioms CollatzDiophantineRigidity.Conditional.acceleratedStep_pos
#print axioms CollatzDiophantineRigidity.Conditional.acceleratedStep_one
#print axioms CollatzDiophantineRigidity.Conditional.acceleratedStep_two
#print axioms CollatzDiophantineRigidity.Conditional.positivePeriodicPoint_one
#print axioms CollatzDiophantineRigidity.Conditional.positivePeriodicPoint_two
#print axioms CollatzDiophantineRigidity.Conditional.accelerated_one_bounded
#print axioms CollatzDiophantineRigidity.Conditional.boundedOrbit_of_reachesOne
#print axioms CollatzDiophantineRigidity.Conditional.reachesOne_of_noDivergentOrbitHypothesis
#print axioms CollatzDiophantineRigidity.Conditional.noDivergent_iff_reachesOne
#print axioms CollatzDiophantineRigidity.Conditional.cycleEquation_one
#print axioms CollatzDiophantineRigidity.Conditional.cycleEquation_two
#print axioms CollatzDiophantineRigidity.Conditional.pow_two_lt_of_cycleEquation
#print axioms CollatzDiophantineRigidity.Conditional.cycleEquation_k_pos
#print axioms CollatzDiophantineRigidity.Conditional.log_two_pow
#print axioms CollatzDiophantineRigidity.Conditional.log_three_pow
#print axioms CollatzDiophantineRigidity.Conditional.logGap_eq_log_div
#print axioms CollatzDiophantineRigidity.Conditional.logGap_pos_of_cycleEquation
#print axioms CollatzDiophantineRigidity.Conditional.logGap_lt_of_cycleEquation
#print axioms CollatzDiophantineRigidity.Conditional.baker_rigidity_of_cycleEquation
#print axioms CollatzDiophantineRigidity.Conditional.baker_upper_bound_of_cycleEquation
#print axioms CollatzDiophantineRigidity.Conditional.no_cycleEquation_of_baker_of_exclusion
#print axioms CollatzDiophantineRigidity.Conditional.onlyTrivialPositiveCycles_of_baker
#print axioms CollatzDiophantineRigidity.Conditional.reachesOne_of_noDivergent_and_baker
#print axioms CollatzDiophantineRigidity.Conditional.cycleEquation_scaled
#print axioms CollatzDiophantineRigidity.Conditional.baker_incompatible_with_universal_nontrivial_exclusion
#print axioms CollatzDiophantineRigidity.Conditional.cycleEquation_with_correction_two
#print axioms CollatzDiophantineRigidity.boxAsDyadic_of_boxPointwise
#print axioms CollatzDiophantineRigidity.boxPointwise_of_boxAsDyadic
#print axioms CollatzDiophantineRigidity.no_nontrivial_cycle_of_diophantine_gap
#print axioms CollatzDiophantineRigidity.collatz_global_convergence_of_rigidity
