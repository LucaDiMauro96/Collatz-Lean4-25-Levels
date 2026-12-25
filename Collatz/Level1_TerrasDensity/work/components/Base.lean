import Mathlib

/-!
# A small, standalone foundation for accelerated Collatz dynamics

This file deliberately proves only unconditional elementary facts.  In particular,
no global Collatz assertion is made.  The Cesàro and boundedness definitions are
provided so that more advanced results can use precisely the same conventions.
-/

namespace CollatzDeltaErgodic

/-- The ordinary Collatz map on the natural numbers. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The accelerated orbit, with `acceleratedOrbit n 0 = n`. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The infinite accelerated parity vector. -/
def parityVector (n : ℕ) : ℕ → Bool := fun k => oddBit (acceleratedOrbit n k)

/-- The unilateral shift on Boolean sequences. -/
def shift (ω : ℕ → Bool) : ℕ → Bool := fun k => ω (k + 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if parityVector n k = true then 1 else 0

/-- The finite Cesàro mean of the accelerated parity observable. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The critical exponent, written with real powers in mind. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The accelerated orbit has an explicit finite bound. -/
def OrbitBounded (n : ℕ) : Prop := ∃ B : ℕ, ∀ k : ℕ, acceleratedOrbit n k ≤ B

/-- The accelerated orbit reaches the trivial cycle. -/
def ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, acceleratedOrbit n k = 1

@[simp] theorem oddBit_eq_true (n : ℕ) : oddBit n = true ↔ n % 2 = 1 := by
  simp [oddBit]

@[simp] theorem oddBit_zero : oddBit 0 = false := by decide

@[simp] theorem oddBit_one : oddBit 1 = true := by decide

theorem collatzStep_of_even {n : ℕ} (h : n % 2 = 0) :
    collatzStep n = n / 2 := by
  simp [collatzStep, h]

theorem collatzStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    collatzStep n = 3 * n + 1 := by
  simp [collatzStep, h]

theorem acceleratedStep_of_even {n : ℕ} (h : n % 2 = 0) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, h]

theorem acceleratedStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  simp [acceleratedStep, h]

/-- On even input the classical and accelerated steps agree. -/
theorem collatzStep_eq_acceleratedStep_of_even {n : ℕ} (h : n % 2 = 0) :
    collatzStep n = acceleratedStep n := by
  simp [collatzStep, acceleratedStep, h]

/-- On odd input one classical odd step is twice the accelerated step. -/
theorem collatzStep_eq_two_mul_acceleratedStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    collatzStep n = 2 * acceleratedStep n := by
  rw [collatzStep_of_odd h, acceleratedStep_of_odd h]
  omega

/-- Two classical steps implement one accelerated step when the input is odd. -/
theorem collatzStep_collatzStep_of_odd {n : ℕ} (h : n % 2 = 1) :
    collatzStep (collatzStep n) = acceleratedStep n := by
  rw [collatzStep_of_odd h]
  have heven : (3 * n + 1) % 2 = 0 := by omega
  rw [collatzStep_of_even heven, acceleratedStep_of_odd h]

theorem collatzStep_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  by_cases h : n % 2 = 0
  · rw [collatzStep_of_even h]
    omega
  · have ho : n % 2 = 1 := by omega
    rw [collatzStep_of_odd ho]
    omega

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : n % 2 = 0
  · rw [acceleratedStep_of_even h]
    omega
  · have ho : n % 2 = 1 := by omega
    rw [acceleratedStep_of_odd ho]
    omega

/-- The elementary one-step estimate from the brief, over natural numbers. -/
theorem acceleratedStep_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    acceleratedStep n ≤ 2 * n := by
  by_cases h : n % 2 = 0
  · rw [acceleratedStep_of_even h]
    omega
  · have ho : n % 2 = 1 := by omega
    rw [acceleratedStep_of_odd ho]
    omega

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

/-- Peel an application of the step off the end of an orbit. -/
theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Peel an application of the step off the beginning of an orbit. -/
theorem acceleratedOrbit_succ' (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

/-- Additivity of orbit time. -/
theorem acceleratedOrbit_add (n : ℕ) (m k : ℕ) :
    acceleratedOrbit n (m + k) = acceleratedOrbit (acceleratedOrbit n m) k := by
  simpa [acceleratedOrbit, Nat.add_comm] using
    (Function.iterate_add_apply acceleratedStep k m n)

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [show k + 1 = k + 1 by rfl, acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- The shift--orbit commutation identity is definitional up to iterate additivity. -/
theorem shift_parityVector (n : ℕ) :
    shift (parityVector n) = parityVector (acceleratedStep n) := by
  funext k
  exact congrArg oddBit (Function.iterate_succ_apply acceleratedStep k n)

@[simp] theorem oddCount_zero (n : ℕ) : oddCount n 0 = 0 := by
  simp [oddCount]

theorem oddCount_succ (n : ℕ) (N : ℕ) :
    oddCount n (N + 1) = oddCount n N +
      (if parityVector n N = true then 1 else 0) := by
  unfold oddCount
  rw [Finset.sum_range_succ]

theorem oddCount_le_length (n : ℕ) (N : ℕ) : oddCount n N ≤ N := by
  unfold oddCount
  calc
    (∑ k ∈ Finset.range N, if parityVector n k = true then 1 else 0) ≤
        ∑ _k ∈ Finset.range N, 1 := by
      apply Finset.sum_le_sum
      intro k hk
      split <;> omega
    _ = N := by simp

@[simp] theorem cesaroMean_zero (n : ℕ) : cesaroMean n 0 = 0 := by
  simp [cesaroMean]

theorem cesaroMean_nonneg (n : ℕ) (N : ℕ) : 0 ≤ cesaroMean n N := by
  unfold cesaroMean
  positivity

theorem cesaroMean_le_one (n : ℕ) (N : ℕ) : cesaroMean n N ≤ 1 := by
  by_cases hN : N = 0
  · simp [hN]
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
    rw [cesaroMean, div_le_one₀ hNpos]
    exact_mod_cast oddCount_le_length n N

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos log_two_pos log_three_pos

theorem thetaCrit_lt_one : thetaCrit < 1 := by
  rw [thetaCrit, div_lt_one log_three_pos]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem thetaCrit_mem_Ioo : thetaCrit ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨thetaCrit_pos, thetaCrit_lt_one⟩

/-- The defining identity of the critical exponent. -/
theorem three_rpow_thetaCrit : (3 : ℝ) ^ thetaCrit = 2 := by
  calc
    (3 : ℝ) ^ thetaCrit = Real.exp (Real.log 3 * thetaCrit) :=
      Real.rpow_def_of_pos (by norm_num) thetaCrit
    _ = Real.exp (Real.log 2) := by
      congr 1
      simp only [thetaCrit]
      field_simp [ne_of_gt log_three_pos]
    _ = 2 := Real.exp_log (by norm_num)

/-- The numerical comparison in the brief is true: `log 4 > log 3` proves it. -/
theorem half_lt_thetaCrit : (1 / 2 : ℝ) < thetaCrit := by
  have h34 : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    calc
      Real.log 4 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      _ = (2 : ℕ) * Real.log 2 := Real.log_pow 2 2
      _ = 2 * Real.log 2 := by norm_num
  rw [thetaCrit, lt_div_iff₀ log_three_pos]
  rw [h4] at h34
  linarith

@[simp] theorem collatzStep_one : collatzStep 1 = 4 := by
  norm_num [collatzStep]

@[simp] theorem collatzStep_four : collatzStep 4 = 2 := by
  norm_num [collatzStep]

@[simp] theorem collatzStep_two : collatzStep 2 = 1 := by
  norm_num [collatzStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- The accelerated trivial cycle has period two. -/
theorem acceleratedOrbit_one_add_two (k : ℕ) :
    acceleratedOrbit 1 (k + 2) = acceleratedOrbit 1 k := by
  induction k with
  | zero => norm_num [acceleratedOrbit_succ]
  | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, acceleratedOrbit_succ, ih]
      exact (acceleratedOrbit_succ 1 k).symm

/-- Every point of the accelerated trivial cycle is at most `2`. -/
theorem acceleratedOrbit_one_le_two (k : ℕ) : acceleratedOrbit 1 k ≤ 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      match k with
      | 0 => simp
      | 1 => norm_num [acceleratedOrbit_succ]
      | k + 2 =>
          rw [acceleratedOrbit_one_add_two]
          exact ih k (by omega)

/-- A finite prefix has a (very simple) uniform upper bound. -/
theorem exists_prefix_bound (n k : ℕ) :
    ∃ B : ℕ, ∀ j : ℕ, j < k → acceleratedOrbit n j ≤ B := by
  refine ⟨∑ j ∈ Finset.range k, acceleratedOrbit n j, ?_⟩
  intro j hj
  exact Finset.single_le_sum (fun i hi => Nat.zero_le (acceleratedOrbit n i))
    (Finset.mem_range.mpr hj)

/-- Reaching `1` is sufficient for boundedness; no unproved cycle exclusion is used. -/
theorem orbitBounded_of_reachesOne {n : ℕ} (h : ReachesOne n) : OrbitBounded n := by
  rcases h with ⟨k, hk⟩
  rcases exists_prefix_bound n k with ⟨B, hB⟩
  refine ⟨max B 2, ?_⟩
  intro j
  by_cases hj : j < k
  · exact (hB j hj).trans (le_max_left B 2)
  · have hjk : j = k + (j - k) := by omega
    have hiter : acceleratedOrbit n j = acceleratedOrbit 1 (j - k) := by
      calc
        acceleratedOrbit n j = acceleratedOrbit n (k + (j - k)) := congrArg _ hjk
        _ = acceleratedOrbit (acceleratedOrbit n k) (j - k) :=
          acceleratedOrbit_add n k (j - k)
        _ = acceleratedOrbit 1 (j - k) := by rw [hk]
    rw [hiter]
    exact (acceleratedOrbit_one_le_two (j - k)).trans (le_max_right B 2)

theorem reachesOne_one : ReachesOne 1 := ⟨0, rfl⟩

theorem reachesOne_two : ReachesOne 2 := by
  refine ⟨1, ?_⟩
  norm_num [acceleratedOrbit_succ]

theorem reachesOne_four : ReachesOne 4 := by
  refine ⟨2, ?_⟩
  norm_num [acceleratedOrbit_succ, acceleratedStep]

theorem orbitBounded_one : OrbitBounded 1 := orbitBounded_of_reachesOne reachesOne_one

theorem orbitBounded_two : OrbitBounded 2 := orbitBounded_of_reachesOne reachesOne_two

theorem orbitBounded_four : OrbitBounded 4 := orbitBounded_of_reachesOne reachesOne_four

end CollatzDeltaErgodic

-- Audit every public theorem in this module.
#print axioms CollatzDeltaErgodic.oddBit_eq_true
#print axioms CollatzDeltaErgodic.oddBit_zero
#print axioms CollatzDeltaErgodic.oddBit_one
#print axioms CollatzDeltaErgodic.collatzStep_of_even
#print axioms CollatzDeltaErgodic.collatzStep_of_odd
#print axioms CollatzDeltaErgodic.acceleratedStep_of_even
#print axioms CollatzDeltaErgodic.acceleratedStep_of_odd
#print axioms CollatzDeltaErgodic.collatzStep_eq_acceleratedStep_of_even
#print axioms CollatzDeltaErgodic.collatzStep_eq_two_mul_acceleratedStep_of_odd
#print axioms CollatzDeltaErgodic.collatzStep_collatzStep_of_odd
#print axioms CollatzDeltaErgodic.collatzStep_pos
#print axioms CollatzDeltaErgodic.acceleratedStep_pos
#print axioms CollatzDeltaErgodic.acceleratedStep_le_two_mul
#print axioms CollatzDeltaErgodic.acceleratedOrbit_zero
#print axioms CollatzDeltaErgodic.acceleratedOrbit_succ
#print axioms CollatzDeltaErgodic.acceleratedOrbit_succ'
#print axioms CollatzDeltaErgodic.acceleratedOrbit_add
#print axioms CollatzDeltaErgodic.acceleratedOrbit_pos
#print axioms CollatzDeltaErgodic.shift_parityVector
#print axioms CollatzDeltaErgodic.oddCount_zero
#print axioms CollatzDeltaErgodic.oddCount_succ
#print axioms CollatzDeltaErgodic.oddCount_le_length
#print axioms CollatzDeltaErgodic.cesaroMean_zero
#print axioms CollatzDeltaErgodic.cesaroMean_nonneg
#print axioms CollatzDeltaErgodic.cesaroMean_le_one
#print axioms CollatzDeltaErgodic.log_two_pos
#print axioms CollatzDeltaErgodic.log_three_pos
#print axioms CollatzDeltaErgodic.thetaCrit_pos
#print axioms CollatzDeltaErgodic.thetaCrit_lt_one
#print axioms CollatzDeltaErgodic.thetaCrit_mem_Ioo
#print axioms CollatzDeltaErgodic.three_rpow_thetaCrit
#print axioms CollatzDeltaErgodic.half_lt_thetaCrit
#print axioms CollatzDeltaErgodic.collatzStep_one
#print axioms CollatzDeltaErgodic.collatzStep_four
#print axioms CollatzDeltaErgodic.collatzStep_two
#print axioms CollatzDeltaErgodic.acceleratedStep_one
#print axioms CollatzDeltaErgodic.acceleratedStep_two
#print axioms CollatzDeltaErgodic.acceleratedOrbit_one_add_two
#print axioms CollatzDeltaErgodic.acceleratedOrbit_one_le_two
#print axioms CollatzDeltaErgodic.exists_prefix_bound
#print axioms CollatzDeltaErgodic.orbitBounded_of_reachesOne
#print axioms CollatzDeltaErgodic.reachesOne_one
#print axioms CollatzDeltaErgodic.reachesOne_two
#print axioms CollatzDeltaErgodic.reachesOne_four
#print axioms CollatzDeltaErgodic.orbitBounded_one
#print axioms CollatzDeltaErgodic.orbitBounded_two
#print axioms CollatzDeltaErgodic.orbitBounded_four
