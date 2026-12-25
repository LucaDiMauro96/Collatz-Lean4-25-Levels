import Mathlib

set_option warningAsError true

/-!
# Exact-time ordinary/accelerated Collatz simulation

This component proves simulations and conditional equivalences only.  It does
not assert either Collatz conjecture.
-/

namespace CollatzBitPotential

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated state at exact time `k`. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The number of odd accelerated states at times `0, ..., k - 1`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0

/-- The ordinary, unaccelerated Collatz step. -/
def standardStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The ordinary state at exact time `m`. -/
def standardOrbit (n m : ℕ) : ℕ := standardStep^[m] n

/-- Number of ordinary steps simulated by one accelerated step. -/
def acceleratedStepDuration (n : ℕ) : ℕ := if Even n then 1 else 2

/-- Exact ordinary duration of the first `k` accelerated steps. -/
def acceleratedTime (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, acceleratedStepDuration (acceleratedOrbit n i)

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem standardOrbit_zero (n : ℕ) : standardOrbit n 0 = n := rfl

theorem standardOrbit_succ (n m : ℕ) :
    standardOrbit n (m + 1) = standardStep (standardOrbit n m) := by
  exact Function.iterate_succ_apply' standardStep m n

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) = cycleOdds n k +
      if Odd (acceleratedOrbit n k) then 1 else 0 := rfl

@[simp] theorem acceleratedTime_zero (n : ℕ) : acceleratedTime n 0 = 0 := by
  simp [acceleratedTime]

theorem acceleratedTime_succ (n k : ℕ) :
    acceleratedTime n (k + 1) = acceleratedTime n k +
      acceleratedStepDuration (acceleratedOrbit n k) := by
  simp [acceleratedTime, Finset.sum_range_succ]

/-- A generic exact-time simulation by variable-duration blocks. -/
theorem iterate_sum_durations {α : Type*} (f g : α → α) (d : α → ℕ)
    (h : ∀ x, f^[d x] x = g x) (x : α) (k : ℕ) :
    f^[∑ i ∈ Finset.range k, d (g^[i] x)] x = g^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_comm, Function.iterate_add_apply,
        ih, h, Function.iterate_succ_apply']

/-- An even accelerated step is one ordinary step; an odd one is two. -/
theorem standardOrbit_acceleratedStepDuration (n : ℕ) :
    standardOrbit n (acceleratedStepDuration n) = acceleratedStep n := by
  by_cases h : Even n
  · have hn : n % 2 = 0 := Nat.even_iff.mp h
    simp [standardOrbit, acceleratedStepDuration, h, standardStep,
      acceleratedStep, hn]
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    have hn : n % 2 = 1 := Nat.odd_iff.mp ho
    have h3 : (3 * n + 1) % 2 = 0 := by omega
    simp [standardOrbit, acceleratedStepDuration, h, standardStep,
      acceleratedStep, hn, h3, Function.iterate_succ_apply]

/-- Exact-time embedding of every finite accelerated prefix. -/
theorem standardOrbit_acceleratedTime (n k : ℕ) :
    standardOrbit n (acceleratedTime n k) = acceleratedOrbit n k := by
  simpa [standardOrbit, acceleratedOrbit, acceleratedTime] using
    iterate_sum_durations standardStep acceleratedStep acceleratedStepDuration
      standardOrbit_acceleratedStepDuration n k

/-- The parity-dependent duration is one plus the odd indicator. -/
theorem acceleratedStepDuration_eq (n : ℕ) :
    acceleratedStepDuration n = 1 + if Odd n then 1 else 0 := by
  by_cases h : Even n
  · have ho : ¬ Odd n := by
      intro ho
      exact (Nat.not_even_iff_odd.mpr ho) h
    simp [acceleratedStepDuration, h, ho]
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    simp [acceleratedStepDuration, h, ho]

/-- Closed form: an odd accelerated state accounts for exactly one extra
ordinary step. -/
theorem acceleratedTime_eq_add_cycleOdds (n k : ℕ) :
    acceleratedTime n k = k + cycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [acceleratedTime_succ, ih, cycleOdds_succ, acceleratedStepDuration_eq]
      omega

/-- The exact ordinary time is `k + cycleOdds n k`. -/
theorem standardOrbit_add_cycleOdds (n k : ℕ) :
    standardOrbit n (k + cycleOdds n k) = acceleratedOrbit n k := by
  rw [← acceleratedTime_eq_add_cycleOdds, standardOrbit_acceleratedTime]

theorem cycleOdds_le (n k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => exact Nat.zero_le 0
  | succ k ih =>
      rw [cycleOdds_succ]
      split <;> omega

theorem acceleratedTime_lower_bound (n k : ℕ) : k ≤ acceleratedTime n k := by
  rw [acceleratedTime_eq_add_cycleOdds]
  omega

theorem acceleratedTime_upper_bound (n k : ℕ) : acceleratedTime n k ≤ 2 * k := by
  rw [acceleratedTime_eq_add_cycleOdds]
  have h := cycleOdds_le n k
  omega

/-- Accelerated convergence; this proposition is defined, not inhabited. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Standard convergence; this proposition is defined, not inhabited. -/
def StandardCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, standardStep^[m] n = 1

/-- Accelerated arrival at one gives ordinary arrival at an explicit time. -/
theorem exists_standardOrbit_eq_one_of_accelerated {n k : ℕ}
    (hk : acceleratedOrbit n k = 1) :
    ∃ m : ℕ, standardOrbit n m = 1 :=
  ⟨acceleratedTime n k, by rw [standardOrbit_acceleratedTime, hk]⟩

/-- A standard state is either an accelerated checkpoint or the intermediate
state immediately after an odd ordinary step. -/
def StandardView (n m k : ℕ) : Prop :=
  standardOrbit n m = acceleratedOrbit n k ∨
    (Odd (acceleratedOrbit n k) ∧
      standardOrbit n m = 3 * acceleratedOrbit n k + 1)

/-- Every standard state has the two-state view. -/
theorem exists_standardView (n m : ℕ) : ∃ k : ℕ, StandardView n m k := by
  induction m with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      rcases hk with hk | hk
      · by_cases he : Even (acceleratedOrbit n k)
        · have hmod : acceleratedOrbit n k % 2 = 0 := Nat.even_iff.mp he
          refine ⟨k + 1, Or.inl ?_⟩
          rw [standardOrbit_succ, hk, acceleratedOrbit_succ]
          simp [standardStep, acceleratedStep, hmod, he]
        · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp he
          have hmod : acceleratedOrbit n k % 2 = 1 := Nat.odd_iff.mp ho
          refine ⟨k, Or.inr ⟨ho, ?_⟩⟩
          rw [standardOrbit_succ, hk]
          simp [standardStep, hmod]
      · rcases hk with ⟨ho, hk⟩
        have he : ¬ Even (acceleratedOrbit n k) := by
          intro he
          have hnot : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr ho
          exact hnot he
        have h3 : (3 * acceleratedOrbit n k + 1) % 2 = 0 := by
          have hmod := Nat.odd_iff.mp ho
          omega
        refine ⟨k + 1, Or.inl ?_⟩
        rw [standardOrbit_succ, hk, acceleratedOrbit_succ]
        simp [standardStep, acceleratedStep, h3, he]

/-- Ordinary arrival at one implies accelerated arrival at one. -/
theorem exists_acceleratedOrbit_eq_one_of_standard {n m : ℕ}
    (hm : standardOrbit n m = 1) : ∃ k : ℕ, acceleratedOrbit n k = 1 := by
  obtain ⟨k, hk | hk⟩ := exists_standardView n m
  · exact ⟨k, hk.symm.trans hm⟩
  · have hmod := Nat.odd_iff.mp hk.1
    rw [hk.2] at hm
    omega

/-- Exact equivalence of the two open convergence formulations. -/
theorem acceleratedCollatz_iff_standardCollatz :
    AcceleratedCollatzConjecture ↔ StandardCollatzConjecture := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    exact ⟨acceleratedTime n k, by
      change standardOrbit n (acceleratedTime n k) = 1
      rw [standardOrbit_acceleratedTime, hk]⟩
  · intro h n hn
    obtain ⟨m, hm⟩ := h n hn
    exact exists_acceleratedOrbit_eq_one_of_standard hm

/-- Off-by-one anchors, including the two phases of the trivial cycle. -/
theorem exact_time_anchors :
    standardOrbit 0 1 = 0 ∧ acceleratedOrbit 0 1 = 0 ∧
      standardOrbit 1 2 = 2 ∧ acceleratedOrbit 1 1 = 2 ∧
      standardOrbit 2 1 = 1 ∧ acceleratedOrbit 2 1 = 1 ∧
      standardOrbit 3 7 = 1 ∧ acceleratedOrbit 3 5 = 1 ∧
      acceleratedTime 3 5 = 7 ∧ acceleratedTime 1 2 = 3 := by
  decide


end CollatzBitPotential

namespace Nat

/-- Number of ones in the canonical binary representation. -/
def popCount (n : ℕ) : ℕ := n.bits.count true

@[simp] theorem popCount_zero : popCount 0 = 0 := rfl

@[simp] theorem popCount_one : popCount 1 = 1 := by rfl

/-- Population count is bounded by binary length. -/
theorem popCount_le_size (n : ℕ) : popCount n ≤ size n := by
  rw [← size_eq_bits_len]
  exact List.count_le_length

end Nat

namespace CollatzBitPotential

/-- Linear potential in binary length and Hamming weight. -/
def bitPotential (α β : ℕ) (n : ℕ) : ℕ := α * Nat.size n + β * Nat.popCount n

/-- Localized linear-window drift of the bit potential. -/
def BitPotentialDriftHypothesis : Prop :=
  ∃ (α β c : ℕ), 1 ≤ α ∧ 1 ≤ β ∧ 1 ≤ c ∧ ∀ n : ℕ, 3 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ c * Nat.size n ∧
      bitPotential α β (acceleratedOrbit n k) < bitPotential α β n

/-- Carry/overflow non-persistence, with a numerical-descent alternative. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨ acceleratedOrbit n k < n)

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · have hnmod : n % 2 = 0 := Nat.even_iff.mp h
    omega
  · omega

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- `[C]` Potential drift gives accelerated convergence by well-founded
induction on the potential, independently of whether the value also drops. -/
theorem acceleratedCollatzConjecture_of_bitPotentialDrift
    (hH : BitPotentialDriftHypothesis) : AcceleratedCollatzConjecture := by
  obtain ⟨α, β, c, hα, hβ, hc, hH⟩ := hH
  intro n
  induction hp : bitPotential α β n using Nat.strong_induction_on generalizing n with
  | h p ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      by_cases hn2 : n = 2
      · subst n
        exact ⟨1, by decide⟩
      have hn3 : 3 ≤ n := by omega
      obtain ⟨k, hkpos, hkbound, hdrop⟩ := hH n hn3
      have houtpos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos (by omega) k
      obtain ⟨j, hj⟩ := ih (bitPotential α β (acceleratedOrbit n k))
        (by rw [← hp]; exact hdrop) (acceleratedOrbit n k) rfl houtpos
      exact ⟨k + j, by rw [acceleratedOrbit_add, hj]⟩

/-- `[C]` Standard convergence follows through the exact-time bridge. -/
theorem standardCollatzConjecture_of_bitPotentialDrift
    (hH : BitPotentialDriftHypothesis) : StandardCollatzConjecture :=
  acceleratedCollatz_iff_standardCollatz.mp
    (acceleratedCollatzConjecture_of_bitPotentialDrift hH)

/-- `[C]` Accelerated convergence gives carry non-persistence.  The witness is
an arrival at one, not necessarily the original potential-drift time. -/
theorem carryOverflowNonPersistence_of_acceleratedCollatz
    (hconv : AcceleratedCollatzConjecture) : CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hk⟩ := hconv n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, Or.inr (by rw [hk]; omega)⟩

/-- `[C]` Drift closes all three requested conclusions. -/
theorem bitPotentialDrift_conditional_closure
    (hH : BitPotentialDriftHypothesis) :
    CarryOverflowNonPersistence ∧ AcceleratedCollatzConjecture ∧
      StandardCollatzConjecture := by
  have hacc := acceleratedCollatzConjecture_of_bitPotentialDrift hH
  exact ⟨carryOverflowNonPersistence_of_acceleratedCollatz hacc, hacc,
    acceleratedCollatz_iff_standardCollatz.mp hacc⟩

end CollatzBitPotential
