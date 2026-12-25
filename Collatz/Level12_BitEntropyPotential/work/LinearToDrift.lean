import Mathlib

set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

/-! # Finite bit-window audit

This file is standalone.  Its main numerical conclusion is a counterexample, not a
certificate of the (false) literal bit-window assertion.
-/

namespace CollatzBitPotential

/-- One accelerated Collatz step: an odd step is immediately followed by halving. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The state after exactly `k` accelerated steps. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ :=
  acceleratedStep^[k] n

/-- The number of odd states at the exact times `0, ..., k - 1`. -/
def cycleOdds (n : ℕ) (k : ℕ) : ℕ :=
  Nat.count (fun i ↦ Odd (acceleratedOrbit n i)) k

/-- The strict odd-density event at time `k`. -/
def GoodTime (n : ℕ) (k : ℕ) : Prop :=
  2 * cycleOdds n k < k

/-- The literal linear bit-window conjecture specified for this level. -/
def LinearBitWindowCollatzConjecture : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, 3 ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ c * Nat.size n ∧ GoodTime n k

instance goodTimeDecidable (n k : ℕ) : Decidable (GoodTime n k) :=
  inferInstanceAs (Decidable (2 * cycleOdds n k < k))

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

@[simp] theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := by
  simp [cycleOdds]

theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) = cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0 := by
  exact Nat.count_succ _ k

/-- Executable bounded ascending search.  The fuel is the number of candidate times. -/
def findGoodFrom (n start : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
      if GoodTime n start then some start else findGoodFrom n (start + 1) fuel

/-- Search all candidate times `1, ..., bound`. -/
def findGood (n bound : ℕ) : Option ℕ :=
  findGoodFrom n 1 bound

theorem findGoodFrom_some {n start fuel k : ℕ}
    (h : findGoodFrom n start fuel = some k) :
    start ≤ k ∧ k < start + fuel ∧ GoodTime n k := by
  induction fuel generalizing start with
  | zero => simp [findGoodFrom] at h
  | succ fuel ih =>
      rw [findGoodFrom] at h
      by_cases hg : GoodTime n start
      · simp [hg] at h
        subst k
        exact ⟨le_rfl, by omega, hg⟩
      · rw [if_neg hg] at h
        obtain ⟨hlo, hhi, hgood⟩ := ih h
        exact ⟨by omega, by omega, hgood⟩

theorem findGoodFrom_none {n start fuel : ℕ}
    (h : findGoodFrom n start fuel = none) :
    ∀ k, start ≤ k → k < start + fuel → ¬ GoodTime n k := by
  induction fuel generalizing start with
  | zero => intro k hlo hhi; omega
  | succ fuel ih =>
      rw [findGoodFrom] at h
      by_cases hg : GoodTime n start
      · simp [hg] at h
      · rw [if_neg hg] at h
        intro k hlo hhi
        by_cases hk : k = start
        · simpa [hk] using hg
        · exact ih h k (by omega) (by omega)

theorem findGood_some {n bound k : ℕ} (h : findGood n bound = some k) :
    1 ≤ k ∧ k ≤ bound ∧ GoodTime n k := by
  obtain ⟨hlo, hhi, hg⟩ := findGoodFrom_some h
  exact ⟨hlo, by omega, hg⟩

theorem findGood_none {n bound : ℕ} (h : findGood n bound = none) :
    ∀ k, 1 ≤ k → k ≤ bound → ¬ GoodTime n k := by
  intro k hlo hhi
  exact findGoodFrom_none h k hlo (by omega)

/-- The base orbit and odd-count values at entry to the terminal cycle. -/
theorem orbit_27_70 : acceleratedOrbit 27 70 = 1 := by
  decide

theorem cycleOdds_27_70 : cycleOdds 27 70 = 41 := by
  decide

theorem cycleOdds_27_71 : cycleOdds 27 71 = 42 := by
  decide

/-- Exact orbit and odd count on the two phases of the terminal cycle. -/
theorem cycle_27 (j : ℕ) :
    acceleratedOrbit 27 (70 + 2 * j) = 1 ∧
    cycleOdds 27 (70 + 2 * j) = 41 + j ∧
    acceleratedOrbit 27 (71 + 2 * j) = 2 ∧
    cycleOdds 27 (71 + 2 * j) = 42 + j := by
  induction j with
  | zero =>
      have hodd : acceleratedOrbit 27 71 = 2 := by decide
      exact ⟨orbit_27_70, cycleOdds_27_70, hodd, cycleOdds_27_71⟩
  | succ j ih =>
      obtain ⟨horbit0, hodds0, horbit1, hodds1⟩ := ih
      have htime0 : 70 + 2 * (j + 1) = (71 + 2 * j) + 1 := by omega
      have htime1 : 71 + 2 * (j + 1) = (70 + 2 * (j + 1)) + 1 := by omega
      have horbit0' : acceleratedOrbit 27 (70 + 2 * (j + 1)) = 1 := by
        rw [htime0, acceleratedOrbit_succ, horbit1]
        decide
      have hodds0' : cycleOdds 27 (70 + 2 * (j + 1)) = 41 + (j + 1) := by
        rw [htime0, cycleOdds_succ, horbit1, hodds1]
        norm_num
        omega
      refine ⟨horbit0', hodds0', ?_, ?_⟩
      · rw [htime1, acceleratedOrbit_succ, horbit0']
        decide
      · rw [htime1, cycleOdds_succ, horbit0', hodds0']
        norm_num
        omega

/-- Before entering the terminal cycle, the strict event never occurs either. -/
theorem cycleOdds_27_initial :
    ∀ k ∈ Finset.range 70, k ≤ 2 * cycleOdds 27 k := by
  decide

/-- `27` has no strict odd-density time, with no upper bound on `k`. -/
theorem no_goodTime_27 (k : ℕ) : ¬ GoodTime 27 k := by
  unfold GoodTime
  by_cases hk : k < 70
  · have h := cycleOdds_27_initial k (Finset.mem_range.mpr hk)
    omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    let j := t / 2
    have hdiv : t % 2 + 2 * j = t := by
      exact Nat.mod_add_div t 2
    have hmod := Nat.mod_two_eq_zero_or_one t
    have hp := cycle_27 j
    rcases hmod with hmod | hmod
    · have ht : 70 + t = 70 + 2 * j := by omega
      rw [ht, hp.2.1]
      omega
    · have ht : 70 + t = 71 + 2 * j := by omega
      rw [ht, hp.2.2.2]
      omega

/-- The requested `c = 12` finite-range assertion is false at its smallest bad input. -/
theorem bitWindow_12_16384_false :
    ¬ ∀ n : ℕ, 3 ≤ n → n < 16384 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 * Nat.size n ∧ GoodTime n k := by
  intro h
  obtain ⟨k, hk1, hkbound, hkgood⟩ := h 27 (by norm_num) (by norm_num)
  exact no_goodTime_27 k hkgood

/-- In fact the literal unrestricted linear bit-window conjecture is false. -/
theorem linearBitWindowCollatzConjecture_false :
    ¬ LinearBitWindowCollatzConjecture := by
  rintro ⟨c, hc, h⟩
  obtain ⟨k, hk1, hkbound, hkgood⟩ := h 27 (by norm_num)
  exact no_goodTime_27 k hkgood

end CollatzBitPotential

#print axioms CollatzBitPotential.linearBitWindowCollatzConjecture_false
