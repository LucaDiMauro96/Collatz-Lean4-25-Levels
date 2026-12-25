import Mathlib

set_option warningAsError true

namespace CollatzAdaptiveSieve.BitBalance

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Number of odd states in the first `k` steps. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) =
      cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0 := rfl

/-- Positivity is preserved by one accelerated step. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : Even n
  · rw [show acceleratedStep n = n / 2 by simp [acceleratedStep, h]]
    obtain ⟨q, hq⟩ := h
    rw [hq]
    exact Nat.div_pos (by omega) (by norm_num)
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [show acceleratedStep n = (3 * n + 1) / 2 by simp [acceleratedStep, h]]
    exact Nat.div_pos (by omega) (by norm_num)

/-- Positivity is preserved throughout the orbit. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- Positive halving drops exactly one binary digit. -/
theorem size_acceleratedStep_add_one_of_even {n : ℕ} (hn : 0 < n)
    (heven : Even n) :
    Nat.size (acceleratedStep n) + 1 = Nat.size n := by
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp heven)
  have htwo : 2 ≤ n := by omega
  have hqpos : 0 < n / 2 := Nat.div_pos htwo (by norm_num)
  have hmul : n / 2 * 2 = n := Nat.div_mul_cancel hdiv
  have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
    calc
      Nat.size n = Nat.size (n / 2 * 2) := congrArg Nat.size hmul.symm
      _ = Nat.size (n / 2) + 1 := by
        simpa [Nat.shiftLeft_eq_mul_pow] using
          (Nat.size_shiftLeft (m := n / 2) (Nat.ne_of_gt hqpos) 1)
  rw [show acceleratedStep n = n / 2 by simp [acceleratedStep, heven], hsize]

/-- An odd accelerated step adds at most one binary digit. -/
theorem size_acceleratedStep_le_add_one_of_odd {n : ℕ} (hn : Odd n) :
    Nat.size (acceleratedStep n) ≤ Nat.size n + 1 := by
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  have hnpos : 0 < n := by
    obtain ⟨q, hq⟩ := hn
    omega
  have hstep : acceleratedStep n = (3 * n + 1) / 2 := by
    simp [acceleratedStep, hnot]
  have hle : (3 * n + 1) / 2 ≤ 2 * n := by omega
  have hsize : Nat.size (2 * n) = Nat.size n + 1 := by
    rw [Nat.mul_comm]
    simpa [Nat.shiftLeft_eq_mul_pow] using
      (Nat.size_shiftLeft (m := n) (Nat.ne_of_gt hnpos) 1)
  rw [hstep]
  exact (Nat.size_le_size hle).trans_eq hsize

/-- The exact additive bit balance: even steps remove one bit and odd steps
add at most one. No non-growth hypothesis on intermediate values is used. -/
theorem size_orbit_add_le (n : ℕ) (hn : 0 < n) : ∀ k : ℕ,
    Nat.size (acceleratedOrbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k
  | 0 => by simp
  | k + 1 => by
      have ih := size_orbit_add_le n hn k
      by_cases h : Even (acceleratedOrbit n k)
      · have hs := size_acceleratedStep_add_one_of_even (acceleratedOrbit_pos hn k) h
        rw [acceleratedOrbit_succ, cycleOdds_succ]
        split_ifs
        all_goals omega
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        have hs := size_acceleratedStep_le_add_one_of_odd ho
        rw [acceleratedOrbit_succ, cycleOdds_succ]
        split_ifs
        all_goals omega

/-- Strict linear odd-density implies a strict binary-size drop. -/
theorem size_orbit_lt_of_two_mul_odds_lt {n k : ℕ} (hn : 0 < n)
    (h : 2 * cycleOdds n k < k) :
    Nat.size (acceleratedOrbit n k) < Nat.size n := by
  have hb := size_orbit_add_le n hn k
  omega

/-- A positive-time size-descent window depending on the initial bit length. -/
def WindowedBitLengthDescent (W : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ W (Nat.size n) ∧
    Nat.size (acceleratedOrbit n k) < Nat.size n

/-- Canonical carry/overflow non-persistence. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨ acceleratedOrbit n k < n)

/-- Windowed binary-size descent implies carry non-persistence. -/
theorem carryOverflowNonPersistence_of_windowed {W : ℕ → ℕ}
    (hW : WindowedBitLengthDescent W) : CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hkpos, _hkW, hdesc⟩ := hW n hn
  exact ⟨k, hkpos, Or.inl hdesc⟩

end CollatzAdaptiveSieve.BitBalance
