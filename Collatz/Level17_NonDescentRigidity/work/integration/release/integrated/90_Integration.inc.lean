/-! ## Release-only mathematical glue

These lemmas are deliberately parameterized by the first-drop function. The
finite certificate must discharge the two numerical hypotheses with ordinary
`decide`; this fragment does not hide a finite computation or assert a global
bound. In particular, the requested unique-maximum clause is not retained.
-/

namespace CollatzNonDescentRigidity
namespace Release

/-- If the measured first-drop times at 27 and 703 are 59 and 81, then 27 is
not even a maximum on the requested finite interval, let alone a unique one. -/
theorem n27_not_maximum_of_dropTime
    (dropTime : ℕ → ℕ)
    (h27 : dropTime 27 = 59)
    (h703 : dropTime 703 = 81) :
    ¬ (∀ n : ℕ, 3 ≤ n → n < 4096 → dropTime n ≤ dropTime 27) := by
  intro hmax
  have hle := hmax 703 (by omega) (by omega)
  omega

/-- The same two certified values refute the stronger assertion that every
maximizer of the finite first-drop function is 27. -/
theorem n27_not_unique_maximum_of_dropTime
    (dropTime : ℕ → ℕ)
    (h27 : dropTime 27 = 59)
    (h703 : dropTime 703 = 81) :
    ¬ ((∀ n : ℕ, 3 ≤ n → n < 4096 → dropTime n ≤ dropTime 27) ∧
      (∀ m : ℕ, 3 ≤ m → m < 4096 →
        dropTime 27 ≤ dropTime m → m = 27)) := by
  rintro ⟨hmax, _⟩
  exact n27_not_maximum_of_dropTime dropTime h27 h703 hmax

/-- Concrete affine lower bound for a non-descending accelerated prefix. -/
theorem accelerated_nonDescent_mul_le {n k : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    2 ^ k * n ≤ 3 ^ cycleOdds n k * n + cycleCorrection n k := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_mul_le (f := acceleratedStep) hnd' haff

/-- Positive-gap truncated-subtraction consequence for the canonical orbit. -/
theorem accelerated_nonDescent_tsub_mul_le_of_gap {n k : ℕ}
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_tsub_mul_le_of_gap (f := acceleratedStep) hgap hnd' haff

/-- Integer subtraction form of the canonical non-descent consequence. -/
theorem accelerated_nonDescent_sub_mul_le_int {n k : ℕ}
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    ((2 : ℤ) ^ k - (3 : ℤ) ^ cycleOdds n k) * (n : ℤ) ≤
      (cycleCorrection n k : ℤ) := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_sub_mul_le_int (f := acceleratedStep) hnd' haff

/-- Exact natural-division form of the canonical non-strict inequality. -/
theorem accelerated_nonDescent_le_add_div {n k : ℕ} (hn : 0 < n)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    2 ^ k ≤ 3 ^ cycleOdds n k + cycleCorrection n k / n := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_le_add_div (f := acceleratedStep) hn hnd' haff

/-- The requested sufficient criterion, with an explicit positive-time witness. -/
theorem accelerated_exists_descent_of_two_mul_le_of_correction_lt {n k : ℕ}
    (hpow : 2 * 3 ^ cycleOdds n k ≤ 2 ^ k)
    (hc : cycleCorrection n k < 3 ^ cycleOdds n k * n) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ acceleratedOrbit n j < n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  obtain ⟨j, hj, hjk, hdrop⟩ :=
    exists_iterate_lt_of_two_mul_le_of_correction_lt
      (f := acceleratedStep) haff hpow hc
  exact ⟨j, hj, hjk, by simpa only [acceleratedOrbit] using hdrop⟩

/-- Non-strict rational correction-ratio form for the canonical orbit. -/
theorem accelerated_nonDescent_ratio_le {n k : ℕ} (hn : 0 < n)
    (hnd : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedOrbit n j) :
    (2 : ℚ) ^ k ≤ (3 : ℚ) ^ cycleOdds n k *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ cycleOdds n k * (n : ℚ))) := by
  have hnd' : ∀ j, 1 ≤ j → j ≤ k → n ≤ acceleratedStep^[j] n := by
    simpa only [acceleratedOrbit] using hnd
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  exact nonDescent_ratio_le (f := acceleratedStep) hn hnd' haff

/-- The literal strict ratio is exactly strict endpoint growth, not a
consequence of non-descent alone. -/
theorem accelerated_ratio_lt_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k < (3 : ℚ) ^ cycleOdds n k *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ cycleOdds n k * (n : ℚ))) ↔
      n < acceleratedOrbit n k := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_lt_iff (f := acceleratedStep) hn haff)

/-- Equality of the canonical ratio is exactly a return to the starting point. -/
theorem accelerated_ratio_eq_iff {n k : ℕ} (hn : 0 < n) :
    (2 : ℚ) ^ k = (3 : ℚ) ^ cycleOdds n k *
      (1 + (cycleCorrection n k : ℚ) /
        ((3 : ℚ) ^ cycleOdds n k * (n : ℚ))) ↔
      acceleratedOrbit n k = n := by
  have haff : 2 ^ k * acceleratedStep^[k] n =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
    simpa only [acceleratedOrbit] using
      two_pow_mul_orbit_eq_three_pow_mul_add_correction n k
  simpa only [acceleratedOrbit] using
    (nonDescent_ratio_eq_iff (f := acceleratedStep) hn haff)

/-- A returned accelerated iterate is a periodic point in the standard API. -/
theorem accelerated_isPeriodicPt_of_orbit_eq {n k : ℕ}
    (hfixed : acceleratedOrbit n k = n) :
    Function.IsPeriodicPt acceleratedStep k n := by
  apply isPeriodicPt_of_fixed (f := acceleratedStep)
  simpa only [acceleratedOrbit] using hfixed

end Release
end CollatzNonDescentRigidity
