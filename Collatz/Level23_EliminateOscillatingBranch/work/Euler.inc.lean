/-
Direction A: exact weighted odd sum, geometric cap, odd-last bound, and
finite even-tail freezes.

Integration prerequisites in namespace `CollatzContradictionClosure`:
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `cycleOdds_monotone`,
`cycleOdds_le`, and `cycleCorrection_le`.
-/

namespace CollatzEliminateOscillating


/-- The chronological contribution of time `j` to the correction through time `k`. -/
def weightedOddTerm (n k j : ℕ) : ℕ :=
  if Odd (acceleratedOrbit n j) then
    3 ^ (cycleOdds n k - 1 - cycleOdds n j) * 2 ^ j
  else 0

/-- The exact finite weighted sum over the odd inputs before time `k`. -/
def weightedOddSum (n k : ℕ) : ℕ :=
  ((List.range k).map (weightedOddTerm n k)).sum

/-- Before an odd input at time `j`, fewer odds have occurred than by any later time `k`. -/
theorem cycleOdds_lt_of_odd_of_lt {n j k : ℕ} (hjk : j < k)
    (hj : Odd (acceleratedOrbit n j)) : cycleOdds n j < cycleOdds n k := by
  have hne : ¬ Even (acceleratedOrbit n j) := Nat.not_even_iff_odd.mpr hj
  have hstep : cycleOdds n (j + 1) = cycleOdds n j + 1 := by
    simp [cycleOdds, hne]
  have hmono : cycleOdds n (j + 1) ≤ cycleOdds n k :=
    cycleOdds_monotone n (by omega)
  omega

/-- An even last step leaves every earlier weighted term unchanged. -/
theorem weightedOddTerm_succ_of_even (n k j : ℕ)
    (hk : Even (acceleratedOrbit n k)) :
    weightedOddTerm n (k + 1) j = weightedOddTerm n k j := by
  simp [weightedOddTerm, cycleOdds, hk]

/-- An odd last step triples every earlier weighted term. -/
theorem weightedOddTerm_succ_of_odd {n j k : ℕ} (hjk : j < k)
    (hk : Odd (acceleratedOrbit n k)) :
    weightedOddTerm n (k + 1) j = 3 * weightedOddTerm n k j := by
  have hne : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr hk
  by_cases hj : Odd (acceleratedOrbit n j)
  · have hSj : cycleOdds n j < cycleOdds n k := cycleOdds_lt_of_odd_of_lt hjk hj
    have hexp : cycleOdds n (k + 1) - 1 - cycleOdds n j =
        (cycleOdds n k - 1 - cycleOdds n j) + 1 := by
      simp only [cycleOdds, hne, ↓reduceIte]
      omega
    simp only [weightedOddTerm, hj, if_pos, hexp, pow_succ]
    ring
  · simp [weightedOddTerm, hj]

/-- The new term at an odd last step is exactly `2 ^ k`. -/
theorem weightedOddTerm_succ_self_of_odd (n k : ℕ)
    (hk : Odd (acceleratedOrbit n k)) : weightedOddTerm n (k + 1) k = 2 ^ k := by
  have hne : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr hk
  have hexp : cycleOdds n (k + 1) - 1 - cycleOdds n k = 0 := by
    simp only [cycleOdds, hne, ↓reduceIte]
    omega
  simp [weightedOddTerm, hk, hexp]

/-- The new term at an even last step is zero. -/
theorem weightedOddTerm_succ_self_of_even (n k : ℕ)
    (hk : Even (acceleratedOrbit n k)) : weightedOddTerm n (k + 1) k = 0 := by
  have hno : ¬ Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr hk
  simp [weightedOddTerm, hno]

/-- Even-step recurrence for the weighted sum. -/
theorem weightedOddSum_succ_of_even (n k : ℕ)
    (hk : Even (acceleratedOrbit n k)) :
    weightedOddSum n (k + 1) = weightedOddSum n k := by
  unfold weightedOddSum
  rw [List.sum_range_succ]
  have hterms : ((List.range k).map (weightedOddTerm n (k + 1))).sum =
      ((List.range k).map (weightedOddTerm n k)).sum := by
    congr 1
    apply List.map_congr_left
    intro j _
    exact weightedOddTerm_succ_of_even n k j hk
  rw [hterms, weightedOddTerm_succ_self_of_even n k hk, add_zero]

/-- Odd-step recurrence for the weighted sum. -/
theorem weightedOddSum_succ_of_odd (n k : ℕ)
    (hk : Odd (acceleratedOrbit n k)) :
    weightedOddSum n (k + 1) = 3 * weightedOddSum n k + 2 ^ k := by
  unfold weightedOddSum
  rw [List.sum_range_succ]
  have hterms : ((List.range k).map (weightedOddTerm n (k + 1))).sum =
      3 * ((List.range k).map (weightedOddTerm n k)).sum := by
    calc
      ((List.range k).map (weightedOddTerm n (k + 1))).sum =
          ((List.range k).map (fun j => 3 * weightedOddTerm n k j)).sum := by
        congr 1
        apply List.map_congr_left
        intro j hj
        exact weightedOddTerm_succ_of_odd (List.mem_range.mp hj) hk
      _ = 3 * ((List.range k).map (weightedOddTerm n k)).sum := by
        rw [List.sum_map_mul_left]
  rw [hterms, weightedOddTerm_succ_self_of_odd n k hk]

/-- Euler's exact correction formula as a chronological weighted odd sum. -/
theorem cycleCorrection_eq_weighted_odd_sum (n k : ℕ) :
    cycleCorrection n k = weightedOddSum n k := by
  induction k with
  | zero => simp [weightedOddSum]
  | succ k ih =>
      by_cases hk : Even (acceleratedOrbit n k)
      · simp only [cycleCorrection, hk, ↓reduceIte]
        rw [weightedOddSum_succ_of_even n k hk, ih]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp hk
        simp only [cycleCorrection, hk, ↓reduceIte]
        rw [weightedOddSum_succ_of_odd n k ho, ih]

/-- Cross-multiplied geometric correction bound, with no natural subtraction on the right exponent. -/
theorem cycleCorrection_mul_two_pow_le_geometric (n k : ℕ) :
    cycleCorrection n k * 2 ^ cycleOdds n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k := by
  have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
  calc
    cycleCorrection n k * 2 ^ cycleOdds n k ≤
        ((3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k)) * 2 ^ cycleOdds n k :=
      Nat.mul_le_mul_right _ (cycleCorrection_le n k)
    _ = (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        (2 ^ (k - cycleOdds n k) * 2 ^ cycleOdds n k) := by ring
    _ = (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hSk]

/-- The existing sharp cap in the truncated-exponent form used by the window estimates. -/
theorem cycleCorrection_le_truncated_geometric (n k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ (k - cycleOdds n k) :=
  cycleCorrection_le n k

/-- If the last accelerated input is odd, its contribution alone gives the lower bound. -/
theorem two_pow_le_cycleCorrection_succ_of_odd (n k : ℕ)
    (hk : Odd (acceleratedOrbit n k)) : 2 ^ k ≤ cycleCorrection n (k + 1) := by
  have hne : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr hk
  simp only [cycleCorrection, hne, ↓reduceIte]
  omega

/-- Positive-time form of the odd-last lower bound. -/
theorem two_pow_pred_le_cycleCorrection_of_odd_last {n k : ℕ} (hk : 1 ≤ k)
    (hodd : Odd (acceleratedOrbit n (k - 1))) : 2 ^ (k - 1) ≤ cycleCorrection n k := by
  cases k with
  | zero => omega
  | succ k => simpa using two_pow_le_cycleCorrection_succ_of_odd n k hodd

/-- The odd count is frozen over a finite tail all of whose inputs are even. -/
theorem cycleOdds_add_of_even_tail (n k m : ℕ)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    cycleOdds n (k + m) = cycleOdds n k := by
  induction m with
  | zero => simp
  | succ m ih =>
      have heven : Even (acceleratedOrbit n (k + m)) := htail m (by omega)
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      simp only [cycleOdds, heven, ↓reduceIte, Nat.add_zero]
      exact ih (fun j hj => htail j (by omega))

/-- The correction is frozen over a finite tail all of whose inputs are even. -/
theorem cycleCorrection_add_of_even_tail (n k m : ℕ)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    cycleCorrection n (k + m) = cycleCorrection n k := by
  induction m with
  | zero => simp
  | succ m ih =>
      have heven : Even (acceleratedOrbit n (k + m)) := htail m (by omega)
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      simp only [cycleCorrection, heven, ↓reduceIte]
      exact ih (fun j hj => htail j (by omega))

/-- `List.range` interface for the finite even-tail correction freeze. -/
theorem cycleCorrection_add_of_range_even_tail (n k m : ℕ)
    (htail : ∀ j ∈ List.range m, Even (acceleratedOrbit n (k + j))) :
    cycleCorrection n (k + m) = cycleCorrection n k :=
  cycleCorrection_add_of_even_tail n k m (fun j hj => htail j (List.mem_range.mpr hj))

/-- Public geometric-window form of the cross-multiplied correction bound. -/
theorem cycleCorrection_le_geometric_window (n k : ℕ) :
    cycleCorrection n k * 2 ^ cycleOdds n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k :=
  cycleCorrection_mul_two_pow_le_geometric n k

/-- Public odd-last-step lower bound. -/
theorem cycleCorrection_odd_last_step {n k : ℕ} (hk : 1 ≤ k)
    (hodd : Odd (acceleratedOrbit n (k - 1))) :
    2 ^ (k - 1) ≤ cycleCorrection n k :=
  two_pow_pred_le_cycleCorrection_of_odd_last hk hodd

/-- Public even-tail correction freeze. -/
theorem cycleCorrection_freeze_on_even_tail (n k m : ℕ)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    cycleCorrection n (k + m) = cycleCorrection n k :=
  cycleCorrection_add_of_even_tail n k m htail

end CollatzEliminateOscillating
