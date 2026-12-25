/- Concrete direction-B adapter.  Paste after:
   * the local orbit API defining cycleOdds;
   * A's sum_cycleOdds_pow;
   * RebelCountDecay.inc.lean and the existing threshold API. -/

namespace CollatzWeightedTransfer

/-- Number of `k`-bit residues whose odd count meets the growth threshold. -/
def RebelCount (k : ℕ) : ℕ :=
  rebelCount (fun n j => cycleOdds n j) k

@[simp] theorem RebelCount_zero : RebelCount 0 = 1 := by
  exact rebelCount_zero _

/-- The requested pointwise-domination/Chernoff estimate. -/
theorem RebelCount_chernoff (k : ℕ) (x : ℚ) (hx : 1 ≤ x) :
    (RebelCount k : ℚ) * x ^ (minOddsForGrowth k) ≤ (1 + x) ^ k := by
  exact rebelCount_chernoff (fun n j => cycleOdds n j)
    (fun j x => sum_cycleOdds_pow x j) k x hx

/-- Actual exponential-density decay certified using `λ = 2`. -/
theorem rebelDensity_two (k : ℕ) :
    (RebelCount k : ℚ) / (2 : ℚ) ^ k ≤ (39 / 40 : ℚ) ^ k := by
  exact rebelDensity_two_le (fun n j => cycleOdds n j)
    (fun j x => sum_cycleOdds_pow x j) k

/-- The independent fixed-weight certificate at `λ = 3/2`. -/
theorem rebelDensity_threeHalves (k : ℕ) :
    (RebelCount k : ℚ) / (2 : ℚ) ^ k ≤ (39 / 40 : ℚ) ^ k := by
  exact rebelDensity_threeHalves_le (fun n j => cycleOdds n j)
    (fun j x => sum_cycleOdds_pow x j) k

/-- The `λ = 1` estimate is deliberately non-strict. -/
theorem rebelDensity_one (k : ℕ) :
    (RebelCount k : ℚ) / (2 : ℚ) ^ k ≤ 1 := by
  exact rebelDensity_le_one (fun n j => cycleOdds n j) k

end CollatzWeightedTransfer
