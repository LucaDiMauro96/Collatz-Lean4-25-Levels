import Collatz.Level7_PenultimateBridge.work.components.Core

/-!
# Ordinary-kernel exclusion of accelerated return times through nineteen

The sharp correction ratio first reduces a positive closed orbit to `n ≤ 582`.
An ordinary `decide` certificate then checks the actual orbit in every case.
Nothing is asserted for return times greater than nineteen.
-/

namespace CollatzPenultimateFinite

open CollatzPenultimateCore

set_option warningAsError true

/-- The sharp correction-ratio bound gives `n ≤ 582` for every positive closed
orbit with return time between one and nineteen. -/
theorem cycle_le_582_of_period_le_19 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk19 : k ≤ 19) (hcycle : acceleratedOrbit n k = n) : n ≤ 582 := by
  have hS : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hn hk hcycle
  have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
  have hS19 : cycleOdds n k ≤ 19 := hSk.trans hk19
  have hbound := cycle_le_sharp_correction_ratio hn hk hcycle hS
  have hn583R : (n : ℝ) < 583 := by
    interval_cases hSval : cycleOdds n k <;> interval_cases k <;>
      exact hbound.trans_lt (by norm_num)
  have hn583 : n < 583 := by exact_mod_cast hn583R
  omega

set_option maxRecDepth 150000 in
/-- A finite certificate for all 11,020 cases with `3 ≤ n ≤ 582` and
`1 ≤ k ≤ 19`.  It uses ordinary kernel decision, not `native_decide`. -/
theorem smallPeriod19_fin_certificate :
    ∀ n : Fin 583, ∀ k : Fin 20,
      3 ≤ n.val → 1 ≤ k.val → acceleratedOrbit n.val k.val ≠ n.val := by
  set_option maxHeartbeats 8000000 in
    decide

/-- No value at least three has an actual accelerated return time through
nineteen. -/
theorem no_cycle_of_three_le_of_period_le_19 {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hk19 : k ≤ 19) : acceleratedOrbit n k ≠ n := by
  intro hcycle
  have hn582 : n ≤ 582 :=
    cycle_le_582_of_period_le_19 (by omega) (by omega) hk19 hcycle
  have hcert := smallPeriod19_fin_certificate
    (⟨n, by omega⟩ : Fin 583) (⟨k, by omega⟩ : Fin 20) hn hk
  exact hcert hcycle

/-- Every positive point with return time through nineteen is one of the two
trivial values.  The period is not required to be minimal. -/
theorem eq_one_or_two_of_cycle_of_period_le_19 {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hk19 : k ≤ 19)
    (hcycle : acceleratedOrbit n k = n) : n = 1 ∨ n = 2 := by
  by_cases hn3 : 3 ≤ n
  · exact (no_cycle_of_three_le_of_period_le_19 hn3 hk hk19 hcycle).elim
  · omega

/-- The two trivial representatives are preserved at return time two. -/
theorem trivial_cycle_witnesses_preserved :
    (acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1) ∧
      (acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1) := by
  exact ⟨⟨trivial_cycle_from_one.1, trivial_cycle_from_one.2.1⟩,
    ⟨trivial_cycle_from_two.1, trivial_cycle_from_two.2.1⟩⟩

end CollatzPenultimateFinite

#print axioms CollatzPenultimateFinite.cycle_le_582_of_period_le_19
#print axioms CollatzPenultimateFinite.smallPeriod19_fin_certificate
#print axioms CollatzPenultimateFinite.no_cycle_of_three_le_of_period_le_19
#print axioms CollatzPenultimateFinite.eq_one_or_two_of_cycle_of_period_le_19
#print axioms CollatzPenultimateFinite.trivial_cycle_witnesses_preserved
