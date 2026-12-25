import Collatz.Level3_DiophantineRigidity.CollatzDiophantineRigidity

/-!
# Certified small-period exclusion for the accelerated Collatz map

This file proves a finite theorem only. It does not assert exclusion of cycles of
arbitrary period, and therefore does not assert the Collatz conjecture.
-/

namespace CollatzLevel6SmallPeriod

open CollatzDiophantineRigidity

set_option warningAsError true

/-- The sharp Level 3 correction-ratio bound gives a uniform bound `n ≤ 150`
for every positive closed orbit whose period is between one and twelve. -/
theorem cycle_le_150_of_period_le_12 {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hk12 : k ≤ 12) (hcycle : acceleratedOrbit n k = n) : n ≤ 150 := by
  have hS : 0 < cycleOdds n k := cycleOdds_pos_of_cycle hn hk hcycle
  have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
  have hS12 : cycleOdds n k ≤ 12 := hSk.trans hk12
  have hbound := cycle_le_sharp_correction_ratio hn hk hcycle hS
  have hn150R : (n : ℝ) ≤ 150 := by
    interval_cases hSval : cycleOdds n k <;> interval_cases k <;>
      exact hbound.trans (by norm_num)
  exact_mod_cast hn150R

set_option maxRecDepth 100000 in
/-- A finite kernel-checked orbit certificate. `Fin` makes both quantifiers
finite; the proof uses ordinary kernel decision only. -/
theorem smallPeriod_fin_certificate :
    ∀ n : Fin 151, ∀ k : Fin 13,
      3 ≤ n.val → 1 ≤ k.val → acceleratedOrbit n.val k.val ≠ n.val := by
  set_option maxHeartbeats 1000000 in
    decide

/-- No value at least three lies on an accelerated positive cycle of period at
most twelve. The hypothesis is on the actual orbit, not merely on its affine
cycle equation. -/
theorem no_cycle_of_three_le_of_period_le_12 {n k : ℕ} (hn : 3 ≤ n)
    (hk : 1 ≤ k) (hk12 : k ≤ 12) : acceleratedOrbit n k ≠ n := by
  intro hcycle
  have hn150 : n ≤ 150 :=
    cycle_le_150_of_period_le_12 (by omega) (by omega) hk12 hcycle
  have hcert := smallPeriod_fin_certificate
    (⟨n, by omega⟩ : Fin 151) (⟨k, by omega⟩ : Fin 13) hn hk
  exact hcert hcycle

/-- The finite exclusion preserves both one-odd-step representatives of the
trivial accelerated two-cycle. -/
theorem trivial_cycle_witnesses_preserved :
    (acceleratedOrbit 1 2 = 1 ∧ cycleOdds 1 2 = 1) ∧
      (acceleratedOrbit 2 2 = 2 ∧ cycleOdds 2 2 = 1) := by
  exact ⟨⟨trivial_cycle_from_one.1, trivial_cycle_from_one.2.1⟩,
    ⟨trivial_cycle_from_two.1, trivial_cycle_from_two.2.1⟩⟩

/-- The two trivial values are the only positive points having an accelerated
period between one and twelve. This does not exclude longer periods. -/
theorem eq_one_or_two_of_cycle_of_period_le_12 {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hk12 : k ≤ 12) (hcycle : acceleratedOrbit n k = n) :
    n = 1 ∨ n = 2 := by
  by_cases hn3 : 3 ≤ n
  · exact (no_cycle_of_three_le_of_period_le_12 hn3 hk hk12 hcycle).elim
  · omega

#print axioms CollatzLevel6SmallPeriod.cycle_le_150_of_period_le_12
#print axioms CollatzLevel6SmallPeriod.smallPeriod_fin_certificate
#print axioms CollatzLevel6SmallPeriod.no_cycle_of_three_le_of_period_le_12
#print axioms CollatzLevel6SmallPeriod.trivial_cycle_witnesses_preserved
#print axioms CollatzLevel6SmallPeriod.eq_one_or_two_of_cycle_of_period_le_12

end CollatzLevel6SmallPeriod
