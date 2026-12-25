import Collatz.Level10_SurvivorTree16.CollatzSurvivorTree16
import SurvivorTree16Table

set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

namespace CollatzSurvivorTree16

/-- Odd count at the front of an accelerated prefix. -/
theorem cycleOdds_front_succ (n k : ℕ) :
    cycleOdds n (k + 1) =
      (if Odd n then 1 else 0) + cycleOdds (acceleratedStep n) k := by
  induction k generalizing n with
  | zero => simp [cycleOdds, acceleratedOrbit_zero]; rfl
  | succ k ih =>
      rw [cycleOdds_succ, acceleratedOrbit_succ']
      rw [ih]
      simp only [cycleOdds_succ]
      omega

/-- The table's reverse structural odd count equals the canonical forward count. -/
theorem kernel_cycleOdds_eq (n k : ℕ) :
    Kernel.cycleOdds n k = cycleOdds n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      by_cases h : Even n
      · have ho : ¬ Odd n := Nat.not_odd_iff_even.mpr h
        rw [cycleOdds_front_succ]
        simp [Kernel.cycleOdds, Kernel.acceleratedStep, acceleratedStep, h, ho, ih]
      · have ho : Odd n := Nat.not_even_iff_odd.mp h
        rw [cycleOdds_front_succ]
        simp [Kernel.cycleOdds, Kernel.acceleratedStep, acceleratedStep, h, ho, ih, Nat.add_comm]

/-- The two eight-step predicates agree. -/
theorem kernel_survives8_iff (r : ℕ) : Kernel.Survives8 r ↔ Survives8 r := by
  unfold Kernel.Survives8 Survives8
  rw [kernel_cycleOdds_eq]

/-- The two sixteen-step predicates agree. -/
theorem kernel_survives16_iff (x : ℕ) : Kernel.Survives16 x ↔ Survives16 x := by
  unfold Kernel.Survives16 Survives16
  rw [kernel_cycleOdds_eq]

/-- The two corrected tree predicates agree. -/
theorem kernel_treeSurvives16_iff (x : ℕ) :
    Kernel.TreeSurvives16 x ↔ TreeSurvives16 x := by
  unfold Kernel.TreeSurvives16 TreeSurvives16
  rw [kernel_survives8_iff, kernel_survives16_iff]

/-- The canonical literal survivor count is the kernel-certified 6885. -/
theorem raw_count_exact_canonical : Nat.count Survives16 65536 = 6885 := by
  calc
    Nat.count Survives16 65536 = Nat.count Kernel.Survives16 65536 := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact congrArg (fun s : Finset ℕ => s.card)
        (Finset.filter_congr (s := Finset.range 65536)
          (fun x _ => (kernel_survives16_iff x).symm))
    _ = 6885 := Kernel.raw_count_exact

/-- The canonical survivor-tree count is the kernel-certified 4127. -/
theorem tree_count_exact_canonical : Nat.count TreeSurvives16 65536 = 4127 := by
  calc
    Nat.count TreeSurvives16 65536 = Nat.count Kernel.TreeSurvives16 65536 := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact congrArg (fun s : Finset ℕ => s.card)
        (Finset.filter_congr (s := Finset.range 65536)
          (fun x _ => (kernel_treeSurvives16_iff x).symm))
    _ = Kernel.TreeN16 := Kernel.tree_count_eq_treeN16
    _ = 4127 := Kernel.treeN16_exact

end CollatzSurvivorTree16
