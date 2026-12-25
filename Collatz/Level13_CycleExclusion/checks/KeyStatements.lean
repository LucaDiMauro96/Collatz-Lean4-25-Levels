import Collatz.Level13_CycleExclusion.CollatzCycleExclusion

set_option warningAsError true

namespace CollatzCycleExclusion

example {n r m e : ℕ} (hm : 1 ≤ m)
    (hn : n = 2 ^ r * m - 1) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    acceleratedOrbit n (r + e) = (3 ^ r * m - 1) / 2 ^ e :=
  acceleratedOrbit_one_peak hm hn hdiv

example {n r m e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hn : n = 2 ^ r * m - 1) (hdiv : 2 ^ e ∣ 3 ^ r * m - 1) :
    acceleratedOrbit n (r + e) = n ↔
      (2 ^ (r + e) - 3 ^ r) * m = 2 ^ e - 1 ∧ 3 ^ r < 2 ^ (r + e) :=
  one_peak_cycle_diophantine hm he hn hdiv

example {n r e m : ℕ}
    (hr : 1 ≤ r) (he : 1 ≤ e) (hm : 1 ≤ m) (hr64 : r ≤ 64)
    (hn : n = 2 ^ r * m - 1) (hn3 : 3 ≤ n)
    (hdiv : 2 ^ e ∣ 3 ^ r * m - 1)
    (hcycle : acceleratedOrbit n (r + e) = n) : False :=
  no_nontrivial_one_peak_cycle_of_r_le_64 hr he hm hr64 hn hn3 hdiv hcycle

example {n k : ℕ} (hcycle : acceleratedOrbit n k = n) :
    ((2 : ℤ) ^ k - 3 ^ (cycleOdds n k)) * (n : ℤ) = cycleCorrectionZ n k :=
  cycle_eq_subZ hcycle

example {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcycle : acceleratedOrbit n k = n) :
    0 < cycleCorrection n k :=
  cycleCorrection_pos_of_nontrivial_cycle hn hk hcycle

example {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcycle : acceleratedOrbit n k = n) :
    3 ^ cycleOdds n k < 2 ^ k :=
  three_pow_lt_two_pow_of_nontrivial_cycle hn hk hcycle

example {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hcycle : acceleratedOrbit n k = n) :
    n = cycleCorrection n k / (2 ^ k - 3 ^ cycleOdds n k) :=
  cycle_start_eq_correction_div_gap hn hk hcycle

example {n : ℕ} (hn : 3 ≤ n) :
    ∀ k : ℕ, 0 < k → k ≤ 32 → acceleratedOrbit n k ≠ n :=
  acceleratedOrbit_ne_of_le_32 hn

example :
    ∀ n : ℕ, 3 ≤ n → n < 65536 →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 * Nat.size n ∧ acceleratedOrbit n k < n :=
  accelerated_descent_below_65536

end CollatzCycleExclusion

#check CollatzLevel13Affine.cycle_equation
#check CollatzLevel13Affine.correction_pos
#check CollatzLevel13Affine.three_pow_lt_two_pow_of_cycle
#check CollatzLevel13AffineAudit.unbounded_abstract_sharp_data
#check CollatzLevel13AffineAudit.trivial_cycle_fails_power_legendre_comparison
#check CollatzCycleExclusionAudit.one_peak_iff_needs_even_run
#check CollatzCycleExclusionAudit.one_peak_nat_subtraction_needs_e_pos
#check CollatzCycleExclusionKernelAudit.descentListCheck_sound
