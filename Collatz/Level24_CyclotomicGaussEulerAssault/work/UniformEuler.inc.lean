namespace CollatzGaussEulerAssault

/-- Uniform Euler descent below the size-shell correction bound. -/
theorem uniform_euler_drop_criterion {n L k : ℕ}
    (hL : 13 ≤ L) (hsize : Nat.size n = L)
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1)) :
    acceleratedOrbit n k < n := by
  have hsizePos : 1 ≤ L := by omega
  have hlower := size_bounds hsize hsizePos
  have hmul := Nat.mul_le_mul_left (2 ^ k - 3 ^ cycleOdds n k) hlower.1
  have hstrict : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n :=
    hc.trans_le hmul
  exact (orbit_lt_iff_correction_lt_of_three_pow_lt n k hgap).mpr hstrict

/-- The same criterion is incompatible with minimal positive-time non-drop. -/
theorem minimalCounterexample_euler_contradiction {n L k : ℕ}
    (hL : 13 ≤ L) (hsize : Nat.size n = L)
    (hmin : IsMinimalCounterexample n) (hk : 1 ≤ k)
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1)) :
    False := by
  have hdrop := uniform_euler_drop_criterion hL hsize hgap hc
  exact (not_lt_of_ge (hmin.2.1 k hk)) hdrop

/-- Uniform compensation band from the minimal lower bound and geometric cap. -/
theorem uniform_large_n_compensation_band {n L k : ℕ}
    (hL : 13 ≤ L) (hsize : Nat.size n = L)
    (hmin : IsMinimalCounterexample n) (hk : 1 ≤ k)
    (hgap : 3 ^ cycleOdds n k < 2 ^ k) :
    (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1 + cycleOdds n k) ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k := by
  have hsizePos : 1 ≤ L := by omega
  have hlower := size_bounds hsize hsizePos
  have hmain : 2 ^ k * n ≤ 3 ^ cycleOdds n k * n + cycleCorrection n k := by
    calc
      2 ^ k * n ≤ 2 ^ k * acceleratedOrbit n k :=
        Nat.mul_le_mul_left _ (hmin.2.1 k hk)
      _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := affine_identity n k
  have hsub : (2 ^ k - 3 ^ cycleOdds n k) * n + 3 ^ cycleOdds n k * n =
      2 ^ k * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hgap.le]
  have hminimal : (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    omega
  have hmul : (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1) ≤ cycleCorrection n k :=
    (Nat.mul_le_mul_left (2 ^ k - 3 ^ cycleOdds n k) hlower.1).trans hminimal
  have hpow := Nat.mul_le_mul_right (2 ^ cycleOdds n k) hmul
  have hcap := cycleCorrection_le_geometric_window n k
  have hle := hpow.trans hcap
  simpa [Nat.mul_assoc, ← pow_add] using hle

/-- The same uniform band after an even tail: only the left time exponent moves. -/
theorem uniform_large_n_compensation_band_even_tail {n L k m : ℕ}
    (hL : 13 ≤ L) (hsize : Nat.size n = L)
    (hmin : IsMinimalCounterexample n) (hk : 1 ≤ k)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j)))
    (hgap : 3 ^ cycleOdds n k < 2 ^ k) :
    (2 ^ (k + m) - 3 ^ cycleOdds n k) * 2 ^ (L - 1 + cycleOdds n k) ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k := by
  have hsizePos : 1 ≤ L := by omega
  have hlower := size_bounds hsize hsizePos
  have hnon := hmin.2.1 (k + m) (by omega)
  have hgap' : 3 ^ cycleOdds n k < 2 ^ (k + m) :=
    hgap.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k m))
  have hmain : 2 ^ (k + m) * n ≤ 3 ^ cycleOdds n k * n + cycleCorrection n k := by
    calc
      2 ^ (k + m) * n ≤ 2 ^ (k + m) * acceleratedOrbit n (k + m) :=
        Nat.mul_le_mul_left _ hnon
      _ = 3 ^ cycleOdds n k * n + cycleCorrection n k :=
        affine_identity_even_tail n k m htail
  have hsub : (2 ^ (k + m) - 3 ^ cycleOdds n k) * n + 3 ^ cycleOdds n k * n =
      2 ^ (k + m) * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hgap'.le]
  have hminimal : (2 ^ (k + m) - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    omega
  have hmul : (2 ^ (k + m) - 3 ^ cycleOdds n k) * 2 ^ (L - 1) ≤
      cycleCorrection n k :=
    (Nat.mul_le_mul_left (2 ^ (k + m) - 3 ^ cycleOdds n k) hlower.1).trans hminimal
  have hpow := Nat.mul_le_mul_right (2 ^ cycleOdds n k) hmul
  have hcap := cycleCorrection_le_geometric_window n k
  have hle := hpow.trans hcap
  simpa [Nat.mul_assoc, ← pow_add] using hle

/-- Small-range interface reused from the sixteen fuel certificates. -/
theorem tower24_reachesOne_of_pos_of_le_4096 {n : ℕ}
    (hn : 1 ≤ n) (hmax : n ≤ 4096) : ReachesOne n :=
  reachesOne_of_pos_of_le_4096 hn hmax

/-- Minimal-counterexample size interface reused from Level 22. -/
theorem tower24_minimalCounterexample_thirteen_le_size {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 13 ≤ Nat.size n :=
  minimalCounterexample_thirteen_le_size hmin

/-- Final conditional master theorem of the 24-level tower. -/
theorem collatz_master_theorem_24
    (hnontrapping : FiniteSupportNonTrapping)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  exact collatz_of_single_nonTrapping_and_noCompWindow hnontrapping hwindow

end CollatzGaussEulerAssault
