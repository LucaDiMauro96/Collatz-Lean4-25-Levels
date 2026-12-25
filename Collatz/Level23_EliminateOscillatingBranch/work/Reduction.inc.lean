namespace CollatzEliminateOscillating

/-- Absence of strict non-rebel correction/descent windows for every
hypothetical large minimal counterexample. This is an explicit open frontier,
not an assertion proved by this module. -/
abbrev NoCompensatedDropWindow : Prop :=
  ∀ n : ℕ, 4097 ≤ n → IsMinimalCounterexample n →
    ∀ k : ℕ, 1 ≤ k → 3 ^ cycleOdds n k < 2 ^ k →
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n

/-- A no-window premise eliminates the compensated oscillating branch. -/
theorem noCompensatedDropWindow_implies_oscillatingNonCompensation
    (hwindow : NoCompensatedDropWindow) : OscillatingNonCompensation := by
  intro n _hn3 hmin hcomp
  have hlarge : 4097 ≤ n := minimalCounterexample_4097_le hmin
  obtain ⟨k, hk, hgap, hlower⟩ := hcomp 1
  have hdesc := hwindow n hlarge hmin k hk hgap
  exact (not_lt_of_ge hlower) hdesc

/-- API alias for the no-window elimination of oscillation. -/
theorem oscillatingNonCompensation_of_noCompensatedDropWindow
    (hwindow : NoCompensatedDropWindow) : OscillatingNonCompensation :=
  noCompensatedDropWindow_implies_oscillatingNonCompensation hwindow

/-- The single NonTrapping/no-window bridge to Collatz, conditional on both
explicit premises. -/
theorem collatz_of_single_nonTrapping_and_noCompWindow
    (hnontrapping : FiniteSupportNonTrapping)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  exact collatz_reaches_one_of_bridge hnontrapping
    (noCompensatedDropWindow_implies_oscillatingNonCompensation hwindow)

/-- Every small nontrivial integer has a positive-time strict non-rebel
correction/descent window at most 150. -/
theorem exists_nonCompensatedDropWindow_of_three_le_le_4096 {n : ℕ}
    (hn3 : 3 ≤ n) (hnmax : n ≤ 4096) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 150 ∧
      3 ^ cycleOdds n k < 2 ^ k ∧
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n := by
  obtain ⟨k, hk150, hk1⟩ := exists_hit_time_le_150_of_pos_of_le_4096
    (by omega) hnmax
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk1
    omega
  have hdrop : acceleratedOrbit n k < n := by omega
  have hadd := (orbit_lt_iff_correction_add_three_pow_mul_lt n k).mp hdrop
  have hmul : 3 ^ cycleOdds n k * n < 2 ^ k * n := by omega
  have hgap : 3 ^ cycleOdds n k < 2 ^ k :=
    (Nat.mul_lt_mul_right (show 0 < n by omega)).mp hmul
  have hstrict := (orbit_lt_iff_correction_lt_of_three_pow_lt n k hgap).mp hdrop
  exact ⟨k, hkpos, hk150, hgap, hstrict⟩

end CollatzEliminateOscillating
