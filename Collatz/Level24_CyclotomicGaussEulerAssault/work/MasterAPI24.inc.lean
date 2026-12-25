namespace CollatzGaussEulerAssault

/-- Reachability with an explicit accelerated-orbit time bound. -/
abbrev ReachesOneWithin24 (n fuel : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ fuel ∧ acceleratedOrbit n k = 1

/-- Boolean fuel soundness, with the same bound as the fuel search. -/
theorem reachesOneWithin24_of_reachesOneFuel {n fuel : ℕ}
    (h : reachesOneFuel n fuel = true) : ReachesOneWithin24 n fuel := by
  exact reachesOneFuel_bounded_sound h

/-- Forgetting a certified time bound gives ordinary reachability. -/
theorem reachesOne_of_reachesOneWithin24 {n fuel : ℕ}
    (h : ReachesOneWithin24 n fuel) : ReachesOne n := by
  obtain ⟨k, _hk, hk⟩ := h
  exact ⟨k, hk⟩

/-- A certified hitting time remains certified after weakening its bound. -/
theorem reachesOneWithin24_mono {n fuel bound : ℕ}
    (h : ReachesOneWithin24 n fuel) (hfuel : fuel ≤ bound) :
    ReachesOneWithin24 n bound := by
  obtain ⟨k, hk, horbit⟩ := h
  exact ⟨k, hk.trans hfuel, horbit⟩

/-- Generic soundness of a finite fuel-certified contiguous chunk. -/
theorem reachesOneWithin24_of_mem_fuel_chunk {start len fuel n : ℕ}
    (hcert : (List.range' start len).all
      (fun m => reachesOneFuel m fuel) = true)
    (hn : n ∈ List.range' start len) : ReachesOneWithin24 n fuel := by
  rw [List.all_eq_true] at hcert
  exact reachesOneWithin24_of_reachesOneFuel (hcert n hn)

/-- Generic unbounded soundness of a finite fuel-certified contiguous chunk. -/
theorem reachesOne_of_mem_fuel_chunk_24 {start len fuel n : ℕ}
    (hcert : (List.range' start len).all
      (fun m => reachesOneFuel m fuel) = true)
    (hn : n ∈ List.range' start len) : ReachesOne n := by
  exact reachesOne_of_reachesOneWithin24
    (reachesOneWithin24_of_mem_fuel_chunk hcert hn)

/-- The sixteen sealed 256-value chunks certify a time bound of 150 through 4096. -/
theorem reachesOneWithin24_150_of_pos_of_le_4096 {n : ℕ}
    (hn : 1 ≤ n) (hmax : n ≤ 4096) : ReachesOneWithin24 n 150 := by
  exact exists_hit_time_le_150_of_pos_of_le_4096 hn hmax

/-- The sixteen sealed chunks give ordinary reachability through 4096. -/
theorem tower24_reachesOne_of_pos_of_le_4096 {n : ℕ}
    (hn : 1 ≤ n) (hmax : n ≤ 4096) : ReachesOne n := by
  exact reachesOne_of_pos_of_le_4096 hn hmax

/-- A hypothetical minimal counterexample lies beyond the certified range. -/
theorem tower24_minimalCounterexample_4097_le {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 4097 ≤ n := by
  exact minimalCounterexample_4097_le hmin

/-- A hypothetical minimal counterexample has binary size at least thirteen. -/
theorem tower24_minimalCounterexample_thirteen_le_size {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 13 ≤ Nat.size n := by
  exact minimalCounterexample_thirteen_le_size hmin

/-- The range and size interfaces used by the uniform Level24 laws. -/
theorem tower24_minimalCounterexample_range_and_size {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 4097 ≤ n ∧ 13 ≤ Nat.size n := by
  exact ⟨tower24_minimalCounterexample_4097_le hmin,
    tower24_minimalCounterexample_thirteen_le_size hmin⟩

/-- Final conditional master theorem: both asymptotic frontiers remain explicit. -/
theorem collatz_master_theorem_24
    (hnontrapping : FiniteSupportNonTrapping)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  exact collatz_of_single_nonTrapping_and_noCompWindow hnontrapping hwindow

/-- Under both frontiers, no minimal counterexample exists. -/
theorem no_minimalCounterexample_24
    (hnontrapping : FiniteSupportNonTrapping)
    (hwindow : NoCompensatedDropWindow) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n := by
  exact no_minimal_counterexample_of_bridge hnontrapping
    (noCompensatedDropWindow_implies_oscillatingNonCompensation hwindow)

end CollatzGaussEulerAssault
