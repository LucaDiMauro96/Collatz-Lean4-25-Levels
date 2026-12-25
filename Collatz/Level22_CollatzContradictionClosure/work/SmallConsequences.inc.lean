namespace CollatzContradictionClosure

/-- A hypothetical minimal counterexample lies above the certified range. -/
theorem minimalCounterexample_4097_le {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 4097 ≤ n := by
  by_contra hnot
  have hmax : n ≤ 4096 := by omega
  have hn : 1 ≤ n := by omega
  obtain ⟨k, hk⟩ := reachesOne_of_pos_of_le_4096 hn hmax
  by_cases hk0 : k = 0
  · subst k
    simp only [acceleratedOrbit_zero] at hk
    have hthree := hmin.1
    omega
  · have hkpos : 1 ≤ k := by omega
    have hdrop : acceleratedOrbit n k < n := by
      have hthree := hmin.1
      omega
    exact (not_lt_of_ge (hmin.2.1 k hkpos)) hdrop

/-- Consequently its binary size is at least thirteen. -/
theorem minimalCounterexample_thirteen_le_size {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 13 ≤ Nat.size n := by
  have hmono := Nat.size_le_size (show 4096 ≤ n by
    have hlarge := minimalCounterexample_4097_le hmin
    omega)
  have hsize : Nat.size 4096 = 13 := by decide
  omega

end CollatzContradictionClosure
