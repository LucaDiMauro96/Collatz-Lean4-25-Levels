namespace CollatzEliminateOscillating

/-- The affine numerator is frozen, not rescaled, over a finite even tail. -/
theorem affine_identity_even_tail (n k m : ℕ)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    2 ^ (k + m) * acceleratedOrbit n (k + m) =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  rw [affine_identity, cycleOdds_add_of_even_tail n k m htail,
    cycleCorrection_add_of_even_tail n k m htail]

/-- A minimal counterexample cannot have the strict unscaled inequality along
an even tail: at positive total time it would contradict non-drop. -/
theorem minimalCounterexample_no_even_tail_drop_window {n k m : ℕ}
    (hmin : IsMinimalCounterexample n)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    ¬ (3 ^ cycleOdds n k * n + cycleCorrection n k < 2 ^ (k + m) * n) := by
  intro hlt
  by_cases hkm : k + m = 0
  · have hk : k = 0 := by omega
    have hm : m = 0 := by omega
    subst k
    subst m
    simp at hlt
  · have hnon := hmin.2.1 (k + m) (by omega)
    have hmul := Nat.mul_le_mul_left (2 ^ (k + m)) hnon
    rw [affine_identity_even_tail n k m htail] at hmul
    exact (not_lt_of_ge hmul) hlt

end CollatzEliminateOscillating
