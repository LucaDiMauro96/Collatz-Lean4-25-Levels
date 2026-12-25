/-
Direction B: bounded odd counts and divergence for a no-descent orbit.

Integration prerequisites inside `CollatzMinimalBridge`:
  `acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `cycleOdds_monotone`,
  `affine_identity`, `IsMinimalCounterexample`, and Direction A's
  `orbit_lt_iff_correction_add_three_pow_mul_lt`.
This file is a namespace fragment: concatenate it after Direction A's core.
No open arithmetic assertion (in particular, NonTrapping) is used.
-/

namespace CollatzMinimalBridge

/-- Bounded natural-valued monotone sequences of odd counts stabilize. -/
theorem cycleOdds_eventually_constant_of_bounded {n B : ℕ}
    (hbound : ∀ k, cycleOdds n k ≤ B) :
    ∃ S N : ℕ, ∀ k ≥ N, cycleOdds n k = S := by
  exact converges_of_monotone_of_bounded (cycleOdds_monotone n) hbound

/-- Once the odd count is constant, every later input is even, so the
correction is constant as well. -/
theorem cycleCorrection_eventually_constant_of_bounded {n B : ℕ}
    (hbound : ∀ k, cycleOdds n k ≤ B) :
    ∃ N : ℕ,
      (∀ k ≥ N, cycleOdds n k = cycleOdds n N) ∧
      (∀ k ≥ N, cycleCorrection n k = cycleCorrection n N) := by
  obtain ⟨S, N, hS⟩ := cycleOdds_eventually_constant_of_bounded (n := n) hbound
  have hSN : cycleOdds n N = S := hS N le_rfl
  refine ⟨N, ?_, ?_⟩
  · intro k hk
    exact (hS k hk).trans hSN.symm
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
        have hk' : N ≤ k + 1 := by omega
        have heven : Even (acceleratedOrbit n k) := by
          by_contra hne
          have hrec : cycleOdds n (k + 1) = cycleOdds n k + 1 := by
            simp [cycleOdds, hne]
          have hSk := hS k hk
          have hSk' := hS (k + 1) hk'
          omega
        simpa [cycleCorrection, heven] using ih

/-- The affine numerator is eventually constant when the odd count is bounded. -/
theorem affine_numerator_eventually_constant_of_bounded {n B : ℕ}
    (hbound : ∀ k, cycleOdds n k ≤ B) :
    ∃ A N : ℕ, ∀ k ≥ N,
      3 ^ cycleOdds n k * n + cycleCorrection n k = A := by
  obtain ⟨N, hodds, hcorrection⟩ :=
    cycleCorrection_eventually_constant_of_bounded (n := n) hbound
  refine ⟨3 ^ cycleOdds n N * n + cycleCorrection n N, N, ?_⟩
  intro k hk
  rw [hodds k hk, hcorrection k hk]

/-- The requested bounded-odds descent wrapper.  The bound on `S` is an
explicit interface hypothesis; the strict additive inequality is the actual
arithmetic descent criterion. -/
theorem bounded_odds_forces_descent {n k S_max : ℕ}
    (_hS : cycleOdds n k ≤ S_max)
    (hlt : cycleCorrection n k + 3 ^ cycleOdds n k * n < 2 ^ k * n) :
    acceleratedOrbit n k < n := by
  exact (orbit_lt_iff_correction_add_three_pow_mul_lt n k).2 hlt

/-- A minimal counterexample has no positive-time bounded-odds descent witness. -/
theorem minimal_counterexample_no_bounded_odds_descent {n k S_max : ℕ}
    (hmin : IsMinimalCounterexample n) (hk : 1 ≤ k)
    (hS : cycleOdds n k ≤ S_max)
    (hlt : cycleCorrection n k + 3 ^ cycleOdds n k * n < 2 ^ k * n) :
    False := by
  exact (not_lt_of_ge (hmin.2.1 k hk)) (bounded_odds_forces_descent hS hlt)

/-- Existential form of the preceding obstruction. -/
theorem minimal_counterexample_not_exists_bounded_odds_descent {n S_max : ℕ}
    (hmin : IsMinimalCounterexample n) :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ cycleOdds n k ≤ S_max ∧
      cycleCorrection n k + 3 ^ cycleOdds n k * n < 2 ^ k * n := by
  rintro ⟨k, hk, hS, hlt⟩
  exact minimal_counterexample_no_bounded_odds_descent hmin hk hS hlt

/-- Large-time arithmetic turns a global odd-count bound into an actual
positive-time descent.  The explicit time is positive, lies in the stable
region, and makes `2^k*n` larger than the constant affine numerator. -/
theorem exists_descent_of_bounded_cycleOdds {n B : ℕ} (hn : 1 ≤ n)
    (hbound : ∀ k, cycleOdds n k ≤ B) :
    ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n := by
  obtain ⟨A, N, hA⟩ := affine_numerator_eventually_constant_of_bounded (n := n) hbound
  let k := N + Nat.size A + 1
  have hNk : N ≤ k := by
    dsimp [k]
    omega
  have hk : 1 ≤ k := by
    dsimp [k]
    omega
  have hpow : 2 ^ (Nat.size A) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  have hnmul : 2 ^ k ≤ 2 ^ k * n := by
    simpa using Nat.mul_le_mul_left (2 ^ k) hn
  have hAlt : A < 2 ^ k * n :=
    (Nat.lt_size_self A).trans_le (hpow.trans hnmul)
  refine ⟨k, hk, bounded_odds_forces_descent (S_max := B) (hbound k) ?_⟩
  calc
    cycleCorrection n k + 3 ^ cycleOdds n k * n =
        3 ^ cycleOdds n k * n + cycleCorrection n k := Nat.add_comm _ _
    _ = A := hA k hNk
    _ < 2 ^ k * n := hAlt

/-- A positive no-descent orbit has unbounded odd counts. -/
theorem tendsto_cycleOdds_of_no_descent {n : ℕ} (hn : 1 ≤ n)
    (hno : ∀ k : ℕ, 1 ≤ k → n ≤ acceleratedOrbit n k) :
    Filter.Tendsto (cycleOdds n) Filter.atTop Filter.atTop := by
  apply (cycleOdds_monotone n).tendsto_atTop_atTop
  intro B
  by_contra h
  have hbound : ∀ k, cycleOdds n k ≤ B := by
    intro k
    by_contra hk
    exact h ⟨k, by omega⟩
  obtain ⟨k, hk, hdrop⟩ := exists_descent_of_bounded_cycleOdds hn hbound
  exact (not_lt_of_ge (hno k hk)) hdrop

/-- In particular, the odd count along a hypothetical minimal counterexample
tends to infinity.  This is proved and does not assume NonTrapping. -/
theorem tendsto_cycleOdds_minimalCounterexample {n : ℕ}
    (hmin : IsMinimalCounterexample n) :
    Filter.Tendsto (cycleOdds n) Filter.atTop Filter.atTop := by
  exact tendsto_cycleOdds_of_no_descent ((by decide : 1 ≤ 3).trans hmin.1) hmin.2.1

end CollatzMinimalBridge
