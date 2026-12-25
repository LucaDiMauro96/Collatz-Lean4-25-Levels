/-
Direction A additions, extracted from the accepted Direction A development.
The canonical orbit, affine identity, minimality predicate and size API live in
IntegrationCore.lean; this fragment adds only non-duplicate declarations.
-/

namespace CollatzMinimalBridge

theorem cycleOdds_le (n k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · simpa [cycleOdds, h] using ih.trans (Nat.le_succ k)
      · simpa [cycleOdds, h] using Nat.succ_le_succ ih

theorem cycleOdds_monotone (n : ℕ) : Monotone (cycleOdds n) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases h : Even (acceleratedOrbit n k) <;> simp [cycleOdds, h]

theorem two_mul_acceleratedStep (n : ℕ) :
    2 * acceleratedStep n = if Even n then n else 3 * n + 1 := by
  by_cases h : Even n
  · simp [acceleratedStep, h, Nat.two_mul_div_two_of_even h]
  · have hOdd : Odd n := Nat.not_even_iff_odd.mp h
    have hn : n % 2 = 1 := Nat.odd_iff.mp hOdd
    have hEven : Even (3 * n + 1) := by
      rw [Nat.even_iff]
      omega
    simp [acceleratedStep, h, Nat.two_mul_div_two_of_even hEven]

/-- Level 19-compatible name for the affine identity. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correction (n k : ℕ) :
    2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k :=
  affine_identity n k

/-- The odd-step recurrence for the sharp correction cap. -/
theorem correctionCap_odd (S k : ℕ) (hSk : S ≤ k) :
    (3 ^ (S + 1) - 2 ^ (S + 1)) * 2 ^ (k + 1 - (S + 1)) =
      3 * ((3 ^ S - 2 ^ S) * 2 ^ (k - S)) + 2 ^ k := by
  have h23 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
  have hsub : 3 ^ (S + 1) - 2 ^ (S + 1) = 3 * (3 ^ S - 2 ^ S) + 2 ^ S := by
    simp only [pow_succ]
    omega
  have hpow : 2 ^ S * 2 ^ (k - S) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hSk]
  rw [show k + 1 - (S + 1) = k - S by omega, hsub, add_mul, ← mul_assoc, hpow]

/-- The sharp uniform bound on the affine correction. -/
theorem cycleCorrection_le (n k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
      by_cases h : Even (acceleratedOrbit n k)
      · simp only [cycleOdds, cycleCorrection, if_pos h, Nat.add_zero]
        exact ih.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · simp only [cycleOdds, cycleCorrection, if_neg h]
        rw [correctionCap_odd (cycleOdds n k) k hSk]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 ih) (2 ^ k)

/-- Level 19-compatible name for the sharp correction bound. -/
theorem cycleCorrection_bound (n k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) :=
  cycleCorrection_le n k

/-- Natural-subtraction lower bound for an affine no-drop inequality. -/
theorem affine_tsub_mul_le {p q n c : ℕ}
    (h : p * n ≤ q * n + c) : (p - q) * n ≤ c := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  simpa [Nat.add_comm] using h

/-- Strict affine descent in additive form.  There is no subtraction and no
hypothesis comparing `p` and `q`. -/
theorem affine_endpoint_lt_iff_add {p q n x c : ℕ} (hp : 0 < p)
    (haff : p * x = q * n + c) : x < n ↔ c + q * n < p * n := by
  constructor
  · intro hx
    have hlt : p * x < p * n := (Nat.mul_lt_mul_left hp).2 hx
    rw [haff] at hlt
    simpa [Nat.add_comm] using hlt
  · intro hc
    apply (Nat.mul_lt_mul_left hp).1
    rw [haff]
    simpa [Nat.add_comm] using hc

/-- Exact additive characterization of accelerated-orbit descent.  In
particular it applies for every `n ≥ 1` and `k ≥ 1`; those hypotheses are not
needed. -/
theorem orbit_lt_iff_correction_add_three_pow_mul_lt (n k : ℕ) :
    acceleratedOrbit n k < n ↔
      cycleCorrection n k + 3 ^ cycleOdds n k * n < 2 ^ k * n := by
  exact affine_endpoint_lt_iff_add (by positivity) (affine_identity n k)

/-- In the nonnegative-gap regime, strict descent is exactly the strict
correction bound. -/
theorem affine_endpoint_lt_iff_tsub {p q n x c : ℕ} (hp : 0 < p)
    (hqp : q ≤ p) (haff : p * x = q * n + c) :
    x < n ↔ c < (p - q) * n := by
  have hsub : (p - q) * n + q * n = p * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hqp]
  constructor
  · intro hx
    have hlt : p * x < p * n := (Nat.mul_lt_mul_left hp).2 hx
    rw [haff] at hlt
    omega
  · intro hc
    apply (Nat.mul_lt_mul_left hp).1
    rw [haff]
    omega

/-- Exact natural-subtraction characterization under the requested strict
power inequality. -/
theorem orbit_lt_iff_correction_lt_of_three_pow_lt (n k : ℕ)
    (hgap : 3 ^ cycleOdds n k < 2 ^ k) :
    acceleratedOrbit n k < n ↔
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n := by
  exact affine_endpoint_lt_iff_tsub (by positivity) hgap.le (affine_identity n k)

/-- The same characterization with a non-strict power hypothesis. -/
theorem orbit_lt_iff_correction_lt (n k : ℕ)
    (hgap : 3 ^ cycleOdds n k ≤ 2 ^ k) :
    acceleratedOrbit n k < n ↔
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n := by
  exact affine_endpoint_lt_iff_tsub (by positivity) hgap (affine_identity n k)

/-- A minimal counterexample has the explicit correction lower bound at every
horizon.  The `k = 0` case is trivial and is included. -/
theorem minimal_counterexample_correction_lower_bound {n k : ℕ}
    (hmin : IsMinimalCounterexample n) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  by_cases hk : k = 0
  · subst k
    simp
  · apply affine_tsub_mul_le
    calc
      2 ^ k * n ≤ 2 ^ k * acceleratedOrbit n k :=
        Nat.mul_le_mul_left _ (hmin.2.1 k (by omega))
      _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := affine_identity n k

/-- Lower binary-size bound, copied from Level 20. -/
theorem size_eq_lower_bound {n L : ℕ} (hL : 1 ≤ L) (hsize : Nat.size n = L) :
    2 ^ (L - 1) ≤ n := by
  exact Nat.lt_size.mp (by omega)

/-- Combining minimality, the sharp cap, and the size-shell lower bound. -/
theorem minimal_counterexample_shell_gap_le_cap {n k L : ℕ}
    (hmin : IsMinimalCounterexample n) (hsize : Nat.size n = L) (hL : 1 ≤ L) :
    (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1) ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) := by
  have hshell : 2 ^ (L - 1) ≤ n := size_eq_lower_bound hL hsize
  have hmul :
      (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1) ≤
        (2 ^ k - 3 ^ cycleOdds n k) * n :=
    Nat.mul_le_mul_left _ hshell
  exact hmul.trans ((minimal_counterexample_correction_lower_bound hmin).trans
    (cycleCorrection_le n k))

/-- Thus every step with cap strictly below the shell-scaled gap is excluded. -/
theorem minimal_counterexample_not_cap_lt_shell_gap {n k L : ℕ}
    (hmin : IsMinimalCounterexample n) (hsize : Nat.size n = L) (hL : 1 ≤ L) :
    ¬ ((3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k) <
        (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1)) := by
  exact not_lt_of_ge (minimal_counterexample_shell_gap_le_cap hmin hsize hL)

/-- The shell exclusion specialized to the counterexample's own binary size. -/
theorem minimal_counterexample_not_cap_lt_own_shell_gap {n k : ℕ}
    (hmin : IsMinimalCounterexample n) :
    ¬ ((3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k) <
        (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (Nat.size n - 1)) := by
  apply minimal_counterexample_not_cap_lt_shell_gap hmin rfl
  have hsize := two_le_size_of_three_le hmin.1
  omega

end CollatzMinimalBridge
