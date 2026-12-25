namespace CollatzEliminateOscillating

/-- The `m` consecutive accelerated inputs beginning at time `k` are even.
The list has exactly the indices `k, ..., k + m - 1`. -/
abbrev EvenTail (n k m : ℕ) : Prop :=
  ∀ j ∈ List.range' k m, Even (acceleratedOrbit n j)

/-- Restrict an even tail of length `m + 1` to its prefix of length `m`. -/
theorem evenTail_prefix {n k m : ℕ} (htail : EvenTail n k (m + 1)) :
    EvenTail n k m := by
  intro j hj
  have hj' := List.mem_range'_1.mp hj
  exact htail j (List.mem_range'_1.mpr (by omega))

/-- The last input of an even tail of length `m + 1` is at time `k + m`. -/
theorem evenTail_last {n k m : ℕ} (htail : EvenTail n k (m + 1)) :
    Even (acceleratedOrbit n (k + m)) := by
  apply htail (k + m)
  exact List.mem_range'_1.mpr ⟨by omega, by omega⟩

/-- Odd counts are frozen along an even tail. -/
theorem cycleOdds_evenTail (n k : ℕ) :
    ∀ m : ℕ, EvenTail n k m →
      cycleOdds n (k + m) = cycleOdds n k := by
  intro m
  induction m with
  | zero =>
      intro _
      simp
  | succ m ih =>
      intro htail
      have hlast := evenTail_last htail
      calc
        cycleOdds n (k + (m + 1)) =
            cycleOdds n (k + m) +
              (if Even (acceleratedOrbit n (k + m)) then 0 else 1) := by
          rw [show k + (m + 1) = (k + m) + 1 by omega]
          simp only [cycleOdds]
        _ = cycleOdds n (k + m) := by rw [if_pos hlast, Nat.add_zero]
        _ = cycleOdds n k := ih (evenTail_prefix htail)

/-- Corrections are frozen along an even tail. -/
theorem cycleCorrection_evenTail (n k : ℕ) :
    ∀ m : ℕ, EvenTail n k m →
      cycleCorrection n (k + m) = cycleCorrection n k := by
  intro m
  induction m with
  | zero =>
      intro _
      simp
  | succ m ih =>
      intro htail
      have hlast := evenTail_last htail
      calc
        cycleCorrection n (k + (m + 1)) =
            if Even (acceleratedOrbit n (k + m)) then
              cycleCorrection n (k + m)
            else 3 * cycleCorrection n (k + m) + 2 ^ (k + m) := by
          rw [show k + (m + 1) = (k + m) + 1 by omega]
          simp only [cycleCorrection]
        _ = cycleCorrection n (k + m) := if_pos hlast
        _ = cycleCorrection n k := ih (evenTail_prefix htail)

/-- Exact orbit scaling along an even tail. -/
theorem two_pow_mul_orbit_evenTail (n k : ℕ) :
    ∀ m : ℕ, EvenTail n k m →
      2 ^ m * acceleratedOrbit n (k + m) = acceleratedOrbit n k := by
  intro m
  induction m with
  | zero =>
      intro _
      simp
  | succ m ih =>
      intro htail
      have hlast := evenTail_last htail
      have hstep :
          2 * acceleratedOrbit n ((k + m) + 1) =
            acceleratedOrbit n (k + m) := by
        rw [acceleratedOrbit_succ]
        exact two_mul_acceleratedStep_of_even hlast
      calc
        2 ^ (m + 1) * acceleratedOrbit n (k + (m + 1)) =
            2 ^ m * (2 * acceleratedOrbit n ((k + m) + 1)) := by
          rw [show k + (m + 1) = (k + m) + 1 by omega, pow_succ]
          ring
        _ = 2 ^ m * acceleratedOrbit n (k + m) := by rw [hstep]
        _ = acceleratedOrbit n k := ih (evenTail_prefix htail)

/-- The affine numerator at the end of an even tail is the original numerator,
without an additional factor `2 ^ m`. -/
theorem affine_identity_evenTail {n k m : ℕ} (htail : EvenTail n k m) :
    2 ^ (k + m) * acceleratedOrbit n (k + m) =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  calc
    2 ^ (k + m) * acceleratedOrbit n (k + m) =
        3 ^ cycleOdds n (k + m) * n + cycleCorrection n (k + m) :=
      affine_identity n (k + m)
    _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := by
      rw [cycleOdds_evenTail n k m htail,
        cycleCorrection_evenTail n k m htail]

/-- Multiplying the base-time affine identity by `2 ^ m` scales the numerator,
but leaves the base-time orbit value on the left. -/
theorem affine_identity_scaled_base (n k m : ℕ) :
    2 ^ (k + m) * acceleratedOrbit n k =
      2 ^ m * (3 ^ cycleOdds n k * n + cycleCorrection n k) := by
  calc
    2 ^ (k + m) * acceleratedOrbit n k =
        2 ^ m * (2 ^ k * acceleratedOrbit n k) := by
      rw [pow_add]
      ring
    _ = 2 ^ m * (3 ^ cycleOdds n k * n + cycleCorrection n k) := by
      rw [affine_identity]

/-- The scaled comparison is exactly descent at the base time `k`. -/
theorem orbit_lt_base_iff_scaled_affine_numerator_lt (n k m : ℕ) :
    acceleratedOrbit n k < n ↔
      2 ^ m * (3 ^ cycleOdds n k * n + cycleCorrection n k) <
        2 ^ (k + m) * n := by
  have hp : 0 < 2 ^ m := by positivity
  rw [orbit_lt_iff_correction_add_three_pow_mul_lt]
  constructor
  · intro h
    calc
      2 ^ m * (3 ^ cycleOdds n k * n + cycleCorrection n k) =
          2 ^ m * (cycleCorrection n k + 3 ^ cycleOdds n k * n) := by ring
      _ < 2 ^ m * (2 ^ k * n) := (Nat.mul_lt_mul_left hp).2 h
      _ = 2 ^ (k + m) * n := by
        rw [pow_add]
        ring
  · intro h
    apply (Nat.mul_lt_mul_left hp).1
    calc
      2 ^ m * (cycleCorrection n k + 3 ^ cycleOdds n k * n) =
          2 ^ m * (3 ^ cycleOdds n k * n + cycleCorrection n k) := by ring
      _ < 2 ^ (k + m) * n := h
      _ = 2 ^ m * (2 ^ k * n) := by
        rw [pow_add]
        ring

/-- Along an even tail, the unscaled comparison is exactly descent at the tail
endpoint `k + m`. -/
theorem orbit_lt_evenTail_iff_affine_numerator_lt {n k m : ℕ}
    (htail : EvenTail n k m) :
    acceleratedOrbit n (k + m) < n ↔
      3 ^ cycleOdds n k * n + cycleCorrection n k < 2 ^ (k + m) * n := by
  rw [orbit_lt_iff_correction_add_three_pow_mul_lt,
    cycleOdds_evenTail n k m htail, cycleCorrection_evenTail n k m htail]
  constructor <;> intro h <;> omega

/-- The requested `n = 1`, `k = 2`, `m = 1` arithmetic fixture distinguishes
the unscaled cross-time inequality from base-time descent. -/
theorem audit_unscaled_cross_time_fixture :
    3 ^ cycleOdds 1 2 * 1 + cycleCorrection 1 2 < 2 ^ (2 + 1) * 1 ∧
      ¬ acceleratedOrbit 1 2 < 1 := by
  decide

/-- At the same fixture, the scaled comparison is false. -/
theorem audit_scaled_cross_time_fixture :
    ¬ 2 ^ 1 * (3 ^ cycleOdds 1 2 * 1 + cycleCorrection 1 2) <
      2 ^ (2 + 1) * 1 := by
  decide

/-- The requested fixture is not itself an even-tail fixture. -/
theorem audit_requested_fixture_tail_is_not_even : ¬ EvenTail 1 2 1 := by
  decide

/-- A genuine even tail distinguishes tail-end descent from the scaled
base-time comparison: the unscaled inequality and tail-end descent hold, while
the scaled comparison is false. -/
theorem audit_genuine_even_tail_distinguishes_criteria :
    EvenTail 4 0 1 ∧
      acceleratedOrbit 4 (0 + 1) < 4 ∧
      3 ^ cycleOdds 4 0 * 4 + cycleCorrection 4 0 < 2 ^ (0 + 1) * 4 ∧
      ¬ 2 ^ 1 * (3 ^ cycleOdds 4 0 * 4 + cycleCorrection 4 0) <
        2 ^ (0 + 1) * 4 := by
  decide

end CollatzEliminateOscillating
