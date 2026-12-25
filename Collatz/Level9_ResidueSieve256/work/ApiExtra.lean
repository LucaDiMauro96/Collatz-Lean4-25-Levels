/-!
# Additional canonical Level-9 adapters

These declarations use only the public API exposed by `Api.lean`.  They make
the requested theorem names explicit without altering any sealed component.
The former good-visit/non-growth statement appears only as a proved refutation;
`HighOddDensityResidue256Conjecture` is the sole open residue frontier.
-/

namespace CollatzResidueSieve256

/-- Terras--Euler critical threshold, stated for any exact affine representation.
The arithmetic uses only the displayed identity; no identification of `S` or
`C` with a particular recursion is needed. -/
theorem modular_descent_of_small_odd_count {n k S C : ℕ}
    (hpow : 3 ^ S < 2 ^ k)
    (hAffine : 2 ^ k * acceleratedOrbit n k = 3 ^ S * n + C)
    (hcritical : C < (2 ^ k - 3 ^ S) * n) :
    acceleratedOrbit n k < n := by
  have hle : 3 ^ S ≤ 2 ^ k := Nat.le_of_lt hpow
  have hdecomp : (2 ^ k - 3 ^ S) * n + 3 ^ S * n = 2 ^ k * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hle]
  have hlt : 3 ^ S * n + C < 2 ^ k * n := by
    calc
      3 ^ S * n + C < 3 ^ S * n + (2 ^ k - 3 ^ S) * n :=
        Nat.add_lt_add_left hcritical _
      _ = (2 ^ k - 3 ^ S) * n + 3 ^ S * n := Nat.add_comm _ _
      _ = 2 ^ k * n := hdecomp
  rw [← hAffine] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- A strict numerical decrease which stays in the same binary-size band
strictly decreases the distance from the band's lower power-of-two edge. -/
theorem distance_to_lower_band_decreases {s x x' : ℕ}
    (hs : 1 ≤ s) (hx : Nat.size x = s) (hx' : Nat.size x' = s)
    (hdecrease : x' < x) :
    x' - 2 ^ (s - 1) < x - 2 ^ (s - 1) := by
  have hlo : 2 ^ (s - 1) ≤ x' := by
    apply Nat.lt_size.mp
    omega
  omega

/-- [H] Numerical descent at every value of one fixed size band. -/
abbrev NumericalDescentCage (f : ℕ → ℕ) (s : ℕ) : Prop :=
  Assembly256.Cage.CollatzResidueSieve256.SizeCage.NumericalDescentCage f s

/-- [C] Repeated numerical descent at every same-band restart forces a final
strict `Nat.size` drop.  Intermediate iterates may increase in size, and the
selected descent endpoints need not be consecutive in the original orbit. -/
theorem value_descent_chain_forces_size_drop {f : ℕ → ℕ} {s : ℕ}
    (hcage : NumericalDescentCage f s) :
    ∀ n, InSizeBand s n → ∃ k, 1 ≤ k ∧ Nat.size (f^[k] n) < Nat.size n :=
  Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_size_descent_of_numericalDescentCage
    hcage

/-- [C] One-step numerical descent at every point of a size band forces a
strict size drop within the requested `2 ^ (s - 1)` accelerated-time bound. -/
theorem oneStep_value_descent_chain_forces_size_drop {f : ℕ → ℕ} {s : ℕ}
    (hs : 1 ≤ s)
    (hcage : Assembly256.Cage.CollatzResidueSieve256.SizeCage.OneStepNumericalDescentCage f s)
    {n : ℕ} (hn : InSizeBand s n) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 ^ (s - 1) ∧ Nat.size (f^[k] n) < Nat.size n := by
  have hbounded : Assembly256.Cage.CollatzResidueSieve256.SizeCage.BoundedNumericalDescentCage
      f s 1 := by
    intro m hm
    exact ⟨1, le_rfl, le_rfl, by simpa using hcage m hm⟩
  obtain ⟨k, hk, hkbound, hdesc⟩ :=
    Assembly256.Cage.CollatzResidueSieve256.SizeCage.exists_bounded_size_descent_of_boundedNumericalDescentCage
      hs hbounded n hn
  have hb := Assembly256.Cage.CollatzResidueSieve256.SizeCage.band_bounds_of_size_eq hs hn
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    calc
      2 ^ s = 2 ^ ((s - 1) + 1) := by congr 1; omega
      _ = 2 ^ (s - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (s - 1) := by ring
  refine ⟨k, hk, ?_, hdesc⟩
  calc
    k ≤ 1 * (n - 2 ^ (s - 1) + 1) := hkbound
    _ = n - 2 ^ (s - 1) + 1 := by ring
    _ ≤ 2 ^ (s - 1) := by omega

/-- Ordinary decidability of the canonical survivor predicate. -/
instance survives8Decidable (r : ℕ) : Decidable (Survives8 r) :=
  inferInstanceAs (Decidable
    (6 ≤ Assembly256.Conditional.CollatzResidueSieve256.orbitOdds r 8))

/-- The computed survivor filtration on `Finset.range 256` has 37 classes. -/
theorem survivor_finset_card :
    ((Finset.range 256).filter (fun r => Survives8 r)).card = 37 := by
  decide

/-- The complementary good filtration on `Finset.range 256` has 219 classes. -/
theorem good_finset_card :
    ((Finset.range 256).filter (fun r => ¬ Survives8 r)).card = 219 := by
  decide

/-- [X] The former strengthened good-visit/non-growth statement is refuted at
its first boundary value and is not an open residual hypothesis.  Its positive
time would force the prefix condition at `j = 1`, but `505 ↦ 758` increases
binary size from `9` to `10`.  The only open residue frontier retained by this
module is `HighOddDensityResidue256Conjecture`. -/
theorem highOddVisitNonGrowth_residue256_refuted :
    ¬ (∀ n : ℕ, 505 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
      ¬ Survives8 (acceleratedOrbit n m % 256) ∧
      acceleratedOrbit n m ≤ n ∧
      ∀ j ≤ m, Nat.size (acceleratedOrbit n j) ≤ Nat.size n) := by
  intro hH
  obtain ⟨m, hm, _hgood, _hvalue, hsize⟩ := hH 505 le_rfl
  have hfirst := hsize 1 hm
  have horbit : acceleratedOrbit 505 1 = 758 := by decide
  have hsize505 : Nat.size 505 = 9 := by decide
  have hsize758 : Nat.size 758 = 10 := by decide
  rw [horbit, hsize505, hsize758] at hfirst
  omega

end CollatzResidueSieve256
