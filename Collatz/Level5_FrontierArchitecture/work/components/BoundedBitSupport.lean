import Mathlib

set_option warningAsError true

/-!
# Bounded accelerated orbits, binary windows, and explicit pigeonhole

This file is autonomous: it uses only `Mathlib` and proves no open Collatz
statement. `Nat.size` is the bit length, and `Nat.testBit` denotes ordinary
binary digits (not accelerated-orbit parity).
-/

namespace CollatzLevel5Bounded

open Function

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ := acceleratedStep^[m] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

/-- Zero is a fixed accelerated orbit, so it also tests the degenerate window. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

/-- Ordinary boundedness of one accelerated orbit. -/
def OrbitBounded (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, acceleratedOrbit n m ≤ B

/-- A uniform strict power-of-two bound on one accelerated orbit. -/
def PowerBounded (n : ℕ) : Prop :=
  ∃ L : ℕ, ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L

/-- A uniform `Nat.size` bound on one accelerated orbit. -/
def SizeBounded (n : ℕ) : Prop :=
  ∃ L : ℕ, ∀ m : ℕ, Nat.size (acceleratedOrbit n m) ≤ L

/-- All ordinary binary digits outside one finite window vanish, uniformly
along the orbit. The window consists of positions `0, ..., L - 1`. -/
def FiniteBitSupport (n : ℕ) : Prop :=
  ∃ L : ℕ, ∀ m j : ℕ, L ≤ j → Nat.testBit (acceleratedOrbit n m) j = false

/-- For a single natural, a size bound and the corresponding power bound
use exactly the same parameter `L`; this includes `x = 0` and `L = 0`. -/
theorem size_le_iff_lt_twoPow (x L : ℕ) :
    Nat.size x ≤ L ↔ x < 2 ^ L :=
  Nat.size_le

/-- A natural is below `2^L` exactly when all its bits at positions at least
`L` are false. -/
theorem lt_twoPow_iff_testBit_window (x L : ℕ) :
    x < 2 ^ L ↔ ∀ j : ℕ, L ≤ j → Nat.testBit x j = false := by
  constructor
  · intro hx j hj
    apply Nat.testBit_eq_false_of_lt
    exact hx.trans_le (Nat.pow_le_pow_right (by omega) hj)
  · intro hx
    exact Nat.lt_pow_two_of_testBit x hx

/-- The single-point size/binary-window characterization. -/
theorem size_le_iff_testBit_window (x L : ℕ) :
    Nat.size x ≤ L ↔ ∀ j : ℕ, L ≤ j → Nat.testBit x j = false :=
  (size_le_iff_lt_twoPow x L).trans (lt_twoPow_iff_testBit_window x L)

/-- The power and size formulations have identical uniform bounds. -/
theorem powerBounded_iff_sizeBounded (n : ℕ) :
    PowerBounded n ↔ SizeBounded n := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => Nat.size_le.mpr (hL m)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => Nat.size_le.mp (hL m)⟩

/-- The power and finite-support formulations have identical windows. -/
theorem powerBounded_iff_finiteBitSupport (n : ℕ) :
    PowerBounded n ↔ FiniteBitSupport n := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => (lt_twoPow_iff_testBit_window _ L).mp (hL m)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => (lt_twoPow_iff_testBit_window _ L).mpr (hL m)⟩

/-- Ordinary boundedness is equivalent to a strict power-of-two bound. -/
theorem orbitBounded_iff_powerBounded (n : ℕ) :
    OrbitBounded n ↔ PowerBounded n := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun m => ?_⟩
    exact (hB m).trans_lt (by
      have h := Nat.lt_two_pow_self (n := B + 1)
      omega)
  · rintro ⟨L, hL⟩
    exact ⟨2 ^ L, fun m => (hL m).le⟩

/-- All four boundedness interfaces are equivalent, with explicit statements
rather than asymptotic notation. -/
theorem orbitBounded_iff_sizeBounded (n : ℕ) :
    OrbitBounded n ↔ SizeBounded n :=
  (orbitBounded_iff_powerBounded n).trans (powerBounded_iff_sizeBounded n)

theorem orbitBounded_iff_finiteBitSupport (n : ℕ) :
    OrbitBounded n ↔ FiniteBitSupport n :=
  (orbitBounded_iff_powerBounded n).trans (powerBounded_iff_finiteBitSupport n)

theorem sizeBounded_iff_finiteBitSupport (n : ℕ) :
    SizeBounded n ↔ FiniteBitSupport n :=
  (powerBounded_iff_sizeBounded n).symm.trans (powerBounded_iff_finiteBitSupport n)

/-- Concrete `L = 0` instance: zero has the empty binary-support window. -/
theorem zero_powerBounded : PowerBounded 0 := by
  refine ⟨0, fun m => ?_⟩
  simp [acceleratedOrbit_zero_start]

theorem zero_orbitBounded : OrbitBounded 0 :=
  (orbitBounded_iff_powerBounded 0).mpr zero_powerBounded

theorem zero_sizeBounded : SizeBounded 0 :=
  (powerBounded_iff_sizeBounded 0).mp zero_powerBounded

theorem zero_finiteBitSupport : FiniteBitSupport 0 :=
  (powerBounded_iff_finiteBitSupport 0).mp zero_powerBounded

/-- The zero window really does force every orbit value to be zero. -/
theorem orbit_eq_zero_of_lt_twoPow_zero {n : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ 0) (m : ℕ) :
    acceleratedOrbit n m = 0 := by
  simpa using h m

/-- At `L = 0`, the general positive-period conclusion specializes to a
period-one repetition at times zero and one. -/
theorem orbit_one_eq_zero_of_lt_twoPow_zero {n : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ 0) :
    acceleratedOrbit n 1 = acceleratedOrbit n 0 := by
  rw [orbit_eq_zero_of_lt_twoPow_zero h 1, orbit_eq_zero_of_lt_twoPow_zero h 0]

/-- Constructive finite pigeonhole for the first `2^L + 1` orbit values.
The collision is returned as Fin indices before being converted to ordered
natural indices below. -/
theorem exists_fin_orbit_collision {n L : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L) :
    ∃ i j : Fin (2 ^ L + 1), i ≠ j ∧
      acceleratedOrbit n i.val = acceleratedOrbit n j.val := by
  let f : Fin (2 ^ L + 1) → Fin (2 ^ L) := fun i =>
    ⟨acceleratedOrbit n i.val, h i.val⟩
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  refine ⟨i, j, hij, ?_⟩
  exact congrArg Fin.val hf

/-- Ordered form of the explicit collision bound: both times are at most
`2^L`, and the later time is positive. -/
theorem exists_lt_orbit_eq_of_powerBounded {n L : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2 ^ L ∧
      acceleratedOrbit n i = acceleratedOrbit n j := by
  obtain ⟨i, j, hij, heq⟩ := exists_fin_orbit_collision h
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · refine ⟨i.val, j.val, hijlt, ?_, heq⟩
    exact Nat.le_of_lt_succ j.isLt
  · refine ⟨j.val, i.val, hjilt, ?_, heq.symm⟩
    exact Nat.le_of_lt_succ i.isLt

/-- A strict orbit bound yields a positive-period point on the orbit, with
an exact bound on the end of its first period. No positivity hypothesis on
the point is needed: the theorem also covers the fixed zero orbit. -/
theorem exists_positive_period_of_powerBounded {n L : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L) :
    ∃ i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i := by
  obtain ⟨i, j, hij, hj, heq⟩ := exists_lt_orbit_eq_of_powerBounded h
  refine ⟨i, j - i, by omega, by omega, ?_⟩
  change acceleratedStep^[i] n = acceleratedStep^[j] n at heq
  unfold acceleratedOrbit
  rw [← Function.iterate_add_apply]
  rw [show j - i + i = j by omega]
  exact heq.symm

/-- Packaged bounded-orbit version, retaining a power bound for the period. -/
theorem exists_positive_period_of_orbitBounded {n : ℕ} (hn : OrbitBounded n) :
    ∃ L i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i := by
  obtain ⟨L, hL⟩ := (orbitBounded_iff_powerBounded n).mp hn
  obtain ⟨i, p, hp, hip, hper⟩ := exists_positive_period_of_powerBounded hL
  exact ⟨L, i, p, hp, hip, hper⟩

/-- In the zero-window case the explicit period theorem recovers `i = 0`
and `p = 1`; the separate theorem above also proves the resulting equality
without inspecting the witnesses. -/
theorem zero_witness_of_positive_period_bound {i p : ℕ}
    (hp : 0 < p) (hip : i + p ≤ 2 ^ 0) : i = 0 ∧ p = 1 := by
  norm_num at hip
  omega

end CollatzLevel5Bounded

#print axioms CollatzLevel5Bounded.size_le_iff_lt_twoPow
#print axioms CollatzLevel5Bounded.lt_twoPow_iff_testBit_window
#print axioms CollatzLevel5Bounded.size_le_iff_testBit_window
#print axioms CollatzLevel5Bounded.powerBounded_iff_sizeBounded
#print axioms CollatzLevel5Bounded.powerBounded_iff_finiteBitSupport
#print axioms CollatzLevel5Bounded.orbitBounded_iff_powerBounded
#print axioms CollatzLevel5Bounded.orbitBounded_iff_sizeBounded
#print axioms CollatzLevel5Bounded.orbitBounded_iff_finiteBitSupport
#print axioms CollatzLevel5Bounded.sizeBounded_iff_finiteBitSupport
#print axioms CollatzLevel5Bounded.zero_powerBounded
#print axioms CollatzLevel5Bounded.zero_orbitBounded
#print axioms CollatzLevel5Bounded.zero_sizeBounded
#print axioms CollatzLevel5Bounded.zero_finiteBitSupport
#print axioms CollatzLevel5Bounded.exists_fin_orbit_collision
#print axioms CollatzLevel5Bounded.exists_lt_orbit_eq_of_powerBounded
#print axioms CollatzLevel5Bounded.exists_positive_period_of_powerBounded
#print axioms CollatzLevel5Bounded.exists_positive_period_of_orbitBounded
#print axioms CollatzLevel5Bounded.orbit_one_eq_zero_of_lt_twoPow_zero
