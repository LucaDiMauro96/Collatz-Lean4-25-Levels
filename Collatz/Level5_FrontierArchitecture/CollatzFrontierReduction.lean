import Mathlib

/-!
# Level 5: frontier architecture and constructive reductions

This autonomous module separates proved reductions [P], conditional closures
[C], and open interfaces [H]. It makes no unconditional Collatz claim. The
ordinary binary observable `Nat.testBit` is kept distinct from accelerated
orbit parity, and `liminf` is not identified with `limsup`.
-/

set_option warningAsError true


namespace CollatzLevel5BitLength

/-!
# Exact bit-length dynamics of one accelerated Collatz step

`bitLength` is `Nat.size`, not a logarithm.  The even-step formula includes
zero.  For odd positive inputs the new size is exactly the old size or its
successor, and both alternatives have exact tests in terms of `3 * n + 1`.
No orbit or convergence assertion is made here.
-/


/-- Binary bit length, characterized by `Nat.size_le` and `Nat.lt_size_self`. -/
abbrev bitLength (n : ℕ) : ℕ := Nat.size n

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Exact doubling equation after an even accelerated step. -/
theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    2 * acceleratedStep n = n := by
  unfold acceleratedStep
  rw [if_pos hn]
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have h := Nat.div_mul_cancel hdiv
  omega

/-- Exact doubling equation after an odd accelerated step. -/
theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    2 * acceleratedStep n = 3 * n + 1 := by
  unfold acceleratedStep
  rw [if_neg (by omega)]
  have hdiv : 2 ∣ 3 * n + 1 := by omega
  have h := Nat.div_mul_cancel hdiv
  omega

/-- Halving an even natural decreases its bit length by exactly one.
At zero both sides are zero because natural subtraction is truncated. -/
theorem size_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    Nat.size (acceleratedStep n) = Nat.size n - 1 := by
  by_cases hzero : n = 0
  · subst n
    decide
  have hnpos : 0 < n := Nat.pos_of_ne_zero hzero
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
  have htwo : 2 ≤ n := by omega
  have hqpos : 0 < n / 2 := Nat.div_pos htwo (by norm_num)
  have hmul : n / 2 * 2 = n := Nat.div_mul_cancel hdiv
  have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
    calc
      Nat.size n = Nat.size (n / 2 * 2) := congrArg Nat.size hmul.symm
      _ = Nat.size (n / 2) + 1 := by
        simpa [Nat.shiftLeft_eq_mul_pow] using
          (Nat.size_shiftLeft (m := n / 2) (Nat.ne_of_gt hqpos) 1)
  have hstep : acceleratedStep n = n / 2 := by simp [acceleratedStep, hn]
  rw [hstep, hsize]
  omega

/-- An odd accelerated step strictly increases the input. -/
theorem lt_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    n < acceleratedStep n := by
  have hdouble := two_mul_acceleratedStep_of_odd hn
  omega

/-- After an odd step, the old bit length is a lower bound and its successor
is an upper bound.  Positivity is retained as an explicit interface hypothesis,
although oddness already implies it. -/
theorem size_acceleratedStep_bounds_of_odd_pos {n : ℕ} (_hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size n ≤ Nat.size (acceleratedStep n) ∧
      Nat.size (acceleratedStep n) ≤ Nat.size n + 1 := by
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hgrow := lt_acceleratedStep_of_odd hodd
  have hlower : Nat.size n ≤ Nat.size (acceleratedStep n) :=
    Nat.size_le_size (Nat.le_of_lt hgrow)
  have hnlt : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have hpow : 2 * 2 ^ (Nat.size n + 1) = 4 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  have hupperlt : acceleratedStep n < 2 ^ (Nat.size n + 1) := by
    omega
  exact ⟨hlower, Nat.size_le.mpr hupperlt⟩

/-- The odd-step size has exactly the two possible values. -/
theorem size_acceleratedStep_eq_or_eq_add_one_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size (acceleratedStep n) = Nat.size n ∨
      Nat.size (acceleratedStep n) = Nat.size n + 1 := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  omega

/-- Exact overflow characterization of the size-increasing odd case. -/
theorem size_acceleratedStep_eq_add_one_iff_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size (acceleratedStep n) = Nat.size n + 1 ↔
      2 ^ (Nat.size n + 1) ≤ 3 * n + 1 := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  constructor
  · intro hsize
    have hlt : Nat.size n < Nat.size (acceleratedStep n) := by omega
    have hle : 2 ^ Nat.size n ≤ acceleratedStep n := Nat.lt_size.mp hlt
    omega
  · intro hoverflow
    have hle : 2 ^ Nat.size n ≤ acceleratedStep n := by omega
    have hlt : Nat.size n < Nat.size (acceleratedStep n) := Nat.lt_size.mpr hle
    omega

/-- Exact non-overflow characterization of the size-preserving odd case. -/
theorem size_acceleratedStep_eq_iff_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size (acceleratedStep n) = Nat.size n ↔
      3 * n + 1 < 2 ^ (Nat.size n + 1) := by
  obtain ⟨hlower, hupper⟩ := size_acceleratedStep_bounds_of_odd_pos hn hodd
  have hdouble := two_mul_acceleratedStep_of_odd hodd
  have hpow : 2 ^ (Nat.size n + 1) = 2 * 2 ^ Nat.size n := by
    rw [pow_succ]
    ring
  constructor
  · intro hsize
    have hlt : acceleratedStep n < 2 ^ Nat.size n := by
      rw [← hsize]
      exact Nat.lt_size_self _
    omega
  · intro hnonoverflow
    have hlt : acceleratedStep n < 2 ^ Nat.size n := by omega
    have hle : Nat.size (acceleratedStep n) ≤ Nat.size n := Nat.size_le.mpr hlt
    omega

/-- The size increases exactly on overflow and stays fixed exactly otherwise. -/
theorem size_acceleratedStep_cases_of_odd_pos {n : ℕ} (hn : 0 < n)
    (hodd : n % 2 = 1) :
    (2 ^ (Nat.size n + 1) ≤ 3 * n + 1 ∧
        Nat.size (acceleratedStep n) = Nat.size n + 1) ∨
      (3 * n + 1 < 2 ^ (Nat.size n + 1) ∧
        Nat.size (acceleratedStep n) = Nat.size n) := by
  by_cases hoverflow : 2 ^ (Nat.size n + 1) ≤ 3 * n + 1
  · exact Or.inl ⟨hoverflow,
      (size_acceleratedStep_eq_add_one_iff_of_odd_pos hn hodd).mpr hoverflow⟩
  · have hnonoverflow : 3 * n + 1 < 2 ^ (Nat.size n + 1) := by omega
    exact Or.inr ⟨hnonoverflow,
      (size_acceleratedStep_eq_iff_of_odd_pos hn hodd).mpr hnonoverflow⟩

/-! The requested boundary tests, including both odd alternatives and zero. -/

theorem test_zero :
    acceleratedStep 0 = 0 ∧ Nat.size (acceleratedStep 0) = Nat.size 0 - 1 := by
  decide

theorem test_one :
    Nat.size 1 = 1 ∧ Nat.size (acceleratedStep 1) = 2 ∧
      2 ^ (Nat.size 1 + 1) = 3 * 1 + 1 := by
  decide

theorem test_three :
    Nat.size 3 = 2 ∧ Nat.size (acceleratedStep 3) = 3 ∧
      2 ^ (Nat.size 3 + 1) < 3 * 3 + 1 := by
  decide

theorem test_five :
    Nat.size 5 = 3 ∧ Nat.size (acceleratedStep 5) = 4 ∧
      2 ^ (Nat.size 5 + 1) = 3 * 5 + 1 := by
  decide

theorem test_nine :
    Nat.size 9 = 4 ∧ Nat.size (acceleratedStep 9) = 4 ∧
      3 * 9 + 1 < 2 ^ (Nat.size 9 + 1) := by
  decide

end CollatzLevel5BitLength

namespace CollatzLevel5Bounded

/-!
# Bounded accelerated orbits, binary windows, and explicit pigeonhole

This file is autonomous: it uses only `Mathlib` and proves no open Collatz
statement. `Nat.size` is the bit length, and `Nat.testBit` denotes ordinary
binary digits (not accelerated-orbit parity).
-/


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

namespace CollatzLevel5Coherent
/-!
# Coherent residue stabilization and bounded binary orbits

The stabilization predicate is the one used by Level 4. For a diagonal
natural point it is exactly a power-of-two height bound, hence it is also
exactly the finite binary-support window. No dynamical bound is asserted.
-/



/-- Coherent 2-adic integers, with all downward projection laws. -/
structure Coherent2AdicInt where
  residue : (k : ℕ) → ZMod (2 ^ k)
  coherent : ∀ {k l : ℕ}, (h : k ≤ l) →
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ k)) (residue l) = residue k

/-- Canonical diagonal natural image. -/
def natTo2Adic (n : ℕ) : Coherent2AdicInt where
  residue _ := n
  coherent h := by
    exact map_natCast (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ _))) n

@[simp] theorem natTo2Adic_residue (n k : ℕ) :
    (natTo2Adic n).residue k = (n : ZMod (2 ^ k)) := rfl

/-- Level-4 stabilization of least nonnegative representatives from `L`. -/
def StabilizesFrom (z : Coherent2AdicInt) (L : ℕ) : Prop :=
  ∀ k : ℕ, L ≤ k → (z.residue k).val = (z.residue L).val

/-- Existence of a level from which the high representatives stabilize. -/
def HighBitStabilization (z : Coherent2AdicInt) : Prop :=
  ∃ L : ℕ, StabilizesFrom z L

/-- The finitary-program predicate, in exactly its stabilization form. -/
abbrev IsFinitaryProgram (z : Coherent2AdicInt) : Prop := HighBitStabilization z

/-- The accelerated orbit, reused from the bounded-support component. -/
abbrev acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ :=
  CollatzLevel5Bounded.acceleratedOrbit n m

/-- On a diagonal natural, stabilization from `L` is exactly `x < 2^L`.
The converse direction uses the level `Nat.size x`, not merely `L + 1`. -/
theorem stabilizesFrom_natTo2Adic_iff_lt_twoPow (x L : ℕ) :
    StabilizesFrom (natTo2Adic x) L ↔ x < 2 ^ L := by
  constructor
  · intro h
    by_contra hx
    have hge : 2 ^ L ≤ x := by omega
    have hLs : L < Nat.size x := Nat.lt_size.mpr hge
    have heq := h (Nat.size x) (Nat.le_of_lt hLs)
    change (x : ZMod (2 ^ Nat.size x)).val = (x : ZMod (2 ^ L)).val at heq
    rw [ZMod.val_natCast, ZMod.val_natCast] at heq
    have hleft : x % 2 ^ Nat.size x = x := Nat.mod_eq_of_lt (Nat.lt_size_self x)
    have hright : x % 2 ^ L < 2 ^ L := Nat.mod_lt _ (by positivity)
    omega
  · intro hx k hk
    change (x : ZMod (2 ^ k)).val = (x : ZMod (2 ^ L)).val
    rw [ZMod.val_natCast, ZMod.val_natCast]
    have hklt : x < 2 ^ k := hx.trans_le (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hklt]

/-- Every diagonal natural is finitary, with its own bit length as an explicit
threshold. Thus stabilization alone cannot yield a uniform effective rank. -/
theorem isFinitaryProgram_natTo2Adic (x : ℕ) :
    IsFinitaryProgram (natTo2Adic x) := by
  exact ⟨Nat.size x, (stabilizesFrom_natTo2Adic_iff_lt_twoPow x (Nat.size x)).mpr
    (Nat.lt_size_self x)⟩

/-- A single finiteness threshold is equivalent to a finite binary window. -/
theorem stabilizesFrom_natTo2Adic_iff_testBit_window (x L : ℕ) :
    StabilizesFrom (natTo2Adic x) L ↔
      ∀ j : ℕ, L ≤ j → Nat.testBit x j = false :=
  (stabilizesFrom_natTo2Adic_iff_lt_twoPow x L).trans
    (CollatzLevel5Bounded.lt_twoPow_iff_testBit_window x L)

/-- Uniform stabilization of every coherent natural image along one orbit. -/
def OrbitHighBitStabilization (n : ℕ) : Prop :=
  ∃ L : ℕ, ∀ m : ℕ, StabilizesFrom (natTo2Adic (acceleratedOrbit n m)) L

/-- [P] Exact coherent-stabilization/bounded-orbit equivalence. -/
theorem orbitBounded_iff_orbitHighBitStabilization (n : ℕ) :
    CollatzLevel5Bounded.OrbitBounded n ↔ OrbitHighBitStabilization n := by
  rw [CollatzLevel5Bounded.orbitBounded_iff_powerBounded]
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => (stabilizesFrom_natTo2Adic_iff_lt_twoPow _ L).mpr (hL m)⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, fun m => (stabilizesFrom_natTo2Adic_iff_lt_twoPow _ L).mp (hL m)⟩

/-- In particular, uniform stabilization and the finite bit-support window
are two presentations of the same combinatorial bound. -/
theorem orbitHighBitStabilization_iff_finiteBitSupport (n : ℕ) :
    OrbitHighBitStabilization n ↔ CollatzLevel5Bounded.FiniteBitSupport n := by
  rw [← orbitBounded_iff_orbitHighBitStabilization]
  exact CollatzLevel5Bounded.orbitBounded_iff_finiteBitSupport n

end CollatzLevel5Coherent

namespace CollatzLevel5Periodic

/-!
# Periodic finitary obstruction: exact stabilization and rank boundaries

This autonomous Level 5 component does not assert any open Collatz statement.
It isolates three elementary points used by the periodic finitary bridge.

* For the canonical residue stream of `n`, stabilization from a *specified*
  level `L` is exactly the height bound `n < 2^L`.  Every natural image is
  finitary, with the explicit (deliberately non-minimal) rank `L = n`.
* A positive natural fixed point of the closed affine periodic map is
  characterized by divisibility, with coefficient and correction positivity
  kept explicit.  Rational affine fixed points can be spurious.
* Divisibility data with arbitrary correction `C` cannot have a stabilization
  rank depending only on `(k,S)`.  A height bound is exactly what supplies
  such a rank.  For a fixed finite family of words, a separate finite-sup
  argument gives a uniform but not intrinsically effective rank; the no-go
  theorem below is therefore explicitly about arbitrary correction data, not
  about the finitely many actual word corrections of fixed length.

Only `Mathlib` is imported.  No Level 1--4 source is modified or assumed.
-/


open Function

/-- The values of the canonical diagonal residues of `n`.  This is the
`ZMod.val` stream of the Level 4 natural image, written using only naturals. -/
def natResidue (n k : ℕ) : ℕ := n % 2 ^ k

/-- A residue-value stream is constant from level `L` onwards. -/
def StableFrom (r : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ k : ℕ, L ≤ k → r k = r L

/-- The usual tail-stabilization (finitary) predicate. -/
def FinitaryStream (r : ℕ → ℕ) : Prop := ∃ L : ℕ, StableFrom r L

lemma natResidue_eq_self_of_lt {n k : ℕ} (h : n < 2 ^ k) :
    natResidue n k = n := Nat.mod_eq_of_lt h

/-- Stabilization of a canonical natural image at a prescribed level is
exactly a strict power-of-two height bound.  In particular, at `L = 0` both
sides are equivalent to `n = 0`. -/
theorem stableFrom_natResidue_iff (n L : ℕ) :
    StableFrom (natResidue n) L ↔ n < 2 ^ L := by
  constructor
  · intro h
    let K := max L n
    have hLK : L ≤ K := le_max_left _ _
    have hnK : n < 2 ^ K := by
      have hn : n < 2 ^ n := Nat.lt_two_pow_self
      exact hn.trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have heq := h K hLK
    change n % 2 ^ K = n % 2 ^ L at heq
    rw [Nat.mod_eq_of_lt hnK] at heq
    apply (Nat.mod_eq_iff_lt (pow_ne_zero L (by norm_num : 2 ≠ 0))).mp
    exact heq.symm
  · intro hn k hLk
    have hpow : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hLk
    have hnL : natResidue n L = n := natResidue_eq_self_of_lt hn
    have hnk : natResidue n k = n := natResidue_eq_self_of_lt (hn.trans_le hpow)
    rw [hnk, hnL]

/-- A larger level remains a valid stabilization rank. -/
theorem StableFrom.mono {r : ℕ → ℕ} {L M : ℕ}
    (h : StableFrom r L) (hLM : L ≤ M) : StableFrom r M := by
  intro k hMk
  exact (h k (hLM.trans hMk)).trans (h M hLM).symm

/-- Every canonical natural image is finitary.  No periodicity, positivity,
or dynamical hypothesis is needed; `L = n` works by `Nat.lt_two_pow_self`. -/
theorem finitaryStream_natResidue (n : ℕ) : FinitaryStream (natResidue n) :=
  ⟨n, (stableFrom_natResidue_iff n n).mpr Nat.lt_two_pow_self⟩

/-- At level zero, stabilization holds exactly for the zero natural image. -/
theorem stableFrom_natResidue_zero_iff (n : ℕ) :
    StableFrom (natResidue n) 0 ↔ n = 0 := by
  rw [stableFrom_natResidue_iff]
  omega

/-- Concrete boundary checks at levels zero, one, and two. -/
theorem stabilization_boundary_tests :
    StableFrom (natResidue 0) 0 ∧
      ¬ StableFrom (natResidue 1) 0 ∧
      StableFrom (natResidue 1) 1 ∧
      ¬ StableFrom (natResidue 2) 1 ∧
      StableFrom (natResidue 2) 2 := by
  norm_num [stableFrom_natResidue_iff]

/-- Existence of a stabilization rank needs no effective arithmetic input:
for a natural image it is equivalent to some strict power-of-two height bound. -/
theorem finitaryStream_natResidue_iff (n : ℕ) :
    FinitaryStream (natResidue n) ↔ ∃ L : ℕ, n < 2 ^ L := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, (stableFrom_natResidue_iff n L).mp hL⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, (stableFrom_natResidue_iff n L).mpr hL⟩

/-- A positive point with a positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ p : ℕ, 0 < p ∧ T^[p] n = n

/-- The nontrivial positive cycles excluded by the frontier interface. -/
def NontrivialPositivePeriodic (T : ℕ → ℕ) (n : ℕ) : Prop :=
  PositivePeriodicPoint T n ∧ n ≠ 1 ∧ n ≠ 2

/-- Every positive periodic point is one of the two trivial-cycle points. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint T n → n = 1 ∨ n = 2

/-- Cycle exclusion phrased on positive, finitary natural images.  The
stabilization premise is intentionally visible in the statement. -/
def FinitaryNaturalCycleExclusion (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → FinitaryStream (natResidue n) →
    ¬ NontrivialPositivePeriodic T n

/-- The finitary-natural formulation is exactly ordinary positive cycle
exclusion.  The reverse direction uses automatic finitarity of every natural
image; it does not derive finitarity from periodicity or from affine data. -/
theorem finitaryNaturalCycleExclusion_iff_onlyTrivialPositiveCycles (T : ℕ → ℕ) :
    FinitaryNaturalCycleExclusion T ↔ OnlyTrivialPositiveCycles T := by
  constructor
  · intro h n hn
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    by_cases hn2 : n = 2
    · exact Or.inr hn2
    exfalso
    exact h n hn.1 (finitaryStream_natResidue n) ⟨hn, hn1, hn2⟩
  · intro h n hn _hfin hnontriv
    rcases h n hnontriv.1 with hn1 | hn2
    · exact hnontriv.2.1 hn1
    · exact hnontriv.2.2 hn2

/-- Periodicity is not what makes a natural image finitary: the conclusion
already holds for every natural, periodic or not. -/
theorem finitaryStream_of_positivePeriodicPoint {T : ℕ → ℕ} {n : ℕ}
    (_hn : PositivePeriodicPoint T n) : FinitaryStream (natResidue n) :=
  finitaryStream_natResidue n

/-- A finite family of individually stabilized streams has one uniform rank.
This finite-sup fact must not be confused with an effective formula for a
family parameterized by unbounded natural heights. -/
theorem exists_uniform_stableFrom_of_fintype {ι : Type*} [Fintype ι]
    (r : ι → ℕ → ℕ) (rank : ι → ℕ)
    (h : ∀ i, StableFrom (r i) (rank i)) :
    ∃ B : ℕ, ∀ i, StableFrom (r i) B := by
  classical
  refine ⟨Finset.univ.sup rank, fun i => ?_⟩
  exact (h i).mono (Finset.le_sup (Finset.mem_univ i))

/-- The accelerated Collatz map, used only for the zero-period boundary test. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- A periodic point outside the two trivial values, without a positivity
assumption.  Zero belongs here and shows why the strong exclusion is restricted
to positive programs. -/
def NontrivialPeriodicPoint (T : ℕ → ℕ) (n : ℕ) : Prop :=
  (∃ p : ℕ, 0 < p ∧ T^[p] n = n) ∧ n ≠ 1 ∧ n ≠ 2

/-- Zero is a positive-period accelerated point outside `1` and `2`. -/
theorem zero_nontrivialPeriodicPoint : NontrivialPeriodicPoint acceleratedStep 0 := by
  refine ⟨⟨1, by omega, ?_⟩, by norm_num, by norm_num⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The positive-cycle interface is nonvacuous at the odd trivial-cycle point. -/
theorem accelerated_one_positivePeriodicPoint :
    PositivePeriodicPoint acceleratedStep 1 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The other representative of the trivial accelerated two-cycle. -/
theorem accelerated_two_positivePeriodicPoint :
    PositivePeriodicPoint acceleratedStep 2 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Actual natural periodic points are finitary with the explicit witness `n`.
The two conjuncts are independent proofs; the second does not use the first. -/
theorem accelerated_trivial_cycles_are_finitary :
    (PositivePeriodicPoint acceleratedStep 1 ∧ FinitaryStream (natResidue 1)) ∧
      (PositivePeriodicPoint acceleratedStep 2 ∧ FinitaryStream (natResidue 2)) := by
  exact ⟨⟨accelerated_one_positivePeriodicPoint, finitaryStream_natResidue 1⟩,
    accelerated_two_positivePeriodicPoint, finitaryStream_natResidue 2⟩

/-- The cycle coefficient `Λ = 2^k - 3^S`. -/
def periodicLambda (k S : ℕ) : ℤ := 2 ^ k - 3 ^ S

/-- The closed affine map associated to period `k`, odd count `S`, and integer
correction `C`.  For an actual finite word this is its Böhm--Sontacchi affine
run; here `C` is deliberately arbitrary unless separately restricted. -/
noncomputable def periodicAffineMap (k S : ℕ) (C : ℤ) (q : ℚ) : ℚ :=
  ((3 : ℚ) ^ S * q + (C : ℚ)) / (2 : ℚ) ^ k

/-- A rational fixed point is exactly a solution of the cycle equation.
This includes degenerate data; no parity realization is hidden in the claim. -/
theorem periodicAffineMap_fixed_iff_cycleEquation (k S : ℕ) (C : ℤ) (q : ℚ) :
    periodicAffineMap k S C q = q ↔
      (periodicLambda k S : ℚ) * q = (C : ℚ) := by
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold periodicAffineMap
  constructor
  · intro h
    have hmul := (div_eq_iff h2).mp h
    unfold periodicLambda
    push_cast
    linear_combination -hmul
  · intro h
    apply (div_eq_iff h2).mpr
    unfold periodicLambda at h
    push_cast at h
    linear_combination -h

/-- Positive natural solutions of the integer cycle equation. -/
def PositiveNaturalCycleEquation (k S : ℕ) (C : ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ periodicLambda k S * (n : ℤ) = C

/-- Positive natural fixed points of the closed affine map. -/
def PositiveNaturalAffineFixed (k S : ℕ) (C : ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ periodicAffineMap k S C (n : ℚ) = (n : ℚ)

/-- Affine fixed-point and cycle-equivalent formulations are identical on
positive naturals. -/
theorem positiveNaturalAffineFixed_iff_cycleEquation (k S : ℕ) (C : ℤ) :
    PositiveNaturalAffineFixed k S C ↔ PositiveNaturalCycleEquation k S C := by
  constructor
  · rintro ⟨n, hn, hfixed⟩
    refine ⟨n, hn, ?_⟩
    have hQ := (periodicAffineMap_fixed_iff_cycleEquation k S C (n : ℚ)).mp hfixed
    exact_mod_cast hQ
  · rintro ⟨n, hn, heq⟩
    refine ⟨n, hn, (periodicAffineMap_fixed_iff_cycleEquation k S C (n : ℚ)).mpr ?_⟩
    exact_mod_cast heq

/-- Under `0 < Λ`, positive natural solutions are exactly divisibility plus a
positive correction.  The correction conjunct is essential for arbitrary `C`;
for an actual word it follows from the separate positive-odd-count input. -/
theorem positiveNaturalCycleEquation_iff_lambda_dvd_and_correction_pos
    (k S : ℕ) (C : ℤ) (hΛ : 0 < periodicLambda k S) :
    PositiveNaturalCycleEquation k S C ↔ periodicLambda k S ∣ C ∧ 0 < C := by
  constructor
  · rintro ⟨n, hn, heq⟩
    refine ⟨⟨n, heq.symm⟩, ?_⟩
    rw [← heq]
    exact mul_pos hΛ (by exact_mod_cast hn)
  · rintro ⟨⟨q, hCq⟩, hC⟩
    have hq : 0 < q := by
      by_contra hq
      have hnonpos : q ≤ 0 := le_of_not_gt hq
      have hprod : periodicLambda k S * q ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hΛ.le hnonpos
      rw [← hCq] at hprod
      exact (not_le_of_gt hC) hprod
    refine ⟨q.toNat, ?_, ?_⟩
    · have hcast : (0 : ℤ) < (q.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hq.le]
        exact hq
      exact_mod_cast hcast
    · rw [Int.toNat_of_nonneg hq.le]
      exact hCq.symm

/-- Explicit positive periodic data.  Positivity of the period and odd count
is retained even though the generic divisibility proof directly uses the
coefficient and correction fields. -/
structure PositivePeriodicData (k S : ℕ) (C : ℤ) : Prop where
  period_pos : 0 < k
  odds_pos : 0 < S
  lambda_pos : 0 < periodicLambda k S
  correction_pos : 0 < C

/-- With all positivity fields exposed, positive natural affine membership is
exactly `Λ ∣ C`.  This is arithmetic membership, not by itself a claim about
an actual accelerated orbit with a prescribed parity word. -/
theorem positiveNaturalAffineFixed_iff_lambda_dvd
    (k S : ℕ) (C : ℤ) (h : PositivePeriodicData k S C) :
    PositiveNaturalAffineFixed k S C ↔ periodicLambda k S ∣ C := by
  rw [positiveNaturalAffineFixed_iff_cycleEquation,
    positiveNaturalCycleEquation_iff_lambda_dvd_and_correction_pos k S C h.lambda_pos]
  exact and_iff_left h.correction_pos

/-- A positive rational affine fixed point need not be a natural fixed point:
`k = 3`, `S = 1`, `C = 1` has `Λ = 5` and rational state `1/5`. -/
theorem positive_rational_affine_fixed_can_be_spurious :
    0 < periodicLambda 3 1 ∧
      periodicAffineMap 3 1 1 (1 / 5 : ℚ) = (1 / 5 : ℚ) ∧
      ¬ PositiveNaturalAffineFixed 3 1 1 := by
  refine ⟨by norm_num [periodicLambda], by norm_num [periodicAffineMap], ?_⟩
  rw [positiveNaturalAffineFixed_iff_cycleEquation]
  rintro ⟨n, hn, heq⟩
  norm_num [periodicLambda] at heq
  omega

/-- Positive odd count and positive correction do not replace `0 < Λ`.
The all-odd length-two data has `Λ = -5`, integer affine state `-1`, and no
positive natural state. -/
theorem negative_lambda_affine_fixed_is_not_positive :
    0 < (2 : ℕ) ∧
      periodicAffineMap 2 2 5 (-1 : ℚ) = (-1 : ℚ) ∧
      ¬ PositiveNaturalAffineFixed 2 2 5 := by
  refine ⟨by norm_num, by norm_num [periodicAffineMap], ?_⟩
  rw [positiveNaturalAffineFixed_iff_cycleEquation]
  rintro ⟨n, hn, heq⟩
  norm_num [periodicLambda] at heq
  omega

/-- Cycle-equation data with positive period, odd count, coefficient and
natural state.  The correction is intentionally unrestricted apart from the
equation, so this is not the finite set of actual word corrections. -/
def PositiveCycleEquationData (k S : ℕ) (C : ℤ) (n : ℕ) : Prop :=
  0 < k ∧ 0 < S ∧ 0 < n ∧ 0 < periodicLambda k S ∧
    periodicLambda k S * (n : ℤ) = C

/-- A purported rank depending only on `k` and `S` for arbitrary correction
data. -/
def HeightFreeRank (rank : ℕ → ℕ → ℕ) : Prop :=
  ∀ k S C n, PositiveCycleEquationData k S C n →
    StableFrom (natResidue n) (rank k S)

/-- No height-free rank exists for arbitrary correction data, even with
`0 < k`, `0 < S`, `0 < Λ`, and positive natural affine membership.  At fixed
`(k,S) = (3,1)`, take `n = 2^(rank 3 1)` and `C = Λ*n`. -/
theorem no_heightFreeRank : ¬ ∃ rank : ℕ → ℕ → ℕ, HeightFreeRank rank := by
  rintro ⟨rank, hrank⟩
  let L := rank 3 1
  let n := 2 ^ L
  let C : ℤ := periodicLambda 3 1 * (n : ℤ)
  have hn : 0 < n := by dsimp [n]; positivity
  have hdata : PositiveCycleEquationData 3 1 C n := by
    refine ⟨by norm_num, by norm_num, hn, by norm_num [periodicLambda], ?_⟩
    rfl
  have hstable := hrank 3 1 C n hdata
  have hlt := (stableFrom_natResidue_iff n (rank 3 1)).mp hstable
  change n < 2 ^ L at hlt
  rw [show n = 2 ^ L from rfl] at hlt
  exact (lt_irrefl _ hlt)

/-- Once a height bound is supplied, the same level is an exact stabilization
rank for every such cycle-equation datum. -/
theorem stableFrom_of_height_bound {k S : ℕ} {C : ℤ} {n L : ℕ}
    (_hdata : PositiveCycleEquationData k S C n) (hheight : n < 2 ^ L) :
    StableFrom (natResidue n) L :=
  (stableFrom_natResidue_iff n L).mpr hheight
end CollatzLevel5Periodic

namespace CollatzFrontierReduction
/-!
# Level 6 / Level 7 frontier-reduction architecture

This autonomous component defines the open Level 6 inputs and the positive
Level 7 conclusion. It proves only conditional reductions. In particular,
finite-prefix rigidity, Lyapunov descent, and exclusion of nontrivial positive
cycles remain fields of `Level6`; none is asserted unconditionally.

The finite repetition interface is the small deterministic argument already
verified in `Collatz/Level4_2AdicFinitaryBridge/work/components/
ConditionalClosure.lean`. The new work here is the explicit positive-time
`StrictDescent` interface, its well-founded boundedness consequence, and the
Level 6 / Level 7 packaging. Ordinary binary digits play no role: the
frequency below is the accelerated-orbit odd-parity Cesàro frequency.
-/



open Filter Function

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ := acceleratedStep^[m] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n m : ℕ) :
    acceleratedOrbit n (m + 1) = acceleratedStep (acceleratedOrbit n m) := by
  exact Function.iterate_succ_apply' acceleratedStep m n

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (acceleratedOrbit n k) = true then 1 else 0

/-- The finite Cesàro mean of the accelerated parity observable. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic threshold used by the preceding levels. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The upper accelerated odd-parity Cesàro frequency is below `θ`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < θ

/-- [H] Finite-prefix rigidity interface; this is not a proved assertion. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- [H] The separate open implication from low upper frequency to actual
positive-time strict descent. -/
def LyapunovDescentHypothesis : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- A natural-valued deterministic orbit has one uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- A positive point having some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- [H] Every positive periodic point belongs to the trivial two-cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Actual strict descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Small copied finite-orbit interface: boundedness gives ordered repetition. -/
theorem exists_lt_iterate_eq_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  obtain ⟨B, hB⟩ := h
  exact Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => T^[k] n) (t := Set.Iic B)
    (fun k => hB k) (Set.finite_Iic B)

/-- A bounded deterministic orbit meets a point of positive period. -/
theorem boundedOrbit_meets_positive_period {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i p : ℕ, 0 < p ∧ T^[p] (T^[i] n) = T^[i] n := by
  obtain ⟨i, j, hij, heq⟩ := exists_lt_iterate_eq_of_boundedOrbit h
  refine ⟨i, j - i, by omega, ?_⟩
  rw [← Function.iterate_add_apply]
  rw [show j - i + i = j by omega, heq]

/-- Boundedness and exclusion of nontrivial positive cycles force a positive
orbit to reach `1`. Positivity of the whole forward orbit is essential. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  rcases hcycles (T^[i] n) ⟨hi, p, hp, hper⟩ with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Reaching a point with bounded orbit bounds the whole orbit, including
its finite prefix. -/
theorem boundedOrbit_of_reaches_bounded {T : ℕ → ℕ} {n m : ℕ}
    (hreach : ∃ k : ℕ, T^[k] n = m) (hm : BoundedOrbit T m) :
    BoundedOrbit T n := by
  obtain ⟨k, hk⟩ := hreach
  obtain ⟨B, hB⟩ := hm
  refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
  by_cases hj : j < k
  · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
        (Finset.mem_range.mpr hj)
    omega
  · have hdecomp : j = (j - k) + k := by omega
    rw [hdecomp, Function.iterate_add_apply, hk]
    exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Positive accelerated inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Every accelerated iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < acceleratedOrbit n m := by
  exact iterate_pos (fun _ h => acceleratedStep_pos h) hn m

/-- The zero orbit is fixed; it is deliberately outside `Level7`. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

/-- The trivial cycle based at `1` has period two. -/
theorem positivePeriodicPoint_one : PositivePeriodicPoint acceleratedStep 1 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The other representative of the trivial two-cycle. -/
theorem positivePeriodicPoint_two : PositivePeriodicPoint acceleratedStep 2 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Reaching `1` is sufficient for accelerated-orbit boundedness. -/
theorem boundedOrbit_of_reachesOne {n : ℕ}
    (h : ReachesOne acceleratedStep n) : BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_reaches_bounded h accelerated_one_bounded

/-- Well-founded descent gives boundedness. The descent time is explicitly
positive; no frequency inequality is converted into descent here. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Conditional boundedness for the accelerated map from strict descent. -/
theorem collatz_bounded_of_strictDescent (hdesc : StrictDescent acceleratedStep) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded hdesc

/-- Rigidity and the separate Lyapunov interface yield positive-time strict
 descent. The second input is indispensable and remains explicit. -/
theorem strictDescent_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : StrictDescent acceleratedStep := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hR.below_threshold n hn)
  exact ⟨N, by omega, hdesc⟩

/-- Conditional boundedness with both open interfaces visible. -/
theorem collatz_bounded_of_diophantine_rigidity_and_descent
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact collatz_bounded_of_strictDescent
    (strictDescent_of_rigidity_and_lyapunov hR hD)

/-- Deterministic closure from boundedness and positive-cycle exclusion. -/
theorem reachesOne_of_bounded_positive_orbits
    (hb : EveryPositiveOrbitBounded acceleratedStep)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycles acceleratedStep_two

/-- [H] Level 6 package. Every field is an open hypothesis, not a theorem.
Rigidity and Lyapunov descent already give positive-time strict descent and
hence `Level7` by well-founded induction, without using the cycle field.
Conversely, `Level7` supplies Lyapunov descent and trivial-cycle exclusion.
Thus the whole package is logically equivalent to
`DiophantineFinitePrefixRigidity ∧ Level7`; it is not an independently weaker
penultimate assumption. -/
structure Level6 : Prop where
  finitePrefixRigidity : DiophantineFinitePrefixRigidity
  positiveCycleExclusion : OnlyTrivialPositiveCycles acceleratedStep
  lyapunovDescent : LyapunovDescentHypothesis

/-- Level 7 is exactly positive finite-time arrival at `1`: no rigidity,
carry, cycle-exclusion or Baker hypothesis is included in the conclusion.
Under fixed finite-prefix rigidity, `LyapunovDescentHypothesis` is equivalent
to this statement; `Level6` is correspondingly equivalent to rigidity plus
`Level7`. -/
def Level7 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Level 6 supplies boundedness of every positive accelerated orbit. -/
theorem level6_bounded (h : Level6) : EveryPositiveOrbitBounded acceleratedStep :=
  collatz_bounded_of_diophantine_rigidity_and_descent
    h.finitePrefixRigidity h.lyapunovDescent

/-- Under positive-cycle exclusion, global boundedness and Level 7 are
actually equivalent. The reverse implication uses boundedness of `1 ↔ 2`. -/
theorem everyPositiveBounded_iff_level7
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    EveryPositiveOrbitBounded acceleratedStep ↔ Level7 := by
  constructor
  · intro hb n hn
    exact reachesOne_of_bounded_positive_orbits hb hcycles n (by omega)
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)

/-- **Conditional Level 6 implies Level 7.** No open Level 6 field is proved. -/
theorem level6_implies_level7 (h : Level6) : Level7 := by
  exact (everyPositiveBounded_iff_level7 h.positiveCycleExclusion).mp
    (level6_bounded h)

/-- Unpackaged form convenient for integration with earlier components. -/
theorem level7_of_rigidity_and_lyapunov_and_cycles
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) : Level7 := by
  exact level6_implies_level7 ⟨hR, hcycles, hD⟩

/-- Reaching `1` is immediate from `1`, at time zero. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- Reaching `1` from `2` takes one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- The fixed zero orbit never reaches `1`, showing why Level 7 is positive-only. -/
theorem zero_never_reachesOne : ¬ ReachesOne acceleratedStep 0 := by
  rintro ⟨k, hk⟩
  change acceleratedOrbit 0 k = 1 at hk
  rw [acceleratedOrbit_zero_start] at hk
  norm_num at hk
end CollatzFrontierReduction

namespace CollatzFrontierReduction
/-!
# Refined carry obstruction and exact frontier reductions

This integration keeps the unique interfaces and countermodels from direction C
and reuses the already verified Level 6 deterministic closure.
-/


open Filter Function
open scoped Topology BigOperators


def oddCountOn (T : ℕ → ℕ) (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (T^[k] n) = true then 1 else 0

/-- The finite Cesàro mean for an arbitrary deterministic orbit. -/
noncomputable def cesaroMeanOn (T : ℕ → ℕ) (n : ℕ) (N : ℕ) : ℝ :=
  (oddCountOn T n N : ℝ) / (N : ℝ)

def HasOddFrequencyLimSupBelowOn (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMeanOn T n N) atTop < θ

def HasPositiveTimeDescent (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ N : ℕ, 1 ≤ N ∧ T^[N] n < n

def NontrivialPositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  PositivePeriodicPoint T x ∧ x ≠ 1 ∧ x ≠ 2

theorem onlyTrivialPositiveCycles_iff_no_nontrivial (T : ℕ → ℕ) :
    OnlyTrivialPositiveCycles T ↔ ∀ x : ℕ, ¬ NontrivialPositivePeriodicPoint T x := by
  constructor
  · intro h x hx
    rcases h x hx.1 with hx1 | hx2
    · exact hx.2.1 hx1
    · exact hx.2.2 hx2
  · intro h x hx
    by_cases hx1 : x = 1
    · exact Or.inl hx1
    by_cases hx2 : x = 2
    · exact Or.inr hx2
    exact (h x ⟨hx, hx1, hx2⟩).elim

/-! ## The refined carry interface and its exact projections -/

/-- The refined obstruction explicitly combines accelerated odd **limsup**
control with positive-cycle exclusion. Its first field is not about ordinary
binary digits and its second field is not a frequency statement. -/
structure RefinedFinitaryCarryObstruction : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit
  onlyTrivialCycles : OnlyTrivialPositiveCycles acceleratedStep

/-- The refined obstruction is exactly rigidity together with cycle exclusion. -/
theorem refinedCarry_iff_rigidity_and_cycles :
    RefinedFinitaryCarryObstruction ↔
      DiophantineFinitePrefixRigidity ∧ OnlyTrivialPositiveCycles acceleratedStep := by
  constructor
  · intro h
    exact ⟨⟨h.below_threshold⟩, h.onlyTrivialCycles⟩
  · rintro ⟨hR, hC⟩
    exact { below_threshold := hR.below_threshold, onlyTrivialCycles := hC }

/-- First projection of the refined obstruction. -/
theorem refinedCarry_rigidity_projection
    (hF : RefinedFinitaryCarryObstruction) : DiophantineFinitePrefixRigidity :=
  ⟨hF.below_threshold⟩

/-- Second projection of the refined obstruction. -/
theorem refinedCarry_cycle_projection
    (hF : RefinedFinitaryCarryObstruction) :
    OnlyTrivialPositiveCycles acceleratedStep :=
  hF.onlyTrivialCycles

/-- The two fields can be injected separately into the refined interface. -/
theorem refinedCarry_of_rigidity_and_cycles
    (hR : DiophantineFinitePrefixRigidity)
    (hC : OnlyTrivialPositiveCycles acceleratedStep) :
    RefinedFinitaryCarryObstruction :=
  refinedCarry_iff_rigidity_and_cycles.mpr ⟨hR, hC⟩

/-- The refined obstruction is also exactly rigidity together with the
absence of nontrivial positive periodic points. -/
theorem refinedCarry_iff_rigidity_and_no_nontrivial_cycles :
    RefinedFinitaryCarryObstruction ↔
      DiophantineFinitePrefixRigidity ∧
        ∀ x : ℕ, ¬ NontrivialPositivePeriodicPoint acceleratedStep x := by
  rw [refinedCarry_iff_rigidity_and_cycles,
    onlyTrivialPositiveCycles_iff_no_nontrivial]

/-- The packaged remaining input: refined carry control plus the separate
Lyapunov implication. -/
structure RefinedCarryLyapunovInput : Prop where
  refinedCarry : RefinedFinitaryCarryObstruction
  lyapunovDescent : LyapunovDescentHypothesis

/-- Packaging the two inputs is logically inert. -/
theorem refinedCarry_and_lyapunov_iff_input :
    RefinedFinitaryCarryObstruction ∧ LyapunovDescentHypothesis ↔
      RefinedCarryLyapunovInput := by
  constructor
  · rintro ⟨hF, hD⟩
    exact ⟨hF, hD⟩
  · intro h
    exact ⟨h.refinedCarry, h.lyapunovDescent⟩

/-- The missing implication, isolated explicitly rather than asserted. -/
def RefinedCarryDescentBridge : Prop :=
  RefinedFinitaryCarryObstruction → LyapunovDescentHypothesis

/-- The same two-field interface for arbitrary deterministic dynamics. -/
def RefinedFinitaryCarryObstructionOn (T : ℕ → ℕ) (θ : ℝ) : Prop :=
  (∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelowOn T n θ) ∧
    OnlyTrivialPositiveCycles T

/-- The Lyapunov implication for arbitrary deterministic dynamics. -/
def LyapunovDescentHypothesisOn (T : ℕ → ℕ) (θ : ℝ) : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelowOn T n θ →
    HasPositiveTimeDescent T n

/-- The generic refined interface specializes to the accelerated interface. -/
theorem refinedCarryOn_accelerated_iff :
    RefinedFinitaryCarryObstructionOn acceleratedStep thetaCrit ↔
      RefinedFinitaryCarryObstruction := by
  constructor
  · rintro ⟨hlow, hcycle⟩
    exact ⟨hlow, hcycle⟩
  · intro h
    exact ⟨h.below_threshold, h.onlyTrivialCycles⟩

/-- The generic Lyapunov interface is definitionally the accelerated one. -/
theorem lyapunovOn_accelerated_iff :
    LyapunovDescentHypothesisOn acceleratedStep thetaCrit ↔
      LyapunovDescentHypothesis := Iff.rfl


/-- The refined carry/Lyapunov package is exactly the Level 6 package. -/
theorem refinedCarryLyapunovInput_iff_level6 :
    RefinedCarryLyapunovInput ↔ Level6 := by
  constructor
  · intro h
    exact ⟨refinedCarry_rigidity_projection h.refinedCarry,
      refinedCarry_cycle_projection h.refinedCarry, h.lyapunovDescent⟩
  · intro h
    exact ⟨⟨h.finitePrefixRigidity.below_threshold, h.positiveCycleExclusion⟩,
      h.lyapunovDescent⟩

/-- Refined carry supplies the premise of Lyapunov, not Lyapunov itself. -/
theorem strictDescent_of_refinedCarry_and_lyapunov
    (hF : RefinedFinitaryCarryObstruction)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 1 < n → HasPositiveTimeDescent acceleratedStep n := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hF.below_threshold n hn)
  exact ⟨N, hN, hdesc⟩

/-- Conditional boundedness with only the two refined inputs visible. -/
theorem collatz_bounded_of_refinedCarry_and_lyapunov
    (hF : RefinedFinitaryCarryObstruction)
    (hD : LyapunovDescentHypothesis) :
    EveryPositiveOrbitBounded acceleratedStep :=
  collatz_bounded_of_diophantine_rigidity_and_descent
    (refinedCarry_rigidity_projection hF) hD

/-- Main conditional reduction, reusing the verified Level 6 implication. -/
theorem reachesOne_of_refinedCarry_and_lyapunov
    (hF : RefinedFinitaryCarryObstruction)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  have h6 : Level6 := refinedCarryLyapunovInput_iff_level6.mp ⟨hF, hD⟩
  intro n hn
  exact level6_implies_level7 h6 n (by omega)

/-- Packaged form of the main conditional reduction. -/
theorem reachesOne_of_refinedCarryLyapunovInput
    (h : RefinedCarryLyapunovInput) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_refinedCarry_and_lyapunov h.refinedCarry h.lyapunovDescent

/-- The missing bridge remains an explicit argument. -/
theorem reachesOne_of_refinedCarry_and_descentBridge
    (hF : RefinedFinitaryCarryObstruction)
    (hbridge : RefinedCarryDescentBridge) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_refinedCarry_and_lyapunov hF (hbridge hF)

/-- Under refined carry control, reaching one is equivalent to boundedness. -/
theorem reachesOne_iff_bounded_of_refinedCarry
    (hF : RefinedFinitaryCarryObstruction) :
    (∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) ↔
      EveryPositiveOrbitBounded acceleratedStep := by
  constructor
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)
  · intro h n hn
    exact reachesOne_of_bounded_positive_orbits h hF.onlyTrivialCycles n (by omega)


/-- Every forward value in the accelerated orbit of `1` is `1` or `2`. -/
theorem accelerated_orbit_one_eq_one_or_two (k : ℕ) :
    acceleratedStep^[k] 1 = 1 ∨ acceleratedStep^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hone | htwo
      · rw [hone, acceleratedStep_one]
        exact Or.inr rfl
      · rw [htwo, acceleratedStep_two]
        exact Or.inl rfl

/-- Global reaching-one implies the separate Lyapunov interface: for `n > 1`,
the hitting time of `1` is positive and is itself a strict-descent witness. -/
theorem lyapunov_of_reachesOne
    (hconv : ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) :
    LyapunovDescentHypothesis := by
  intro n hn _hfreq
  obtain ⟨N, hN⟩ := hconv n (by omega)
  have hNpos : 0 < N := by
    by_contra h
    have hNz : N = 0 := by omega
    subst N
    simp at hN
    omega
  refine ⟨N, by omega, ?_⟩
  change acceleratedStep^[N] n < n
  rw [hN]
  omega

/-- Global reaching-one also forces positive-cycle exclusion.  A periodic
point whose orbit reaches `1` is itself on the forward orbit of `1`, which
contains only `1` and `2`. -/
theorem onlyTrivialPositiveCycles_of_reachesOne
    (hconv : ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨k, hk⟩ := hconv x hx.1
  obtain ⟨p, hp, hper⟩ := hx.2
  have hkp : k ≤ (k + 1) * p := by
    calc
      k = k * 1 := by simp
      _ ≤ k * p := Nat.mul_le_mul_left k hp
      _ ≤ (k + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hmul : acceleratedStep^[(k + 1) * p] x = x := by
    have hmod := Function.IsPeriodicPt.iterate_mod_apply
      (show Function.IsPeriodicPt acceleratedStep p x from hper) ((k + 1) * p)
    simpa using hmod.symm
  have hxiter : acceleratedStep^[(k + 1) * p - k] 1 = x := by
    calc
      acceleratedStep^[(k + 1) * p - k] 1 =
          acceleratedStep^[(k + 1) * p - k] (acceleratedStep^[k] x) :=
        congrArg (acceleratedStep^[(k + 1) * p - k]) hk.symm
      _ = acceleratedStep^[((k + 1) * p - k) + k] x :=
        (Function.iterate_add_apply acceleratedStep ((k + 1) * p - k) k x).symm
      _ = acceleratedStep^[(k + 1) * p] x := by
        rw [show ((k + 1) * p - k) + k = (k + 1) * p by omega]
      _ = x := hmul
  have hmem := accelerated_orbit_one_eq_one_or_two ((k + 1) * p - k)
  rw [hxiter] at hmem
  exact hmem

/-- For the accelerated map, global reaching-one is exactly global
boundedness together with positive-cycle exclusion. -/
theorem reachesOne_iff_bounded_and_cycles :
    (∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n) ↔
      EveryPositiveOrbitBounded acceleratedStep ∧
        OnlyTrivialPositiveCycles acceleratedStep := by
  constructor
  · intro hconv
    refine ⟨fun n hn => boundedOrbit_of_reachesOne (hconv n hn), ?_⟩
    exact onlyTrivialPositiveCycles_of_reachesOne hconv
  · rintro ⟨hb, hcycle⟩ n hn
    exact reachesOne_of_boundedOrbit
      (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycle acceleratedStep_two

/-- Zero is a positive-period fixed point outside the two permitted values.
This is why `PositivePeriodicPoint` and the carry interface must be restricted
to positive naturals. -/

theorem zero_is_nontrivial_periodic_without_positivity :
    (∃ p : ℕ, 0 < p ∧ acceleratedStep^[p] 0 = 0) ∧ 0 ≠ 1 ∧ 0 ≠ 2 := by
  refine ⟨⟨1, by norm_num, ?_⟩, by norm_num, by norm_num⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

def skipTwoDynamics (n : ℕ) : ℕ := n + 2

@[simp] theorem iterate_skipTwoDynamics (n k : ℕ) :
    skipTwoDynamics^[k] n = n + 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [skipTwoDynamics]
      omega

/-- Iteration by two preserves parity. -/
theorem skipTwoDynamics_parity (n k : ℕ) :
    (skipTwoDynamics^[k] n) % 2 = n % 2 := by
  rw [iterate_skipTwoDynamics]
  omega

/-- The two-step dynamics has no positive periodic point at all. -/
theorem skipTwoDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles skipTwoDynamics := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  rw [iterate_skipTwoDynamics] at hper
  omega

/-- The two-step dynamics never descends, at positive time or otherwise. -/
theorem skipTwoDynamics_no_descent (n : ℕ) :
    ¬ HasPositiveTimeDescent skipTwoDynamics n := by
  rintro ⟨N, _hN, hdesc⟩
  rw [iterate_skipTwoDynamics] at hdesc
  omega

@[simp] theorem skipTwoDynamics_oddCount_two (N : ℕ) :
    oddCountOn skipTwoDynamics 2 N = 0 := by
  unfold oddCountOn oddBit
  simp

@[simp] theorem skipTwoDynamics_cesaroMean_two (N : ℕ) :
    cesaroMeanOn skipTwoDynamics 2 N = 0 := by
  simp [cesaroMeanOn]

/-- The even two-step orbit has upper odd frequency zero. -/
theorem skipTwoDynamics_limsup_two :
    limsup (fun N => cesaroMeanOn skipTwoDynamics 2 N) atTop = 0 := by
  have h : Tendsto (fun N => cesaroMeanOn skipTwoDynamics 2 N) atTop (nhds 0) := by
    simpa only [skipTwoDynamics_cesaroMean_two] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  exact h.limsup_eq

/-- The logarithmic critical threshold is strictly positive. -/
theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- The even two-step orbit satisfies the actual low-frequency predicate. -/
theorem skipTwoDynamics_low_frequency_two :
    HasOddFrequencyLimSupBelowOn skipTwoDynamics 2 thetaCrit := by
  rw [HasOddFrequencyLimSupBelowOn, skipTwoDynamics_limsup_two]
  exact thetaCrit_pos

/-- Low accelerated-orbit odd `limsup` and complete positive-cycle exclusion
do not, for arbitrary deterministic dynamics, imply positive-time descent. -/
theorem low_frequency_and_cycle_exclusion_do_not_imply_descent :
    HasOddFrequencyLimSupBelowOn skipTwoDynamics 2 thetaCrit ∧
      OnlyTrivialPositiveCycles skipTwoDynamics ∧
      ¬ HasPositiveTimeDescent skipTwoDynamics 2 :=
  ⟨skipTwoDynamics_low_frequency_two, skipTwoDynamics_onlyTrivialPositiveCycles,
    skipTwoDynamics_no_descent 2⟩

/-! ## The full generic refined schema still does not give descent

The strictly increasing map `n ↦ 2*n+2` has no positive periodic point.  Every
positive-time value is even, so at most the time-zero term can be odd.  Hence
**every** orbit has odd Cesàro frequency zero.  It therefore satisfies the
whole generic refined carry interface at the actual `thetaCrit`, while its
Lyapunov interface is false.  This countermodel concerns arbitrary dynamics;
it does not refute any hypothesis specialized to accelerated Collatz.
-/

/-- An affine strictly increasing map whose positive-time values are even. -/
def doubleShiftDynamics (n : ℕ) : ℕ := 2 * n + 2

/-- An explicit linear lower bound for its iterates. -/
theorem le_iterate_doubleShiftDynamics (n k : ℕ) :
    n + k ≤ doubleShiftDynamics^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      change n + (k + 1) ≤ 2 * (doubleShiftDynamics^[k] n) + 2
      omega

/-- The affine countermodel has no positive periodic point. -/
theorem doubleShiftDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles doubleShiftDynamics := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  have hbound := le_iterate_doubleShiftDynamics x p
  rw [hper] at hbound
  omega

/-- The affine countermodel has no positive-time descent. -/
theorem doubleShiftDynamics_no_descent (n : ℕ) :
    ¬ HasPositiveTimeDescent doubleShiftDynamics n := by
  rintro ⟨N, hN, hdesc⟩
  have hbound := le_iterate_doubleShiftDynamics n N
  omega

/-- Every positive-time value of the affine countermodel is even. -/
theorem doubleShiftDynamics_iterate_even (n k : ℕ) :
    (doubleShiftDynamics^[k + 1] n) % 2 = 0 := by
  rw [Function.iterate_succ_apply']
  unfold doubleShiftDynamics
  omega

/-- For a nonempty prefix, the only possible odd term is at time zero. -/
theorem doubleShiftDynamics_oddCount_of_pos {n N : ℕ} (hN : 0 < N) :
    oddCountOn doubleShiftDynamics n N = if n % 2 = 1 then 1 else 0 := by
  unfold oddCountOn oddBit
  by_cases hn : n % 2 = 1
  · rw [if_pos hn]
    rw [Finset.sum_eq_single 0]
    · simp [hn]
    · intro b _hb hb0
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega)
      have heven := doubleShiftDynamics_iterate_even n j
      rw [heven]
      norm_num
    · intro h
      exact False.elim (h (Finset.mem_range.mpr hN))
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro k _hk
    cases k with
    | zero => simp [hn]
    | succ k =>
        have heven := doubleShiftDynamics_iterate_even n k
        rw [heven]
        norm_num

/-- The affine countermodel's positive Cesàro prefixes are either `1/N` or
zero, according to the parity of the initial value. -/
theorem doubleShiftDynamics_cesaroMean_of_pos {n N : ℕ} (hN : 0 < N) :
    cesaroMeanOn doubleShiftDynamics n N =
      if n % 2 = 1 then 1 / (N : ℝ) else 0 := by
  unfold cesaroMeanOn
  rw [doubleShiftDynamics_oddCount_of_pos hN]
  by_cases hn : n % 2 = 1 <;> simp [hn]

/-- Every affine-countermodel orbit has zero odd Cesàro frequency. -/
theorem doubleShiftDynamics_tendsto_zero (n : ℕ) :
    Tendsto (fun N => cesaroMeanOn doubleShiftDynamics n N) atTop (nhds 0) := by
  by_cases hn : n % 2 = 1
  · refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [doubleShiftDynamics_cesaroMean_of_pos hN, if_pos hn]
  · refine (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [doubleShiftDynamics_cesaroMean_of_pos hN, if_neg hn]

/-- Every affine-countermodel orbit has upper odd frequency zero. -/
theorem doubleShiftDynamics_limsup_zero (n : ℕ) :
    limsup (fun N => cesaroMeanOn doubleShiftDynamics n N) atTop = 0 :=
  (doubleShiftDynamics_tendsto_zero n).limsup_eq

/-- The full generic refined interface holds for the affine countermodel at
exactly the same logarithmic threshold. -/
theorem doubleShiftDynamics_refinedCarry :
    RefinedFinitaryCarryObstructionOn doubleShiftDynamics thetaCrit := by
  refine ⟨?_, doubleShiftDynamics_onlyTrivialPositiveCycles⟩
  intro n _hn
  rw [HasOddFrequencyLimSupBelowOn, doubleShiftDynamics_limsup_zero]
  exact thetaCrit_pos

/-- The corresponding Lyapunov interface is false for the affine countermodel. -/
theorem doubleShiftDynamics_not_lyapunov :
    ¬ LyapunovDescentHypothesisOn doubleShiftDynamics thetaCrit := by
  intro hD
  have hlow : HasOddFrequencyLimSupBelowOn doubleShiftDynamics 2 thetaCrit := by
    rw [HasOddFrequencyLimSupBelowOn, doubleShiftDynamics_limsup_zero]
    exact thetaCrit_pos
  exact doubleShiftDynamics_no_descent 2 (hD 2 (by norm_num) hlow)

/-- Even all fields of the generic refined carry schema do not logically
supply Lyapunov descent. -/
theorem refinedCarry_does_not_supply_lyapunov_in_general :
    RefinedFinitaryCarryObstructionOn doubleShiftDynamics thetaCrit ∧
      ¬ LyapunovDescentHypothesisOn doubleShiftDynamics thetaCrit :=
  ⟨doubleShiftDynamics_refinedCarry, doubleShiftDynamics_not_lyapunov⟩

/-! ## Ordinary binary support is not accelerated parity

At starting value `1`, the ordinary binary word has one nonzero digit, so its
Cesàro means tend to zero. The odd two-step orbit `1, 3, 5, …` has Cesàro
means eventually equal to one. This concrete separation blocks any
observable-agnostic identification of ordinary binary carry control with
accelerated-parity rigidity. It does not assert high frequency for an actual
accelerated Collatz orbit.
-/

/-- The critical threshold is strictly below one. -/
theorem thetaCrit_lt_one : thetaCrit < 1 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [thetaCrit, div_lt_one hlog3]
  exact Real.log_lt_log (by norm_num) (by norm_num)

@[simp] theorem skipTwoDynamics_oddCount_one (N : ℕ) :
    oddCountOn skipTwoDynamics 1 N = N := by
  unfold oddCountOn oddBit
  simp

/-- For positive prefix lengths, every odd two-step Cesàro mean is one. -/
theorem skipTwoDynamics_cesaroMean_one_of_pos {N : ℕ} (hN : 0 < N) :
    cesaroMeanOn skipTwoDynamics 1 N = 1 := by
  unfold cesaroMeanOn
  rw [skipTwoDynamics_oddCount_one]
  exact div_self (by exact_mod_cast (Nat.ne_of_gt hN))

/-- The odd two-step Cesàro means tend to one; the value at prefix length zero
is irrelevant. -/
theorem skipTwoDynamics_tendsto_one :
    Tendsto (fun N => cesaroMeanOn skipTwoDynamics 1 N) atTop (nhds 1) := by
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact skipTwoDynamics_cesaroMean_one_of_pos hN

/-- The odd two-step orbit has upper odd frequency one. -/
theorem skipTwoDynamics_limsup_one :
    limsup (fun N => cesaroMeanOn skipTwoDynamics 1 N) atTop = 1 :=
  skipTwoDynamics_tendsto_one.limsup_eq

/-- The odd two-step orbit is not below the critical accelerated threshold. -/
theorem skipTwoDynamics_not_low_frequency_one :
    ¬ HasOddFrequencyLimSupBelowOn skipTwoDynamics 1 thetaCrit := by
  rw [HasOddFrequencyLimSupBelowOn, skipTwoDynamics_limsup_one]
  exact not_lt_of_ge thetaCrit_lt_one.le

/-- Number of nonzero ordinary base-two digits in a finite index prefix. -/
def binaryCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if n.testBit k = true then 1 else 0

/-- Cesàro mean of the ordinary binary digits of a fixed natural. -/
noncomputable def binaryCesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (binaryCount n N : ℝ) / (N : ℝ)

/-- Low upper frequency of the ordinary binary digits. -/
def HasBinaryFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => binaryCesaroMean n N) atTop < θ

/-- Every nonempty prefix of the binary word of `1` has exactly one nonzero
bit, namely the bit at index zero. -/
theorem binaryCount_one {N : ℕ} (hN : 0 < N) : binaryCount 1 N = 1 := by
  unfold binaryCount
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _hb hb0
    have hb1 : 1 ≤ b := by omega
    rw [show Nat.testBit 1 b = false from Nat.testBit_eq_false_of_lt
      (Nat.one_lt_two_pow_iff.mpr (by omega))]
    simp
  · intro h
    exact False.elim (h (Finset.mem_range.mpr hN))

/-- The binary Cesàro means of `1` are `1/N` for positive `N`. -/
theorem binaryCesaroMean_one_of_pos {N : ℕ} (hN : 0 < N) :
    binaryCesaroMean 1 N = 1 / (N : ℝ) := by
  unfold binaryCesaroMean
  rw [binaryCount_one hN]
  norm_num

/-- The ordinary binary frequency of the fixed natural `1` tends to zero. -/
theorem binaryCesaroMean_one_tendsto :
    Tendsto (fun N => binaryCesaroMean 1 N) atTop (nhds 0) := by
  refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (binaryCesaroMean_one_of_pos hN).symm

/-- The ordinary binary upper frequency of `1` is zero. -/
theorem binaryCesaroMean_one_limsup :
    limsup (fun N => binaryCesaroMean 1 N) atTop = 0 :=
  binaryCesaroMean_one_tendsto.limsup_eq

/-- The ordinary binary word of `1` satisfies the low-frequency predicate. -/
theorem binary_one_low_frequency : HasBinaryFrequencyLimSupBelow 1 thetaCrit := by
  rw [HasBinaryFrequencyLimSupBelow, binaryCesaroMean_one_limsup]
  exact thetaCrit_pos

/-- Ordinary binary low frequency does not definitionally or logically yield
accelerated-orbit low frequency for arbitrary deterministic dynamics. -/
theorem binary_low_does_not_give_accelerated_low :
    HasBinaryFrequencyLimSupBelow 1 thetaCrit ∧
      ¬ HasOddFrequencyLimSupBelowOn skipTwoDynamics 1 thetaCrit :=
  ⟨binary_one_low_frequency, skipTwoDynamics_not_low_frequency_one⟩


end CollatzFrontierReduction

namespace CollatzFrontierCountermodels

/-!
# Level 5 frontier semantics: countermodels and exact distinctions

This autonomous component proves three negative statements needed by the
frontier-reduction interface.

* The raw sequence `1, 0, 1, 0, ...` has `liminf = 0` and `limsup = 1`.
  Thus low `liminf` does not imply low `limsup`.
* The Cesàro means of that sequence nevertheless tend to `1/2`.  The same
  periodic-average calculation applies to successor parity.  Successor
  dynamics therefore satisfies low upper accelerated-parity frequency while
  admitting no finite descent.  Cycle exclusion also holds vacuously.
* On the actual accelerated Collatz orbit of `1`, accelerated parity has
  Cesàro limit `1/2`, whereas the ordinary binary digits of the natural `1`
  have Cesàro limit `0`.  These observables cannot be interchanged.

No open Collatz assertion is assumed or proved here.
-/


open Filter Function Finset
open scoped Topology BigOperators

/-- The raw alternating sequence `1, 0, 1, 0, ...`. -/
noncomputable def alternating (n : ℕ) : ℝ := if n % 2 = 0 then 1 else 0

lemma alternating_nonneg (n : ℕ) : 0 ≤ alternating n := by
  unfold alternating
  split_ifs <;> norm_num

lemma alternating_le_one (n : ℕ) : alternating n ≤ 1 := by
  unfold alternating
  split_ifs <;> norm_num

lemma frequently_alternating_eq_one : ∃ᶠ n in atTop, alternating n = 1 := by
  rw [frequently_atTop]
  intro a
  refine ⟨2 * a, by omega, ?_⟩
  simp [alternating, Nat.mul_mod_right]

lemma frequently_alternating_eq_zero : ∃ᶠ n in atTop, alternating n = 0 := by
  rw [frequently_atTop]
  intro a
  refine ⟨2 * a + 1, by omega, ?_⟩
  simp [alternating, Nat.add_mod, Nat.mul_mod_right]

/-- The lower limit of the raw alternating sequence is exactly zero. -/
theorem liminf_alternating : liminf alternating atTop = 0 := by
  apply le_antisymm
  · apply liminf_le_of_frequently_le _
      (isBoundedUnder_of ⟨0, alternating_nonneg⟩)
    exact frequently_alternating_eq_zero.mono fun n hn => hn.le
  · exact le_liminf_of_le
      (isCoboundedUnder_ge_of_le atTop alternating_le_one)
      (Eventually.of_forall alternating_nonneg)

/-- The upper limit of the raw alternating sequence is exactly one. -/
theorem limsup_alternating : limsup alternating atTop = 1 := by
  apply le_antisymm
  · exact limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop alternating_nonneg)
      (Eventually.of_forall alternating_le_one)
  · apply le_limsup_of_frequently_le _
      (isBoundedUnder_of ⟨1, alternating_le_one⟩)
    exact frequently_alternating_eq_one.mono fun n hn => hn.ge

/-- The critical logarithmic frequency threshold used in the frontier files. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem thetaCrit_lt_one : thetaCrit < 1 := by
  rw [thetaCrit, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- A raw sequence has low `liminf` at `thetaCrit`, but not low `limsup`.
No `liminf`-to-`limsup` reduction is therefore valid. -/
theorem low_liminf_does_not_imply_low_limsup :
    liminf alternating atTop < thetaCrit ∧
      ¬ limsup alternating atTop < thetaCrit := by
  rw [liminf_alternating, limsup_alternating]
  exact ⟨thetaCrit_pos, not_lt_of_ge thetaCrit_lt_one.le⟩

/-- The average of the first `N` values of a real sequence. -/
noncomputable def prefixAverage (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ k ∈ range N, f k) / N

private lemma sum_range_mul_period (f : ℕ → ℝ) {m : ℕ}
    (hf : Periodic f m) : ∀ q : ℕ,
      (∑ k ∈ range (q * m), f k) = q * (∑ k ∈ range m, f k)
  | 0 => by simp
  | q + 1 => by
      rw [Nat.succ_mul, sum_range_add, sum_range_mul_period f hf q]
      have hshift : (∑ k ∈ range m, f (q * m + k)) = ∑ k ∈ range m, f k := by
        apply sum_congr rfl
        intro k hk
        have hp := hf.nsmul q
        simpa [nsmul_eq_mul, Nat.add_comm] using hp k
      rw [hshift]
      push_cast
      ring

private lemma sum_range_div_mod_period (f : ℕ → ℝ) {m : ℕ}
    (hf : Periodic f m) (N : ℕ) :
    (∑ k ∈ range N, f k) =
      (N / m : ℕ) * (∑ k ∈ range m, f k) + ∑ k ∈ range (N % m), f k := by
  conv_lhs => rw [← Nat.div_add_mod N m]
  rw [Nat.mul_comm m (N / m), sum_range_add, sum_range_mul_period f hf]
  congr 1
  apply sum_congr rfl
  intro k hk
  have hp := hf.nsmul (N / m)
  simpa [nsmul_eq_mul, Nat.add_comm] using hp k

private lemma tendsto_nat_div_ratio {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / N) atTop (𝓝 (1 / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hmod := tendsto_mod_div_atTop_nhds_zero_nat hm
  have hlim : Tendsto (fun N : ℕ => (1 - ((N % m : ℕ) : ℝ) / N) / m)
      atTop (𝓝 ((1 - 0) / m)) :=
    (tendsto_const_nhds.sub hmod).div_const (m : ℝ)
  simpa only [sub_zero] using hlim.congr' (by
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
    have hreal : (m : ℝ) * (N / m : ℕ) + (N % m : ℕ) = N := by
      exact_mod_cast Nat.div_add_mod N m
    have hq : ((N / m : ℕ) : ℝ) = ((N : ℝ) - (N % m : ℕ)) / m := by
      apply (eq_div_iff hm0).2
      nlinarith
    rw [hq]
    field_simp)

/-- A nonnegative periodic sequence has Cesàro limit equal to its average
over one period. -/
theorem tendsto_prefixAverage_of_periodic {f : ℕ → ℝ} {m : ℕ}
    (hm : 0 < m) (hf : Periodic f m) (hf0 : ∀ k, 0 ≤ f k) :
    Tendsto (prefixAverage f) atTop
      (𝓝 ((∑ k ∈ range m, f k) / m)) := by
  let S : ℝ := ∑ k ∈ range m, f k
  have hS0 : 0 ≤ S := sum_nonneg fun k _ => hf0 k
  have hrem0 : ∀ᶠ N : ℕ in atTop,
      0 ≤ ∑ k ∈ range (N % m), f k :=
    .of_forall fun N => sum_nonneg fun k _ => hf0 k
  have hremB : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ range (N % m), f k) ≤ S := by
    filter_upwards [] with N
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [mem_range] at hk ⊢
      exact hk.trans (Nat.mod_lt N hm)
    · intro k hk hkm
      exact hf0 k
  have hrem : Tendsto (fun N : ℕ => (∑ k ∈ range (N % m), f k) / N)
      atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hrem0 hremB tendsto_natCast_atTop_atTop
  have hmain := (tendsto_nat_div_ratio hm).const_mul S
  have hadd := hmain.add hrem
  have heq : prefixAverage f = fun N : ℕ =>
      S * (((N / m : ℕ) : ℝ) / N) + (∑ k ∈ range (N % m), f k) / N := by
    funext N
    unfold prefixAverage
    rw [sum_range_div_mod_period f hf N]
    ring
  rw [heq]
  convert hadd using 1
  simp [S, div_eq_mul_inv, mul_comm]

/-- The alternating sequence has period two. -/
theorem alternating_periodic : Periodic alternating 2 := by
  intro k
  unfold alternating
  have hmod : (k + 2) % 2 = k % 2 := by omega
  rw [hmod]

/-- Its sum over one period is one. -/
theorem alternating_sum_two : (∑ k ∈ range 2, alternating k) = 1 := by
  rw [show range 2 = {0, 1} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [alternating]

/-- The raw alternating sequence does not converge, but its Cesàro means do. -/
theorem alternating_tendsto_prefixAverage :
    Tendsto (prefixAverage alternating) atTop (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_prefixAverage_of_periodic
    (f := alternating) (m := 2) (by omega)
    alternating_periodic alternating_nonneg
  rw [alternating_sum_two] at h
  norm_num at h
  exact h

/-- A natural-valued deterministic parity observable, as a real sequence. -/
noncomputable def orbitOddReal (T : ℕ → ℕ) (n : ℕ) (k : ℕ) : ℝ :=
  if (T^[k] n) % 2 = 1 then 1 else 0

/-- Low upper Cesàro frequency for the parity of a deterministic orbit. -/
def HasOddFrequencyLimSupBelow (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (prefixAverage (orbitOddReal T n)) atTop < θ

/-- Actual finite descent; time zero is allowed but can never witness it. -/
def HasFiniteDescent (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n < n

/-- Every positive periodic point is one of the two permitted trivial points. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- The successor countermodel. -/
def successorDynamics (n : ℕ) : ℕ := n + 1

@[simp] theorem iterate_successorDynamics (n k : ℕ) :
    successorDynamics^[k] n = n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl

/-- Successor parity is periodic with period two. -/
theorem successorOdd_periodic (n : ℕ) :
    Periodic (orbitOddReal successorDynamics n) 2 := by
  intro k
  unfold orbitOddReal
  rw [iterate_successorDynamics, iterate_successorDynamics]
  have hmod : (n + (k + 2)) % 2 = (n + k) % 2 := by omega
  rw [hmod]

/-- One of the first two successor-parity values is odd. -/
theorem successorOdd_sum_two (n : ℕ) :
    (∑ k ∈ range 2, orbitOddReal successorDynamics n k) = 1 := by
  have hpair : orbitOddReal successorDynamics n 0 +
      orbitOddReal successorDynamics n 1 = 1 := by
    unfold orbitOddReal
    simp only [iterate_successorDynamics, add_zero]
    by_cases h : n % 2 = 1
    · have hn : (n + 1) % 2 = 0 := by omega
      simp [h, hn]
    · have hn0 : n % 2 = 0 := by omega
      have hn1 : (n + 1) % 2 = 1 := by omega
      simp [h, hn1]
  simpa [Finset.sum_range_succ, add_assoc] using hpair

/-- Every successor orbit has parity Cesàro limit `1/2`. -/
theorem successorOdd_tendsto (n : ℕ) :
    Tendsto (prefixAverage (orbitOddReal successorDynamics n)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  have h := tendsto_prefixAverage_of_periodic
    (f := orbitOddReal successorDynamics n) (m := 2) (by omega)
    (successorOdd_periodic n) (fun k => by
      unfold orbitOddReal
      split_ifs <;> norm_num)
  rw [successorOdd_sum_two] at h
  norm_num at h
  exact h

theorem successorOdd_limsup (n : ℕ) :
    limsup (prefixAverage (orbitOddReal successorDynamics n)) atTop = 1 / 2 :=
  (successorOdd_tendsto n).limsup_eq

/-- The numerical comparison `1/2 < log 2 / log 3`. -/
theorem half_lt_thetaCrit : (1 / 2 : ℝ) < thetaCrit := by
  have h34 : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    calc
      Real.log 4 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
      _ = (2 : ℕ) * Real.log 2 := Real.log_pow 2 2
      _ = 2 * Real.log 2 := by norm_num
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [thetaCrit, lt_div_iff₀ hlog3]
  rw [h4] at h34
  linarith

/-- Every successor orbit satisfies the low-`limsup` threshold. -/
theorem successorDynamics_low_frequency (n : ℕ) :
    HasOddFrequencyLimSupBelow successorDynamics n thetaCrit := by
  rw [HasOddFrequencyLimSupBelow, successorOdd_limsup]
  exact half_lt_thetaCrit

/-- No successor orbit ever descends below its initial value. -/
theorem successorDynamics_no_descent (n : ℕ) :
    ¬ HasFiniteDescent successorDynamics n := by
  rintro ⟨k, hk⟩
  rw [iterate_successorDynamics] at hk
  omega

/-- Successor dynamics has no positive periodic points. -/
theorem successorDynamics_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles successorDynamics := by
  intro x hx
  obtain ⟨p, hp, hperiod⟩ := hx.2
  rw [iterate_successorDynamics] at hperiod
  omega

/-- Low upper parity frequency and full positive-cycle exclusion together do
not imply finite descent.  Lyapunov descent remains a separate input. -/
theorem low_frequency_and_cycle_exclusion_do_not_imply_descent :
    HasOddFrequencyLimSupBelow successorDynamics 2 thetaCrit ∧
      OnlyTrivialPositiveCycles successorDynamics ∧
      ¬ HasFiniteDescent successorDynamics 2 := by
  exact ⟨successorDynamics_low_frequency 2,
    successorDynamics_onlyTrivialPositiveCycles, successorDynamics_no_descent 2⟩

/-- The accelerated Collatz map, used only for the semantic comparison below. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Its orbit, with time zero equal to the input. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

lemma acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- The accelerated orbit of `1` alternates exactly between `1` and `2`. -/
theorem acceleratedOrbit_one (k : ℕ) :
    acceleratedOrbit 1 k = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [acceleratedOrbit_succ, ih]
      by_cases hk : k % 2 = 0
      · have hk' : (k + 1) % 2 = 1 := by omega
        simp [hk, hk']
      · have hk0 : k % 2 = 1 := by omega
        have hk' : (k + 1) % 2 = 0 := by omega
        simp [hk0, hk']

/-- The actual accelerated parity stream of `1` is the raw alternating stream. -/
theorem accelerated_one_orbitOddReal :
    orbitOddReal acceleratedStep 1 = alternating := by
  funext k
  unfold orbitOddReal alternating
  change (if (acceleratedOrbit 1 k) % 2 = 1 then (1 : ℝ) else 0) = _
  rw [acceleratedOrbit_one]
  by_cases hk : k % 2 = 0 <;> simp [hk]

/-- Accelerated parity on the trivial natural cycle has frequency `1/2`. -/
theorem accelerated_one_parity_tendsto :
    Tendsto (prefixAverage (orbitOddReal acceleratedStep 1)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
  rw [accelerated_one_orbitOddReal]
  exact alternating_tendsto_prefixAverage

/-- The ordinary base-two digits of a natural, as a real sequence. -/
noncomputable def binaryReal (n : ℕ) (k : ℕ) : ℝ :=
  if n.testBit k = true then 1 else 0

/-- The only nonzero ordinary binary digit of `1` occurs at index zero. -/
theorem binaryReal_one (k : ℕ) : binaryReal 1 k = if k = 0 then 1 else 0 := by
  unfold binaryReal
  cases k with
  | zero => norm_num [Nat.testBit]
  | succ k =>
      have hlt : 1 < 2 ^ (k + 1) :=
        Nat.one_lt_pow (by omega) (by norm_num)
      simp [Nat.testBit_eq_false_of_lt hlt]

/-- The binary-prefix sum of `1` is zero at time zero and one thereafter. -/
theorem sum_binaryReal_one (N : ℕ) :
    (∑ k ∈ range N, binaryReal 1 k) = if N = 0 then 0 else 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ, ih, binaryReal_one]
      by_cases hN : N = 0
      · subst N
        norm_num
      · simp [hN]

/-- The ordinary binary digits of `1` have Cesàro limit zero. -/
theorem binary_one_tendsto_prefixAverage :
    Tendsto (prefixAverage (binaryReal 1)) atTop (𝓝 0) := by
  apply tendsto_one_div_atTop_nhds_zero_nat.congr'
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [prefixAverage, sum_binaryReal_one]
  simp [hN]

/-- On the same natural `1`, accelerated-orbit parity frequency is `1/2`,
while ordinary binary-digit frequency is `0`. -/
theorem accelerated_parity_frequency_ne_binary_frequency :
    limsup (prefixAverage (orbitOddReal acceleratedStep 1)) atTop = 1 / 2 ∧
      limsup (prefixAverage (binaryReal 1)) atTop = 0 ∧
      (1 / 2 : ℝ) ≠ 0 := by
  exact ⟨accelerated_one_parity_tendsto.limsup_eq,
    binary_one_tendsto_prefixAverage.limsup_eq, by norm_num⟩

end CollatzFrontierCountermodels

namespace CollatzFrontierAudit

/-!
# Independent audit of Level 5 frontier statements

This file contains only elementary proved facts and countermodels.  It does not
assert finite-prefix rigidity, Lyapunov descent, cycle exclusion, boundedness,
or the Collatz conjecture for the actual accelerated Collatz map.

The countermodel in the last section uses the actual ordinary-binary Cesàro
frequency on natural images.  That frequency is proved to tend to zero, while
positive-cycle exclusion holds vacuously for a strictly increasing dynamics.
It is not represented as a model of the actual Level 4 coherent 2-adic
hypothesis.  Its purpose is to show that these two kinds of information have
no generic projection to accelerated-orbit finite-prefix rigidity.
-/


open Filter Function
open scoped Topology BigOperators

/-- The accelerated map used in the boundary tests. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Time zero is the initial value. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-! ## Bit-length and binary-window boundaries -/

/-- The even formula includes zero, with truncated subtraction on naturals. -/
theorem size_step_zero : Nat.size (acceleratedStep 0) = Nat.size 0 - 1 := by
  decide

/-- `n = 1` is an equality overflow case: `3*n+1 = 2^(L+1)`. -/
theorem size_step_one_boundary :
    Nat.size 1 = 1 ∧ Nat.size (acceleratedStep 1) = 2 ∧
      3 * 1 + 1 = 2 ^ (1 + 1) := by
  decide

/-- At `n = 5`, overflow is detected by `≤`, not by strict `<`. -/
theorem overflow_threshold_must_be_nonstrict :
    Nat.size 5 = 3 ∧ Nat.size (acceleratedStep 5) = 4 ∧
      3 * 5 + 1 = 2 ^ (3 + 1) ∧ ¬ 2 ^ (3 + 1) < 3 * 5 + 1 := by
  decide

/-- Further requested exact tests: no overflow at `9`, overflow at `3`. -/
theorem requested_size_tests :
    Nat.size (acceleratedStep 3) = 3 ∧
      2 ^ (Nat.size 3 + 1) ≤ 3 * 3 + 1 ∧
      Nat.size (acceleratedStep 9) = Nat.size 9 ∧
      3 * 9 + 1 < 2 ^ (Nat.size 9 + 1) := by
  decide

/-- A power-of-two upper endpoint is not covered by `Nat.size n ≤ L`. -/
theorem size_power_two_not_le_exponent (L : ℕ) : ¬ Nat.size (2 ^ L) ≤ L := by
  rw [Nat.size_pow]
  omega

/-- The corresponding binary window cannot stop before index `L`. -/
theorem power_two_has_bit_at_exponent (L : ℕ) : (2 ^ L).testBit L = true :=
  Nat.testBit_two_pow_self

/-- Even at `n = 1`, the window `L-1 ≤ j` would wrongly erase the units bit. -/
theorem one_shows_L_sub_one_window_is_too_short :
    Nat.size 1 = 1 ∧ Nat.testBit 1 (1 - 1) = true := by
  decide

/-- No positive odd number has the zero bit-length. -/
theorem odd_size_ne_zero {n : ℕ} (hn : n % 2 = 1) : Nat.size n ≠ 0 := by
  intro hsize
  have hzero : n = 0 := Nat.size_eq_zero.mp hsize
  subst n
  norm_num at hn

/-- The zero binary support is empty, so the `L = 0` window is valid. -/
theorem zero_testBit_window (j : ℕ) : Nat.testBit 0 j = false := by
  simp

/-! ## The pigeonhole off-by-one boundary -/

/-- The successor map on `{0, ..., B}`, wrapping at the upper endpoint. -/
def cappedSucc (B n : ℕ) : ℕ := if n < B then n + 1 else 0

theorem cappedSucc_le {B n : ℕ} (hn : n ≤ B) : cappedSucc B n ≤ B := by
  unfold cappedSucc
  split_ifs <;> omega

theorem cappedSucc_iterate_le (B k : ℕ) : (cappedSucc B)^[k] 0 ≤ B := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact cappedSucc_le ih

/-- Before wrapping, the capped successor orbit is just the time index. -/
theorem cappedSucc_iterate_of_le {B k : ℕ} (hk : k ≤ B) :
    (cappedSucc B)^[k] 0 = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k ≤ B := by omega
      rw [Function.iterate_succ_apply', ih hk']
      simp [cappedSucc, show k < B by omega]

/-- With the non-strict bound `orbit ≤ 2^L`, the first `2^L+1` values can all
be distinct.  Thus the strict bound `orbit < 2^L` is essential when only
`2^L+1` iterates are mapped into `Fin (2^L)`. -/
theorem weak_power_bound_has_no_forced_prefix_repeat (L : ℕ) :
    (∀ k : ℕ, (cappedSucc (2 ^ L))^[k] 0 ≤ 2 ^ L) ∧
      (∀ i j : ℕ, i < 2 ^ L + 1 → j < 2 ^ L + 1 →
        (cappedSucc (2 ^ L))^[i] 0 = (cappedSucc (2 ^ L))^[j] 0 → i = j) := by
  constructor
  · exact cappedSucc_iterate_le (2 ^ L)
  · intro i j hi hj heq
    have hi' : i ≤ 2 ^ L := by omega
    have hj' : j ≤ 2 ^ L := by omega
    rw [cappedSucc_iterate_of_le hi', cappedSucc_iterate_of_le hj'] at heq
    exact heq

/-! ## Zero must be excluded from strong cycle quantifiers -/

/-- Zero is a positive-period point of the actual accelerated map. -/
theorem accelerated_zero_has_positive_period :
    ∃ p : ℕ, 0 < p ∧ acceleratedStep^[p] 0 = 0 := by
  exact ⟨1, by norm_num, by decide⟩

/-- Cycle exclusion over all naturals, without a positivity restriction. -/
def AllPeriodicPointsTrivial (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- The unrestricted cycle-exclusion strengthening is false at zero. -/
theorem all_natural_cycle_exclusion_is_false :
    ¬ AllPeriodicPointsTrivial acceleratedStep := by
  intro h
  rcases h 0 accelerated_zero_has_positive_period with h0 | h0 <;> norm_num at h0

/-! ## Affine membership alone supplies no height rank -/

/-- Membership in the scalar affine cycle equation `Λ*n = C`. -/
def AffineMembership (k S C n : ℕ) : Prop :=
  ((2 : ℤ) ^ k - 3 ^ S) * (n : ℤ) = (C : ℤ)

/-- Positive scalar affine data, including both positivity side conditions. -/
def PositiveAffineMembership (k S C n : ℕ) : Prop :=
  0 < n ∧ 0 < S ∧ 0 < (2 : ℤ) ^ k - 3 ^ S ∧ AffineMembership k S C n

/-- For fixed `k = 2`, `S = 1`, every natural height occurs when the correction
is unconstrained: take `Λ = 1` and `C = n`.  This is a countermodel to deriving
a rank from scalar affine/divisibility data alone, not an actual Collatz cycle.
-/
theorem affine_membership_has_arbitrary_height (L : ℕ) :
    ∃ n C : ℕ, PositiveAffineMembership 2 1 C n ∧ 2 ^ L ≤ n := by
  refine ⟨2 ^ L, 2 ^ L, ⟨by positivity, by norm_num, by norm_num, ?_⟩, le_rfl⟩
  norm_num [AffineMembership]

/-- Consequently there is no bound `n < 2^L` depending only on `(k,S)` for
unconstrained positive scalar affine membership. -/
theorem no_uniform_rank_from_affine_membership :
    ¬ ∃ L : ℕ, ∀ n C : ℕ, PositiveAffineMembership 2 1 C n → n < 2 ^ L := by
  rintro ⟨L, hL⟩
  obtain ⟨n, C, hmem, hn⟩ := affine_membership_has_arbitrary_height L
  exact (not_lt_of_ge hn) (hL n C hmem)

/-! ## Legacy binary carry does not generically supply accelerated rigidity -/

/-- Positive-cycle exclusion for a deterministic natural map. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, (0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x) → x = 1 ∨ x = 2

/-- The two informational components in a legacy-carry-shaped hypothesis.
`binaryHigh` is an ordinary-binary predicate, not accelerated parity. -/
def LegacyCarryShape (binaryHigh : ℕ → Prop) (T : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, 0 < n → ¬ binaryHigh n) ∧ OnlyTrivialPositiveCycles T

/-- Number of odd accelerated-orbit values in the first `N` places. -/
def oddCount (T : ℕ → ℕ) (n N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if (T^[k] n) % 2 = 1 then 1 else 0

/-- The finite accelerated-parity Cesàro mean. -/
noncomputable def cesaroMean (T : ℕ → ℕ) (n N : ℕ) : ℝ :=
  (oddCount T n N : ℝ) / (N : ℝ)

/-- The critical logarithmic threshold. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

theorem thetaCrit_pos : 0 < thetaCrit := by
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- Ordinary binary streams, distinct from accelerated-orbit parity. -/
abbrev BinaryProgram := ℕ → Bool

def binaryProgram (n : ℕ) : BinaryProgram := fun k => n.testBit k

def BinaryFinitary (ω : BinaryProgram) : Prop :=
  ∃ L : ℕ, ∀ k : ℕ, L ≤ k → ω k = false

def binaryTrueCount (ω : BinaryProgram) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if ω k = true then 1 else 0

noncomputable def binaryFrequency (ω : BinaryProgram) (N : ℕ) : ℝ :=
  (binaryTrueCount ω N : ℝ) / (N : ℝ)

/-- The legacy high-tail predicate on a natural ordinary-binary image. -/
def HighBinaryFrequency (n : ℕ) : Prop :=
  thetaCrit ≤ liminf (binaryFrequency (binaryProgram n)) atTop

theorem binaryProgram_finitary (n : ℕ) : BinaryFinitary (binaryProgram n) := by
  refine ⟨Nat.size n, fun k hk => ?_⟩
  apply Nat.testBit_eq_false_of_lt
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by omega) hk)

theorem binaryTrueCount_eq_of_tail_false {ω : BinaryProgram} {L M : ℕ}
    (hLM : L ≤ M) (hbound : ∀ k : ℕ, L ≤ k → ω k = false) :
    binaryTrueCount ω M = binaryTrueCount ω L := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr hLM)
  intro k _hkM hkL
  have hLk : L ≤ k := Nat.le_of_not_gt (by simpa using hkL)
  rw [hbound k hLk]
  simp

theorem binaryTrueCount_eventually_constant {ω : BinaryProgram}
    (hω : BinaryFinitary ω) :
    ∃ C : ℕ, (fun M : ℕ => binaryTrueCount ω M) =ᶠ[atTop] fun _ => C := by
  obtain ⟨L, hL⟩ := hω
  refine ⟨binaryTrueCount ω L, ?_⟩
  filter_upwards [eventually_ge_atTop L] with M hM
  exact binaryTrueCount_eq_of_tail_false hM hL

theorem binaryFrequency_eventually_eq {ω : BinaryProgram} (hω : BinaryFinitary ω) :
    ∃ C : ℝ, (fun N : ℕ => C / (N : ℝ)) =ᶠ[atTop] binaryFrequency ω := by
  obtain ⟨C, hC⟩ := binaryTrueCount_eventually_constant hω
  refine ⟨(C : ℝ), ?_⟩
  filter_upwards [hC] with M hM
  rw [binaryFrequency, hM]

/-- Every finitary ordinary-binary frequency tends to zero. -/
theorem tendsto_binaryFrequency_of_finitary {ω : BinaryProgram}
    (hω : BinaryFinitary ω) : Tendsto (binaryFrequency ω) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := binaryFrequency_eventually_eq hω
  exact (tendsto_const_div_atTop_nhds_zero_nat C).congr' hC

/-- In particular every natural image has zero ordinary-binary liminf and is
not high-frequency at the strictly positive critical threshold. -/
theorem not_highBinaryFrequency (n : ℕ) : ¬ HighBinaryFrequency n := by
  rw [HighBinaryFrequency, (tendsto_binaryFrequency_of_finitary
    (binaryProgram_finitary n)).liminf_eq]
  exact not_le_of_gt thetaCrit_pos

/-- Natural-image form of the legacy carry information for a dynamics `T`. -/
def LegacyNaturalCarry (T : ℕ → ℕ) : Prop :=
  LegacyCarryShape HighBinaryFrequency T

/-- The Level 3/4 low upper-frequency predicate. -/
def HasOddFrequencyLimSupBelow (T : ℕ → ℕ) (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean T n N) atTop < θ

/-- Finite-prefix rigidity for a deterministic map. -/
def AcceleratedRigidity (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow T n thetaCrit

/-- A strictly increasing map all of whose positive iterates preserve oddness. -/
def oddStep (n : ℕ) : ℕ := 2 * n + 1

theorem le_iterate_of_lt_step {T : ℕ → ℕ} (hT : ∀ n, n < T n) (n k : ℕ) :
    n + k ≤ T^[k] n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hnext := hT (T^[k] n)
      omega

theorem no_positive_period_of_lt_step {T : ℕ → ℕ} (hT : ∀ n, n < T n)
    {n p : ℕ} (hp : 0 < p) (hper : T^[p] n = n) : False := by
  have hle := le_iterate_of_lt_step hT n p
  rw [hper] at hle
  omega

/-- The countermodel has no positive periodic point at all. -/
theorem oddStep_onlyTrivialPositiveCycles : OnlyTrivialPositiveCycles oddStep := by
  intro x hx
  obtain ⟨_hxpos, p, hp, hper⟩ := hx
  exact (no_positive_period_of_lt_step (fun n => by unfold oddStep; omega) hp hper).elim

/-- Actual natural-image legacy binary information and cycle exclusion both
hold for this model.  The first conjunct is the proved zero-frequency fact;
the second is vacuous because the dynamics is strictly increasing. -/
theorem oddStep_legacyNaturalCarry : LegacyNaturalCarry oddStep := by
  exact ⟨fun n _ => not_highBinaryFrequency n, oddStep_onlyTrivialPositiveCycles⟩

theorem oddStep_preserves_odd {n : ℕ} (hn : n % 2 = 1) : oddStep n % 2 = 1 := by
  unfold oddStep
  omega

theorem oddStep_iterate_odd {n : ℕ} (hn : n % 2 = 1) (k : ℕ) :
    (oddStep^[k] n) % 2 = 1 := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact oddStep_preserves_odd ih

theorem oddStep_oddCount {n : ℕ} (hn : n % 2 = 1) (N : ℕ) :
    oddCount oddStep n N = N := by
  unfold oddCount
  simp [oddStep_iterate_odd hn]

theorem oddStep_cesaroMean {n N : ℕ} (hn : n % 2 = 1) (hN : 0 < N) :
    cesaroMean oddStep n N = 1 := by
  unfold cesaroMean
  rw [oddStep_oddCount hn]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  exact div_self hN0

theorem oddStep_cesaroMean_tendsto {n : ℕ} (hn : n % 2 = 1) :
    Tendsto (fun N => cesaroMean oddStep n N) atTop (nhds 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (oddStep_cesaroMean hn hN).symm

/-- Every initially odd `oddStep` orbit has upper odd frequency exactly one. -/
theorem oddStep_limsup {n : ℕ} (hn : n % 2 = 1) :
    limsup (fun N => cesaroMean oddStep n N) atTop = 1 :=
  (oddStep_cesaroMean_tendsto hn).limsup_eq

theorem thetaCrit_lt_one : thetaCrit < 1 := by
  rw [thetaCrit, div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Hence this legacy-carry-shaped model does not satisfy accelerated rigidity. -/
theorem oddStep_not_acceleratedRigidity : ¬ AcceleratedRigidity oddStep := by
  intro hR
  have h := hR 3 (by norm_num)
  rw [HasOddFrequencyLimSupBelow, oddStep_limsup (by norm_num : 3 % 2 = 1)] at h
  linarith [thetaCrit_lt_one]

/-- The exact non-reduction on natural binary images: zero ordinary-binary
frequency and vacuous positive-cycle exclusion coexist with upper accelerated
frequency one, hence without finite-prefix rigidity. -/
theorem legacy_natural_carry_does_not_imply_accelerated_rigidity :
    LegacyNaturalCarry oddStep ∧ ¬ AcceleratedRigidity oddStep :=
  ⟨oddStep_legacyNaturalCarry, oddStep_not_acceleratedRigidity⟩

/-- Corrected interface: accelerated rigidity must be inserted explicitly into
a refined carry package; it is not recovered from the legacy conjuncts. -/
def RefinedNaturalCarry (T : ℕ → ℕ) : Prop :=
  LegacyNaturalCarry T ∧ AcceleratedRigidity T

theorem rigidity_of_refinedNaturalCarry {T : ℕ → ℕ}
    (h : RefinedNaturalCarry T) : AcceleratedRigidity T := h.2
end CollatzFrontierAudit

namespace CollatzFrontierReduction

/-- Binary length used throughout the frontier architecture. -/
abbrev bitLength (n : ℕ) : ℕ := Nat.size n

/- The common accelerated map and orbit are defined in the Level 6 component
and are definitionally equal to every other component copy. -/

/-- Ordinary boundedness of one orbit. -/
abbrev OrbitBounded (n : ℕ) : Prop := CollatzLevel5Bounded.OrbitBounded n

/-- Uniform strict power-of-two bound. -/
abbrev PowerBounded (n : ℕ) : Prop := CollatzLevel5Bounded.PowerBounded n

/-- Uniform bound on the binary length. -/
abbrev SizeBounded (n : ℕ) : Prop := CollatzLevel5Bounded.SizeBounded n

/-- Uniform finite support of the ordinary binary expansion. -/
abbrev FiniteBitSupport (n : ℕ) : Prop := CollatzLevel5Bounded.FiniteBitSupport n

/-- The component definitions of the accelerated map agree definitionally. -/
theorem acceleratedStep_eq_bitLength_component (n : ℕ) :
    acceleratedStep n = CollatzLevel5BitLength.acceleratedStep n := rfl

/-- [P] Exact even-step bit-length decrease. -/
theorem bitLength_acceleratedStep_of_even {n : ℕ} (hn : n % 2 = 0) :
    bitLength (acceleratedStep n) = bitLength n - 1 :=
  CollatzLevel5BitLength.size_acceleratedStep_of_even hn

/-- [P] An odd step has only the outcomes `L` and `L + 1`. -/
theorem bitLength_acceleratedStep_eq_or_eq_add_one_of_odd_pos {n : ℕ}
    (hn : 0 < n) (hodd : n % 2 = 1) :
    bitLength (acceleratedStep n) = bitLength n ∨
      bitLength (acceleratedStep n) = bitLength n + 1 :=
  CollatzLevel5BitLength.size_acceleratedStep_eq_or_eq_add_one_of_odd_pos hn hodd

/-- [P] Exact overflow condition for the odd step. -/
theorem bitLength_acceleratedStep_eq_add_one_iff_of_odd_pos {n : ℕ}
    (hn : 0 < n) (hodd : n % 2 = 1) :
    bitLength (acceleratedStep n) = bitLength n + 1 ↔
      2 ^ (bitLength n + 1) ≤ 3 * n + 1 :=
  CollatzLevel5BitLength.size_acceleratedStep_eq_add_one_iff_of_odd_pos hn hodd

/-- [P] Exact non-overflow condition for the odd step. -/
theorem bitLength_acceleratedStep_eq_iff_of_odd_pos {n : ℕ}
    (hn : 0 < n) (hodd : n % 2 = 1) :
    bitLength (acceleratedStep n) = bitLength n ↔
      3 * n + 1 < 2 ^ (bitLength n + 1) :=
  CollatzLevel5BitLength.size_acceleratedStep_eq_iff_of_odd_pos hn hodd

/-- [P] The four bounded-orbit interfaces are equivalent. -/
theorem orbitBounded_iff_powerBounded (n : ℕ) :
    OrbitBounded n ↔ PowerBounded n :=
  CollatzLevel5Bounded.orbitBounded_iff_powerBounded n

theorem orbitBounded_iff_sizeBounded (n : ℕ) :
    OrbitBounded n ↔ SizeBounded n :=
  CollatzLevel5Bounded.orbitBounded_iff_sizeBounded n

theorem orbitBounded_iff_finiteBitSupport (n : ℕ) :
    OrbitBounded n ↔ FiniteBitSupport n :=
  CollatzLevel5Bounded.orbitBounded_iff_finiteBitSupport n

/-- [P] A power bound gives a positive-period point before time `2^L`. -/
theorem exists_positive_period_of_powerBounded {n L : ℕ}
    (h : ∀ m : ℕ, acceleratedOrbit n m < 2 ^ L) :
    ∃ i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i :=
  CollatzLevel5Bounded.exists_positive_period_of_powerBounded h

/-- [P] Packaged constructive finitary pigeonhole. -/
theorem exists_positive_period_of_orbitBounded {n : ℕ} (hn : OrbitBounded n) :
    ∃ L i p : ℕ, 0 < p ∧ i + p ≤ 2 ^ L ∧
      acceleratedOrbit (acceleratedOrbit n i) p = acceleratedOrbit n i :=
  CollatzLevel5Bounded.exists_positive_period_of_orbitBounded hn

/-- Coherent 2-adic integers, reused for the Level 4 stabilization interface. -/
abbrev Coherent2AdicInt := CollatzLevel5Coherent.Coherent2AdicInt

/-- Diagonal natural image in the coherent inverse limit. -/
abbrev natTo2Adic (n : ℕ) : Coherent2AdicInt := CollatzLevel5Coherent.natTo2Adic n

/-- Level-4 stabilization of least nonnegative representatives. -/
abbrev StabilizesFrom (z : Coherent2AdicInt) (L : ℕ) : Prop :=
  CollatzLevel5Coherent.StabilizesFrom z L

/-- Uniform coherent stabilization along an orbit. -/
abbrev OrbitHighBitStabilization (n : ℕ) : Prop :=
  CollatzLevel5Coherent.OrbitHighBitStabilization n

/-- [P] Diagonal stabilization from `L` is exactly the bound `x < 2^L`. -/
theorem stabilizesFrom_natTo2Adic_iff_lt_twoPow (x L : ℕ) :
    StabilizesFrom (natTo2Adic x) L ↔ x < 2 ^ L :=
  CollatzLevel5Coherent.stabilizesFrom_natTo2Adic_iff_lt_twoPow x L

/-- [P] Boundedness is exactly uniform coherent high-bit stabilization. -/
theorem orbitBounded_iff_orbitHighBitStabilization (n : ℕ) :
    OrbitBounded n ↔ OrbitHighBitStabilization n :=
  CollatzLevel5Coherent.orbitBounded_iff_orbitHighBitStabilization n

/-- [P] Every diagonal natural is finitary; no uniform effective rank follows
from stabilization alone. -/
theorem isFinitaryProgram_natTo2Adic (x : ℕ) :
    CollatzLevel5Coherent.IsFinitaryProgram (natTo2Adic x) :=
  CollatzLevel5Coherent.isFinitaryProgram_natTo2Adic x

/-- The bounded-orbit notion agrees with the generic Level 6 interface. -/
theorem orbitBounded_iff_boundedOrbit (n : ℕ) :
    OrbitBounded n ↔ BoundedOrbit acceleratedStep n := Iff.rfl

/-- [H] Periodic part of the finitary carry obstruction. -/
abbrev PeriodicFinitaryObstruction (T : ℕ → ℕ) : Prop :=
  CollatzLevel5Periodic.FinitaryNaturalCycleExclusion T

/-- [P] Periodic finitary obstruction is exactly positive cycle exclusion. -/
theorem periodicFinitaryObstruction_iff_onlyTrivialPositiveCycles (T : ℕ → ℕ) :
    PeriodicFinitaryObstruction T ↔ OnlyTrivialPositiveCycles T :=
  CollatzLevel5Periodic.finitaryNaturalCycleExclusion_iff_onlyTrivialPositiveCycles T

/-- [H] Aperiodic high-tail obstruction in the accelerated `limsup` sense.
This is an explicit new interface, not the old ordinary-binary carry fact. -/
abbrev AperiodicHighTailObstruction : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- [P] Exact decomposition into periodic and aperiodic frontier inputs. -/
theorem refinedCarry_iff_periodic_and_aperiodic :
    RefinedFinitaryCarryObstruction ↔
      PeriodicFinitaryObstruction acceleratedStep ∧ AperiodicHighTailObstruction := by
  constructor
  · intro h
    exact ⟨(periodicFinitaryObstruction_iff_onlyTrivialPositiveCycles
      acceleratedStep).mpr h.onlyTrivialCycles, h.below_threshold⟩
  · rintro ⟨hp, ha⟩
    exact { below_threshold := ha, onlyTrivialCycles :=
      (periodicFinitaryObstruction_iff_onlyTrivialPositiveCycles acceleratedStep).mp hp }

/-- [H] The penultimate package: Baker/cycle exclusion, finite-prefix rigidity
and the separate carry-to-descent Lyapunov bridge. Every field remains open. -/
abbrev Level6_PenultimateCarryAndBakerBridge : Prop := Level6

/-- The final positive Collatz statement. It is not asserted without Level 6. -/
abbrev Level7_CompleteCollatzConjecture : Prop := Level7

end CollatzFrontierReduction
