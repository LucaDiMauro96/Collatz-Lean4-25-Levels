import BoundedBitSupport

/-!
# Coherent residue stabilization and bounded binary orbits

The stabilization predicate is the one used by Level 4. For a diagonal
natural point it is exactly a power-of-two height bound, hence it is also
exactly the finite binary-support window. No dynamical bound is asserted.
-/

namespace CollatzLevel5Coherent

set_option warningAsError true
set_option autoImplicit false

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

#print axioms CollatzLevel5Coherent.stabilizesFrom_natTo2Adic_iff_lt_twoPow
#print axioms CollatzLevel5Coherent.isFinitaryProgram_natTo2Adic
#print axioms CollatzLevel5Coherent.stabilizesFrom_natTo2Adic_iff_testBit_window
#print axioms CollatzLevel5Coherent.orbitBounded_iff_orbitHighBitStabilization
#print axioms CollatzLevel5Coherent.orbitHighBitStabilization_iff_finiteBitSupport

end CollatzLevel5Coherent
