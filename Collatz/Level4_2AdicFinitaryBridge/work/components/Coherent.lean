import Collatz.Level1_TerrasDensity.Standalone.CollatzDeltaErgodic

/-!
# Coherent 2-adic integers and finitary natural points

This component uses the inverse system whose level `k` is `ZMod (2 ^ k)`.
Coherence is required for every pair `k ≤ l`, rather than only for adjacent
levels.  The level-zero ring is the subsingleton ring `ZMod 1`; none of the
injectivity arguments uses that level.
-/

namespace CollatzFinitaryBridge

set_option warningAsError true

/-- A point of the inverse limit of the rings `ZMod (2 ^ k)`, presented as a
coherent sequence.  The divisibility proof is determined by `k ≤ l`. -/
structure Coherent2AdicInt where
  residue : (k : ℕ) → ZMod (2 ^ k)
  coherent : ∀ {k l : ℕ}, (h : k ≤ l) →
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ k)) (residue l) = residue k

namespace Coherent2AdicInt

/-- Extensionality for coherent 2-adic integers. -/
@[ext] theorem ext {z w : Coherent2AdicInt}
    (h : ∀ k, z.residue k = w.residue k) : z = w := by
  cases z with
  | mk zr zc =>
      cases w with
      | mk wr wc =>
          have hr : zr = wr := funext h
          subst hr
          rfl

/-- The zeroth residue carries no information. -/
theorem residue_zero_eq_zero (z : Coherent2AdicInt) : z.residue 0 = 0 := by
  have : Subsingleton (ZMod (2 ^ 0)) := by
    rw [pow_zero]
    infer_instance
  exact Subsingleton.elim _ _

/-- Projecting a representative to a lower level is casting its least
nonnegative representative. -/
theorem castHom_val (z : Coherent2AdicInt) {k l : ℕ} (h : k ≤ l) :
    ((z.residue l).val : ZMod (2 ^ k)) = z.residue k := by
  have hc := z.coherent h
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hc
  exact hc

/-- Coherence expressed as a congruence of least nonnegative representatives. -/
theorem val_modEq (z : Coherent2AdicInt) {k l : ℕ} (h : k ≤ l) :
    (z.residue l).val ≡ (z.residue k).val [MOD 2 ^ k] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  exact z.castHom_val h

end Coherent2AdicInt

/-- The canonical diagonal image of a natural number. -/
def natTo2Adic (n : ℕ) : Coherent2AdicInt where
  residue _ := n
  coherent h := by
    exact map_natCast (ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ _))) n

@[simp] theorem natTo2Adic_residue (n k : ℕ) :
    (natTo2Adic n).residue k = (n : ZMod (2 ^ k)) := rfl

/-- The diagonal embedding of natural numbers is injective.  The modulus is
chosen strictly larger than both candidate numbers; in particular `k ≠ 0`. -/
theorem natTo2Adic_injective : Function.Injective natTo2Adic := by
  intro m n h
  let k := m + n + 1
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hm : m < 2 ^ k := by dsimp [k] at hk ⊢; omega
  have hn : n < 2 ^ k := by dsimp [k] at hk ⊢; omega
  have hv := congrArg (fun z : Coherent2AdicInt => (z.residue k).val) h
  change (m : ZMod (2 ^ k)).val = (n : ZMod (2 ^ k)).val at hv
  rwa [ZMod.val_natCast_of_lt hm, ZMod.val_natCast_of_lt hn] at hv

@[simp] theorem natTo2Adic_inj {m n : ℕ} : natTo2Adic m = natTo2Adic n ↔ m = n :=
  natTo2Adic_injective.eq_iff

/-- Natural points are exactly the points whose residues are eventually the
cast of one fixed natural number. -/
def IsFinitary (z : Coherent2AdicInt) : Prop := ∃ n : ℕ, z = natTo2Adic n

/-- Eventual equality to a natural residue, with an explicit threshold. -/
def HasNaturalResidueTail (z : Coherent2AdicInt) : Prop :=
  ∃ n L : ℕ, ∀ k : ℕ, L ≤ k → z.residue k = (n : ZMod (2 ^ k))

/-- A natural point can be recovered from any natural-residue tail.  Given an
arbitrary level `k`, coherence projects a witness at `max k L` down to `k`.
Thus comparison at one fixed level is not being mistaken for this theorem. -/
theorem isFinitary_iff_hasNaturalResidueTail (z : Coherent2AdicInt) :
    IsFinitary z ↔ HasNaturalResidueTail z := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, 0, fun k _ => rfl⟩
  · rintro ⟨n, L, htail⟩
    refine ⟨n, Coherent2AdicInt.ext fun k => ?_⟩
    let l := max k L
    have hkl : k ≤ l := le_max_left _ _
    have hLl : L ≤ l := le_max_right _ _
    have hc := z.coherent hkl
    rw [htail l hLl] at hc
    have hn : ((n : ZMod (2 ^ l)).cast : ZMod (2 ^ k)) = n :=
      ZMod.cast_natCast (pow_dvd_pow 2 hkl) n
    rw [ZMod.castHom_apply, hn] at hc
    exact hc.symm

/-- A convenient form of the tail characterization. -/
theorem eq_natTo2Adic_of_residue_tail {z : Coherent2AdicInt} {n L : ℕ}
    (h : ∀ k : ℕ, L ≤ k → z.residue k = (n : ZMod (2 ^ k))) :
    z = natTo2Adic n := by
  apply Coherent2AdicInt.ext
  intro k
  let l := max k L
  have hkl : k ≤ l := le_max_left _ _
  have hLl : L ≤ l := le_max_right _ _
  have hc := z.coherent hkl
  rw [h l hLl] at hc
  have hn : ((n : ZMod (2 ^ l)).cast : ZMod (2 ^ k)) = n :=
    ZMod.cast_natCast (pow_dvd_pow 2 hkl) n
  rw [ZMod.castHom_apply, hn] at hc
  exact hc.symm


/-- Halving respects the projected congruence when both representatives are
even.  The modulus drops from `2 ^ (k + 1)` to `2 ^ k`. -/
theorem natCast_div_two_eq_of_modEq {a b k : ℕ}
    (h : a ≡ b [MOD 2 ^ (k + 1)]) (ha : 2 ∣ a) (hb : 2 ∣ b) :
    ((a / 2 : ℕ) : ZMod (2 ^ k)) = ((b / 2 : ℕ) : ZMod (2 ^ k)) := by
  rw [ZMod.natCast_eq_natCast_iff]
  apply Nat.ModEq.mul_left_cancel' (c := 2) (by norm_num)
  rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
  simpa [pow_succ, Nat.mul_comm] using h

/-- The residue at level `k` of the accelerated 2-adic step.  One extra binary
digit makes both divisions by two well-defined modulo `2 ^ k`. -/
def twoAdicStepResidue (z : Coherent2AdicInt) (k : ℕ) : ZMod (2 ^ k) :=
  if z.residue 1 = 0 then
    ((z.residue (k + 1)).val / 2 : ℕ)
  else
    (((3 * (z.residue (k + 1)).val + 1) / 2 : ℕ) : ZMod (2 ^ k))

namespace Coherent2AdicInt

/-- In the even branch, every positive-level representative is even. -/
theorem two_dvd_val_of_residue_one_eq_zero (z : Coherent2AdicInt)
    (hp : z.residue 1 = 0) (k : ℕ) : 2 ∣ (z.residue (k + 1)).val := by
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  have hc : ((z.residue (k + 1)).val : ZMod 2) = z.residue 1 := by
    simpa using z.castHom_val (show 1 ≤ k + 1 by omega)
  exact hc.trans hp

/-- In the odd branch, `3z+1` is even at every positive level. -/
theorem two_dvd_three_mul_val_add_one_of_residue_one_ne_zero
    (z : Coherent2AdicInt) (hp : z.residue 1 ≠ 0) (k : ℕ) :
    2 ∣ 3 * (z.residue (k + 1)).val + 1 := by
  have hc : ((z.residue (k + 1)).val : ZMod 2) = z.residue 1 := by
    simpa using z.castHom_val (show 1 ≤ k + 1 by omega)
  have hn : ¬ 2 ∣ (z.residue (k + 1)).val := by
    intro hd
    have hz : ((z.residue (k + 1)).val : ZMod 2) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 2).mpr hd
    apply hp
    rw [← hc, hz]
  have hm : (z.residue (k + 1)).val % 2 = 1 := by omega
  omega

end Coherent2AdicInt

/-- The accelerated Collatz step on the coherent inverse limit.  Its defining
parity is the residue modulo two, and its coherence proof uses all pairwise
projections. -/
def twoAdicStep (z : Coherent2AdicInt) : Coherent2AdicInt where
  residue := twoAdicStepResidue z
  coherent := by
    intro k l hkl
    have hxy := z.val_modEq (Nat.add_le_add_right hkl 1)
    by_cases hp : z.residue 1 = 0
    · simp only [twoAdicStepResidue, hp, ↓reduceIte, map_natCast]
      exact natCast_div_two_eq_of_modEq hxy
        (z.two_dvd_val_of_residue_one_eq_zero hp l)
        (z.two_dvd_val_of_residue_one_eq_zero hp k)
    · simp only [twoAdicStepResidue, hp, ↓reduceIte, map_natCast]
      apply natCast_div_two_eq_of_modEq ((hxy.mul_left 3).add_right 1)
      · exact z.two_dvd_three_mul_val_add_one_of_residue_one_ne_zero hp l
      · exact z.two_dvd_three_mul_val_add_one_of_residue_one_ne_zero hp k

@[simp] theorem twoAdicStep_residue (z : Coherent2AdicInt) (k : ℕ) :
    (twoAdicStep z).residue k = twoAdicStepResidue z k := rfl

open CollatzDeltaErgodic

/-- On diagonal natural points, the coherent step is exactly the Terras
accelerated step from Level 1. -/
theorem twoAdicStep_natTo2Adic (n : ℕ) :
    twoAdicStep (natTo2Adic n) = natTo2Adic (acceleratedStep n) := by
  apply Coherent2AdicInt.ext
  intro k
  change twoAdicStepResidue (natTo2Adic n) k =
    (acceleratedStep n : ZMod (2 ^ k))
  have hpar : (n % 2 ^ (k + 1)) % 2 = n % 2 :=
    (Nat.mod_modEq n (2 ^ (k + 1))).of_dvd
      (dvd_pow_self 2 (Nat.succ_ne_zero k))
  by_cases hn : n % 2 = 0
  · have hp : (natTo2Adic n).residue 1 = 0 := by
      change (n : ZMod 2) = 0
      exact (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_iff_mod_eq_zero.mpr hn)
    unfold twoAdicStepResidue
    rw [if_pos hp]
    simp only [natTo2Adic_residue, ZMod.val_natCast, acceleratedStep_of_even hn]
    exact natCast_div_two_eq_of_modEq (Nat.mod_modEq n (2 ^ (k + 1)))
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (Nat.dvd_iff_mod_eq_zero.mpr hn)
  · have hn1 : n % 2 = 1 := by omega
    have hp : (natTo2Adic n).residue 1 ≠ 0 := by
      change (n : ZMod 2) ≠ 0
      intro hzero
      have hd := (ZMod.natCast_eq_zero_iff n 2).mp hzero
      have hm := Nat.dvd_iff_mod_eq_zero.mp hd
      omega
    unfold twoAdicStepResidue
    rw [if_neg hp]
    simp only [natTo2Adic_residue, ZMod.val_natCast, acceleratedStep_of_odd hn1]
    exact natCast_div_two_eq_of_modEq
      (((Nat.mod_modEq n (2 ^ (k + 1))).mul_left 3).add_right 1)
      (by omega) (by omega)

/-- Iteration of the coherent accelerated step. -/
def twoAdicOrbit (z : Coherent2AdicInt) (k : ℕ) : Coherent2AdicInt :=
  twoAdicStep^[k] z

@[simp] theorem twoAdicOrbit_zero (z : Coherent2AdicInt) : twoAdicOrbit z 0 = z := rfl

theorem twoAdicOrbit_succ (z : Coherent2AdicInt) (k : ℕ) :
    twoAdicOrbit z (k + 1) = twoAdicStep (twoAdicOrbit z k) := by
  exact Function.iterate_succ_apply' twoAdicStep k z

/-- Coherent orbit dynamics restrict to the Level 1 accelerated orbit. -/
theorem twoAdicOrbit_natTo2Adic (n k : ℕ) :
    twoAdicOrbit (natTo2Adic n) k = natTo2Adic (acceleratedOrbit n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [twoAdicOrbit_succ, ih, twoAdicStep_natTo2Adic, acceleratedOrbit_succ]

/-- The coherent step preserves natural-image (finitary) points. -/
theorem IsFinitary.twoAdicStep {z : Coherent2AdicInt} (hz : IsFinitary z) :
    IsFinitary (twoAdicStep z) := by
  rcases hz with ⟨n, rfl⟩
  exact ⟨acceleratedStep n, by rw [twoAdicStep_natTo2Adic]⟩

/-- Every finite coherent iterate of a finitary point is finitary. -/
theorem IsFinitary.twoAdicOrbit {z : Coherent2AdicInt} (hz : IsFinitary z) (k : ℕ) :
    IsFinitary (twoAdicOrbit z k) := by
  rcases hz with ⟨n, rfl⟩
  exact ⟨acceleratedOrbit n k, by rw [twoAdicOrbit_natTo2Adic]⟩


/-- The least nonnegative representatives are uniformly bounded. -/
def HasBoundedResidues (z : Coherent2AdicInt) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, (z.residue k).val ≤ B

/-- Bounded least nonnegative representatives characterize the natural image.
For the reverse direction, choose a level `L` with `B < 2 ^ L`.  Coherence
forces every later representative to project to the one at `L`; since it is
already below `2 ^ L`, the two representatives coincide. -/
theorem isFinitary_iff_hasBoundedResidues (z : Coherent2AdicInt) :
    IsFinitary z ↔ HasBoundedResidues z := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n, fun k => ?_⟩
    rw [natTo2Adic_residue, ZMod.val_natCast]
    exact Nat.mod_le _ _
  · rintro ⟨B, hB⟩
    let L := B + 1
    have hL : L < 2 ^ L := Nat.lt_two_pow_self
    have hBL : B < 2 ^ L := by dsimp [L] at hL ⊢; omega
    apply (isFinitary_iff_hasNaturalResidueTail z).mpr
    refine ⟨(z.residue L).val, L, fun k hLk => ?_⟩
    have hc := congrArg ZMod.val (z.castHom_val hLk)
    have hk : (z.residue k).val < 2 ^ L := (hB k).trans_lt hBL
    rw [ZMod.val_natCast_of_lt hk] at hc
    rw [← ZMod.natCast_zmod_val (z.residue k), hc]

/-- The diagonal 2-adic integer `-1`. -/
def negOneTo2Adic : Coherent2AdicInt where
  residue _ := -1
  coherent _ := by simp only [map_neg, map_one]

/-- At the positive level `k = 1`, `-1` agrees with the natural number `1`. -/
theorem negOneTo2Adic_residue_one :
    negOneTo2Adic.residue 1 = (natTo2Adic 1).residue 1 := by
  change (-1 : ZMod 2) = (1 : ZMod 2)
  decide

/-- The coherent point `-1` is not in the natural image: at a modulus larger
than `n + 1`, its least representative is `2 ^ k - 1`, not `n`. -/
theorem negOneTo2Adic_not_isFinitary : ¬ IsFinitary negOneTo2Adic := by
  rintro ⟨n, h⟩
  let k := n + 2
  have hk : k < 2 ^ k := Nat.lt_two_pow_self
  have hn : n < 2 ^ k := by dsimp [k] at hk ⊢; omega
  have hmod : 2 ^ k = (2 ^ k - 1) + 1 := by
    have hp := Nat.two_pow_pos k
    omega
  have hv := congrArg (fun z : Coherent2AdicInt => (z.residue k).val) h
  change (-1 : ZMod (2 ^ k)).val = (n : ZMod (2 ^ k)).val at hv
  rw [ZMod.val_natCast_of_lt hn, hmod, ZMod.val_neg_one] at hv
  dsimp [k] at hv hk
  omega

/-- Agreement with a natural residue at one positive level does not imply
finitariness.  This is the sharp obstruction to dropping the tail (or bounded
representative) hypothesis from the characterization above. -/
theorem not_isFinitary_of_residue_one_agreement :
    ¬ (∀ z : Coherent2AdicInt, ∀ n : ℕ,
      z.residue 1 = (natTo2Adic n).residue 1 → IsFinitary z) := by
  intro h
  exact negOneTo2Adic_not_isFinitary
    (h negOneTo2Adic 1 negOneTo2Adic_residue_one)

end CollatzFinitaryBridge

#print axioms CollatzFinitaryBridge.Coherent2AdicInt.ext
#print axioms CollatzFinitaryBridge.Coherent2AdicInt.residue_zero_eq_zero
#print axioms CollatzFinitaryBridge.Coherent2AdicInt.castHom_val
#print axioms CollatzFinitaryBridge.Coherent2AdicInt.val_modEq
#print axioms CollatzFinitaryBridge.natTo2Adic_injective
#print axioms CollatzFinitaryBridge.isFinitary_iff_hasNaturalResidueTail
#print axioms CollatzFinitaryBridge.eq_natTo2Adic_of_residue_tail
#print axioms CollatzFinitaryBridge.natCast_div_two_eq_of_modEq
#print axioms CollatzFinitaryBridge.Coherent2AdicInt.two_dvd_val_of_residue_one_eq_zero
#print axioms CollatzFinitaryBridge.Coherent2AdicInt.two_dvd_three_mul_val_add_one_of_residue_one_ne_zero
#print axioms CollatzFinitaryBridge.twoAdicStep_natTo2Adic
#print axioms CollatzFinitaryBridge.twoAdicOrbit_natTo2Adic
#print axioms CollatzFinitaryBridge.IsFinitary.twoAdicStep
#print axioms CollatzFinitaryBridge.IsFinitary.twoAdicOrbit
#print axioms CollatzFinitaryBridge.isFinitary_iff_hasBoundedResidues
#print axioms CollatzFinitaryBridge.negOneTo2Adic_residue_one
#print axioms CollatzFinitaryBridge.negOneTo2Adic_not_isFinitary
#print axioms CollatzFinitaryBridge.not_isFinitary_of_residue_one_agreement
