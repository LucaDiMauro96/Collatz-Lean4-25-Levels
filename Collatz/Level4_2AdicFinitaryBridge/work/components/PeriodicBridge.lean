import Mathlib

/-!
# Periodic affine words and their coherent 2-adic residues

This file is an autonomous Level 4 component.  It proves the exact affine
cycle identity for a prescribed parity word, constructs its coherent residues
modulo every `2^L`, and characterizes the ordinary integers represented by
those residues.  The affine word map is deliberately not asserted to be the
Collatz map unless a separate parity-realization theorem is supplied.

No subtraction on natural numbers is used in the cycle equation.  The modulus
`2^0 = 1` is included in all coherence statements.
-/

set_option warningAsError true

namespace CollatzFinitaryBridge

open scoped BigOperators

/-- The coefficient occurring in a period-`k` word with `S` odd steps. -/
def periodicLambda (k S : ℕ) : ℤ := 2 ^ k - 3 ^ S

/-- The affine map prescribed by one bit; `true` selects the odd branch. -/
def affineStep (b : Bool) (z : ℚ) : ℚ :=
  if b then (3 * z + 1) / 2 else z / 2

/-- Run the affine branches prescribed by a finite word, from left to right. -/
def affineRun : (k : ℕ) → (Fin k → Bool) → ℚ → ℚ
  | 0, _, z => z
  | k + 1, w, z => affineStep (w (Fin.last k)) (affineRun k (Fin.init w) z)

/-- The number of odd entries of a finite word. -/
def wordOdds : (k : ℕ) → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, w => wordOdds k (Fin.init w) + if w (Fin.last k) then 1 else 0

/-- The additive correction of a finite word, with the same recurrence as in
Level 3: an odd bit at time `k` contributes `2^k` after multiplication by 3. -/
def wordCorrection : (k : ℕ) → (Fin k → Bool) → ℤ
  | 0, _ => 0
  | k + 1, w =>
      if w (Fin.last k) then 3 * wordCorrection k (Fin.init w) + 2 ^ k
      else wordCorrection k (Fin.init w)

@[simp] theorem affineRun_zero (w : Fin 0 → Bool) (z : ℚ) : affineRun 0 w z = z := rfl
@[simp] theorem wordOdds_zero (w : Fin 0 → Bool) : wordOdds 0 w = 0 := rfl
@[simp] theorem wordCorrection_zero (w : Fin 0 → Bool) : wordCorrection 0 w = 0 := rfl

/-- Exact affine evolution over a finite word. -/
theorem two_pow_mul_affineRun (k : ℕ) (w : Fin k → Bool) (z : ℚ) :
    (2 : ℚ) ^ k * affineRun k w z =
      3 ^ wordOdds k w * z + wordCorrection k w := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : w (Fin.last k) = true
      · have hprev := ih (Fin.init w)
        simp only [affineRun, wordOdds, wordCorrection, h, ↓reduceIte,
          Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
        calc
          (2 : ℚ) ^ (k + 1) *
                ((3 * affineRun k (Fin.init w) z + 1) / 2) =
              3 * (2 ^ k * affineRun k (Fin.init w) z) + 2 ^ k := by ring
          _ = 3 * (3 ^ wordOdds k (Fin.init w) * z +
                wordCorrection k (Fin.init w)) + 2 ^ k := by rw [hprev]
          _ = 3 ^ (wordOdds k (Fin.init w) + 1) * z +
                (3 * wordCorrection k (Fin.init w) + 2 ^ k) := by ring
      · have hb : w (Fin.last k) = false := Bool.eq_false_of_not_eq_true h
        have hprev := ih (Fin.init w)
        simp only [affineRun, wordOdds, wordCorrection, hb, Bool.false_eq_true,
          ↓reduceIte, add_zero]
        calc
          (2 : ℚ) ^ (k + 1) * (affineRun k (Fin.init w) z / 2) =
              2 ^ k * affineRun k (Fin.init w) z := by ring
          _ = 3 ^ wordOdds k (Fin.init w) * z + wordCorrection k (Fin.init w) := hprev

/-- The exact cycle equation, in integers, for an integer fixed point of the
prescribed affine word map. -/
theorem cycle_equation_of_affine_fixed {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (hz : affineRun k w (z : ℚ) = (z : ℚ)) :
    periodicLambda k (wordOdds k w) * z = wordCorrection k w := by
  have h := two_pow_mul_affineRun k w (z : ℚ)
  rw [hz] at h
  have hQ : (periodicLambda k (wordOdds k w) : ℚ) * (z : ℚ) =
      (wordCorrection k w : ℚ) := by
    unfold periodicLambda
    push_cast
    linear_combination h
  exact_mod_cast hQ

/-- Conversely, the cycle equation forces a fixed point.  This also covers
`k = 0`, where `periodicLambda 0 0 = 0` and the correction vanishes. -/
theorem affine_fixed_of_cycle_equation {k : ℕ} {w : Fin k → Bool} {z : ℤ}
    (hz : periodicLambda k (wordOdds k w) * z = wordCorrection k w) :
    affineRun k w (z : ℚ) = (z : ℚ) := by
  have h := two_pow_mul_affineRun k w (z : ℚ)
  have hzQ : (periodicLambda k (wordOdds k w) : ℚ) * (z : ℚ) =
      (wordCorrection k w : ℚ) := by exact_mod_cast hz
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h2
  rw [h]
  unfold periodicLambda at hzQ
  push_cast at hzQ
  linear_combination -hzQ

/-- Existence of an ordinary integer affine fixed point is exactly
divisibility of the correction by the cycle coefficient. -/
theorem exists_int_affine_fixed_iff_lambda_dvd_correction (k : ℕ) (w : Fin k → Bool) :
    (∃ z : ℤ, affineRun k w (z : ℚ) = (z : ℚ)) ↔
      periodicLambda k (wordOdds k w) ∣ wordCorrection k w := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, (cycle_equation_of_affine_fixed hz).symm⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, affine_fixed_of_cycle_equation hz.symm⟩

/-- For a positive period, the cycle coefficient is odd. -/
theorem odd_periodicLambda {k : ℕ} (hk : 0 < k) (S : ℕ) : Odd (periodicLambda k S) := by
  have h2 : Even ((2 : ℤ) ^ k) := Int.even_pow.mpr ⟨even_two, Nat.ne_of_gt hk⟩
  have h3 : Odd ((3 : ℤ) ^ S) := Int.odd_pow.mpr (Or.inl ⟨1, by norm_num⟩)
  exact h2.sub_odd h3

/-- In particular, a positive-period cycle coefficient is nonzero. -/
theorem periodicLambda_ne_zero {k : ℕ} (hk : 0 < k) (S : ℕ) :
    periodicLambda k S ≠ 0 := by
  have h := odd_periodicLambda hk S
  intro hz
  rw [hz] at h
  simp at h

/-- The cycle coefficient is a unit modulo every `2^L`, including `L = 0`. -/
theorem isUnit_periodicLambda_zmod {k : ℕ} (hk : 0 < k) (S L : ℕ) :
    IsUnit (periodicLambda k S : ZMod (2 ^ L)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  have hc : IsCoprime (2 : ℤ) (periodicLambda k S) :=
    Int.isCoprime_two_left.mpr (odd_periodicLambda hk S)
  simpa using hc.pow_left (m := L)

/-- The canonical residue of a periodic word modulo `2^L`. -/
noncomputable def periodicResidue {k : ℕ} (_hk : 0 < k) (S : ℕ) (C : ℤ) (L : ℕ) :
    ZMod (2 ^ L) :=
  (periodicLambda k S : ZMod (2 ^ L))⁻¹ * (C : ZMod (2 ^ L))

/-- The global cycle equation holds at every finite 2-adic stage. -/
theorem lambda_mul_periodicResidue {k : ℕ} (hk : 0 < k) (S : ℕ) (C : ℤ) (L : ℕ) :
    (periodicLambda k S : ZMod (2 ^ L)) * periodicResidue hk S C L =
      (C : ZMod (2 ^ L)) := by
  unfold periodicResidue
  rw [← mul_assoc, ZMod.mul_inv_of_unit _ (isUnit_periodicLambda_zmod hk S L), one_mul]

/-- The usual downward projection between dyadic residue rings. -/
def residueProj {l m : ℕ} (h : l ≤ m) : ZMod (2 ^ m) →+* ZMod (2 ^ l) :=
  ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ l))

/-- A family of residues is coherent when every downward projection is exact. -/
def IsDyadicCoherent (z : (L : ℕ) → ZMod (2 ^ L)) : Prop :=
  ∀ {l m : ℕ} (h : l ≤ m), residueProj h (z m) = z l

/-- At stage zero the target is `ZMod 1`; coherence and unitness need no
nonzero-modulus instance. -/
theorem periodicResidue_at_zero {k : ℕ} (hk : 0 < k) (S : ℕ) (C : ℤ) :
    periodicResidue hk S C 0 = 0 := by
  change (show ZMod 1 from periodicResidue hk S C 0) = (0 : ZMod 1)
  exact Subsingleton.elim _ _

/-- Coherence of the canonical periodic residues.  The proof cancels a unit,
so it does not rely on a bogus preservation theorem for arbitrary `ZMod.inv`. -/
theorem isDyadicCoherent_periodicResidue {k : ℕ} (hk : 0 < k) (S : ℕ) (C : ℤ) :
    IsDyadicCoherent (periodicResidue hk S C) := by
  intro l m hlm
  apply (isUnit_periodicLambda_zmod hk S l).mul_left_cancel
  calc
    (periodicLambda k S : ZMod (2 ^ l)) * residueProj hlm (periodicResidue hk S C m) =
        residueProj hlm ((periodicLambda k S : ZMod (2 ^ m)) *
          periodicResidue hk S C m) := by simp
    _ = residueProj hlm (C : ZMod (2 ^ m)) := by rw [lambda_mul_periodicResidue]
    _ = (C : ZMod (2 ^ l)) := by simp
    _ = (periodicLambda k S : ZMod (2 ^ l)) * periodicResidue hk S C l :=
      (lambda_mul_periodicResidue hk S C l).symm

/-- If an ordinary integer has all the periodic residues, its difference from
the rational candidate is divisible by every power of two. -/
theorem exists_int_cast_periodicResidue_iff_lambda_dvd {k : ℕ} (hk : 0 < k)
    (S : ℕ) (C : ℤ) :
    (∃ z : ℤ, ∀ L : ℕ, (z : ZMod (2 ^ L)) = periodicResidue hk S C L) ↔
      periodicLambda k S ∣ C := by
  constructor
  · rintro ⟨z, hz⟩
    have hdvd : ∀ L : ℕ, 2 ^ L ∣ (C - periodicLambda k S * z).natAbs := by
      intro L
      have hcast : ((periodicLambda k S * z : ℤ) : ZMod (2 ^ L)) =
          (C : ZMod (2 ^ L)) := by
        rw [Int.cast_mul, hz, lambda_mul_periodicResidue]
      have hdivZ : ((2 ^ L : ℕ) : ℤ) ∣ C - periodicLambda k S * z :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub
          (periodicLambda k S * z) C (2 ^ L)).mp hcast
      exact Int.natCast_dvd.mp hdivZ
    have hzero : C - periodicLambda k S * z = 0 := by
      by_contra hn
      have hpos : 0 < (C - periodicLambda k S * z).natAbs := Int.natAbs_pos.mpr hn
      have hle := Nat.le_of_dvd hpos (hdvd (C - periodicLambda k S * z).natAbs)
      exact (Nat.not_le_of_lt Nat.lt_two_pow_self) hle
    exact ⟨z, sub_eq_zero.mp hzero⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, fun L => ?_⟩
    apply (isUnit_periodicLambda_zmod hk S L).mul_left_cancel
    calc
      (periodicLambda k S : ZMod (2 ^ L)) * (z : ZMod (2 ^ L)) =
          (C : ZMod (2 ^ L)) := by rw [← Int.cast_mul, ← hz]
      _ = (periodicLambda k S : ZMod (2 ^ L)) * periodicResidue hk S C L :=
        (lambda_mul_periodicResidue hk S C L).symm

/-- The correction of every prescribed word is nonnegative. -/
theorem wordCorrection_nonneg (k : ℕ) (w : Fin k → Bool) : 0 ≤ wordCorrection k w := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev := ih (Fin.init w)
      by_cases h : w (Fin.last k) = true
      · simp only [wordCorrection, h, ↓reduceIte]
        have hp : (0 : ℤ) < 2 ^ k := pow_pos (by norm_num) _
        omega
      · have hb : w (Fin.last k) = false := Bool.eq_false_of_not_eq_true h
        simpa only [wordCorrection, hb, Bool.false_eq_true, ↓reduceIte] using hprev

/-- A word containing an odd entry has strictly positive correction. -/
theorem wordCorrection_pos_of_wordOdds_pos {k : ℕ} {w : Fin k → Bool}
    (hS : 0 < wordOdds k w) : 0 < wordCorrection k w := by
  induction k with
  | zero => simp at hS
  | succ k ih =>
      by_cases h : w (Fin.last k) = true
      · simp only [wordCorrection, h, ↓reduceIte]
        have hn := wordCorrection_nonneg k (Fin.init w)
        have hp : (0 : ℤ) < 2 ^ k := pow_pos (by norm_num) _
        omega
      · have hb : w (Fin.last k) = false := Bool.eq_false_of_not_eq_true h
        simp only [wordOdds, hb, Bool.false_eq_true, ↓reduceIte, add_zero] at hS
        simp only [wordCorrection, hb, Bool.false_eq_true, ↓reduceIte]
        exact ih hS

/-- The unique rational fixed point for a positive period. -/
theorem affine_fixed_unique {k : ℕ} (hk : 0 < k) {w : Fin k → Bool} {z : ℚ}
    (hz : affineRun k w z = z) :
    z = (wordCorrection k w : ℚ) / (periodicLambda k (wordOdds k w) : ℚ) := by
  have h := two_pow_mul_affineRun k w z
  rw [hz] at h
  have hΛ : (periodicLambda k (wordOdds k w) : ℚ) ≠ 0 := by
    exact_mod_cast periodicLambda_ne_zero hk (wordOdds k w)
  apply (eq_div_iff hΛ).mpr
  unfold periodicLambda
  push_cast
  linear_combination h

/-- The canonical rational fixed point really is fixed. -/
theorem affineRun_canonicalRational {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    affineRun k w ((wordCorrection k w : ℚ) /
      (periodicLambda k (wordOdds k w) : ℚ)) =
        (wordCorrection k w : ℚ) / (periodicLambda k (wordOdds k w) : ℚ) := by
  have hΛZ : periodicLambda k (wordOdds k w) ≠ 0 := periodicLambda_ne_zero hk _
  have hΛ : (periodicLambda k (wordOdds k w) : ℚ) ≠ 0 := by exact_mod_cast hΛZ
  have hcycle : (periodicLambda k (wordOdds k w) : ℚ) *
      ((wordCorrection k w : ℚ) / (periodicLambda k (wordOdds k w) : ℚ)) =
        (wordCorrection k w : ℚ) := by field_simp
  have h := two_pow_mul_affineRun k w ((wordCorrection k w : ℚ) /
    (periodicLambda k (wordOdds k w) : ℚ))
  have h2 : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h2
  rw [h]
  unfold periodicLambda at hcycle ⊢
  push_cast at hcycle ⊢
  linear_combination -hcycle

/-- Under explicit positivity of the coefficient, a word with an odd entry
has a positive canonical rational fixed point. -/
theorem canonicalRational_pos {k : ℕ} {w : Fin k → Bool}
    (hΛ : 0 < periodicLambda k (wordOdds k w)) (hS : 0 < wordOdds k w) :
    0 < (wordCorrection k w : ℚ) / (periodicLambda k (wordOdds k w) : ℚ) := by
  apply div_pos
  · exact_mod_cast wordCorrection_pos_of_wordOdds_pos hS
  · exact_mod_cast hΛ

/-- If divisibility holds as well, the unique integer fixed point is positive.
The coefficient-positivity hypothesis is indispensable; see the example below. -/
theorem int_affine_fixed_pos {k : ℕ} (hk : 0 < k) {w : Fin k → Bool} {z : ℤ}
    (hz : affineRun k w (z : ℚ) = (z : ℚ))
    (hΛ : 0 < periodicLambda k (wordOdds k w)) (hS : 0 < wordOdds k w) : 0 < z := by
  have hcanonical := affine_fixed_unique hk hz
  have hpos := canonicalRational_pos hΛ hS
  rw [← hcanonical] at hpos
  exact_mod_cast hpos

/-- The coherent residue family attached directly to a prescribed word. -/
noncomputable def wordResidue {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) (L : ℕ) :
    ZMod (2 ^ L) :=
  periodicResidue hk (wordOdds k w) (wordCorrection k w) L

/-- The global word equation `Λ * z = C` at each finite stage. -/
theorem lambda_mul_wordResidue {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) (L : ℕ) :
    (periodicLambda k (wordOdds k w) : ZMod (2 ^ L)) * wordResidue hk w L =
      (wordCorrection k w : ZMod (2 ^ L)) :=
  lambda_mul_periodicResidue hk _ _ _

/-- Projective compatibility of the word residues. -/
theorem isDyadicCoherent_wordResidue {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    IsDyadicCoherent (wordResidue hk w) :=
  isDyadicCoherent_periodicResidue hk _ _

/-- The two ordinary-integer formulations of the periodic word bridge are
exactly equivalent: affine fixed point and membership in the integer image of
the coherent residue family. -/
theorem exists_int_affine_fixed_iff_exists_int_cast_wordResidue
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    (∃ z : ℤ, affineRun k w (z : ℚ) = (z : ℚ)) ↔
      ∃ z : ℤ, ∀ L : ℕ, (z : ZMod (2 ^ L)) = wordResidue hk w L := by
  exact (exists_int_affine_fixed_iff_lambda_dvd_correction k w).trans
    (exists_int_cast_periodicResidue_iff_lambda_dvd hk _ _).symm

/-- With explicit coefficient positivity and at least one odd bit, the same
divisibility criterion characterizes a positive integer affine fixed point. -/
theorem exists_pos_int_affine_fixed_iff_lambda_dvd_correction
    {k : ℕ} (hk : 0 < k) (w : Fin k → Bool)
    (hΛ : 0 < periodicLambda k (wordOdds k w)) (hS : 0 < wordOdds k w) :
    (∃ z : ℤ, 0 < z ∧ affineRun k w (z : ℚ) = (z : ℚ)) ↔
      periodicLambda k (wordOdds k w) ∣ wordCorrection k w := by
  constructor
  · rintro ⟨z, _, hz⟩
    exact (exists_int_affine_fixed_iff_lambda_dvd_correction k w).mp ⟨z, hz⟩
  · intro hdiv
    obtain ⟨z, hz⟩ := (exists_int_affine_fixed_iff_lambda_dvd_correction k w).mpr hdiv
    exact ⟨z, int_affine_fixed_pos hk hz hΛ hS, hz⟩

/-- A concrete obstruction to dropping coefficient positivity: the one-bit
odd word has `S = 1`, coefficient `-1`, correction `1`, and fixed point `-1`. -/
example : affineRun 1 (fun _ => true) (-1 : ℤ) = (-1 : ℤ) := by
  norm_num [affineRun, affineStep]

example : wordOdds 1 (fun _ => true) = 1 ∧
    periodicLambda 1 (wordOdds 1 (fun _ => true)) = -1 ∧
    wordCorrection 1 (fun _ => true) = 1 := by
  norm_num [wordOdds, periodicLambda, wordCorrection]

example : ¬ ∃ z : ℤ, 0 < z ∧
    affineRun 1 (fun _ => true) (z : ℚ) = (z : ℚ) := by
  rintro ⟨z, hzpos, hz⟩
  have hcycle := cycle_equation_of_affine_fixed hz
  norm_num [periodicLambda, wordOdds, wordCorrection] at hcycle
  omega

/-- Degenerate zero-length word: every integer is an affine fixed point and
`0 ∣ 0` holds, so the divisibility theorem does not discard this case. -/
example (z : ℤ) : affineRun 0 (fun i => Fin.elim0 i) (z : ℚ) = (z : ℚ) := rfl

end CollatzFinitaryBridge
