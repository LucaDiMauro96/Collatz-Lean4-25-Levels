import Mathlib

/-! Autonomous Level-10 survivor-tree module, assembled from locally audited
components. Literal Survives16 and TreeSurvives16 are deliberately distinct.
No unconditional Collatz claim is made. -/


/-!
# Exact block algebra and dyadic fiber lifting for the accelerated Collatz map

This component is unconditional: it contains no convergence assertion and no
open residual hypothesis. The canonical names are in `CollatzSurvivorTree16`
so that this file can also be used as the algebra section of the Level-10
module.
-/

set_option warningAsError true
set_option maxHeartbeats 800000

namespace CollatzSurvivorTree16

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Number of odd states at times `0, ..., k-1`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0

/-- The exact additive correction in the forward affine representation. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Odd (acceleratedOrbit n k) then
        3 * cycleCorrection n k + 2 ^ k
      else cycleCorrection n k

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem acceleratedOrbit_succ' (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

@[simp] theorem acceleratedOrbit_one (n : ℕ) :
    acceleratedOrbit n 1 = acceleratedStep n := by
  rw [show 1 = 0 + 1 by omega, acceleratedOrbit_succ, acceleratedOrbit_zero]

theorem acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, hn]

theorem acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  simp [acceleratedStep, hnot]

theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    2 * acceleratedStep n = n := by
  rw [acceleratedStep_of_even hn]
  exact Nat.two_mul_div_two_of_even hn

theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  rw [acceleratedStep_of_odd hn]
  have heven : Even (3 * n + 1) := by
    obtain ⟨q, rfl⟩ := hn
    exact ⟨3 * q + 2, by ring⟩
  exact Nat.two_mul_div_two_of_even heven

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) =
      cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0 := rfl

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleCorrection_succ (n k : ℕ) :
    cycleCorrection n (k + 1) =
      if Odd (acceleratedOrbit n k) then
        3 * cycleCorrection n k + 2 ^ k
      else cycleCorrection n k := rfl

/-- Odd counts add when two consecutive blocks are concatenated. -/
theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j + cycleOdds (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have htime : j + (k + 1) = (j + k) + 1 := by omega
      rw [htime, cycleOdds_succ, cycleOdds_succ, ih, acceleratedOrbit_add]
      omega

/-- Exact two-block affine correction composition. If the blocks have odd
counts `S1`, `S2` and corrections `C1`, `C2`, the combined correction is
`3^S2 * C1 + 2^j * C2`. -/
theorem cycleCorrection_add (n j k : ℕ) :
    cycleCorrection n (j + k) =
      3 ^ cycleOdds (acceleratedOrbit n j) k * cycleCorrection n j +
        2 ^ j * cycleCorrection (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have htime : j + (k + 1) = (j + k) + 1 := by omega
      rw [htime, cycleCorrection_succ, cycleCorrection_succ, cycleOdds_succ, ih,
        acceleratedOrbit_add]
      by_cases hodd : Odd (acceleratedOrbit (acceleratedOrbit n j) k)
      · simp only [hodd, if_true]
        rw [pow_succ, pow_add]
        ring
      · simp only [hodd, if_false, Nat.add_zero]

/-- The two-block affine identity in fully explicit `S1,S2,C1,C2` form. -/
theorem affine_two_block {n j k S1 S2 C1 C2 : ℕ}
    (hfirst : 2 ^ j * acceleratedOrbit n j = 3 ^ S1 * n + C1)
    (hsecond : 2 ^ k * acceleratedOrbit (acceleratedOrbit n j) k =
      3 ^ S2 * acceleratedOrbit n j + C2) :
    2 ^ (j + k) * acceleratedOrbit n (j + k) =
      3 ^ (S1 + S2) * n + (3 ^ S2 * C1 + 2 ^ j * C2) := by
  rw [acceleratedOrbit_add]
  calc
    2 ^ (j + k) * acceleratedOrbit (acceleratedOrbit n j) k =
        2 ^ j * (2 ^ k * acceleratedOrbit (acceleratedOrbit n j) k) := by
      rw [pow_add]
      ring
    _ = 2 ^ j * (3 ^ S2 * acceleratedOrbit n j + C2) := by rw [hsecond]
    _ = 3 ^ S2 * (2 ^ j * acceleratedOrbit n j) + 2 ^ j * C2 := by ring
    _ = 3 ^ S2 * (3 ^ S1 * n + C1) + 2 ^ j * C2 := by rw [hfirst]
    _ = 3 ^ (S1 + S2) * n + (3 ^ S2 * C1 + 2 ^ j * C2) := by
      rw [pow_add]
      ring

/-- The exact natural-number affine identity, with no truncated subtraction. -/
theorem affine_identity (n k : ℕ) :
    2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hodd : Odd (acceleratedOrbit n k)
      · rw [cycleOdds_succ, cycleCorrection_succ, if_pos hodd, if_pos hodd]
        have hstep := two_mul_acceleratedStep_of_odd hodd
        calc
          2 ^ (k + 1) * acceleratedOrbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by
                rw [pow_succ, acceleratedOrbit_succ]
                ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by rw [hstep]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ cycleOdds n k * n + cycleCorrection n k) + 2 ^ k := by
                rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
                (3 * cycleCorrection n k + 2 ^ k) := by
                rw [pow_succ]
                ring
      · have heven : Even (acceleratedOrbit n k) := Nat.not_odd_iff_even.mp hodd
        rw [cycleOdds_succ, cycleCorrection_succ, if_neg hodd, if_neg hodd]
        have hstep := two_mul_acceleratedStep_of_even heven
        calc
          2 ^ (k + 1) * acceleratedOrbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by
                rw [pow_succ, acceleratedOrbit_succ]
                ring
          _ = 2 ^ k * acceleratedOrbit n k := by rw [hstep]
          _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := ih
          _ = 3 ^ (cycleOdds n k + 0) * n + cycleCorrection n k := by simp

/-- The canonical two-block formula, obtained directly from the recursive
odd-count and correction composition laws. -/
theorem affine_identity_add (n j k : ℕ) :
    2 ^ (j + k) * acceleratedOrbit n (j + k) =
      3 ^ (cycleOdds n j + cycleOdds (acceleratedOrbit n j) k) * n +
        (3 ^ cycleOdds (acceleratedOrbit n j) k * cycleCorrection n j +
          2 ^ j * cycleCorrection (acceleratedOrbit n j) k) := by
  rw [← cycleOdds_add, ← cycleCorrection_add]
  exact affine_identity n (j + k)

/-- At most one odd state is counted at each time index. -/
theorem cycleOdds_le (n k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [cycleOdds_succ]
      split_ifs <;> omega

/-- One accelerated step consumes exactly one dyadic bit. -/
theorem acceleratedStep_modEq {n m M : ℕ} (h : n ≡ m [MOD 2 * M]) :
    acceleratedStep n ≡ acceleratedStep m [MOD M] := by
  have hpar : n % 2 = m % 2 := by
    have h' : n ≡ m [MOD M * 2] := by
      simpa [Nat.mul_comm] using h
    exact h'.of_mul_left M
  by_cases hn : Even n
  · have hm : Even m := by
      rw [Nat.even_iff] at hn ⊢
      rwa [← hpar]
    apply Nat.ModEq.mul_left_cancel' (m := M) (by decide : 2 ≠ 0)
    rw [two_mul_acceleratedStep_of_even hn, two_mul_acceleratedStep_of_even hm]
    exact h
  · have hnodd : Odd n := Nat.not_even_iff_odd.mp hn
    have hmodd : Odd m := by
      rw [Nat.odd_iff] at hnodd ⊢
      rwa [← hpar]
    apply Nat.ModEq.mul_left_cancel' (m := M) (by decide : 2 ≠ 0)
    rw [two_mul_acceleratedStep_of_odd hnodd, two_mul_acceleratedStep_of_odd hmodd]
    exact (h.mul_left 3).add_right 1

/-- After `j` steps, exactly `j` dyadic bits have been consumed. -/
theorem acceleratedOrbit_modEq_full (n m j d : ℕ)
    (h : n ≡ m [MOD 2 ^ (j + d)]) :
    acceleratedOrbit n j ≡ acceleratedOrbit m j [MOD 2 ^ d] := by
  induction j generalizing n m with
  | zero => simpa using h
  | succ j ih =>
      rw [acceleratedOrbit_succ', acceleratedOrbit_succ']
      apply ih
      apply acceleratedStep_modEq
      simpa [Nat.succ_add, pow_succ, Nat.mul_comm] using h

/-- Prefix form of `acceleratedOrbit_modEq_full`. -/
theorem acceleratedOrbit_modEq_of_le {n m r j : ℕ} (hj : j ≤ r)
    (h : n ≡ m [MOD 2 ^ r]) :
    acceleratedOrbit n j ≡ acceleratedOrbit m j [MOD 2 ^ (r - j)] := by
  apply acceleratedOrbit_modEq_full n m j (r - j)
  simpa [Nat.add_sub_of_le hj] using h

/-- Before the last certified bit is consumed, orbit parity is invariant. -/
theorem acceleratedOrbit_parity_eq {n m r j : ℕ} (hj : j < r)
    (h : n ≡ m [MOD 2 ^ r]) :
    acceleratedOrbit n j % 2 = acceleratedOrbit m j % 2 := by
  have ho := acceleratedOrbit_modEq_of_le (Nat.le_of_lt hj) h
  exact ho.of_dvd (dvd_pow_self 2 (Nat.ne_of_gt (Nat.sub_pos_of_lt hj)))

/-- Odd counts depend only on the residue modulo `2^k`. -/
theorem cycleOdds_eq_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    cycleOdds n k = cycleOdds m k := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
      have hpre : n ≡ m [MOD 2 ^ k] :=
        h.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
      have hlast : acceleratedOrbit n k % 2 = acceleratedOrbit m k % 2 :=
        acceleratedOrbit_parity_eq (by omega) h
      have hodd : Odd (acceleratedOrbit n k) ↔ Odd (acceleratedOrbit m k) := by
        simp only [Nat.odd_iff, hlast]
      simp only [cycleOdds]
      rw [ih hpre]
      simp only [hodd]

/-- Corrections depend only on the residue modulo `2^k`. -/
theorem cycleCorrection_eq_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    cycleCorrection n k = cycleCorrection m k := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
      have hpre : n ≡ m [MOD 2 ^ k] :=
        h.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
      have hlast : acceleratedOrbit n k % 2 = acceleratedOrbit m k % 2 :=
        acceleratedOrbit_parity_eq (by omega) h
      have hodd : Odd (acceleratedOrbit n k) ↔ Odd (acceleratedOrbit m k) := by
        simp only [Nat.odd_iff, hlast]
      simp only [cycleCorrection]
      rw [ih hpre]
      simp only [hodd]

/-- Exact transport of an affine identity along a dyadic fiber. -/
theorem acceleratedOrbit_eq_add_of_affine {n m q k S C : ℕ}
    (hn : 2 ^ k * acceleratedOrbit n k = 3 ^ S * n + C)
    (hm : 2 ^ k * acceleratedOrbit m k = 3 ^ S * m + C)
    (hnm : n = m + 2 ^ k * q) :
    acceleratedOrbit n k = acceleratedOrbit m k + 3 ^ S * q := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) k)
  calc
    2 ^ k * acceleratedOrbit n k = 3 ^ S * n + C := hn
    _ = 3 ^ S * (m + 2 ^ k * q) + C := by rw [← hnm]
    _ = (3 ^ S * m + C) + 2 ^ k * (3 ^ S * q) := by ring
    _ = 2 ^ k * acceleratedOrbit m k + 2 ^ k * (3 ^ S * q) := by rw [hm]
    _ = 2 ^ k * (acceleratedOrbit m k + 3 ^ S * q) := by ring

/-- Unconditional exact transport from a canonical dyadic residue to its fiber. -/
theorem acceleratedOrbit_eq_residue_add (n k : ℕ) :
    acceleratedOrbit n k = acceleratedOrbit (n % 2 ^ k) k +
      3 ^ cycleOdds n k * (n / 2 ^ k) := by
  have hnm : n ≡ n % 2 ^ k [MOD 2 ^ k] := (Nat.mod_modEq n (2 ^ k)).symm
  have hS : cycleOdds n k = cycleOdds (n % 2 ^ k) k :=
    cycleOdds_eq_of_modEq hnm
  have hC : cycleCorrection n k = cycleCorrection (n % 2 ^ k) k :=
    cycleCorrection_eq_of_modEq hnm
  have hn := affine_identity n k
  have hr := affine_identity (n % 2 ^ k) k
  rw [← hS, ← hC] at hr
  have hdecomp : n = n % 2 ^ k + 2 ^ k * (n / 2 ^ k) :=
    (Nat.mod_add_div n (2 ^ k)).symm
  exact acceleratedOrbit_eq_add_of_affine hn hr hdecomp

/-- The required exact lifting formula on a fiber over a residue modulo 256. -/
theorem acceleratedOrbit8_fiber (q r : ℕ) (hr : r < 256) :
    acceleratedOrbit (256 * q + r) 8 =
      3 ^ cycleOdds r 8 * q + acceleratedOrbit r 8 := by
  have hmod : 256 * q + r ≡ r [MOD 2 ^ 8] := by
    norm_num [Nat.ModEq, Nat.mod_eq_of_lt hr]
  have hS : cycleOdds (256 * q + r) 8 = cycleOdds r 8 :=
    cycleOdds_eq_of_modEq hmod
  have hC : cycleCorrection (256 * q + r) 8 = cycleCorrection r 8 :=
    cycleCorrection_eq_of_modEq hmod
  have hn := affine_identity (256 * q + r) 8
  have hr' := affine_identity r 8
  rw [hS, hC] at hn
  norm_num at hn hr'
  have h := acceleratedOrbit_eq_add_of_affine hn hr'
    (show 256 * q + r = r + 2 ^ 8 * q by norm_num; omega)
  rw [h]
  omega

/-- The next residue modulo 256 is explicitly determined by the base residue
and by `q mod 256`; hence it is determined by the input modulo 65536. -/
theorem acceleratedOrbit8_fiber_mod (q r : ℕ) (hr : r < 256) :
    acceleratedOrbit (256 * q + r) 8 % 256 =
      (acceleratedOrbit r 8 + 3 ^ cycleOdds r 8 * (q % 256)) % 256 := by
  rw [acceleratedOrbit8_fiber q r hr]
  have hq : q ≡ q % 256 [MOD 256] := (Nat.mod_modEq q 256).symm
  have hmul := hq.mul_left (3 ^ cycleOdds r 8)
  have hadd := hmul.add_right (acceleratedOrbit r 8)
  simpa [Nat.ModEq, Nat.add_comm] using hadd

/-- Directly, equal residues modulo 65536 give equal next residues modulo 256
after eight steps. -/
theorem acceleratedOrbit8_mod256_of_mod65536 {n m : ℕ}
    (h : n % 65536 = m % 65536) :
    acceleratedOrbit n 8 % 256 = acceleratedOrbit m 8 % 256 := by
  have h' : n ≡ m [MOD 2 ^ 16] := by
    simpa [Nat.ModEq] using h
  have ho := acceleratedOrbit_modEq_of_le (r := 16) (j := 8) (by omega) h'
  simpa [Nat.ModEq] using ho

/-- The same fiber law in `ZMod 256`, without natural-number truncation. -/
theorem acceleratedOrbit8_fiber_zmod (q r : ℕ) (hr : r < 256) :
    (acceleratedOrbit (256 * q + r) 8 : ZMod 256) =
      acceleratedOrbit r 8 + 3 ^ cycleOdds r 8 * (q : ZMod 256) := by
  rw [acceleratedOrbit8_fiber q r hr]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- `3` is invertible modulo 256; this explicit order certificate avoids any
choice of an inverse or any computational evaluator other than `decide`. -/
theorem three_pow_sixty_four_zmod : (3 : ZMod 256) ^ 64 = 1 := by
  decide

/-- Explicit inverse-power formula recovering the fiber coordinate modulo 256.
The exponent `64-S` is a natural exponent because eight steps give `S ≤ 8`. -/
theorem acceleratedOrbit8_fiber_quotient_zmod (q r : ℕ) (hr : r < 256) :
    ((acceleratedOrbit (256 * q + r) 8 : ZMod 256) - acceleratedOrbit r 8) *
        3 ^ (64 - cycleOdds r 8) = (q : ZMod 256) := by
  have hS : cycleOdds r 8 ≤ 64 := by
    have := cycleOdds_le r 8
    omega
  have hinv : (3 : ZMod 256) ^ cycleOdds r 8 * 3 ^ (64 - cycleOdds r 8) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hS]
    exact three_pow_sixty_four_zmod
  rw [acceleratedOrbit8_fiber_zmod q r hr]
  calc
    (acceleratedOrbit r 8 + 3 ^ cycleOdds r 8 * (q : ZMod 256) - acceleratedOrbit r 8) *
        3 ^ (64 - cycleOdds r 8) =
        (q : ZMod 256) *
          (3 ^ cycleOdds r 8 * 3 ^ (64 - cycleOdds r 8)) := by ring
    _ = (q : ZMod 256) := by rw [hinv, mul_one]

end CollatzSurvivorTree16

namespace CollatzSurvivorTree16

/-- Eight-step survival in the Level-9 sense. -/
def Survives8 (x : ℕ) : Prop := 6 ≤ cycleOdds x 8

/-- Literal sixteen-step odd-count survival. -/
def Survives16 (x : ℕ) : Prop := 11 ≤ cycleOdds x 16

/-- Membership in the survivor tree rooted at the 37 Level-9 survivors. -/
def TreeSurvives16 (x : ℕ) : Prop := Survives8 (x % 256) ∧ Survives16 x

/-- The valid tree hierarchy; the stronger literal hierarchy is false. -/
theorem treeSurvives16_implies_survives8 {x : ℕ}
    (hx : TreeSurvives16 x) : Survives8 (x % 256) := hx.1

/-- Ordinary-kernel counterexample to the literal hierarchy implication. -/
theorem survives16_not_survives8_counterexample :
    Survives16 73 ∧ ¬ Survives8 (73 % 256) := by
  change 11 ≤ cycleOdds 73 16 ∧ ¬ 6 ≤ cycleOdds (73 % 256) 8
  decide

instance survives8Decidable (x : ℕ) : Decidable (Survives8 x) :=
  inferInstanceAs (Decidable (6 ≤ cycleOdds x 8))

instance survives16Decidable (x : ℕ) : Decidable (Survives16 x) :=
  inferInstanceAs (Decidable (11 ≤ cycleOdds x 16))

instance treeSurvives16Decidable (x : ℕ) : Decidable (TreeSurvives16 x) :=
  inferInstanceAs (Decidable (Survives8 (x % 256) ∧ Survives16 x))

end CollatzSurvivorTree16

/-!
# Sharp thresholds for the sixteen-step survivor tree

This autonomous component proves the finite threshold arithmetic used by the
Level-10 residue sieve.  It makes no Collatz convergence assertion.  The exact
affine identities and the sharp correction bound are explicit hypotheses to the
generic reduction lemmas, so the algebra component can discharge them without
any open mathematical assumption.

The word-independent correction bound gives the uniform sixteen-step cutoff
`573`.  Finite ordinary-kernel checks then give the exact cutoff `3`.  The
small-input descent certificate is split into eight independent chunks.
-/

set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

namespace CollatzSurvivorTree16.Threshold

/-- At most one odd step is counted at each time. -/
theorem cycleOdds_le (n : ℕ) : ∀ k : ℕ, cycleOdds n k ≤ k
  | 0 => by simp [cycleOdds]
  | k + 1 => by
      have ih := cycleOdds_le n k
      by_cases h : Even (acceleratedOrbit n k)
      · have hs : cycleOdds n (k + 1) = cycleOdds n k := by
          simp [cycleOdds, h]
        rw [hs]
        exact Nat.le_succ_of_le ih
      · have hs : cycleOdds n (k + 1) = cycleOdds n k + 1 := by
          simp [cycleOdds, h]
        rw [hs]
        exact Nat.succ_le_succ ih

/-- Sharp additive correction bound.  Equality holds for a word whose odd
steps are exactly its final `S` steps. -/
theorem cycleCorrection_add_two_pow_le (n : ℕ) : ∀ k : ℕ,
    cycleCorrection n k + 2 ^ k ≤
      2 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k
  | 0 => by simp [cycleCorrection, cycleOdds]
  | k + 1 => by
      have ih := cycleCorrection_add_two_pow_le n k
      have hS := cycleOdds_le n k
      by_cases h : Even (acceleratedOrbit n k)
      · have hs : cycleOdds n (k + 1) = cycleOdds n k := by
          simp [cycleOdds, h]
        have hc : cycleCorrection n (k + 1) = cycleCorrection n k := by
          simp [cycleCorrection, h]
        rw [hs, hc]
        have hexp : k + 1 - cycleOdds n k = (k - cycleOdds n k) + 1 := by
          omega
        calc
          cycleCorrection n k + 2 ^ (k + 1) ≤
              2 * (cycleCorrection n k + 2 ^ k) := by
                rw [pow_succ]
                omega
          _ ≤ 2 * (2 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k) :=
            Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1 - cycleOdds n k) * 3 ^ cycleOdds n k := by
            rw [hexp, pow_succ]
            ring
      · have hs : cycleOdds n (k + 1) = cycleOdds n k + 1 := by
          simp [cycleOdds, h]
        have hc : cycleCorrection n (k + 1) =
            3 * cycleCorrection n k + 2 ^ k := by
          simp [cycleCorrection, h]
        rw [hs, hc]
        have hexp : k + 1 - (cycleOdds n k + 1) = k - cycleOdds n k := by
          omega
        calc
          3 * cycleCorrection n k + 2 ^ k + 2 ^ (k + 1) =
              3 * (cycleCorrection n k + 2 ^ k) := by
                rw [pow_succ]
                ring
          _ ≤ 3 * (2 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k) :=
            Nat.mul_le_mul_left 3 ih
          _ = 2 ^ (k + 1 - (cycleOdds n k + 1)) * 3 ^ (cycleOdds n k + 1) := by
            rw [hexp, pow_succ]
            ring

/-- The sixteen-step instance used by the threshold certificates. -/
theorem cycleCorrection16_sharp (r : ℕ) :
    cycleCorrection r 16 + 65536 ≤
      2 ^ (16 - cycleOdds r 16) * 3 ^ cycleOdds r 16 := by
  simpa using cycleCorrection_add_two_pow_le r 16

/-- If a linear upper slope is strict at `N`, it remains strict above `N`. -/
theorem descent_of_base {a c m N n : ℕ} (hn : N ≤ n) (ha : a ≤ m)
    (hbase : a * N + c < m * N) : a * n + c < m * n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmul : a * d ≤ m * d := Nat.mul_le_mul_right d ha
  nlinarith

/-- The sharp additive bound yields a single correction-ratio inequality for
all sixteen-step words with at most ten odd entries.  The constants are
`6487 = 65536 - 3^10` and `3713600 = 64 * (3^10 - 2^10)`. -/
theorem correctionRatioBound
    (odds correction : ℕ → ℕ)
    (hSharp : ∀ r, correction r + 65536 ≤
      2 ^ (16 - odds r) * 3 ^ odds r) :
    ∀ r, odds r < 11 →
      6487 * correction r ≤ 3713600 * (65536 - 3 ^ odds r) := by
  intro r hs
  have hsharp := hSharp r
  interval_cases hval : odds r <;>
    norm_num [hval] at hsharp ⊢ <;> omega

/-- The uniform sharp-ratio certificate at `573`.  No enumeration of the
65536 residue classes is needed. -/
theorem baseCertificate16
    (odds correction : ℕ → ℕ)
    (hSharp : ∀ r, correction r + 65536 ≤
      2 ^ (16 - odds r) * 3 ^ odds r) :
    ∀ r, odds r < 11 →
      3 ^ odds r * 573 + correction r < 65536 * 573 := by
  intro r hs
  have hsharp := hSharp r
  interval_cases hval : odds r <;>
    norm_num [hval] at hsharp ⊢ <;> omega

/-- Generic uniform sixteen-step reduction.  Non-descent at time sixteen
above `572` forces at least eleven odd entries. -/
theorem survives_of_not_descent_573
    (odds correction : ℕ → ℕ) (U : ℕ → ℕ)
    (hAffine : ∀ n, 65536 * U n =
      3 ^ odds (n % 65536) * n + correction (n % 65536))
    (hSharp : ∀ r, correction r + 65536 ≤
      2 ^ (16 - odds r) * 3 ^ odds r)
    {n : ℕ} (hn : 573 ≤ n) (hnon : n ≤ U n) :
    11 ≤ odds (n % 65536) := by
  by_contra hsurvives
  have hs : odds (n % 65536) < 11 := Nat.lt_of_not_ge hsurvives
  have hpow : 3 ^ odds (n % 65536) ≤ 65536 := by
    calc
      3 ^ odds (n % 65536) ≤ 3 ^ 10 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 65536 := by decide
  have hbase := baseCertificate16 odds correction hSharp (n % 65536) hs
  have hdescent := descent_of_base hn hpow hbase
  have hle : 65536 * n ≤
      3 ^ odds (n % 65536) * n + correction (n % 65536) := by
    rw [← hAffine n]
    exact Nat.mul_le_mul_left 65536 hnon
  exact (Nat.not_lt_of_ge hle) hdescent

/-- The ratio bound is genuinely sharp: the residue `65472` has the extremal
word with ten final odd entries. -/
theorem correctionRatioBound_attained :
    cycleOdds 65472 16 = 10 ∧ cycleCorrection 65472 16 = 3713600 := by
  decide

/-- The universal residue-class base inequality cannot be moved from `573`
to `572`: at the extremal word, `6487 * 572 < 3713600 < 6487 * 573`.
This concerns the uniform ratio certificate, not the exact global cutoff,
which is refined separately below. -/
theorem uniform_base_cutoff_cannot_be_572 :
    ¬ (3 ^ cycleOdds 65472 16 * 572 + cycleCorrection 65472 16 <
      65536 * 572) := by
  have h := correctionRatioBound_attained
  rw [h.1, h.2]
  decide

/-- Ordinary-kernel certificate for the uniform eight-step ratio at `130`. -/
theorem baseCertificate8 :
    ∀ r : Fin 256, cycleOdds r 8 < 6 →
      3 ^ cycleOdds r 8 * 130 + cycleCorrection r 8 < 256 * 130 := by
  decide

/-- Generic uniform eight-step reduction at `130`. -/
theorem survives8_of_not_descent_130
    (hAffine : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    {n : ℕ} (hn : 130 ≤ n) (hnon : n ≤ acceleratedOrbit n 8) :
    Survives8 (n % 256) := by
  by_contra hsurvives
  have hs : cycleOdds (n % 256) 8 < 6 := Nat.lt_of_not_ge hsurvives
  let r : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  have hpow : 3 ^ cycleOdds (n % 256) 8 ≤ 256 := by
    calc
      3 ^ cycleOdds (n % 256) 8 ≤ 3 ^ 5 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 256 := by decide
  have hbase := baseCertificate8 r hs
  have hdescent := descent_of_base hn hpow hbase
  have hle : 256 * n ≤
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8 := by
    rw [← hAffine n]
    exact Nat.mul_le_mul_left 256 hnon
  exact (Nat.not_lt_of_ge hle) hdescent

/-- Finite bridge between the uniform eight-step cutoff `130` and its exact
cutoff `26`. -/
theorem smallCertificate8 :
    ∀ n : Fin 256, 26 ≤ n.val → n.val < 130 →
      n.val ≤ acceleratedOrbit n.val 8 →
      6 ≤ cycleOdds (n.val % 256) 8 := by
  decide

/-- Exact eight-step reduction: above `25`, non-descent forces a surviving
residue class. -/
theorem survives8_of_not_descent
    (hAffine : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    {n : ℕ} (hn : 26 ≤ n) (hnon : n ≤ acceleratedOrbit n 8) :
    Survives8 (n % 256) := by
  by_cases hlarge : 130 ≤ n
  · exact survives8_of_not_descent_130 hAffine hlarge hnon
  · have hn256 : n < 256 := by omega
    exact smallCertificate8 ⟨n, hn256⟩ hn (by change n < 130; omega) hnon

/-- `26` is the exact eight-step cutoff. -/
theorem counterexample_25 :
    25 ≤ acceleratedOrbit 25 8 ∧ ¬ Survives8 (25 % 256) := by
  unfold Survives8
  decide

/-- The finite check below the uniform sixteen-step cutoff. -/
theorem smallCertificate16 :
    ∀ n : Fin 573, 3 ≤ n.val →
      n.val ≤ acceleratedOrbit n.val 16 →
      11 ≤ cycleOdds (n.val % 65536) 16 := by
  decide

/-- Exact sixteen-step reduction.  The uniform argument handles `n ≥ 573`;
the finite kernel certificate handles `3 ≤ n < 573`. -/
theorem survives16_of_not_descent
    (hAffine : ∀ n, 65536 * acceleratedOrbit n 16 =
      3 ^ cycleOdds (n % 65536) 16 * n + cycleCorrection (n % 65536) 16)
    (hSharp : ∀ r, cycleCorrection r 16 + 65536 ≤
      2 ^ (16 - cycleOdds r 16) * 3 ^ cycleOdds r 16)
    {n : ℕ} (hn : 3 ≤ n) (hnon : n ≤ acceleratedOrbit n 16) :
    Survives16 (n % 65536) := by
  by_cases hlarge : 573 ≤ n
  · exact survives_of_not_descent_573
      (fun r => cycleOdds r 16) (fun r => cycleCorrection r 16)
      (acceleratedOrbit · 16) hAffine hSharp hlarge hnon
  · exact smallCertificate16 ⟨n, by omega⟩ hn hnon

/-- `3` is the exact sixteen-step cutoff: `2` does not descend in sixteen
steps and has a good (non-surviving) residue. -/
theorem counterexample_2 :
    2 ≤ acceleratedOrbit 2 16 ∧ ¬ Survives16 (2 % 65536) := by
  unfold Survives16
  decide

/-- The only good-class inputs which fail strict descent at time sixteen are
`0`, `1`, and `2`. -/
theorem exceptionCertificate16 :
    ∀ n : Fin 573, n.val ≤ acceleratedOrbit n.val 16 →
      ¬ Survives16 (n.val % 65536) →
      n.val = 0 ∨ n.val = 1 ∨ n.val = 2 := by
  unfold Survives16
  decide

/-- Joint finite certificate for non-descent at both times eight and sixteen. -/
theorem smallCertificateBoth :
    ∀ n : Fin 573, 3 ≤ n.val →
      n.val ≤ acceleratedOrbit n.val 8 →
      n.val ≤ acceleratedOrbit n.val 16 →
      Survives8 (n.val % 256) ∧ Survives16 (n.val % 65536) := by
  unfold Survives8 Survives16
  decide

/-- Uniform combined threshold requested by the sixteen-step sieve. -/
theorem survives8_and_survives16_of_not_descent_573
    (hAffine8 : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    (hAffine16 : ∀ n, 65536 * acceleratedOrbit n 16 =
      3 ^ cycleOdds (n % 65536) 16 * n + cycleCorrection (n % 65536) 16)
    (hSharp16 : ∀ r, cycleCorrection r 16 + 65536 ≤
      2 ^ (16 - cycleOdds r 16) * 3 ^ cycleOdds r 16)
    {n : ℕ} (hn : 573 ≤ n)
    (hnon8 : n ≤ acceleratedOrbit n 8)
    (hnon16 : n ≤ acceleratedOrbit n 16) :
    Survives8 (n % 256) ∧ Survives16 (n % 65536) := by
  exact ⟨survives8_of_not_descent hAffine8 (by omega) hnon8,
    survives16_of_not_descent hAffine16 hSharp16 (by omega) hnon16⟩

/-- Exact combined cutoff.  If neither the eight-step nor the sixteen-step
iterate descends, every `n ≥ 3` lies in both survivor trees. -/
theorem survives8_and_survives16_of_not_descent
    (hAffine8 : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    (hAffine16 : ∀ n, 65536 * acceleratedOrbit n 16 =
      3 ^ cycleOdds (n % 65536) 16 * n + cycleCorrection (n % 65536) 16)
    (hSharp16 : ∀ r, cycleCorrection r 16 + 65536 ≤
      2 ^ (16 - cycleOdds r 16) * 3 ^ cycleOdds r 16)
    {n : ℕ} (hn : 3 ≤ n)
    (hnon8 : n ≤ acceleratedOrbit n 8)
    (hnon16 : n ≤ acceleratedOrbit n 16) :
    Survives8 (n % 256) ∧ Survives16 (n % 65536) := by
  by_cases hlarge : 573 ≤ n
  · exact survives8_and_survives16_of_not_descent_573
      hAffine8 hAffine16 hSharp16 hlarge hnon8 hnon16
  · exact smallCertificateBoth ⟨n, by omega⟩ hn hnon8 hnon16

/-- Concrete sixteen-step interface: the sharp correction bound is proved
above, so only direction A's exact affine identity remains to be supplied. -/
theorem survives16_of_not_descent_affine
    (hAffine : ∀ n, 65536 * acceleratedOrbit n 16 =
      3 ^ cycleOdds (n % 65536) 16 * n + cycleCorrection (n % 65536) 16)
    {n : ℕ} (hn : 3 ≤ n) (hnon : n ≤ acceleratedOrbit n 16) :
    Survives16 (n % 65536) :=
  survives16_of_not_descent hAffine cycleCorrection16_sharp hn hnon

/-- Concrete combined interface at the uniform cutoff `573`. -/
theorem survives8_and_survives16_of_not_descent_573_affine
    (hAffine8 : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    (hAffine16 : ∀ n, 65536 * acceleratedOrbit n 16 =
      3 ^ cycleOdds (n % 65536) 16 * n + cycleCorrection (n % 65536) 16)
    {n : ℕ} (hn : 573 ≤ n)
    (hnon8 : n ≤ acceleratedOrbit n 8)
    (hnon16 : n ≤ acceleratedOrbit n 16) :
    Survives8 (n % 256) ∧ Survives16 (n % 65536) :=
  survives8_and_survives16_of_not_descent_573
    hAffine8 hAffine16 cycleCorrection16_sharp hn hnon8 hnon16

/-- Concrete exact combined interface, with no correction-bound assumption. -/
theorem survives8_and_survives16_of_not_descent_affine
    (hAffine8 : ∀ n, 256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8)
    (hAffine16 : ∀ n, 65536 * acceleratedOrbit n 16 =
      3 ^ cycleOdds (n % 65536) 16 * n + cycleCorrection (n % 65536) 16)
    {n : ℕ} (hn : 3 ≤ n)
    (hnon8 : n ≤ acceleratedOrbit n 8)
    (hnon16 : n ≤ acceleratedOrbit n 16) :
    Survives8 (n % 256) ∧ Survives16 (n % 65536) :=
  survives8_and_survives16_of_not_descent
    hAffine8 hAffine16 cycleCorrection16_sharp hn hnon8 hnon16

/-- The combined cutoff `3` cannot be lowered. -/
theorem counterexample_both_2 :
    2 ≤ acceleratedOrbit 2 8 ∧ 2 ≤ acceleratedOrbit 2 16 ∧
      ¬ (Survives8 (2 % 256) ∧ Survives16 (2 % 65536)) := by
  unfold Survives8 Survives16
  decide

/-! ## Chunked small-input positive-descent certificate -/

theorem small_descent_chunk_0 (n : Fin 73) :
    3 ≤ n.val → ∃ k : Fin 65, 1 ≤ k.val ∧
      acceleratedOrbit n.val k.val < n.val := by
  decide +revert

theorem small_descent_chunk_73 (n : Fin 73) :
    ∃ k : Fin 65, 1 ≤ k.val ∧
      acceleratedOrbit (73 + n.val) k.val < 73 + n.val := by
  decide +revert

theorem small_descent_chunk_146 (n : Fin 73) :
    ∃ k : Fin 65, 1 ≤ k.val ∧
      acceleratedOrbit (146 + n.val) k.val < 146 + n.val := by
  decide +revert

theorem small_descent_chunk_219 (n : Fin 73) :
    ∃ k : Fin 65, 1 ≤ k.val ∧
      acceleratedOrbit (219 + n.val) k.val < 219 + n.val := by
  decide +revert

theorem small_descent_chunk_292 (n : Fin 73) :
    ∃ k : Fin 65, 1 ≤ k.val ∧
      acceleratedOrbit (292 + n.val) k.val < 292 + n.val := by
  decide +revert

theorem small_descent_chunk_365 (n : Fin 73) :
    ∃ k : Fin 65, 1 ≤ k.val ∧
      acceleratedOrbit (365 + n.val) k.val < 365 + n.val := by
  decide +revert

theorem small_descent_chunk_438 (n : Fin 73) :
    ∃ k : Fin 65, 1 ≤ k.val ∧
      acceleratedOrbit (438 + n.val) k.val < 438 + n.val := by
  decide +revert

theorem small_descent_chunk_511 (n : Fin 62) :
    ∃ k : Fin 65, 1 ≤ k.val ∧
      acceleratedOrbit (511 + n.val) k.val < 511 + n.val := by
  decide +revert

/-- Assemble the eight ordinary-decide chunks without a monolithic finite
search.  Every input `3 ≤ n < 573` descends within at most 64 steps. -/
theorem small_descent_fin (n : Fin 573) :
    3 ≤ n.val → ∃ k : Fin 65, 1 ≤ k.val ∧
      acceleratedOrbit n.val k.val < n.val := by
  intro hn3
  by_cases h0 : n.val < 73
  · exact small_descent_chunk_0 ⟨n.val, h0⟩ hn3
  by_cases h1 : n.val < 146
  · obtain ⟨k, hk, hd⟩ := small_descent_chunk_73 ⟨n.val - 73, by omega⟩
    have heq : 73 + (n.val - 73) = n.val := by omega
    rw [heq] at hd
    exact ⟨k, hk, hd⟩
  by_cases h2 : n.val < 219
  · obtain ⟨k, hk, hd⟩ := small_descent_chunk_146 ⟨n.val - 146, by omega⟩
    have heq : 146 + (n.val - 146) = n.val := by omega
    rw [heq] at hd
    exact ⟨k, hk, hd⟩
  by_cases h3 : n.val < 292
  · obtain ⟨k, hk, hd⟩ := small_descent_chunk_219 ⟨n.val - 219, by omega⟩
    have heq : 219 + (n.val - 219) = n.val := by omega
    rw [heq] at hd
    exact ⟨k, hk, hd⟩
  by_cases h4 : n.val < 365
  · obtain ⟨k, hk, hd⟩ := small_descent_chunk_292 ⟨n.val - 292, by omega⟩
    have heq : 292 + (n.val - 292) = n.val := by omega
    rw [heq] at hd
    exact ⟨k, hk, hd⟩
  by_cases h5 : n.val < 438
  · obtain ⟨k, hk, hd⟩ := small_descent_chunk_365 ⟨n.val - 365, by omega⟩
    have heq : 365 + (n.val - 365) = n.val := by omega
    rw [heq] at hd
    exact ⟨k, hk, hd⟩
  by_cases h6 : n.val < 511
  · obtain ⟨k, hk, hd⟩ := small_descent_chunk_438 ⟨n.val - 438, by omega⟩
    have heq : 438 + (n.val - 438) = n.val := by omega
    rw [heq] at hd
    exact ⟨k, hk, hd⟩
  · obtain ⟨k, hk, hd⟩ := small_descent_chunk_511 ⟨n.val - 511, by omega⟩
    have heq : 511 + (n.val - 511) = n.val := by omega
    rw [heq] at hd
    exact ⟨k, hk, hd⟩

/-- Natural-number interface to the complete small base. -/
theorem small_value_descent {n : ℕ} (hn3 : 3 ≤ n) (hn573 : n < 573) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 64 ∧ acceleratedOrbit n k < n := by
  obtain ⟨k, hk, hdesc⟩ := small_descent_fin ⟨n, hn573⟩ hn3
  exact ⟨k.val, hk, by omega, hdesc⟩

end CollatzSurvivorTree16.Threshold

set_option warningAsError true

/-!
# Conditional bridge for the sixteen-step survivor tree

This component is parameterised by the explicit large-input cutoff `N₀`.
The finite interfaces `SixteenStepDescentCertificate` and
`SmallDescentCertificate` are proved by the finite/table components; they are
not open Collatz hypotheses. The sole open mathematical input to conditional
closure is `HighOddDensityResidue16Conjecture N₀`, marked `[H]`.
-/

namespace CollatzSurvivorTree16.Bridge

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

@[simp] theorem acceleratedOrbit_one (n : ℕ) :
    acceleratedOrbit n 1 = acceleratedStep n := by
  rw [show 1 = 0 + 1 by omega, acceleratedOrbit_succ, acceleratedOrbit_zero]

theorem acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, hn]

theorem acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  simp [acceleratedStep, hnot]

theorem two_mul_acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    2 * acceleratedStep n = n := by
  rw [acceleratedStep_of_even hn]
  exact Nat.two_mul_div_two_of_even hn

theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  rw [acceleratedStep_of_odd hn]
  have heven : Even (3 * n + 1) := by
    obtain ⟨q, rfl⟩ := hn
    exact ⟨3 * q + 2, by ring⟩
  exact Nat.two_mul_div_two_of_even heven

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

theorem cycleOdds_succ (n k : ℕ) :
    cycleOdds n (k + 1) =
      cycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0 := rfl

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleCorrection_succ (n k : ℕ) :
    cycleCorrection n (k + 1) =
      if Odd (acceleratedOrbit n k) then
        3 * cycleCorrection n k + 2 ^ k
      else cycleCorrection n k := rfl

/-- The exact natural-number affine identity, with no truncated subtraction. -/
theorem affine_identity (n k : ℕ) :
    2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hodd : Odd (acceleratedOrbit n k)
      · rw [cycleOdds_succ, cycleCorrection_succ, if_pos hodd, if_pos hodd]
        have hstep := two_mul_acceleratedStep_of_odd hodd
        calc
          2 ^ (k + 1) * acceleratedOrbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by
                rw [pow_succ, acceleratedOrbit_succ]
                ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by rw [hstep]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ cycleOdds n k * n + cycleCorrection n k) + 2 ^ k := by
                rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
                (3 * cycleCorrection n k + 2 ^ k) := by
                rw [pow_succ]
                ring
      · have heven : Even (acceleratedOrbit n k) := Nat.not_odd_iff_even.mp hodd
        rw [cycleOdds_succ, cycleCorrection_succ, if_neg hodd, if_neg hodd]
        have hstep := two_mul_acceleratedStep_of_even heven
        calc
          2 ^ (k + 1) * acceleratedOrbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by
                rw [pow_succ, acceleratedOrbit_succ]
                ring
          _ = 2 ^ k * acceleratedOrbit n k := by rw [hstep]
          _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := ih
          _ = 3 ^ (cycleOdds n k + 0) * n + cycleCorrection n k := by simp

/-- The tree predicate on a sixteen-bit residue is exactly the two conclusions
of the joint non-descent theorem. -/
theorem treeSurvives16_mod_iff (n : ℕ) :
    TreeSurvives16 (n % 65536) ↔
      Survives8 (n % 256) ∧ Survives16 (n % 65536) := by
  unfold TreeSurvives16
  rw [Nat.mod_mod_of_dvd n (by decide : 256 ∣ 65536)]

/-- The exact subtraction-form critical affine inequality. -/
def CriticalDescentAt (n k : ℕ) : Prop :=
  3 ^ cycleOdds n k < 2 ^ k ∧
    cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n

/-- Critical affine descent is exactly strict numerical descent. -/
theorem criticalDescentAt_iff_orbit_lt (n k : ℕ) :
    CriticalDescentAt n k ↔ acceleratedOrbit n k < n := by
  have hpow : 0 < 2 ^ k := pow_pos (by norm_num) k
  have haff := affine_identity n k
  constructor
  · rintro ⟨hcrit, hcorr⟩
    by_contra hnot
    have hnx : n ≤ acceleratedOrbit n k := Nat.le_of_not_gt hnot
    have hmul := Nat.mul_le_mul_left (2 ^ k) hnx
    have hsplit :
        (2 ^ k - 3 ^ cycleOdds n k) * n + 3 ^ cycleOdds n k * n =
          2 ^ k * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hcrit)]
    omega
  · intro hdesc
    have hmul : 2 ^ k * acceleratedOrbit n k < 2 ^ k * n :=
      (Nat.mul_lt_mul_left hpow).mpr hdesc
    have hcrit : 3 ^ cycleOdds n k < 2 ^ k := by
      by_contra hnot
      have hle : 2 ^ k ≤ 3 ^ cycleOdds n k := Nat.le_of_not_gt hnot
      have hmuln : 2 ^ k * n ≤ 3 ^ cycleOdds n k * n :=
        Nat.mul_le_mul_right n hle
      omega
    refine ⟨hcrit, ?_⟩
    have hsplit :
        (2 ^ k - 3 ^ cycleOdds n k) * n + 3 ^ cycleOdds n k * n =
          2 ^ k * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hcrit)]
    omega

/-- `[H]` The survivor-tree residual at cutoff `N₀`. It quantifies over the
current input, requires a strictly positive time, and asserts descent below
that same input. There is no time window, later-block condition, or auxiliary
non-growth hypothesis.  The tree predicate is used rather than the strictly
larger literal `Survives16` predicate. -/
def HighOddDensityResidue16Conjecture (N₀ : ℕ) : Prop :=
  ∀ n : ℕ, N₀ ≤ n → TreeSurvives16 (n % 65536) →
    ∃ k : ℕ, 1 ≤ k ∧ CriticalDescentAt n k

/-- Numerical-descent form of the sixteen-step tree residual. -/
def SurvivorValueDescent16 (N₀ : ℕ) : Prop :=
  ∀ n : ℕ, N₀ ≤ n → TreeSurvives16 (n % 65536) →
    ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n

theorem highOddDensity16_iff_survivorValueDescent (N₀ : ℕ) :
    HighOddDensityResidue16Conjecture N₀ ↔ SurvivorValueDescent16 N₀ := by
  constructor
  · intro h n hn hsurvive
    obtain ⟨k, hk, hcrit⟩ := h n hn hsurvive
    exact ⟨k, hk, (criticalDescentAt_iff_orbit_lt n k).mp hcrit⟩
  · intro h n hn hsurvive
    obtain ⟨k, hk, hdesc⟩ := h n hn hsurvive
    exact ⟨k, hk, (criticalDescentAt_iff_orbit_lt n k).mpr hdesc⟩

/-- The exact Level-9 survivor residual, restated over the same base map. -/
def HighOddDensityResidue256Conjecture : Prop :=
  ∀ n : ℕ, 505 ≤ n → Survives8 (n % 256) →
    ∃ k : ℕ, 1 ≤ k ∧ CriticalDescentAt n k

/-- `[P]` Finite large-input interface: outside the sixteen-step survivor
tree there is numerical descent from the current input within sixteen steps. -/
def SixteenStepDescentCertificate (N₀ : ℕ) : Prop :=
  ∀ n : ℕ, N₀ ≤ n → ¬ TreeSurvives16 (n % 65536) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ acceleratedOrbit n k < n

/-- `[P]` Finite small-input interface, with no artificial time bound. -/
def SmallDescentCertificate (N₀ : ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < N₀ →
    ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n

/-- Convert the joint non-descent theorem into the finite large-input interface.
Both survivor conclusions are used: their conjunction is precisely membership
in the survivor tree. -/
theorem sixteenStepDescentCertificate_of_nonDescent {N₀ : ℕ}
    (hjoint : ∀ n : ℕ, N₀ ≤ n →
      n ≤ acceleratedOrbit n 8 → n ≤ acceleratedOrbit n 16 →
      Survives8 (n % 256) ∧ Survives16 (n % 65536)) :
    SixteenStepDescentCertificate N₀ := by
  intro n hn hsurvive
  by_cases h8 : acceleratedOrbit n 8 < n
  · exact ⟨8, by omega, by omega, h8⟩
  by_cases h16 : acceleratedOrbit n 16 < n
  · exact ⟨16, by omega, le_rfl, h16⟩
  have h := hjoint n hn (Nat.le_of_not_gt h8) (Nat.le_of_not_gt h16)
  exact False.elim (hsurvive ((treeSurvives16_mod_iff n).mpr h))

/-- `[C]` At every large input, either the residual applies or the finite
sixteen-step certificate applies. -/
theorem large_value_descent_of_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hH : HighOddDensityResidue16Conjecture N₀) :
    ∀ n : ℕ, N₀ ≤ n → ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n := by
  intro n hn
  by_cases hsurvive : TreeSurvives16 (n % 65536)
  · obtain ⟨k, hk, hcrit⟩ := hH n hn hsurvive
    exact ⟨k, hk, (criticalDescentAt_iff_orbit_lt n k).mp hcrit⟩
  · obtain ⟨k, hk, _hk16, hdesc⟩ := hfinite n hn hsurvive
    exact ⟨k, hk, hdesc⟩

/-- The canonical Level-8/9 size-or-value carry proposition. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨ acceleratedOrbit n k < n)

/-- Accelerated Collatz convergence, used only as a conditional conclusion or
as an explicit hypothesis in converse statements. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, acceleratedOrbit n k = 1

/-- `[C]` The finite certificates and `[H]` imply carry non-persistence. -/
theorem carryOverflowNonPersistence_of_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀)
    (hH : HighOddDensityResidue16Conjecture N₀) :
    CarryOverflowNonPersistence := by
  intro n hn3
  by_cases hn : N₀ ≤ n
  · obtain ⟨k, hk, hdesc⟩ := large_value_descent_of_highOddDensity16 hfinite hH n hn
    exact ⟨k, hk, Or.inr hdesc⟩
  · obtain ⟨k, hk, hdesc⟩ := hsmall n hn3 (by omega)
    exact ⟨k, hk, Or.inr hdesc⟩

/-- A smaller binary size implies a smaller natural value. -/
theorem lt_of_size_lt {a b : ℕ} (h : Nat.size a < Nat.size b) : a < b := by
  by_contra hab
  have hba : b ≤ a := by omega
  exact (Nat.not_le_of_gt h) (Nat.size_le_size hba)

/-- Positive-time numerical descent at every value greater than one. -/
def StrictNumericalDescent : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ acceleratedOrbit n k < n

theorem strictNumericalDescent_of_carry
    (hcarry : CarryOverflowNonPersistence) : StrictNumericalDescent := by
  intro n hn
  by_cases hn2 : n = 2
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    norm_num [acceleratedOrbit, acceleratedStep]
  · obtain ⟨k, hk, hsize | hvalue⟩ := hcarry n (by omega)
    · exact ⟨k, by omega, lt_of_size_lt hsize⟩
    · exact ⟨k, by omega, hvalue⟩

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : Even n
  · rw [acceleratedStep_of_even h]
    obtain ⟨q, hq⟩ := h
    rw [hq]
    exact Nat.div_pos (by omega) (by norm_num)
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [acceleratedStep_of_odd ho]
    exact Nat.div_pos (by omega) (by norm_num)

theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact acceleratedStep_pos ih

/-- `[C]` Well-founded numerical descent gives arrival at one. -/
theorem acceleratedCollatz_of_carry (hcarry : CarryOverflowNonPersistence) :
    AcceleratedCollatzConjecture := by
  have hdesc := strictNumericalDescent_of_carry hcarry
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      obtain ⟨k, _hk, hkn⟩ := hdesc n (by omega)
      obtain ⟨j, hj⟩ := ih (acceleratedOrbit n k) hkn
        (acceleratedOrbit_pos hn k)
      refine ⟨k + j, ?_⟩
      rw [acceleratedOrbit_add, hj]

/-- `[C]` Full conditional closure from the sixteen-step residual. -/
theorem acceleratedCollatz_of_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀)
    (hH : HighOddDensityResidue16Conjecture N₀) :
    AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_carry
    (carryOverflowNonPersistence_of_highOddDensity16 hfinite hsmall hH)

/-- `[C]` Convergence implies carry non-persistence. -/
theorem carryOverflowNonPersistence_of_acceleratedCollatz
    (hconv : AcceleratedCollatzConjecture) : CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hk⟩ := hconv n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, Or.inr (by rw [hk]; omega)⟩

theorem carryOverflowNonPersistence_iff_acceleratedCollatz :
    CarryOverflowNonPersistence ↔ AcceleratedCollatzConjecture :=
  ⟨acceleratedCollatz_of_carry, carryOverflowNonPersistence_of_acceleratedCollatz⟩

/-- `[C]` Convergence implies the sixteen-step residual at every cutoff.
For `n ≥ 2`, arrival at one supplies positive-time strict descent.  The cases
`n = 0` and `n = 1` cannot satisfy the survivor-tree premise, so no side
condition `1 < N₀` is needed. -/
theorem highOddDensity16_of_acceleratedCollatz_any_cutoff (N₀ : ℕ)
    (hconv : AcceleratedCollatzConjecture) :
    HighOddDensityResidue16Conjecture N₀ := by
  intro n hn hsurvive
  by_cases hn2 : 2 ≤ n
  · obtain ⟨k, hk⟩ := hconv n (by omega)
    have hkpos : 1 ≤ k := by
      by_contra hnot
      have hk0 : k = 0 := by omega
      subst k
      simp only [acceleratedOrbit_zero] at hk
      omega
    refine ⟨k, hkpos, (criticalDescentAt_iff_orbit_lt n k).mpr ?_⟩
    omega
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · exact False.elim ((by decide : ¬ TreeSurvives16 0) (by simpa using hsurvive))
    · exact False.elim ((by decide : ¬ TreeSurvives16 1) (by simpa using hsurvive))

/-- `[C]` Canonical converse, generalized to every cutoff. -/
theorem highOddDensity16_of_acceleratedCollatz {N₀ : ℕ}
    (hconv : AcceleratedCollatzConjecture) :
    HighOddDensityResidue16Conjecture N₀ :=
  highOddDensity16_of_acceleratedCollatz_any_cutoff N₀ hconv

/-- `[C]` Convergence implies the Level-9 residual. -/
theorem highOddDensity256_of_acceleratedCollatz
    (hconv : AcceleratedCollatzConjecture) :
    HighOddDensityResidue256Conjecture := by
  intro n hn _hsurvive
  obtain ⟨k, hk⟩ := hconv n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  refine ⟨k, hkpos, (criticalDescentAt_iff_orbit_lt n k).mpr ?_⟩
  omega

/-- `[C]` In particular, the new residual implies the exact Level-9 survivor
residual, not merely a later-good-block assertion. -/
theorem highOddDensity256_of_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀)
    (hH : HighOddDensityResidue16Conjecture N₀) :
    HighOddDensityResidue256Conjecture :=
  highOddDensity256_of_acceleratedCollatz
    (acceleratedCollatz_of_highOddDensity16 hfinite hsmall hH)

/-- `[C]` Modulo the two finite certificates, the new residual has exactly
accelerated-Collatz strength at every cutoff. -/
theorem highOddDensity16_iff_acceleratedCollatz {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀) :
    HighOddDensityResidue16Conjecture N₀ ↔ AcceleratedCollatzConjecture :=
  ⟨acceleratedCollatz_of_highOddDensity16 hfinite hsmall,
    highOddDensity16_of_acceleratedCollatz⟩

end CollatzSurvivorTree16.Bridge

/-! Canonical conditional API. The bridge's base and survivor declarations are
reducibly the algebra declarations above, so these adapters do not hide any
transport assumptions. -/
namespace CollatzSurvivorTree16

abbrev CriticalDescentAt (n k : ℕ) : Prop := Bridge.CriticalDescentAt n k
abbrev HighOddDensityResidue16Conjecture (N₀ : ℕ) : Prop :=
  Bridge.HighOddDensityResidue16Conjecture N₀
abbrev SurvivorValueDescent16 (N₀ : ℕ) : Prop := Bridge.SurvivorValueDescent16 N₀
abbrev HighOddDensityResidue256Conjecture : Prop :=
  Bridge.HighOddDensityResidue256Conjecture
abbrev SixteenStepDescentCertificate (N₀ : ℕ) : Prop :=
  Bridge.SixteenStepDescentCertificate N₀
abbrev SmallDescentCertificate (N₀ : ℕ) : Prop := Bridge.SmallDescentCertificate N₀
abbrev CarryOverflowNonPersistence : Prop := Bridge.CarryOverflowNonPersistence
abbrev AcceleratedCollatzConjecture : Prop := Bridge.AcceleratedCollatzConjecture
abbrev StrictNumericalDescent : Prop := Bridge.StrictNumericalDescent

theorem criticalDescentAt_iff_orbit_lt (n k : ℕ) :
    CriticalDescentAt n k ↔ acceleratedOrbit n k < n :=
  Bridge.criticalDescentAt_iff_orbit_lt n k

theorem treeSurvives16_mod_iff (n : ℕ) :
    TreeSurvives16 (n % 65536) ↔
      Survives8 (n % 256) ∧ Survives16 (n % 65536) :=
  Bridge.treeSurvives16_mod_iff n

theorem highOddDensity16_iff_survivorValueDescent (N₀ : ℕ) :
    HighOddDensityResidue16Conjecture N₀ ↔ SurvivorValueDescent16 N₀ :=
  Bridge.highOddDensity16_iff_survivorValueDescent N₀

theorem sixteenStepDescentCertificate_of_nonDescent {N₀ : ℕ}
    (hjoint : ∀ n : ℕ, N₀ ≤ n →
      n ≤ acceleratedOrbit n 8 → n ≤ acceleratedOrbit n 16 →
      Survives8 (n % 256) ∧ Survives16 (n % 65536)) :
    SixteenStepDescentCertificate N₀ :=
  Bridge.sixteenStepDescentCertificate_of_nonDescent hjoint

/-- Residue-form eight-step affine identity discharged by direction A. -/
theorem affine_identity8_residue (n : ℕ) :
    256 * acceleratedOrbit n 8 =
      3 ^ cycleOdds (n % 256) 8 * n + cycleCorrection (n % 256) 8 := by
  have hmod : n ≡ n % 256 [MOD 2 ^ 8] := by
    norm_num
    exact (Nat.mod_modEq n 256).symm
  have hS := cycleOdds_eq_of_modEq hmod
  have hC := cycleCorrection_eq_of_modEq hmod
  have h := affine_identity n 8
  norm_num at h ⊢
  rw [hS, hC] at h
  exact h

/-- Residue-form sixteen-step affine identity discharged by direction A. -/
theorem affine_identity16_residue (n : ℕ) :
    65536 * acceleratedOrbit n 16 =
      3 ^ cycleOdds (n % 65536) 16 * n + cycleCorrection (n % 65536) 16 := by
  have hmod : n ≡ n % 65536 [MOD 2 ^ 16] := by
    norm_num
    exact (Nat.mod_modEq n 65536).symm
  have hS := cycleOdds_eq_of_modEq hmod
  have hC := cycleCorrection_eq_of_modEq hmod
  have h := affine_identity n 16
  norm_num at h ⊢
  rw [hS, hC] at h
  exact h

theorem correctionRatioBound_attained :
    cycleOdds 65472 16 = 10 ∧ cycleCorrection 65472 16 = 3713600 :=
  Threshold.correctionRatioBound_attained

theorem uniform_base_cutoff_cannot_be_572 :
    ¬ (3 ^ cycleOdds 65472 16 * 572 + cycleCorrection 65472 16 <
      65536 * 572) := Threshold.uniform_base_cutoff_cannot_be_572

/-- Uniform joint threshold, with no affine or correction premise left open. -/
theorem survives8_and_survives16_of_not_descent_573 {n : ℕ} (hn : 573 ≤ n)
    (hnon8 : n ≤ acceleratedOrbit n 8) (hnon16 : n ≤ acceleratedOrbit n 16) :
    Survives8 (n % 256) ∧ Survives16 (n % 65536) :=
  Threshold.survives8_and_survives16_of_not_descent_573_affine
    affine_identity8_residue affine_identity16_residue hn hnon8 hnon16

/-- Exact joint threshold `3`, likewise fully discharged. -/
theorem survives8_and_survives16_of_not_descent {n : ℕ} (hn : 3 ≤ n)
    (hnon8 : n ≤ acceleratedOrbit n 8) (hnon16 : n ≤ acceleratedOrbit n 16) :
    Survives8 (n % 256) ∧ Survives16 (n % 65536) :=
  Threshold.survives8_and_survives16_of_not_descent_affine
    affine_identity8_residue affine_identity16_residue hn hnon8 hnon16

theorem counterexample_2 :
    2 ≤ acceleratedOrbit 2 16 ∧ ¬ Survives16 (2 % 65536) :=
  Threshold.counterexample_2

theorem counterexample_both_2 :
    2 ≤ acceleratedOrbit 2 8 ∧ 2 ≤ acceleratedOrbit 2 16 ∧
      ¬ (Survives8 (2 % 256) ∧ Survives16 (2 % 65536)) :=
  Threshold.counterexample_both_2

/-- Proved finite large-input interface at the uniform cutoff. -/
theorem sixteenStepDescentCertificate_573 : SixteenStepDescentCertificate 573 :=
  sixteenStepDescentCertificate_of_nonDescent
    (fun _ hn => survives8_and_survives16_of_not_descent_573 hn)

/-- Proved finite large-input interface at cutoff `3`, obtained from the
fixed-time joint non-descent theorem. -/
theorem sixteenStepDescentCertificate_3 : SixteenStepDescentCertificate 3 :=
  sixteenStepDescentCertificate_of_nonDescent
    (fun _ hn => survives8_and_survives16_of_not_descent hn)

/-- The eight ordinary-decide chunks prove the small base below `573`. -/
theorem smallDescentCertificate_573 : SmallDescentCertificate 573 := by
  intro n hn3 hn
  obtain ⟨k, hk, _hk64, hdesc⟩ := Threshold.small_value_descent hn3 hn
  exact ⟨k, hk, hdesc⟩

/-- The small base below cutoff `3` is empty. -/
theorem smallDescentCertificate_3 : SmallDescentCertificate 3 := by
  intro _ hn3 hn
  omega

/-- Proved finite large-input interface at cutoff `2`: input `2` descends in
one step, and every larger input uses the certificate at cutoff `3`. -/
theorem sixteenStepDescentCertificate_2 : SixteenStepDescentCertificate 2 := by
  intro n hn htree
  by_cases hn2 : n = 2
  · subst n
    exact ⟨1, by decide, by decide, by decide⟩
  · exact sixteenStepDescentCertificate_3 n (by omega) htree

/-- The small-input companion at cutoff `2` is empty. -/
theorem smallDescentCertificate_2 : SmallDescentCertificate 2 := by
  intro n hn3 hn2
  omega

/-- Cutoff `0` cannot have the finite certificate: `0` never descends below `0`. -/
theorem not_sixteenStepDescentCertificate_0 :
    ¬ SixteenStepDescentCertificate 0 := by
  intro h
  obtain ⟨_k, _hk, _hk16, hdesc⟩ := h 0 (by decide) (by decide)
  exact Nat.not_lt_zero _ hdesc

/-- Cutoff `1` cannot have it either: positive orbits cannot descend below `1`. -/
theorem not_sixteenStepDescentCertificate_1 :
    ¬ SixteenStepDescentCertificate 1 := by
  intro h
  obtain ⟨k, _hk, _hk16, hdesc⟩ := h 1 (by decide) (by decide)
  have hpos := Bridge.acceleratedOrbit_pos (n := 1) (by decide) k
  omega

theorem large_value_descent_of_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hH : HighOddDensityResidue16Conjecture N₀) :
    ∀ n : ℕ, N₀ ≤ n → ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n :=
  Bridge.large_value_descent_of_highOddDensity16 hfinite hH

theorem carryOverflowNonPersistence_of_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀)
    (hH : HighOddDensityResidue16Conjecture N₀) : CarryOverflowNonPersistence :=
  Bridge.carryOverflowNonPersistence_of_highOddDensity16 hfinite hsmall hH

theorem acceleratedCollatz_of_carry (hcarry : CarryOverflowNonPersistence) :
    AcceleratedCollatzConjecture := Bridge.acceleratedCollatz_of_carry hcarry

theorem acceleratedCollatz_of_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀)
    (hH : HighOddDensityResidue16Conjecture N₀) : AcceleratedCollatzConjecture :=
  Bridge.acceleratedCollatz_of_highOddDensity16 hfinite hsmall hH

theorem carryOverflowNonPersistence_of_acceleratedCollatz
    (hconv : AcceleratedCollatzConjecture) : CarryOverflowNonPersistence :=
  Bridge.carryOverflowNonPersistence_of_acceleratedCollatz hconv

theorem carryOverflowNonPersistence_iff_acceleratedCollatz :
    CarryOverflowNonPersistence ↔ AcceleratedCollatzConjecture :=
  Bridge.carryOverflowNonPersistence_iff_acceleratedCollatz

/-- `[C]` Convergence implies the residual at every cutoff. -/
theorem highOddDensity16_of_acceleratedCollatz_any_cutoff (N₀ : ℕ)
    (hconv : AcceleratedCollatzConjecture) : HighOddDensityResidue16Conjecture N₀ :=
  Bridge.highOddDensity16_of_acceleratedCollatz_any_cutoff N₀ hconv

/-- `[C]` Canonical converse with no cutoff side condition. -/
theorem highOddDensity16_of_acceleratedCollatz {N₀ : ℕ}
    (hconv : AcceleratedCollatzConjecture) : HighOddDensityResidue16Conjecture N₀ :=
  highOddDensity16_of_acceleratedCollatz_any_cutoff N₀ hconv

theorem highOddDensity256_of_acceleratedCollatz
    (hconv : AcceleratedCollatzConjecture) : HighOddDensityResidue256Conjecture :=
  Bridge.highOddDensity256_of_acceleratedCollatz hconv

theorem highOddDensity256_of_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀)
    (hH : HighOddDensityResidue16Conjecture N₀) : HighOddDensityResidue256Conjecture :=
  Bridge.highOddDensity256_of_highOddDensity16 hfinite hsmall hH

theorem highOddDensity16_iff_acceleratedCollatz {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀) :
    HighOddDensityResidue16Conjecture N₀ ↔ AcceleratedCollatzConjecture :=
  Bridge.highOddDensity16_iff_acceleratedCollatz hfinite hsmall

/-- Therefore `2` is the least cutoff for the existential finite-certificate
decomposition.  The distinct fixed-times `8`/`16` non-descent statement retains
its sharp cutoff `3`, with `2` as its counterexample. -/
theorem acceleratedCollatz_of_highOddDensity16_2
    (hH : HighOddDensityResidue16Conjecture 2) : AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_highOddDensity16
    sixteenStepDescentCertificate_2 smallDescentCertificate_2 hH

theorem highOddDensity16_iff_acceleratedCollatz_2 :
    HighOddDensityResidue16Conjecture 2 ↔ AcceleratedCollatzConjecture :=
  highOddDensity16_iff_acceleratedCollatz
    sixteenStepDescentCertificate_2 smallDescentCertificate_2

/-- `[H]` Literal-survivor residual: positive-time critical descent from the
current large input on every literal `Survives16` residue class. -/
def LiteralHighOddDensityResidue16Conjecture (N₀ : ℕ) : Prop :=
  ∀ n : ℕ, N₀ ≤ n → Survives16 (n % 65536) →
    ∃ k : ℕ, 1 ≤ k ∧ CriticalDescentAt n k

/-- Numerical-descent form of the literal-survivor residual. -/
def LiteralSurvivorValueDescent16 (N₀ : ℕ) : Prop :=
  ∀ n : ℕ, N₀ ≤ n → Survives16 (n % 65536) →
    ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n

theorem literalHighOddDensity16_iff_survivorValueDescent (N₀ : ℕ) :
    LiteralHighOddDensityResidue16Conjecture N₀ ↔
      LiteralSurvivorValueDescent16 N₀ := by
  constructor
  · intro h n hn hs
    obtain ⟨k, hk, hcrit⟩ := h n hn hs
    exact ⟨k, hk, (criticalDescentAt_iff_orbit_lt n k).mp hcrit⟩
  · intro h n hn hs
    obtain ⟨k, hk, hdesc⟩ := h n hn hs
    exact ⟨k, hk, (criticalDescentAt_iff_orbit_lt n k).mpr hdesc⟩

/-- The literal residual restricts to the actual survivor tree. -/
theorem highOddDensity16_of_literalHighOddDensity16 {N₀ : ℕ}
    (hH : LiteralHighOddDensityResidue16Conjecture N₀) :
    HighOddDensityResidue16Conjecture N₀ := by
  intro n hn hs
  exact hH n hn hs.2

/-- Outside the tree the finite certificate supplies descent, so the tree
residual also covers every literal survivor class. -/
theorem literalHighOddDensity16_of_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hH : HighOddDensityResidue16Conjecture N₀) :
    LiteralHighOddDensityResidue16Conjecture N₀ := by
  intro n hn hs
  by_cases ht : TreeSurvives16 (n % 65536)
  · exact hH n hn ht
  · obtain ⟨k, hk, _hk16, hdesc⟩ := hfinite n hn ht
    exact ⟨k, hk, (criticalDescentAt_iff_orbit_lt n k).mpr hdesc⟩

theorem literalHighOddDensity16_iff_highOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀) :
    LiteralHighOddDensityResidue16Conjecture N₀ ↔
      HighOddDensityResidue16Conjecture N₀ :=
  ⟨highOddDensity16_of_literalHighOddDensity16,
    literalHighOddDensity16_of_highOddDensity16 hfinite⟩

/-- `[C]` Full conditional closure from the literal-survivor residual. -/
theorem acceleratedCollatz_of_literalHighOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀)
    (hH : LiteralHighOddDensityResidue16Conjecture N₀) :
    AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_highOddDensity16 hfinite hsmall
    (highOddDensity16_of_literalHighOddDensity16 hH)

/-- `[C]` The literal residual implies the Level-9 survivor residual. -/
theorem highOddDensity256_of_literalHighOddDensity16 {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀)
    (hH : LiteralHighOddDensityResidue16Conjecture N₀) :
    HighOddDensityResidue256Conjecture :=
  highOddDensity256_of_highOddDensity16 hfinite hsmall
    (highOddDensity16_of_literalHighOddDensity16 hH)

/-- `[C]` Convergence gives the literal residual at every cutoff.  Inputs
`0` and `1` do not satisfy `Survives16`; inputs at least two descend when they
reach one, so no cutoff side condition is needed. -/
theorem literalHighOddDensity16_of_acceleratedCollatz {N₀ : ℕ}
    (hconv : AcceleratedCollatzConjecture) :
    LiteralHighOddDensityResidue16Conjecture N₀ := by
  intro n hn hsurvive
  by_cases hn2 : 2 ≤ n
  · obtain ⟨k, hk⟩ := hconv n (by omega)
    have hkpos : 1 ≤ k := by
      by_contra hnot
      have hk0 : k = 0 := by omega
      subst k
      simp only [acceleratedOrbit_zero] at hk
      omega
    exact ⟨k, hkpos, (criticalDescentAt_iff_orbit_lt n k).mpr (by omega)⟩
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · exact False.elim ((by decide : ¬ Survives16 0) (by simpa using hsurvive))
    · exact False.elim ((by decide : ¬ Survives16 1) (by simpa using hsurvive))

/-- `[C]` The literal residual also has exactly Collatz strength modulo the
two proved finite certificates, at every cutoff. -/
theorem literalHighOddDensity16_iff_acceleratedCollatz {N₀ : ℕ}
    (hfinite : SixteenStepDescentCertificate N₀)
    (hsmall : SmallDescentCertificate N₀) :
    LiteralHighOddDensityResidue16Conjecture N₀ ↔ AcceleratedCollatzConjecture :=
  ⟨acceleratedCollatz_of_literalHighOddDensity16 hfinite hsmall,
    literalHighOddDensity16_of_acceleratedCollatz⟩

/-- `[C]` One-argument conditional closure at the uniform cutoff: the finite
large and small certificates are already proved. -/
theorem acceleratedCollatz_of_highOddDensity16_573
    (hH : HighOddDensityResidue16Conjecture 573) : AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_highOddDensity16
    sixteenStepDescentCertificate_573 smallDescentCertificate_573 hH

theorem carryOverflowNonPersistence_of_highOddDensity16_573
    (hH : HighOddDensityResidue16Conjecture 573) : CarryOverflowNonPersistence :=
  carryOverflowNonPersistence_of_highOddDensity16
    sixteenStepDescentCertificate_573 smallDescentCertificate_573 hH

theorem highOddDensity256_of_highOddDensity16_573
    (hH : HighOddDensityResidue16Conjecture 573) : HighOddDensityResidue256Conjecture :=
  highOddDensity256_of_highOddDensity16
    sixteenStepDescentCertificate_573 smallDescentCertificate_573 hH

theorem highOddDensity16_iff_acceleratedCollatz_573 :
    HighOddDensityResidue16Conjecture 573 ↔ AcceleratedCollatzConjecture :=
  highOddDensity16_iff_acceleratedCollatz
    sixteenStepDescentCertificate_573 smallDescentCertificate_573

/-- `[C]` Literal-survivor one-argument conditional closure. -/
theorem acceleratedCollatz_of_literalHighOddDensity16_573
    (hH : LiteralHighOddDensityResidue16Conjecture 573) :
    AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_literalHighOddDensity16
    sixteenStepDescentCertificate_573 smallDescentCertificate_573 hH

theorem literalHighOddDensity16_iff_acceleratedCollatz_573 :
    LiteralHighOddDensityResidue16Conjecture 573 ↔ AcceleratedCollatzConjecture :=
  literalHighOddDensity16_iff_acceleratedCollatz
    sixteenStepDescentCertificate_573 smallDescentCertificate_573

/-- `[C]` The closure at cutoff `3`, the sharp cutoff for the distinct
fixed-times `8`/`16` joint non-descent theorem.  For the existential
sixteen-step certificate and its decomposition, the exact least cutoff is `2`;
see `sixteenStepDescentCertificate_2` and `highOddDensity16_iff_acceleratedCollatz_2`. -/
theorem acceleratedCollatz_of_highOddDensity16_exact
    (hH : HighOddDensityResidue16Conjecture 3) : AcceleratedCollatzConjecture :=
  acceleratedCollatz_of_highOddDensity16
    sixteenStepDescentCertificate_3 smallDescentCertificate_3 hH

theorem highOddDensity16_iff_acceleratedCollatz_exact :
    HighOddDensityResidue16Conjecture 3 ↔ AcceleratedCollatzConjecture :=
  highOddDensity16_iff_acceleratedCollatz
    sixteenStepDescentCertificate_3 smallDescentCertificate_3

end CollatzSurvivorTree16

/-! Exact finite data for the accelerated 16-step residue tree. -/

set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace CollatzSurvivorTree16.Kernel

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Numerical data obtained by following one concrete parity word. -/
structure ResidueProfile where
  odds : ℕ
  correction : ℕ
  terminal : ℕ
  deriving DecidableEq

/-- Reverse structural recursion for concrete affine/parity data. -/
def residueProfile (n : ℕ) : ℕ → ResidueProfile
  | 0 => ⟨0, 0, n⟩
  | k + 1 =>
      let d := residueProfile (acceleratedStep n) k
      if Even n then
        ⟨d.odds, 2 * d.correction, d.terminal⟩
      else
        ⟨d.odds + 1, 2 * d.correction + 3 ^ d.odds, d.terminal⟩

/-- Odds-only structural recursion, suitable for small ordinary-kernel certificates. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let d := cycleOdds (acceleratedStep n) k
      if Even n then d else d + 1

/-- The executable recursion is exactly the odd-count projection of the Level-9 profile. -/
theorem cycleOdds_eq_profile (n : ℕ) (k : ℕ) :
    cycleOdds n k = (residueProfile n k).odds := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      simp only [cycleOdds, residueProfile]
      rw [ih]
      split <;> rfl

/-- The canonical forward odd-count recursion, included as an integration adapter. -/
def forwardCycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => forwardCycleOdds n k + if Odd (acceleratedOrbit n k) then 1 else 0

/-- The reverse orbit recurrence used by the block-addition proof. -/
theorem acceleratedOrbit_succ_reverse (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

/-- Odd counts add over consecutive blocks for the executable recursion. -/
theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j + cycleOdds (acceleratedOrbit n j) k := by
  induction j generalizing n with
  | zero => simp [cycleOdds, acceleratedOrbit]
  | succ j ih =>
      rw [show j + 1 + k = (j + k) + 1 by omega]
      simp only [cycleOdds]
      rw [ih, acceleratedOrbit_succ_reverse]
      by_cases h : Even n
      · simp [h]
      · simp [h, Nat.add_assoc]
        omega

/-- The executable odd count is exactly the canonical forward odd count. -/
theorem cycleOdds_eq_forward (n : ℕ) (k : ℕ) :
    cycleOdds n k = forwardCycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [cycleOdds_add]
      simp only [forwardCycleOdds, ← ih]
      congr 1
      by_cases h : Odd (acceleratedOrbit n k)
      · have hn : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr h
        simp [cycleOdds, h, hn]
      · have he : Even (acceleratedOrbit n k) := Nat.not_odd_iff_even.mp h
        simp [cycleOdds, h, he]

/-- Affine correction in the corresponding exact affine identity. -/
def affineCorrection (n : ℕ) (k : ℕ) : ℕ := (residueProfile n k).correction

/-- The Level-9 eight-step parent predicate. -/
def Survives8 (r : ℕ) : Prop := 6 ≤ cycleOdds r 8

/-- The raw sixteen-step predicate stated in the original brief. -/
def Survives16 (x : ℕ) : Prop := 11 ≤ cycleOdds x 16

instance survives8Decidable (r : ℕ) : Decidable (Survives8 r) :=
  inferInstanceAs (Decidable (6 ≤ cycleOdds r 8))

instance survives16Decidable (x : ℕ) : Decidable (Survives16 x) :=
  inferInstanceAs (Decidable (11 ≤ cycleOdds x 16))

/-- Boolean form of the raw sixteen-step classifier. -/
def survives16b (x : ℕ) : Bool := decide (Survives16 x)

/-- A counterexample to the claimed raw 16-to-8 hierarchy. -/
theorem counterexample_73 :
    Survives16 73 ∧ ¬ Survives8 (73 % 256) := by decide

/-- The claimed hierarchy is therefore false as a universal statement. -/
theorem not_survives16_implies_survives8 :
    ¬ ∀ x : ℕ, Survives16 x → Survives8 (x % 256) := by
  intro h
  exact counterexample_73.2 (h 73 counterexample_73.1)

/-- Corrected tree predicate: retain only children of the 37 surviving parents. -/
def TreeSurvives16 (x : ℕ) : Prop := Survives8 (x % 256) ∧ Survives16 x

instance treeSurvives16Decidable (x : ℕ) : Decidable (TreeSurvives16 x) :=
  inferInstanceAs (Decidable (Survives8 (x % 256) ∧ Survives16 x))

/-- The corrected predicate has the requested parent-hierarchy projection. -/
theorem treeSurvives16_implies_survives8 {x : ℕ} (h : TreeSurvives16 x) :
    Survives8 (x % 256) := h.1

/-- The corrected predicate implies the raw predicate. -/
theorem treeSurvives16_implies_survives16 {x : ℕ} (h : TreeSurvives16 x) :
    Survives16 x := h.2

/-- Count a generic predicate in consecutive blocks, without deciding one large goal. -/
def countBlocks (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) : ℕ :=
  ((List.range a).map (fun r => Nat.count (fun q => p (b * r + q)) b)).sum

/-- Exact block decomposition of `Nat.count`. -/
theorem countBlocks_eq (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) :
    Nat.count p (a * b) = countBlocks p a b := by
  induction a with
  | zero => simp [countBlocks]
  | succ a ih =>
      rw [Nat.succ_mul, Nat.count_add, ih]
      simp only [countBlocks, List.range_succ, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
      congr 1
      simp [Nat.mul_comm]

/-- One raw chunk of 256 consecutive residues. -/
def rawChunkCount (r : ℕ) : ℕ :=
  Nat.count (fun q => Survives16 (256 * r + q)) 256

/-- The raw count over all residues is the sum of 256 independently checked chunks. -/
theorem raw_count_eq_chunks :
    Nat.count Survives16 65536 = ((List.range 256).map rawChunkCount).sum := by
  rw [show 65536 = 256 * 256 by decide, countBlocks_eq]
  rfl

/-- Explicit list of the 37 surviving parents modulo 256. -/
def parentResidues : List ℕ :=
  [27, 31, 41, 47, 54, 55, 62, 63, 71, 82, 83, 91, 103, 111, 121, 126, 127,
   137, 155, 159, 167, 169, 191, 206, 207, 222, 223, 225, 231, 233, 235, 239,
   251, 252, 253, 254, 255]

/-- The explicit parent list is exactly the kernel-computed eight-step filtration. -/
theorem parent_filter_eq :
    (List.range 256).filter (fun r => decide (Survives8 r)) = parentResidues := by
  decide

/-- There are exactly 37 surviving parents. -/
theorem parent_count : parentResidues.length = 37 := by decide

-- BEGIN GENERATED CERTIFICATES
/-- Ordinary-kernel certificate for raw consecutive chunk 0. -/
theorem rawChunkCount_0 : rawChunkCount 0 = 41 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 1. -/
theorem rawChunkCount_1 : rawChunkCount 1 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 2. -/
theorem rawChunkCount_2 : rawChunkCount 2 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 3. -/
theorem rawChunkCount_3 : rawChunkCount 3 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 4. -/
theorem rawChunkCount_4 : rawChunkCount 4 = 19 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 5. -/
theorem rawChunkCount_5 : rawChunkCount 5 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 6. -/
theorem rawChunkCount_6 : rawChunkCount 6 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 7. -/
theorem rawChunkCount_7 : rawChunkCount 7 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 8. -/
theorem rawChunkCount_8 : rawChunkCount 8 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 9. -/
theorem rawChunkCount_9 : rawChunkCount 9 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 10. -/
theorem rawChunkCount_10 : rawChunkCount 10 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 11. -/
theorem rawChunkCount_11 : rawChunkCount 11 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 12. -/
theorem rawChunkCount_12 : rawChunkCount 12 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 13. -/
theorem rawChunkCount_13 : rawChunkCount 13 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 14. -/
theorem rawChunkCount_14 : rawChunkCount 14 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 15. -/
theorem rawChunkCount_15 : rawChunkCount 15 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 16. -/
theorem rawChunkCount_16 : rawChunkCount 16 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 17. -/
theorem rawChunkCount_17 : rawChunkCount 17 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 18. -/
theorem rawChunkCount_18 : rawChunkCount 18 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 19. -/
theorem rawChunkCount_19 : rawChunkCount 19 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 20. -/
theorem rawChunkCount_20 : rawChunkCount 20 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 21. -/
theorem rawChunkCount_21 : rawChunkCount 21 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 22. -/
theorem rawChunkCount_22 : rawChunkCount 22 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 23. -/
theorem rawChunkCount_23 : rawChunkCount 23 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 24. -/
theorem rawChunkCount_24 : rawChunkCount 24 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 25. -/
theorem rawChunkCount_25 : rawChunkCount 25 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 26. -/
theorem rawChunkCount_26 : rawChunkCount 26 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 27. -/
theorem rawChunkCount_27 : rawChunkCount 27 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 28. -/
theorem rawChunkCount_28 : rawChunkCount 28 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 29. -/
theorem rawChunkCount_29 : rawChunkCount 29 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 30. -/
theorem rawChunkCount_30 : rawChunkCount 30 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 31. -/
theorem rawChunkCount_31 : rawChunkCount 31 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 32. -/
theorem rawChunkCount_32 : rawChunkCount 32 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 33. -/
theorem rawChunkCount_33 : rawChunkCount 33 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 34. -/
theorem rawChunkCount_34 : rawChunkCount 34 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 35. -/
theorem rawChunkCount_35 : rawChunkCount 35 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 36. -/
theorem rawChunkCount_36 : rawChunkCount 36 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 37. -/
theorem rawChunkCount_37 : rawChunkCount 37 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 38. -/
theorem rawChunkCount_38 : rawChunkCount 38 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 39. -/
theorem rawChunkCount_39 : rawChunkCount 39 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 40. -/
theorem rawChunkCount_40 : rawChunkCount 40 = 36 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 41. -/
theorem rawChunkCount_41 : rawChunkCount 41 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 42. -/
theorem rawChunkCount_42 : rawChunkCount 42 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 43. -/
theorem rawChunkCount_43 : rawChunkCount 43 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 44. -/
theorem rawChunkCount_44 : rawChunkCount 44 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 45. -/
theorem rawChunkCount_45 : rawChunkCount 45 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 46. -/
theorem rawChunkCount_46 : rawChunkCount 46 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 47. -/
theorem rawChunkCount_47 : rawChunkCount 47 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 48. -/
theorem rawChunkCount_48 : rawChunkCount 48 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 49. -/
theorem rawChunkCount_49 : rawChunkCount 49 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 50. -/
theorem rawChunkCount_50 : rawChunkCount 50 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 51. -/
theorem rawChunkCount_51 : rawChunkCount 51 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 52. -/
theorem rawChunkCount_52 : rawChunkCount 52 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 53. -/
theorem rawChunkCount_53 : rawChunkCount 53 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 54. -/
theorem rawChunkCount_54 : rawChunkCount 54 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 55. -/
theorem rawChunkCount_55 : rawChunkCount 55 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 56. -/
theorem rawChunkCount_56 : rawChunkCount 56 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 57. -/
theorem rawChunkCount_57 : rawChunkCount 57 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 58. -/
theorem rawChunkCount_58 : rawChunkCount 58 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 59. -/
theorem rawChunkCount_59 : rawChunkCount 59 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 60. -/
theorem rawChunkCount_60 : rawChunkCount 60 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 61. -/
theorem rawChunkCount_61 : rawChunkCount 61 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 62. -/
theorem rawChunkCount_62 : rawChunkCount 62 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 63. -/
theorem rawChunkCount_63 : rawChunkCount 63 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 64. -/
theorem rawChunkCount_64 : rawChunkCount 64 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 65. -/
theorem rawChunkCount_65 : rawChunkCount 65 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 66. -/
theorem rawChunkCount_66 : rawChunkCount 66 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 67. -/
theorem rawChunkCount_67 : rawChunkCount 67 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 68. -/
theorem rawChunkCount_68 : rawChunkCount 68 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 69. -/
theorem rawChunkCount_69 : rawChunkCount 69 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 70. -/
theorem rawChunkCount_70 : rawChunkCount 70 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 71. -/
theorem rawChunkCount_71 : rawChunkCount 71 = 37 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 72. -/
theorem rawChunkCount_72 : rawChunkCount 72 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 73. -/
theorem rawChunkCount_73 : rawChunkCount 73 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 74. -/
theorem rawChunkCount_74 : rawChunkCount 74 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 75. -/
theorem rawChunkCount_75 : rawChunkCount 75 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 76. -/
theorem rawChunkCount_76 : rawChunkCount 76 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 77. -/
theorem rawChunkCount_77 : rawChunkCount 77 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 78. -/
theorem rawChunkCount_78 : rawChunkCount 78 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 79. -/
theorem rawChunkCount_79 : rawChunkCount 79 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 80. -/
theorem rawChunkCount_80 : rawChunkCount 80 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 81. -/
theorem rawChunkCount_81 : rawChunkCount 81 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 82. -/
theorem rawChunkCount_82 : rawChunkCount 82 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 83. -/
theorem rawChunkCount_83 : rawChunkCount 83 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 84. -/
theorem rawChunkCount_84 : rawChunkCount 84 = 17 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 85. -/
theorem rawChunkCount_85 : rawChunkCount 85 = 42 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 86. -/
theorem rawChunkCount_86 : rawChunkCount 86 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 87. -/
theorem rawChunkCount_87 : rawChunkCount 87 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 88. -/
theorem rawChunkCount_88 : rawChunkCount 88 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 89. -/
theorem rawChunkCount_89 : rawChunkCount 89 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 90. -/
theorem rawChunkCount_90 : rawChunkCount 90 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 91. -/
theorem rawChunkCount_91 : rawChunkCount 91 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 92. -/
theorem rawChunkCount_92 : rawChunkCount 92 = 17 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 93. -/
theorem rawChunkCount_93 : rawChunkCount 93 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 94. -/
theorem rawChunkCount_94 : rawChunkCount 94 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 95. -/
theorem rawChunkCount_95 : rawChunkCount 95 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 96. -/
theorem rawChunkCount_96 : rawChunkCount 96 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 97. -/
theorem rawChunkCount_97 : rawChunkCount 97 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 98. -/
theorem rawChunkCount_98 : rawChunkCount 98 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 99. -/
theorem rawChunkCount_99 : rawChunkCount 99 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 100. -/
theorem rawChunkCount_100 : rawChunkCount 100 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 101. -/
theorem rawChunkCount_101 : rawChunkCount 101 = 36 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 102. -/
theorem rawChunkCount_102 : rawChunkCount 102 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 103. -/
theorem rawChunkCount_103 : rawChunkCount 103 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 104. -/
theorem rawChunkCount_104 : rawChunkCount 104 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 105. -/
theorem rawChunkCount_105 : rawChunkCount 105 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 106. -/
theorem rawChunkCount_106 : rawChunkCount 106 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 107. -/
theorem rawChunkCount_107 : rawChunkCount 107 = 38 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 108. -/
theorem rawChunkCount_108 : rawChunkCount 108 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 109. -/
theorem rawChunkCount_109 : rawChunkCount 109 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 110. -/
theorem rawChunkCount_110 : rawChunkCount 110 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 111. -/
theorem rawChunkCount_111 : rawChunkCount 111 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 112. -/
theorem rawChunkCount_112 : rawChunkCount 112 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 113. -/
theorem rawChunkCount_113 : rawChunkCount 113 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 114. -/
theorem rawChunkCount_114 : rawChunkCount 114 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 115. -/
theorem rawChunkCount_115 : rawChunkCount 115 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 116. -/
theorem rawChunkCount_116 : rawChunkCount 116 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 117. -/
theorem rawChunkCount_117 : rawChunkCount 117 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 118. -/
theorem rawChunkCount_118 : rawChunkCount 118 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 119. -/
theorem rawChunkCount_119 : rawChunkCount 119 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 120. -/
theorem rawChunkCount_120 : rawChunkCount 120 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 121. -/
theorem rawChunkCount_121 : rawChunkCount 121 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 122. -/
theorem rawChunkCount_122 : rawChunkCount 122 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 123. -/
theorem rawChunkCount_123 : rawChunkCount 123 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 124. -/
theorem rawChunkCount_124 : rawChunkCount 124 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 125. -/
theorem rawChunkCount_125 : rawChunkCount 125 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 126. -/
theorem rawChunkCount_126 : rawChunkCount 126 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 127. -/
theorem rawChunkCount_127 : rawChunkCount 127 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 128. -/
theorem rawChunkCount_128 : rawChunkCount 128 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 129. -/
theorem rawChunkCount_129 : rawChunkCount 129 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 130. -/
theorem rawChunkCount_130 : rawChunkCount 130 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 131. -/
theorem rawChunkCount_131 : rawChunkCount 131 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 132. -/
theorem rawChunkCount_132 : rawChunkCount 132 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 133. -/
theorem rawChunkCount_133 : rawChunkCount 133 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 134. -/
theorem rawChunkCount_134 : rawChunkCount 134 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 135. -/
theorem rawChunkCount_135 : rawChunkCount 135 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 136. -/
theorem rawChunkCount_136 : rawChunkCount 136 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 137. -/
theorem rawChunkCount_137 : rawChunkCount 137 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 138. -/
theorem rawChunkCount_138 : rawChunkCount 138 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 139. -/
theorem rawChunkCount_139 : rawChunkCount 139 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 140. -/
theorem rawChunkCount_140 : rawChunkCount 140 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 141. -/
theorem rawChunkCount_141 : rawChunkCount 141 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 142. -/
theorem rawChunkCount_142 : rawChunkCount 142 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 143. -/
theorem rawChunkCount_143 : rawChunkCount 143 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 144. -/
theorem rawChunkCount_144 : rawChunkCount 144 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 145. -/
theorem rawChunkCount_145 : rawChunkCount 145 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 146. -/
theorem rawChunkCount_146 : rawChunkCount 146 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 147. -/
theorem rawChunkCount_147 : rawChunkCount 147 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 148. -/
theorem rawChunkCount_148 : rawChunkCount 148 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 149. -/
theorem rawChunkCount_149 : rawChunkCount 149 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 150. -/
theorem rawChunkCount_150 : rawChunkCount 150 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 151. -/
theorem rawChunkCount_151 : rawChunkCount 151 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 152. -/
theorem rawChunkCount_152 : rawChunkCount 152 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 153. -/
theorem rawChunkCount_153 : rawChunkCount 153 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 154. -/
theorem rawChunkCount_154 : rawChunkCount 154 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 155. -/
theorem rawChunkCount_155 : rawChunkCount 155 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 156. -/
theorem rawChunkCount_156 : rawChunkCount 156 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 157. -/
theorem rawChunkCount_157 : rawChunkCount 157 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 158. -/
theorem rawChunkCount_158 : rawChunkCount 158 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 159. -/
theorem rawChunkCount_159 : rawChunkCount 159 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 160. -/
theorem rawChunkCount_160 : rawChunkCount 160 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 161. -/
theorem rawChunkCount_161 : rawChunkCount 161 = 38 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 162. -/
theorem rawChunkCount_162 : rawChunkCount 162 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 163. -/
theorem rawChunkCount_163 : rawChunkCount 163 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 164. -/
theorem rawChunkCount_164 : rawChunkCount 164 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 165. -/
theorem rawChunkCount_165 : rawChunkCount 165 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 166. -/
theorem rawChunkCount_166 : rawChunkCount 166 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 167. -/
theorem rawChunkCount_167 : rawChunkCount 167 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 168. -/
theorem rawChunkCount_168 : rawChunkCount 168 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 169. -/
theorem rawChunkCount_169 : rawChunkCount 169 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 170. -/
theorem rawChunkCount_170 : rawChunkCount 170 = 37 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 171. -/
theorem rawChunkCount_171 : rawChunkCount 171 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 172. -/
theorem rawChunkCount_172 : rawChunkCount 172 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 173. -/
theorem rawChunkCount_173 : rawChunkCount 173 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 174. -/
theorem rawChunkCount_174 : rawChunkCount 174 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 175. -/
theorem rawChunkCount_175 : rawChunkCount 175 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 176. -/
theorem rawChunkCount_176 : rawChunkCount 176 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 177. -/
theorem rawChunkCount_177 : rawChunkCount 177 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 178. -/
theorem rawChunkCount_178 : rawChunkCount 178 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 179. -/
theorem rawChunkCount_179 : rawChunkCount 179 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 180. -/
theorem rawChunkCount_180 : rawChunkCount 180 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 181. -/
theorem rawChunkCount_181 : rawChunkCount 181 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 182. -/
theorem rawChunkCount_182 : rawChunkCount 182 = 19 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 183. -/
theorem rawChunkCount_183 : rawChunkCount 183 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 184. -/
theorem rawChunkCount_184 : rawChunkCount 184 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 185. -/
theorem rawChunkCount_185 : rawChunkCount 185 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 186. -/
theorem rawChunkCount_186 : rawChunkCount 186 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 187. -/
theorem rawChunkCount_187 : rawChunkCount 187 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 188. -/
theorem rawChunkCount_188 : rawChunkCount 188 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 189. -/
theorem rawChunkCount_189 : rawChunkCount 189 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 190. -/
theorem rawChunkCount_190 : rawChunkCount 190 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 191. -/
theorem rawChunkCount_191 : rawChunkCount 191 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 192. -/
theorem rawChunkCount_192 : rawChunkCount 192 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 193. -/
theorem rawChunkCount_193 : rawChunkCount 193 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 194. -/
theorem rawChunkCount_194 : rawChunkCount 194 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 195. -/
theorem rawChunkCount_195 : rawChunkCount 195 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 196. -/
theorem rawChunkCount_196 : rawChunkCount 196 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 197. -/
theorem rawChunkCount_197 : rawChunkCount 197 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 198. -/
theorem rawChunkCount_198 : rawChunkCount 198 = 19 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 199. -/
theorem rawChunkCount_199 : rawChunkCount 199 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 200. -/
theorem rawChunkCount_200 : rawChunkCount 200 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 201. -/
theorem rawChunkCount_201 : rawChunkCount 201 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 202. -/
theorem rawChunkCount_202 : rawChunkCount 202 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 203. -/
theorem rawChunkCount_203 : rawChunkCount 203 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 204. -/
theorem rawChunkCount_204 : rawChunkCount 204 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 205. -/
theorem rawChunkCount_205 : rawChunkCount 205 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 206. -/
theorem rawChunkCount_206 : rawChunkCount 206 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 207. -/
theorem rawChunkCount_207 : rawChunkCount 207 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 208. -/
theorem rawChunkCount_208 : rawChunkCount 208 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 209. -/
theorem rawChunkCount_209 : rawChunkCount 209 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 210. -/
theorem rawChunkCount_210 : rawChunkCount 210 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 211. -/
theorem rawChunkCount_211 : rawChunkCount 211 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 212. -/
theorem rawChunkCount_212 : rawChunkCount 212 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 213. -/
theorem rawChunkCount_213 : rawChunkCount 213 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 214. -/
theorem rawChunkCount_214 : rawChunkCount 214 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 215. -/
theorem rawChunkCount_215 : rawChunkCount 215 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 216. -/
theorem rawChunkCount_216 : rawChunkCount 216 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 217. -/
theorem rawChunkCount_217 : rawChunkCount 217 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 218. -/
theorem rawChunkCount_218 : rawChunkCount 218 = 30 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 219. -/
theorem rawChunkCount_219 : rawChunkCount 219 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 220. -/
theorem rawChunkCount_220 : rawChunkCount 220 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 221. -/
theorem rawChunkCount_221 : rawChunkCount 221 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 222. -/
theorem rawChunkCount_222 : rawChunkCount 222 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 223. -/
theorem rawChunkCount_223 : rawChunkCount 223 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 224. -/
theorem rawChunkCount_224 : rawChunkCount 224 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 225. -/
theorem rawChunkCount_225 : rawChunkCount 225 = 25 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 226. -/
theorem rawChunkCount_226 : rawChunkCount 226 = 20 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 227. -/
theorem rawChunkCount_227 : rawChunkCount 227 = 35 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 228. -/
theorem rawChunkCount_228 : rawChunkCount 228 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 229. -/
theorem rawChunkCount_229 : rawChunkCount 229 = 34 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 230. -/
theorem rawChunkCount_230 : rawChunkCount 230 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 231. -/
theorem rawChunkCount_231 : rawChunkCount 231 = 23 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 232. -/
theorem rawChunkCount_232 : rawChunkCount 232 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 233. -/
theorem rawChunkCount_233 : rawChunkCount 233 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 234. -/
theorem rawChunkCount_234 : rawChunkCount 234 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 235. -/
theorem rawChunkCount_235 : rawChunkCount 235 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 236. -/
theorem rawChunkCount_236 : rawChunkCount 236 = 24 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 237. -/
theorem rawChunkCount_237 : rawChunkCount 237 = 31 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 238. -/
theorem rawChunkCount_238 : rawChunkCount 238 = 22 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 239. -/
theorem rawChunkCount_239 : rawChunkCount 239 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 240. -/
theorem rawChunkCount_240 : rawChunkCount 240 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 241. -/
theorem rawChunkCount_241 : rawChunkCount 241 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 242. -/
theorem rawChunkCount_242 : rawChunkCount 242 = 32 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 243. -/
theorem rawChunkCount_243 : rawChunkCount 243 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 244. -/
theorem rawChunkCount_244 : rawChunkCount 244 = 18 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 245. -/
theorem rawChunkCount_245 : rawChunkCount 245 = 28 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 246. -/
theorem rawChunkCount_246 : rawChunkCount 246 = 33 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 247. -/
theorem rawChunkCount_247 : rawChunkCount 247 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 248. -/
theorem rawChunkCount_248 : rawChunkCount 248 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 249. -/
theorem rawChunkCount_249 : rawChunkCount 249 = 38 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 250. -/
theorem rawChunkCount_250 : rawChunkCount 250 = 26 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 251. -/
theorem rawChunkCount_251 : rawChunkCount 251 = 27 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 252. -/
theorem rawChunkCount_252 : rawChunkCount 252 = 29 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 253. -/
theorem rawChunkCount_253 : rawChunkCount 253 = 21 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 254. -/
theorem rawChunkCount_254 : rawChunkCount 254 = 17 := by decide
/-- Ordinary-kernel certificate for raw consecutive chunk 255. -/
theorem rawChunkCount_255 : rawChunkCount 255 = 28 := by decide

/-- The raw count is exactly 6885; this is the sum of the 256 small certificates. -/
theorem raw_count_exact : Nat.count Survives16 65536 = 6885 := by
  rw [raw_count_eq_chunks]
  change ([rawChunkCount 0, rawChunkCount 1, rawChunkCount 2, rawChunkCount 3, rawChunkCount 4, rawChunkCount 5, rawChunkCount 6, rawChunkCount 7, rawChunkCount 8, rawChunkCount 9, rawChunkCount 10, rawChunkCount 11, rawChunkCount 12, rawChunkCount 13, rawChunkCount 14, rawChunkCount 15, rawChunkCount 16, rawChunkCount 17, rawChunkCount 18, rawChunkCount 19, rawChunkCount 20, rawChunkCount 21, rawChunkCount 22, rawChunkCount 23, rawChunkCount 24, rawChunkCount 25, rawChunkCount 26, rawChunkCount 27, rawChunkCount 28, rawChunkCount 29, rawChunkCount 30, rawChunkCount 31, rawChunkCount 32, rawChunkCount 33, rawChunkCount 34, rawChunkCount 35, rawChunkCount 36, rawChunkCount 37, rawChunkCount 38, rawChunkCount 39, rawChunkCount 40, rawChunkCount 41, rawChunkCount 42, rawChunkCount 43, rawChunkCount 44, rawChunkCount 45, rawChunkCount 46, rawChunkCount 47, rawChunkCount 48, rawChunkCount 49, rawChunkCount 50, rawChunkCount 51, rawChunkCount 52, rawChunkCount 53, rawChunkCount 54, rawChunkCount 55, rawChunkCount 56, rawChunkCount 57, rawChunkCount 58, rawChunkCount 59, rawChunkCount 60, rawChunkCount 61, rawChunkCount 62, rawChunkCount 63, rawChunkCount 64, rawChunkCount 65, rawChunkCount 66, rawChunkCount 67, rawChunkCount 68, rawChunkCount 69, rawChunkCount 70, rawChunkCount 71, rawChunkCount 72, rawChunkCount 73, rawChunkCount 74, rawChunkCount 75, rawChunkCount 76, rawChunkCount 77, rawChunkCount 78, rawChunkCount 79, rawChunkCount 80, rawChunkCount 81, rawChunkCount 82, rawChunkCount 83, rawChunkCount 84, rawChunkCount 85, rawChunkCount 86, rawChunkCount 87, rawChunkCount 88, rawChunkCount 89, rawChunkCount 90, rawChunkCount 91, rawChunkCount 92, rawChunkCount 93, rawChunkCount 94, rawChunkCount 95, rawChunkCount 96, rawChunkCount 97, rawChunkCount 98, rawChunkCount 99, rawChunkCount 100, rawChunkCount 101, rawChunkCount 102, rawChunkCount 103, rawChunkCount 104, rawChunkCount 105, rawChunkCount 106, rawChunkCount 107, rawChunkCount 108, rawChunkCount 109, rawChunkCount 110, rawChunkCount 111, rawChunkCount 112, rawChunkCount 113, rawChunkCount 114, rawChunkCount 115, rawChunkCount 116, rawChunkCount 117, rawChunkCount 118, rawChunkCount 119, rawChunkCount 120, rawChunkCount 121, rawChunkCount 122, rawChunkCount 123, rawChunkCount 124, rawChunkCount 125, rawChunkCount 126, rawChunkCount 127, rawChunkCount 128, rawChunkCount 129, rawChunkCount 130, rawChunkCount 131, rawChunkCount 132, rawChunkCount 133, rawChunkCount 134, rawChunkCount 135, rawChunkCount 136, rawChunkCount 137, rawChunkCount 138, rawChunkCount 139, rawChunkCount 140, rawChunkCount 141, rawChunkCount 142, rawChunkCount 143, rawChunkCount 144, rawChunkCount 145, rawChunkCount 146, rawChunkCount 147, rawChunkCount 148, rawChunkCount 149, rawChunkCount 150, rawChunkCount 151, rawChunkCount 152, rawChunkCount 153, rawChunkCount 154, rawChunkCount 155, rawChunkCount 156, rawChunkCount 157, rawChunkCount 158, rawChunkCount 159, rawChunkCount 160, rawChunkCount 161, rawChunkCount 162, rawChunkCount 163, rawChunkCount 164, rawChunkCount 165, rawChunkCount 166, rawChunkCount 167, rawChunkCount 168, rawChunkCount 169, rawChunkCount 170, rawChunkCount 171, rawChunkCount 172, rawChunkCount 173, rawChunkCount 174, rawChunkCount 175, rawChunkCount 176, rawChunkCount 177, rawChunkCount 178, rawChunkCount 179, rawChunkCount 180, rawChunkCount 181, rawChunkCount 182, rawChunkCount 183, rawChunkCount 184, rawChunkCount 185, rawChunkCount 186, rawChunkCount 187, rawChunkCount 188, rawChunkCount 189, rawChunkCount 190, rawChunkCount 191, rawChunkCount 192, rawChunkCount 193, rawChunkCount 194, rawChunkCount 195, rawChunkCount 196, rawChunkCount 197, rawChunkCount 198, rawChunkCount 199, rawChunkCount 200, rawChunkCount 201, rawChunkCount 202, rawChunkCount 203, rawChunkCount 204, rawChunkCount 205, rawChunkCount 206, rawChunkCount 207, rawChunkCount 208, rawChunkCount 209, rawChunkCount 210, rawChunkCount 211, rawChunkCount 212, rawChunkCount 213, rawChunkCount 214, rawChunkCount 215, rawChunkCount 216, rawChunkCount 217, rawChunkCount 218, rawChunkCount 219, rawChunkCount 220, rawChunkCount 221, rawChunkCount 222, rawChunkCount 223, rawChunkCount 224, rawChunkCount 225, rawChunkCount 226, rawChunkCount 227, rawChunkCount 228, rawChunkCount 229, rawChunkCount 230, rawChunkCount 231, rawChunkCount 232, rawChunkCount 233, rawChunkCount 234, rawChunkCount 235, rawChunkCount 236, rawChunkCount 237, rawChunkCount 238, rawChunkCount 239, rawChunkCount 240, rawChunkCount 241, rawChunkCount 242, rawChunkCount 243, rawChunkCount 244, rawChunkCount 245, rawChunkCount 246, rawChunkCount 247, rawChunkCount 248, rawChunkCount 249, rawChunkCount 250, rawChunkCount 251, rawChunkCount 252, rawChunkCount 253, rawChunkCount 254, rawChunkCount 255]).sum = 6885
  rw [rawChunkCount_0, rawChunkCount_1, rawChunkCount_2, rawChunkCount_3, rawChunkCount_4, rawChunkCount_5, rawChunkCount_6, rawChunkCount_7, rawChunkCount_8, rawChunkCount_9, rawChunkCount_10, rawChunkCount_11, rawChunkCount_12, rawChunkCount_13, rawChunkCount_14, rawChunkCount_15, rawChunkCount_16, rawChunkCount_17, rawChunkCount_18, rawChunkCount_19, rawChunkCount_20, rawChunkCount_21, rawChunkCount_22, rawChunkCount_23, rawChunkCount_24, rawChunkCount_25, rawChunkCount_26, rawChunkCount_27, rawChunkCount_28, rawChunkCount_29, rawChunkCount_30, rawChunkCount_31, rawChunkCount_32, rawChunkCount_33, rawChunkCount_34, rawChunkCount_35, rawChunkCount_36, rawChunkCount_37, rawChunkCount_38, rawChunkCount_39, rawChunkCount_40, rawChunkCount_41, rawChunkCount_42, rawChunkCount_43, rawChunkCount_44, rawChunkCount_45, rawChunkCount_46, rawChunkCount_47, rawChunkCount_48, rawChunkCount_49, rawChunkCount_50, rawChunkCount_51, rawChunkCount_52, rawChunkCount_53, rawChunkCount_54, rawChunkCount_55, rawChunkCount_56, rawChunkCount_57, rawChunkCount_58, rawChunkCount_59, rawChunkCount_60, rawChunkCount_61, rawChunkCount_62, rawChunkCount_63, rawChunkCount_64, rawChunkCount_65, rawChunkCount_66, rawChunkCount_67, rawChunkCount_68, rawChunkCount_69, rawChunkCount_70, rawChunkCount_71, rawChunkCount_72, rawChunkCount_73, rawChunkCount_74, rawChunkCount_75, rawChunkCount_76, rawChunkCount_77, rawChunkCount_78, rawChunkCount_79, rawChunkCount_80, rawChunkCount_81, rawChunkCount_82, rawChunkCount_83, rawChunkCount_84, rawChunkCount_85, rawChunkCount_86, rawChunkCount_87, rawChunkCount_88, rawChunkCount_89, rawChunkCount_90, rawChunkCount_91, rawChunkCount_92, rawChunkCount_93, rawChunkCount_94, rawChunkCount_95, rawChunkCount_96, rawChunkCount_97, rawChunkCount_98, rawChunkCount_99, rawChunkCount_100, rawChunkCount_101, rawChunkCount_102, rawChunkCount_103, rawChunkCount_104, rawChunkCount_105, rawChunkCount_106, rawChunkCount_107, rawChunkCount_108, rawChunkCount_109, rawChunkCount_110, rawChunkCount_111, rawChunkCount_112, rawChunkCount_113, rawChunkCount_114, rawChunkCount_115, rawChunkCount_116, rawChunkCount_117, rawChunkCount_118, rawChunkCount_119, rawChunkCount_120, rawChunkCount_121, rawChunkCount_122, rawChunkCount_123, rawChunkCount_124, rawChunkCount_125, rawChunkCount_126, rawChunkCount_127, rawChunkCount_128, rawChunkCount_129, rawChunkCount_130, rawChunkCount_131, rawChunkCount_132, rawChunkCount_133, rawChunkCount_134, rawChunkCount_135, rawChunkCount_136, rawChunkCount_137, rawChunkCount_138, rawChunkCount_139, rawChunkCount_140, rawChunkCount_141, rawChunkCount_142, rawChunkCount_143, rawChunkCount_144, rawChunkCount_145, rawChunkCount_146, rawChunkCount_147, rawChunkCount_148, rawChunkCount_149, rawChunkCount_150, rawChunkCount_151, rawChunkCount_152, rawChunkCount_153, rawChunkCount_154, rawChunkCount_155, rawChunkCount_156, rawChunkCount_157, rawChunkCount_158, rawChunkCount_159, rawChunkCount_160, rawChunkCount_161, rawChunkCount_162, rawChunkCount_163, rawChunkCount_164, rawChunkCount_165, rawChunkCount_166, rawChunkCount_167, rawChunkCount_168, rawChunkCount_169, rawChunkCount_170, rawChunkCount_171, rawChunkCount_172, rawChunkCount_173, rawChunkCount_174, rawChunkCount_175, rawChunkCount_176, rawChunkCount_177, rawChunkCount_178, rawChunkCount_179, rawChunkCount_180, rawChunkCount_181, rawChunkCount_182, rawChunkCount_183, rawChunkCount_184, rawChunkCount_185, rawChunkCount_186, rawChunkCount_187, rawChunkCount_188, rawChunkCount_189, rawChunkCount_190, rawChunkCount_191, rawChunkCount_192, rawChunkCount_193, rawChunkCount_194, rawChunkCount_195, rawChunkCount_196, rawChunkCount_197, rawChunkCount_198, rawChunkCount_199, rawChunkCount_200, rawChunkCount_201, rawChunkCount_202, rawChunkCount_203, rawChunkCount_204, rawChunkCount_205, rawChunkCount_206, rawChunkCount_207, rawChunkCount_208, rawChunkCount_209, rawChunkCount_210, rawChunkCount_211, rawChunkCount_212, rawChunkCount_213, rawChunkCount_214, rawChunkCount_215, rawChunkCount_216, rawChunkCount_217, rawChunkCount_218, rawChunkCount_219, rawChunkCount_220, rawChunkCount_221, rawChunkCount_222, rawChunkCount_223, rawChunkCount_224, rawChunkCount_225, rawChunkCount_226, rawChunkCount_227, rawChunkCount_228, rawChunkCount_229, rawChunkCount_230, rawChunkCount_231, rawChunkCount_232, rawChunkCount_233, rawChunkCount_234, rawChunkCount_235, rawChunkCount_236, rawChunkCount_237, rawChunkCount_238, rawChunkCount_239, rawChunkCount_240, rawChunkCount_241, rawChunkCount_242, rawChunkCount_243, rawChunkCount_244, rawChunkCount_245, rawChunkCount_246, rawChunkCount_247, rawChunkCount_248, rawChunkCount_249, rawChunkCount_250, rawChunkCount_251, rawChunkCount_252, rawChunkCount_253, rawChunkCount_254, rawChunkCount_255]
  decide

/-- The same count as the cardinality of the filtered finite residue set. -/
theorem N16_card :
    {x ∈ Finset.range 65536 | Survives16 x}.card = 6885 := by
  rw [← Nat.count_eq_card_filter_range, raw_count_exact]

/-- The requested raw 9% inequality is false, by an integer cross-multiplication. -/
theorem raw_not_below_nine_percent :
    ¬ 100 * Nat.count Survives16 65536 < 9 * 65536 := by
  rw [raw_count_exact]
  decide

/-- Explicit numerical form of the raw density counterexample. -/
theorem raw_density_counterexample :
    100 * 6885 = 688500 ∧ 9 * 65536 = 589824 ∧ 589824 < 688500 := by decide

/-- Exact count in one of the 37 surviving parent fibers. -/
def parentFiberCount (r : ℕ) : ℕ :=
  Nat.count (fun q => Survives16 (256 * q + r)) 256

/-- Number represented by the 37-fiber survivor-tree computation. -/
def TreeN16 : ℕ := (parentResidues.map parentFiberCount).sum
/-- Parent fiber 27: exact count over q < 256. -/
theorem parentFiberCount_27 : parentFiberCount 27 = 163 := by decide
/-- Parent fiber 31: exact count over q < 256. -/
theorem parentFiberCount_31 : parentFiberCount 31 = 93 := by decide
/-- Parent fiber 41: exact count over q < 256. -/
theorem parentFiberCount_41 : parentFiberCount 41 = 93 := by decide
/-- Parent fiber 47: exact count over q < 256. -/
theorem parentFiberCount_47 : parentFiberCount 47 = 93 := by decide
/-- Parent fiber 54: exact count over q < 256. -/
theorem parentFiberCount_54 : parentFiberCount 54 = 93 := by decide
/-- Parent fiber 55: exact count over q < 256. -/
theorem parentFiberCount_55 : parentFiberCount 55 = 93 := by decide
/-- Parent fiber 62: exact count over q < 256. -/
theorem parentFiberCount_62 : parentFiberCount 62 = 93 := by decide
/-- Parent fiber 63: exact count over q < 256. -/
theorem parentFiberCount_63 : parentFiberCount 63 = 93 := by decide
/-- Parent fiber 71: exact count over q < 256. -/
theorem parentFiberCount_71 : parentFiberCount 71 = 93 := by decide
/-- Parent fiber 82: exact count over q < 256. -/
theorem parentFiberCount_82 : parentFiberCount 82 = 93 := by decide
/-- Parent fiber 83: exact count over q < 256. -/
theorem parentFiberCount_83 : parentFiberCount 83 = 93 := by decide
/-- Parent fiber 91: exact count over q < 256. -/
theorem parentFiberCount_91 : parentFiberCount 91 = 93 := by decide
/-- Parent fiber 103: exact count over q < 256. -/
theorem parentFiberCount_103 : parentFiberCount 103 = 163 := by decide
/-- Parent fiber 111: exact count over q < 256. -/
theorem parentFiberCount_111 : parentFiberCount 111 = 93 := by decide
/-- Parent fiber 121: exact count over q < 256. -/
theorem parentFiberCount_121 : parentFiberCount 121 = 93 := by decide
/-- Parent fiber 126: exact count over q < 256. -/
theorem parentFiberCount_126 : parentFiberCount 126 = 93 := by decide
/-- Parent fiber 127: exact count over q < 256. -/
theorem parentFiberCount_127 : parentFiberCount 127 = 163 := by decide
/-- Parent fiber 137: exact count over q < 256. -/
theorem parentFiberCount_137 : parentFiberCount 137 = 93 := by decide
/-- Parent fiber 155: exact count over q < 256. -/
theorem parentFiberCount_155 : parentFiberCount 155 = 93 := by decide
/-- Parent fiber 159: exact count over q < 256. -/
theorem parentFiberCount_159 : parentFiberCount 159 = 163 := by decide
/-- Parent fiber 167: exact count over q < 256. -/
theorem parentFiberCount_167 : parentFiberCount 167 = 93 := by decide
/-- Parent fiber 169: exact count over q < 256. -/
theorem parentFiberCount_169 : parentFiberCount 169 = 163 := by decide
/-- Parent fiber 191: exact count over q < 256. -/
theorem parentFiberCount_191 : parentFiberCount 191 = 163 := by decide
/-- Parent fiber 206: exact count over q < 256. -/
theorem parentFiberCount_206 : parentFiberCount 206 = 93 := by decide
/-- Parent fiber 207: exact count over q < 256. -/
theorem parentFiberCount_207 : parentFiberCount 207 = 93 := by decide
/-- Parent fiber 222: exact count over q < 256. -/
theorem parentFiberCount_222 : parentFiberCount 222 = 93 := by decide
/-- Parent fiber 223: exact count over q < 256. -/
theorem parentFiberCount_223 : parentFiberCount 223 = 93 := by decide
/-- Parent fiber 225: exact count over q < 256. -/
theorem parentFiberCount_225 : parentFiberCount 225 = 93 := by decide
/-- Parent fiber 231: exact count over q < 256. -/
theorem parentFiberCount_231 : parentFiberCount 231 = 93 := by decide
/-- Parent fiber 233: exact count over q < 256. -/
theorem parentFiberCount_233 : parentFiberCount 233 = 93 := by decide
/-- Parent fiber 235: exact count over q < 256. -/
theorem parentFiberCount_235 : parentFiberCount 235 = 93 := by decide
/-- Parent fiber 239: exact count over q < 256. -/
theorem parentFiberCount_239 : parentFiberCount 239 = 163 := by decide
/-- Parent fiber 251: exact count over q < 256. -/
theorem parentFiberCount_251 : parentFiberCount 251 = 93 := by decide
/-- Parent fiber 252: exact count over q < 256. -/
theorem parentFiberCount_252 : parentFiberCount 252 = 93 := by decide
/-- Parent fiber 253: exact count over q < 256. -/
theorem parentFiberCount_253 : parentFiberCount 253 = 93 := by decide
/-- Parent fiber 254: exact count over q < 256. -/
theorem parentFiberCount_254 : parentFiberCount 254 = 163 := by decide
/-- Parent fiber 255: exact count over q < 256. -/
theorem parentFiberCount_255 : parentFiberCount 255 = 219 := by decide

/-- The corrected 37-fiber tree has exactly 4127 classes. -/
theorem treeN16_exact : TreeN16 = 4127 := by
  unfold TreeN16
  rw [show parentResidues = [27, 31, 41, 47, 54, 55, 62, 63, 71, 82, 83, 91, 103, 111, 121, 126, 127, 137, 155, 159, 167, 169, 191, 206, 207, 222, 223, 225, 231, 233, 235, 239, 251, 252, 253, 254, 255] by rfl]
  change ([parentFiberCount 27, parentFiberCount 31, parentFiberCount 41, parentFiberCount 47, parentFiberCount 54, parentFiberCount 55, parentFiberCount 62, parentFiberCount 63, parentFiberCount 71, parentFiberCount 82, parentFiberCount 83, parentFiberCount 91, parentFiberCount 103, parentFiberCount 111, parentFiberCount 121, parentFiberCount 126, parentFiberCount 127, parentFiberCount 137, parentFiberCount 155, parentFiberCount 159, parentFiberCount 167, parentFiberCount 169, parentFiberCount 191, parentFiberCount 206, parentFiberCount 207, parentFiberCount 222, parentFiberCount 223, parentFiberCount 225, parentFiberCount 231, parentFiberCount 233, parentFiberCount 235, parentFiberCount 239, parentFiberCount 251, parentFiberCount 252, parentFiberCount 253, parentFiberCount 254, parentFiberCount 255]).sum = 4127
  rw [parentFiberCount_27, parentFiberCount_31, parentFiberCount_41, parentFiberCount_47, parentFiberCount_54, parentFiberCount_55, parentFiberCount_62, parentFiberCount_63, parentFiberCount_71, parentFiberCount_82, parentFiberCount_83, parentFiberCount_91, parentFiberCount_103, parentFiberCount_111, parentFiberCount_121, parentFiberCount_126, parentFiberCount_127, parentFiberCount_137, parentFiberCount_155, parentFiberCount_159, parentFiberCount_167, parentFiberCount_169, parentFiberCount_191, parentFiberCount_206, parentFiberCount_207, parentFiberCount_222, parentFiberCount_223, parentFiberCount_225, parentFiberCount_231, parentFiberCount_233, parentFiberCount_235, parentFiberCount_239, parentFiberCount_251, parentFiberCount_252, parentFiberCount_253, parentFiberCount_254, parentFiberCount_255]
  decide

/-- Unlike the raw assertion, the corrected tree density is below 9%. -/
theorem treeN16_below_nine_percent : 100 * TreeN16 < 9 * 65536 := by
  rw [treeN16_exact]
  decide

/-- The 2758 raw survivors outside the tree explain the difference of counts. -/
theorem raw_tree_count_difference : 6885 - 4127 = 2758 := by decide
-- END GENERATED CERTIFICATES

theorem count_eq_sum_mod_fibers (p : ℕ → Prop) [DecidablePred p]
    (a b : ℕ) (hb : 0 < b) :
    Nat.count p (a * b) =
      ∑ r ∈ Finset.range b, Nat.count (fun q => p (b * q + r)) a := by
  rw [Nat.count_eq_card_filter_range]
  have hmaps : Set.MapsTo (fun x => x % b)
      (↑{x ∈ Finset.range (a * b) | p x} : Set ℕ) (↑(Finset.range b) : Set ℕ) := by
    intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
    exact Nat.mod_lt x hb
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Nat.count_eq_card_filter_range]
  simp only [Finset.mem_range] at hr
  apply Finset.card_bij (fun x _ => x / b)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    rcases hx with ⟨⟨hxab, hpx⟩, hxr⟩
    have hxba : x < b * a := by simpa [Nat.mul_comm] using hxab
    refine ⟨Nat.div_lt_of_lt_mul hxba, ?_⟩
    rw [← hxr, Nat.div_add_mod]
    exact hpx
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    have hmod : x % b = y % b := hx.2.trans hy.2.symm
    calc
      x = b * (x / b) + x % b := (Nat.div_add_mod x b).symm
      _ = b * (y / b) + y % b := by rw [hxy, hmod]
      _ = y := Nat.div_add_mod y b
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq
    rcases hq with ⟨hqa, hpq⟩
    have hqa' : q + 1 ≤ a := hqa
    have hmul := Nat.mul_le_mul_left b hqa'
    have hxbound : b * q + r < a * b := by
      calc
        b * q + r < b * q + b := Nat.add_lt_add_left hr _
        _ = b * (q + 1) := by ring
        _ ≤ b * a := hmul
        _ = a * b := Nat.mul_comm _ _
    refine ⟨b * q + r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨hxbound, hpq⟩, ?_⟩
      simp [Nat.mod_eq_of_lt hr]
    · simp [Nat.mul_add_div hb, Nat.div_eq_of_lt hr]

/-- The list-defined tree count is also a sum over the surviving-parent finite set. -/
theorem treeN16_eq_finset_parent : TreeN16 =
    ∑ r ∈ {r ∈ Finset.range 256 | Survives8 r}, parentFiberCount r := by
  unfold TreeN16
  rw [← List.sum_toFinset parentFiberCount (show parentResidues.Nodup by decide)]
  rw [← parent_filter_eq, List.toFinset_filter, List.toFinset_range]
  simp only [decide_eq_true_eq]

/-- A corrected tree fiber outside the surviving parents is empty. -/
theorem treeFiber_eq_zero_of_not_parent {r : ℕ} (hr : r < 256)
    (hp : ¬ Survives8 r) :
    Nat.count (fun q => TreeSurvives16 (256 * q + r)) 256 = 0 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q hq ht
  apply hp
  have hparent := ht.1
  simpa [TreeSurvives16, Nat.mod_eq_of_lt hr] using hparent

/-- On a surviving parent, the raw and corrected fiber counts agree. -/
theorem treeFiber_eq_parentFiberCount {r : ℕ} (hr : r < 256)
    (hp : Survives8 r) :
    Nat.count (fun q => TreeSurvives16 (256 * q + r)) 256 = parentFiberCount r := by
  unfold parentFiberCount
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro q hq
  simp [TreeSurvives16, Nat.mod_eq_of_lt hr, hp]

/-- The corrected predicate over all 65536 residues is exactly the 37-fiber count. -/
theorem tree_count_eq_treeN16 : Nat.count TreeSurvives16 65536 = TreeN16 := by
  calc
    Nat.count TreeSurvives16 65536 =
        ∑ r ∈ Finset.range 256,
          Nat.count (fun q => TreeSurvives16 (256 * q + r)) 256 := by
      rw [show 65536 = 256 * 256 by decide]
      exact count_eq_sum_mod_fibers TreeSurvives16 256 256 (by decide)
    _ = ∑ r ∈ {r ∈ Finset.range 256 | Survives8 r},
          Nat.count (fun q => TreeSurvives16 (256 * q + r)) 256 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r hr hnot
      simp only [Finset.mem_filter] at hnot
      exact treeFiber_eq_zero_of_not_parent (Finset.mem_range.mp hr) (fun hp => hnot ⟨hr, hp⟩)
    _ = ∑ r ∈ {r ∈ Finset.range 256 | Survives8 r}, parentFiberCount r := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact treeFiber_eq_parentFiberCount hr.1 hr.2
    _ = TreeN16 := treeN16_eq_finset_parent.symm

/-- Exact finite-set cardinality for the corrected survivor tree. -/
theorem treeN16_card :
    {x ∈ Finset.range 65536 | TreeSurvives16 x}.card = 4127 := by
  rw [← Nat.count_eq_card_filter_range, tree_count_eq_treeN16, treeN16_exact]

/-- The raw and corrected finite counts differ by exactly 2758 classes. -/
theorem raw_count_sub_tree_count :
    Nat.count Survives16 65536 - Nat.count TreeSurvives16 65536 = 2758 := by
  rw [raw_count_exact, tree_count_eq_treeN16, treeN16_exact]

end CollatzSurvivorTree16.Kernel

set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

namespace CollatzSurvivorTree16

/-- Odd count at the front of an accelerated prefix. -/
theorem cycleOdds_front_succ (n k : ℕ) :
    cycleOdds n (k + 1) =
      (if Odd n then 1 else 0) + cycleOdds (acceleratedStep n) k := by
  induction k generalizing n with
  | zero => simp [cycleOdds, acceleratedOrbit_zero]; rfl
  | succ k ih =>
      rw [cycleOdds_succ, acceleratedOrbit_succ']
      rw [ih]
      simp only [cycleOdds_succ]
      omega

/-- The table's reverse structural odd count equals the canonical forward count. -/
theorem kernel_cycleOdds_eq (n k : ℕ) :
    Kernel.cycleOdds n k = cycleOdds n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
      by_cases h : Even n
      · have ho : ¬ Odd n := Nat.not_odd_iff_even.mpr h
        rw [cycleOdds_front_succ]
        simp [Kernel.cycleOdds, Kernel.acceleratedStep, acceleratedStep, h, ho, ih]
      · have ho : Odd n := Nat.not_even_iff_odd.mp h
        rw [cycleOdds_front_succ]
        simp [Kernel.cycleOdds, Kernel.acceleratedStep, acceleratedStep, h, ho, ih, Nat.add_comm]

/-- The two eight-step predicates agree. -/
theorem kernel_survives8_iff (r : ℕ) : Kernel.Survives8 r ↔ Survives8 r := by
  unfold Kernel.Survives8 Survives8
  rw [kernel_cycleOdds_eq]

/-- The two sixteen-step predicates agree. -/
theorem kernel_survives16_iff (x : ℕ) : Kernel.Survives16 x ↔ Survives16 x := by
  unfold Kernel.Survives16 Survives16
  rw [kernel_cycleOdds_eq]

/-- The two corrected tree predicates agree. -/
theorem kernel_treeSurvives16_iff (x : ℕ) :
    Kernel.TreeSurvives16 x ↔ TreeSurvives16 x := by
  unfold Kernel.TreeSurvives16 TreeSurvives16
  rw [kernel_survives8_iff, kernel_survives16_iff]

/-- The canonical literal survivor count is the kernel-certified 6885. -/
theorem raw_count_exact_canonical : Nat.count Survives16 65536 = 6885 := by
  calc
    Nat.count Survives16 65536 = Nat.count Kernel.Survives16 65536 := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact congrArg (fun s : Finset ℕ => s.card)
        (Finset.filter_congr (s := Finset.range 65536)
          (fun x _ => (kernel_survives16_iff x).symm))
    _ = 6885 := Kernel.raw_count_exact

/-- The canonical survivor-tree count is the kernel-certified 4127. -/
theorem tree_count_exact_canonical : Nat.count TreeSurvives16 65536 = 4127 := by
  calc
    Nat.count TreeSurvives16 65536 = Nat.count Kernel.TreeSurvives16 65536 := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      exact congrArg (fun s : Finset ℕ => s.card)
        (Finset.filter_congr (s := Finset.range 65536)
          (fun x _ => (kernel_treeSurvives16_iff x).symm))
    _ = Kernel.TreeN16 := Kernel.tree_count_eq_treeN16
    _ = 4127 := Kernel.treeN16_exact

end CollatzSurvivorTree16

set_option warningAsError true
set_option maxRecDepth 100000

/-!
# Adversarial Lean checks for `Level10_SurvivorTree16`

This file intentionally keeps the literal `Survives16` predicate separate from
its strengthened survivor-tree version.  The two small finite certificates use
ordinary `decide`; no native evaluator or additional axioms are used.
-/

namespace Collatz.Level10.SurvivorTree16.Audit

/-- One division-accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Number of odd states at times `0, ..., k-1`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

/-- Forward affine correction in `2^k*T^k(n)=3^S*n+C`. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Even (acceleratedOrbit n k) then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

/-- Literal Level-9 survivor predicate. -/
def Survives8 (r : ℕ) : Prop := 6 ≤ cycleOdds r 8

/-- Literal length-16 high-odd predicate, without a parent-fiber assumption. -/
def Survives16 (x : ℕ) : Prop := 11 ≤ cycleOdds x 16

/-- Corrected predicate whose instances lie in the 37 Level-9 parent fibers. -/
def TreeSurvives16 (x : ℕ) : Prop := Survives8 (x % 256) ∧ Survives16 x

/-- The strengthened tree predicate, unlike the literal one, has the hierarchy. -/
theorem treeSurvives16_implies_survives8 {x : ℕ} (hx : TreeSurvives16 x) :
    Survives8 (x % 256) := hx.1

/-- A kernel-checked counterexample to the requested literal hierarchy. -/
theorem hierarchy_counterexample : Survives16 73 ∧ ¬ Survives8 (73 % 256) := by
  unfold Survives16 Survives8
  decide

/-- Apostrophe-suffixed alias, included in the independent axiom audit. -/
theorem hierarchy_counterexample' : cycleOdds 73 8 = 5 ∧ cycleOdds 73 16 = 11 := by
  decide

/-- Consequently the universally quantified hierarchy statement is false. -/
theorem literal_hierarchy_false :
    ¬ ∀ x : ℕ, Survives16 x → Survives8 (x % 256) := by
  intro h
  exact hierarchy_counterexample.2 (h 73 hierarchy_counterexample.1)

/-- The unrestricted count is the top six binomial coefficients, as an
arithmetic identity; the exhaustive enumeration is in `audit_survivor16.py`. -/
theorem literal_N16_as_binomial_sum :
    (Finset.Icc 11 16).sum (Nat.choose 16) = 6885 := by
  decide

/-- The literal density is greater than nine percent, not smaller. -/
theorem literal_density_not_below_nine_percent : 9 * 65536 < 100 * 6885 := by
  decide

/-- The corrected tree count is below nine percent. -/
theorem tree_density_below_nine_percent : 100 * 4127 < 9 * 65536 := by
  decide

/-- The two densities are related by the 2758 literal-hierarchy counterexamples. -/
theorem counterexample_count_arithmetic : 6885 - 4127 = 2758 := by
  decide

/-- Arithmetic in the exact parent-level survivor table.  Membership and the
per-parent child counts are checked independently by the exhaustive Python audit. -/
theorem survivor_parent_table_arithmetic :
    Nat.choose 8 3 * 1 + Nat.choose 8 4 * 9 + Nat.choose 8 5 * 37 +
        Nat.choose 8 6 * 93 + Nat.choose 8 7 * 163 + Nat.choose 8 8 * 219 = 6885 ∧
      Nat.choose 8 6 * 93 + Nat.choose 8 7 * 163 + Nat.choose 8 8 * 219 = 4127 ∧
      Nat.choose 8 3 * 1 + Nat.choose 8 4 * 9 + Nat.choose 8 5 * 37 = 2758 := by
  decide

/-- Witness attaining the exact uniform correction ratio `3713600/6487`. -/
theorem uniform_ratio_attained :
    acceleratedOrbit 65472 16 = 59048 ∧
      cycleOdds 65472 16 = 10 ∧ cycleCorrection 65472 16 = 3713600 := by
  decide

/-- Arithmetic sharpness of the uniform integer cutoff 573. -/
theorem uniform_cutoff_573_sharp :
    572 * 6487 < 3713600 ∧ 3713600 < 573 * 6487 := by
  decide

/-- The only good-class non-descents below 26 are `0,1,2`.  This deliberately
small certificate avoids the memory-heavy monolithic decision over 573 values;
the separate threshold component certifies the full uniform range in chunks. -/
theorem good16_nondescent_below_26 :
    ∀ n : Fin 26, n.val ≤ acceleratedOrbit n.val 16 → cycleOdds n.val 16 ≤ 10 →
      n.val = 0 ∨ n.val = 1 ∨ n.val = 2 := by
  decide

/-- No input from 3 through 25 is a counterexample to the combined statement.
The separate threshold component handles larger inputs by the uniform bounds. -/
theorem joint_nondescent_below_26 :
    ∀ n : Fin 26, 3 ≤ n.val → n.val ≤ acceleratedOrbit n.val 8 →
      n.val ≤ acceleratedOrbit n.val 16 →
      Survives8 (n.val % 256) ∧ Survives16 n.val := by
  unfold Survives8 Survives16
  decide

/-- The Level-9 good-class exceptions all descend by time 16. -/
theorem level9_exceptions_descend_at_16 :
    acceleratedOrbit 7 16 = 2 ∧ acceleratedOrbit 9 16 = 2 ∧
      acceleratedOrbit 18 16 = 1 ∧ acceleratedOrbit 19 16 = 1 ∧
      acceleratedOrbit 25 16 = 1 := by
  decide

/-- Input 2 shows why the exact global joint cutoff cannot be below 3. -/
theorem joint_cutoff_lower_witness :
    2 ≤ acceleratedOrbit 2 8 ∧ 2 ≤ acceleratedOrbit 2 16 ∧
      ¬ Survives8 (2 % 256) ∧ ¬ Survives16 2 := by
  unfold Survives8 Survives16
  decide


end Collatz.Level10.SurvivorTree16.Audit
