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
