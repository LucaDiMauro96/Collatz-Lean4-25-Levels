import Mathlib

/-! Level-11 adaptive-sieve algebra and fiber-lifting component.
No unconditional Collatz claim is made. -/


/-!
# Exact block algebra and dyadic fiber lifting for the accelerated Collatz map

This component is unconditional: it contains no convergence assertion and no
open residual hypothesis. The canonical names are in `CollatzAdaptiveSieve`
so that this file can also be used as the algebra section of the Level-10
module.
-/

set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

namespace CollatzAdaptiveSieve

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def orbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Number of odd states at times `0, ..., k-1`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Odd (orbit n k) then 1 else 0

/-- The exact additive correction in the forward affine representation. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Odd (orbit n k) then
        3 * cycleCorrection n k + 2 ^ k
      else cycleCorrection n k

@[simp] theorem orbit_zero (n : ℕ) : orbit n 0 = n := rfl

theorem orbit_succ (n : ℕ) (k : ℕ) :
    orbit n (k + 1) = acceleratedStep (orbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem orbit_succ' (n : ℕ) (k : ℕ) :
    orbit n (k + 1) = orbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

theorem orbit_add (n j k : ℕ) :
    orbit n (j + k) = orbit (orbit n j) k := by
  simpa only [orbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

@[simp] theorem orbit_one (n : ℕ) :
    orbit n 1 = acceleratedStep n := by
  rw [show 1 = 0 + 1 by omega, orbit_succ, orbit_zero]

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
      cycleOdds n k + if Odd (orbit n k) then 1 else 0 := rfl

@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

theorem cycleCorrection_succ (n k : ℕ) :
    cycleCorrection n (k + 1) =
      if Odd (orbit n k) then
        3 * cycleCorrection n k + 2 ^ k
      else cycleCorrection n k := rfl

/-- Odd counts add when two consecutive blocks are concatenated. -/
theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j + cycleOdds (orbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have htime : j + (k + 1) = (j + k) + 1 := by omega
      rw [htime, cycleOdds_succ, cycleOdds_succ, ih, orbit_add]
      omega

/-- Exact two-block affine correction composition. If the blocks have odd
counts `S1`, `S2` and corrections `C1`, `C2`, the combined correction is
`3^S2 * C1 + 2^j * C2`. -/
theorem cycleCorrection_add (n j k : ℕ) :
    cycleCorrection n (j + k) =
      3 ^ cycleOdds (orbit n j) k * cycleCorrection n j +
        2 ^ j * cycleCorrection (orbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have htime : j + (k + 1) = (j + k) + 1 := by omega
      rw [htime, cycleCorrection_succ, cycleCorrection_succ, cycleOdds_succ, ih,
        orbit_add]
      by_cases hodd : Odd (orbit (orbit n j) k)
      · simp only [hodd, if_true]
        rw [pow_succ, pow_add]
        ring
      · simp only [hodd, if_false, Nat.add_zero]

/-- The two-block affine identity in fully explicit `S1,S2,C1,C2` form. -/
theorem affine_two_block {n j k S1 S2 C1 C2 : ℕ}
    (hfirst : 2 ^ j * orbit n j = 3 ^ S1 * n + C1)
    (hsecond : 2 ^ k * orbit (orbit n j) k =
      3 ^ S2 * orbit n j + C2) :
    2 ^ (j + k) * orbit n (j + k) =
      3 ^ (S1 + S2) * n + (3 ^ S2 * C1 + 2 ^ j * C2) := by
  rw [orbit_add]
  calc
    2 ^ (j + k) * orbit (orbit n j) k =
        2 ^ j * (2 ^ k * orbit (orbit n j) k) := by
      rw [pow_add]
      ring
    _ = 2 ^ j * (3 ^ S2 * orbit n j + C2) := by rw [hsecond]
    _ = 3 ^ S2 * (2 ^ j * orbit n j) + 2 ^ j * C2 := by ring
    _ = 3 ^ S2 * (3 ^ S1 * n + C1) + 2 ^ j * C2 := by rw [hfirst]
    _ = 3 ^ (S1 + S2) * n + (3 ^ S2 * C1 + 2 ^ j * C2) := by
      rw [pow_add]
      ring

/-- The exact natural-number affine identity, with no truncated subtraction. -/
theorem affine_identity (n k : ℕ) :
    2 ^ k * orbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hodd : Odd (orbit n k)
      · rw [cycleOdds_succ, cycleCorrection_succ, if_pos hodd, if_pos hodd]
        have hstep := two_mul_acceleratedStep_of_odd hodd
        calc
          2 ^ (k + 1) * orbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (orbit n k)) := by
                rw [pow_succ, orbit_succ]
                ring
          _ = 2 ^ k * (3 * orbit n k + 1) := by rw [hstep]
          _ = 3 * (2 ^ k * orbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ cycleOdds n k * n + cycleCorrection n k) + 2 ^ k := by
                rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
                (3 * cycleCorrection n k + 2 ^ k) := by
                rw [pow_succ]
                ring
      · have heven : Even (orbit n k) := Nat.not_odd_iff_even.mp hodd
        rw [cycleOdds_succ, cycleCorrection_succ, if_neg hodd, if_neg hodd]
        have hstep := two_mul_acceleratedStep_of_even heven
        calc
          2 ^ (k + 1) * orbit n (k + 1) =
              2 ^ k * (2 * acceleratedStep (orbit n k)) := by
                rw [pow_succ, orbit_succ]
                ring
          _ = 2 ^ k * orbit n k := by rw [hstep]
          _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := ih
          _ = 3 ^ (cycleOdds n k + 0) * n + cycleCorrection n k := by simp

/-- The canonical two-block formula, obtained directly from the recursive
odd-count and correction composition laws. -/
theorem affine_identity_add (n j k : ℕ) :
    2 ^ (j + k) * orbit n (j + k) =
      3 ^ (cycleOdds n j + cycleOdds (orbit n j) k) * n +
        (3 ^ cycleOdds (orbit n j) k * cycleCorrection n j +
          2 ^ j * cycleCorrection (orbit n j) k) := by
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
theorem orbit_modEq_full (n m j d : ℕ)
    (h : n ≡ m [MOD 2 ^ (j + d)]) :
    orbit n j ≡ orbit m j [MOD 2 ^ d] := by
  induction j generalizing n m with
  | zero => simpa using h
  | succ j ih =>
      rw [orbit_succ', orbit_succ']
      apply ih
      apply acceleratedStep_modEq
      simpa [Nat.succ_add, pow_succ, Nat.mul_comm] using h

/-- Prefix form of `orbit_modEq_full`. -/
theorem orbit_modEq_of_le {n m r j : ℕ} (hj : j ≤ r)
    (h : n ≡ m [MOD 2 ^ r]) :
    orbit n j ≡ orbit m j [MOD 2 ^ (r - j)] := by
  apply orbit_modEq_full n m j (r - j)
  simpa [Nat.add_sub_of_le hj] using h

/-- Before the last certified bit is consumed, orbit parity is invariant. -/
theorem orbit_parity_eq {n m r j : ℕ} (hj : j < r)
    (h : n ≡ m [MOD 2 ^ r]) :
    orbit n j % 2 = orbit m j % 2 := by
  have ho := orbit_modEq_of_le (Nat.le_of_lt hj) h
  exact ho.of_dvd (dvd_pow_self 2 (Nat.ne_of_gt (Nat.sub_pos_of_lt hj)))

/-- Odd counts depend only on the residue modulo `2^k`. -/
theorem cycleOdds_eq_of_modEq {n m k : ℕ} (h : n ≡ m [MOD 2 ^ k]) :
    cycleOdds n k = cycleOdds m k := by
  induction k generalizing n m with
  | zero => rfl
  | succ k ih =>
      have hpre : n ≡ m [MOD 2 ^ k] :=
        h.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
      have hlast : orbit n k % 2 = orbit m k % 2 :=
        orbit_parity_eq (by omega) h
      have hodd : Odd (orbit n k) ↔ Odd (orbit m k) := by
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
      have hlast : orbit n k % 2 = orbit m k % 2 :=
        orbit_parity_eq (by omega) h
      have hodd : Odd (orbit n k) ↔ Odd (orbit m k) := by
        simp only [Nat.odd_iff, hlast]
      simp only [cycleCorrection]
      rw [ih hpre]
      simp only [hodd]

/-- Exact transport of an affine identity along a dyadic fiber. -/
theorem orbit_eq_add_of_affine {n m q k S C : ℕ}
    (hn : 2 ^ k * orbit n k = 3 ^ S * n + C)
    (hm : 2 ^ k * orbit m k = 3 ^ S * m + C)
    (hnm : n = m + 2 ^ k * q) :
    orbit n k = orbit m k + 3 ^ S * q := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) k)
  calc
    2 ^ k * orbit n k = 3 ^ S * n + C := hn
    _ = 3 ^ S * (m + 2 ^ k * q) + C := by rw [← hnm]
    _ = (3 ^ S * m + C) + 2 ^ k * (3 ^ S * q) := by ring
    _ = 2 ^ k * orbit m k + 2 ^ k * (3 ^ S * q) := by rw [hm]
    _ = 2 ^ k * (orbit m k + 3 ^ S * q) := by ring

/-- Unconditional exact transport from a canonical dyadic residue to its fiber. -/
theorem orbit_eq_residue_add (n k : ℕ) :
    orbit n k = orbit (n % 2 ^ k) k +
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
  exact orbit_eq_add_of_affine hn hr hdecomp

/-- The required exact lifting formula on a fiber over a residue modulo 256. -/
theorem orbit8_fiber (q r : ℕ) (hr : r < 256) :
    orbit (256 * q + r) 8 =
      3 ^ cycleOdds r 8 * q + orbit r 8 := by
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
  have h := orbit_eq_add_of_affine hn hr'
    (show 256 * q + r = r + 2 ^ 8 * q by norm_num; omega)
  rw [h]
  omega

/-- The next residue modulo 256 is explicitly determined by the base residue
and by `q mod 256`; hence it is determined by the input modulo 65536. -/
theorem orbit8_fiber_mod (q r : ℕ) (hr : r < 256) :
    orbit (256 * q + r) 8 % 256 =
      (orbit r 8 + 3 ^ cycleOdds r 8 * (q % 256)) % 256 := by
  rw [orbit8_fiber q r hr]
  have hq : q ≡ q % 256 [MOD 256] := (Nat.mod_modEq q 256).symm
  have hmul := hq.mul_left (3 ^ cycleOdds r 8)
  have hadd := hmul.add_right (orbit r 8)
  simpa [Nat.ModEq, Nat.add_comm] using hadd

/-- Directly, equal residues modulo 65536 give equal next residues modulo 256
after eight steps. -/
theorem orbit8_mod256_of_mod65536 {n m : ℕ}
    (h : n % 65536 = m % 65536) :
    orbit n 8 % 256 = orbit m 8 % 256 := by
  have h' : n ≡ m [MOD 2 ^ 16] := by
    simpa [Nat.ModEq] using h
  have ho := orbit_modEq_of_le (r := 16) (j := 8) (by omega) h'
  simpa [Nat.ModEq] using ho

/-- The same fiber law in `ZMod 256`, without natural-number truncation. -/
theorem orbit8_fiber_zmod (q r : ℕ) (hr : r < 256) :
    (orbit (256 * q + r) 8 : ZMod 256) =
      orbit r 8 + 3 ^ cycleOdds r 8 * (q : ZMod 256) := by
  rw [orbit8_fiber q r hr]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- `3` is invertible modulo 256; this explicit order certificate avoids any
choice of an inverse or any computational evaluator other than `decide`. -/
theorem three_pow_sixty_four_zmod : (3 : ZMod 256) ^ 64 = 1 := by
  decide

/-- Explicit inverse-power formula recovering the fiber coordinate modulo 256.
The exponent `64-S` is a natural exponent because eight steps give `S ≤ 8`. -/
theorem orbit8_fiber_quotient_zmod (q r : ℕ) (hr : r < 256) :
    ((orbit (256 * q + r) 8 : ZMod 256) - orbit r 8) *
        3 ^ (64 - cycleOdds r 8) = (q : ZMod 256) := by
  have hS : cycleOdds r 8 ≤ 64 := by
    have := cycleOdds_le r 8
    omega
  have hinv : (3 : ZMod 256) ^ cycleOdds r 8 * 3 ^ (64 - cycleOdds r 8) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le hS]
    exact three_pow_sixty_four_zmod
  rw [orbit8_fiber_zmod q r hr]
  calc
    (orbit r 8 + 3 ^ cycleOdds r 8 * (q : ZMod 256) - orbit r 8) *
        3 ^ (64 - cycleOdds r 8) =
        (q : ZMod 256) *
          (3 ^ cycleOdds r 8 * 3 ^ (64 - cycleOdds r 8)) := by ring
    _ = (q : ZMod 256) := by rw [hinv, mul_one]

end CollatzAdaptiveSieve

namespace CollatzAdaptiveSieve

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

end CollatzAdaptiveSieve

namespace CollatzAdaptiveSieve

/-- Twenty-four-step survival: fewer than sixteen odd entries is the good case. -/
def Survives24 (x : ℕ) : Prop := 16 ≤ cycleOdds x 24

/-- The three-stage survivor tree, with each parent condition expressed on its
own dyadic residue. -/
def TreeSurvives24 (x : ℕ) : Prop :=
  Survives8 (x % 256) ∧ Survives16 (x % 65536) ∧ Survives24 (x % 16777216)

instance survives24Decidable (x : ℕ) : Decidable (Survives24 x) :=
  inferInstanceAs (Decidable (16 ≤ cycleOdds x 24))

instance treeSurvives24Decidable (x : ℕ) : Decidable (TreeSurvives24 x) :=
  inferInstanceAs (Decidable
    (Survives8 (x % 256) ∧ Survives16 (x % 65536) ∧ Survives24 (x % 16777216)))

/-- The affine identity with its coefficients evaluated at the canonical
residue, rather than at an arbitrary member of the same dyadic fiber. -/
theorem affine_identity_residue (n k : ℕ) :
    2 ^ k * orbit n k =
      3 ^ cycleOdds (n % 2 ^ k) k * n + cycleCorrection (n % 2 ^ k) k := by
  have hnm : n ≡ n % 2 ^ k [MOD 2 ^ k] := (Nat.mod_modEq n (2 ^ k)).symm
  have hS : cycleOdds n k = cycleOdds (n % 2 ^ k) k :=
    cycleOdds_eq_of_modEq hnm
  have hC : cycleCorrection n k = cycleCorrection (n % 2 ^ k) k :=
    cycleCorrection_eq_of_modEq hnm
  simpa only [hS, hC] using affine_identity n k

/-- Exact lifting over an arbitrary dyadic fiber. -/
theorem orbit_fiber (k q r : ℕ) (hr : r < 2 ^ k) :
    orbit (2 ^ k * q + r) k = 3 ^ cycleOdds r k * q + orbit r k := by
  have hmod : 2 ^ k * q + r ≡ r [MOD 2 ^ k] := by
    simp [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.add_comm]
  have hS : cycleOdds (2 ^ k * q + r) k = cycleOdds r k :=
    cycleOdds_eq_of_modEq hmod
  have hC : cycleCorrection (2 ^ k * q + r) k = cycleCorrection r k :=
    cycleCorrection_eq_of_modEq hmod
  have hn := affine_identity (2 ^ k * q + r) k
  have hr' := affine_identity r k
  rw [hS, hC] at hn
  have h := orbit_eq_add_of_affine hn hr'
    (show 2 ^ k * q + r = r + 2 ^ k * q by omega)
  rw [h]
  omega

/-- Sharp additive correction bound. Equality holds for a word whose odd
steps are exactly its final `S` steps. -/
theorem cycleCorrection_add_two_pow_le (n : ℕ) : ∀ k : ℕ,
    cycleCorrection n k + 2 ^ k ≤
      2 ^ (k - cycleOdds n k) * 3 ^ cycleOdds n k
  | 0 => by simp [cycleCorrection, cycleOdds]
  | k + 1 => by
      have ih := cycleCorrection_add_two_pow_le n k
      have hS := cycleOdds_le n k
      by_cases h : Even (orbit n k)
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

/-- The 24-step instance of the sharp correction inequality. -/
theorem cycleCorrection24_sharp (r : ℕ) :
    cycleCorrection r 24 + 16777216 ≤
      2 ^ (24 - cycleOdds r 24) * 3 ^ cycleOdds r 24 := by
  simpa using cycleCorrection_add_two_pow_le r 24

/-- If a linear upper slope is strict at `N`, it remains strict above `N`. -/
theorem descent_of_base {a c m N n : ℕ} (hn : N ≤ n) (ha : a ≤ m)
    (hbase : a * N + c < m * N) : a * n + c < m * n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmul : a * d ≤ m * d := Nat.mul_le_mul_right d ha
  nlinarith

/-- The exact correction-ratio bound for all good 24-step words. -/
theorem correctionRatioBound24
    (odds correction : ℕ → ℕ)
    (hSharp : ∀ r, correction r + 16777216 ≤
      2 ^ (24 - odds r) * 3 ^ odds r) :
    ∀ r, odds r < 16 →
      2428309 * correction r ≤ 7329863168 * (16777216 - 3 ^ odds r) := by
  intro r hs
  have hsharp := hSharp r
  interval_cases hval : odds r <;>
    norm_num [hval] at hsharp ⊢ <;> omega

/-- The sharp uniform base certificate at `3019`. -/
theorem baseCertificate24
    (odds correction : ℕ → ℕ)
    (hSharp : ∀ r, correction r + 16777216 ≤
      2 ^ (24 - odds r) * 3 ^ odds r) :
    ∀ r, odds r < 16 →
      3 ^ odds r * 3019 + correction r < 16777216 * 3019 := by
  intro r hs
  have hsharp := hSharp r
  interval_cases hval : odds r <;>
    norm_num [hval] at hsharp ⊢ <;> omega

/-- Above the sharp uniform cutoff, non-descent at time 24 forces at least
sixteen odd entries. -/
theorem survives24_of_not_descent_3019 {n : ℕ} (hn : 3019 ≤ n)
    (hnon : n ≤ orbit n 24) : Survives24 (n % 16777216) := by
  by_contra hsurvives
  have hs : cycleOdds (n % 16777216) 24 < 16 := Nat.lt_of_not_ge hsurvives
  have hpow : 3 ^ cycleOdds (n % 16777216) 24 ≤ 16777216 := by
    calc
      3 ^ cycleOdds (n % 16777216) 24 ≤ 3 ^ 15 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 16777216 := by decide
  have hbase := baseCertificate24
    (fun r => cycleOdds r 24) (fun r => cycleCorrection r 24)
    cycleCorrection24_sharp (n % 16777216) hs
  have hdescent := descent_of_base hn hpow hbase
  have hle : 16777216 * n ≤
      3 ^ cycleOdds (n % 16777216) 24 * n +
        cycleCorrection (n % 16777216) 24 := by
    have haff := affine_identity_residue n 24
    norm_num at haff
    rw [← haff]
    exact Nat.mul_le_mul_left 16777216 hnon
  exact (Nat.not_lt_of_ge hle) hdescent

/-- The uniform ratio certificate is sharp: the word with fifteen final odd
entries occurs at `2^24-2^9`. -/
theorem correctionRatioBound24_attained :
    cycleOdds 16776704 24 = 15 ∧ cycleCorrection 16776704 24 = 7329863168 := by
  decide

/-- Consequently `3018` cannot replace `3019` in the uniform base
certificate. -/
theorem uniform_base_cutoff24_cannot_be_3018 :
    ¬ (3 ^ cycleOdds 16776704 24 * 3018 + cycleCorrection 16776704 24 <
      16777216 * 3018) := by
  have h := correctionRatioBound24_attained
  rw [h.1, h.2]
  decide

/-- The good-word denominator is positive exactly as required. -/
theorem three_pow_fifteen_lt_two_pow_twenty_four :
    3 ^ 15 < 2 ^ 24 := by decide

/-- The tree predicate at the 24-bit residue is precisely the conjunction of
the three residue conditions on the original input. -/
theorem treeSurvives24_mod_iff (n : ℕ) :
    TreeSurvives24 (n % 16777216) ↔
      Survives8 (n % 256) ∧ Survives16 (n % 65536) ∧
        Survives24 (n % 16777216) := by
  unfold TreeSurvives24
  rw [Nat.mod_mod_of_dvd n (by decide : 256 ∣ 16777216),
    Nat.mod_mod_of_dvd n (by decide : 65536 ∣ 16777216), Nat.mod_mod]

end CollatzAdaptiveSieve

namespace CollatzAdaptiveSieve

/-- The sixteen-step instance of the sharp correction inequality. -/
theorem cycleCorrection16_sharp (r : ℕ) :
    cycleCorrection r 16 + 65536 ≤
      2 ^ (16 - cycleOdds r 16) * 3 ^ cycleOdds r 16 := by
  simpa using cycleCorrection_add_two_pow_le r 16

/-- Ordinary-kernel certificate for the uniform eight-step ratio at `130`. -/
theorem baseCertificate8 :
    ∀ r : Fin 256, cycleOdds r 8 < 6 →
      3 ^ cycleOdds r 8 * 130 + cycleCorrection r 8 < 256 * 130 := by
  decide

/-- Non-descent at time eight above `129` forces six odd entries. -/
theorem survives8_of_not_descent_130 {n : ℕ} (hn : 130 ≤ n)
    (hnon : n ≤ orbit n 8) : Survives8 (n % 256) := by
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
    have haff := affine_identity_residue n 8
    norm_num at haff
    rw [← haff]
    exact Nat.mul_le_mul_left 256 hnon
  exact (Nat.not_lt_of_ge hle) hdescent

/-- The sharp uniform sixteen-step base certificate at `573`. -/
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

/-- Non-descent at time sixteen above `572` forces eleven odd entries. -/
theorem survives16_of_not_descent_573 {n : ℕ} (hn : 573 ≤ n)
    (hnon : n ≤ orbit n 16) : Survives16 (n % 65536) := by
  by_contra hsurvives
  have hs : cycleOdds (n % 65536) 16 < 11 := Nat.lt_of_not_ge hsurvives
  have hpow : 3 ^ cycleOdds (n % 65536) 16 ≤ 65536 := by
    calc
      3 ^ cycleOdds (n % 65536) 16 ≤ 3 ^ 10 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 65536 := by decide
  have hbase := baseCertificate16
    (fun r => cycleOdds r 16) (fun r => cycleCorrection r 16)
    cycleCorrection16_sharp (n % 65536) hs
  have hdescent := descent_of_base hn hpow hbase
  have hle : 65536 * n ≤
      3 ^ cycleOdds (n % 65536) 16 * n + cycleCorrection (n % 65536) 16 := by
    have haff := affine_identity_residue n 16
    norm_num at haff
    rw [← haff]
    exact Nat.mul_le_mul_left 65536 hnon
  exact (Nat.not_lt_of_ge hle) hdescent

/-- Uniform three-stage non-descent reduction at the sharp 24-step ratio
threshold. -/
theorem treeSurvives24_of_not_descent_3019 {n : ℕ} (hn : 3019 ≤ n)
    (hnon8 : n ≤ orbit n 8) (hnon16 : n ≤ orbit n 16)
    (hnon24 : n ≤ orbit n 24) : TreeSurvives24 (n % 16777216) := by
  apply (treeSurvives24_mod_iff n).mpr
  exact ⟨survives8_of_not_descent_130 (by omega) hnon8,
    survives16_of_not_descent_573 (by omega) hnon16,
    survives24_of_not_descent_3019 hn hnon24⟩

/-- Finite joint certificate on inputs `0` through `255`. -/
theorem smallCertificateAll24_chunk_0 (n : Fin 256) :
    3 ≤ 0 + n.val →
      0 + n.val ≤ orbit (0 + n.val) 8 →
      0 + n.val ≤ orbit (0 + n.val) 16 →
      0 + n.val ≤ orbit (0 + n.val) 24 →
      TreeSurvives24 ((0 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `256` through `511`. -/
theorem smallCertificateAll24_chunk_256 (n : Fin 256) :
    3 ≤ 256 + n.val →
      256 + n.val ≤ orbit (256 + n.val) 8 →
      256 + n.val ≤ orbit (256 + n.val) 16 →
      256 + n.val ≤ orbit (256 + n.val) 24 →
      TreeSurvives24 ((256 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `512` through `767`. -/
theorem smallCertificateAll24_chunk_512 (n : Fin 256) :
    3 ≤ 512 + n.val →
      512 + n.val ≤ orbit (512 + n.val) 8 →
      512 + n.val ≤ orbit (512 + n.val) 16 →
      512 + n.val ≤ orbit (512 + n.val) 24 →
      TreeSurvives24 ((512 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `768` through `1023`. -/
theorem smallCertificateAll24_chunk_768 (n : Fin 256) :
    3 ≤ 768 + n.val →
      768 + n.val ≤ orbit (768 + n.val) 8 →
      768 + n.val ≤ orbit (768 + n.val) 16 →
      768 + n.val ≤ orbit (768 + n.val) 24 →
      TreeSurvives24 ((768 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `1024` through `1279`. -/
theorem smallCertificateAll24_chunk_1024 (n : Fin 256) :
    3 ≤ 1024 + n.val →
      1024 + n.val ≤ orbit (1024 + n.val) 8 →
      1024 + n.val ≤ orbit (1024 + n.val) 16 →
      1024 + n.val ≤ orbit (1024 + n.val) 24 →
      TreeSurvives24 ((1024 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `1280` through `1535`. -/
theorem smallCertificateAll24_chunk_1280 (n : Fin 256) :
    3 ≤ 1280 + n.val →
      1280 + n.val ≤ orbit (1280 + n.val) 8 →
      1280 + n.val ≤ orbit (1280 + n.val) 16 →
      1280 + n.val ≤ orbit (1280 + n.val) 24 →
      TreeSurvives24 ((1280 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `1536` through `1791`. -/
theorem smallCertificateAll24_chunk_1536 (n : Fin 256) :
    3 ≤ 1536 + n.val →
      1536 + n.val ≤ orbit (1536 + n.val) 8 →
      1536 + n.val ≤ orbit (1536 + n.val) 16 →
      1536 + n.val ≤ orbit (1536 + n.val) 24 →
      TreeSurvives24 ((1536 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `1792` through `2047`. -/
theorem smallCertificateAll24_chunk_1792 (n : Fin 256) :
    3 ≤ 1792 + n.val →
      1792 + n.val ≤ orbit (1792 + n.val) 8 →
      1792 + n.val ≤ orbit (1792 + n.val) 16 →
      1792 + n.val ≤ orbit (1792 + n.val) 24 →
      TreeSurvives24 ((1792 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `2048` through `2303`. -/
theorem smallCertificateAll24_chunk_2048 (n : Fin 256) :
    3 ≤ 2048 + n.val →
      2048 + n.val ≤ orbit (2048 + n.val) 8 →
      2048 + n.val ≤ orbit (2048 + n.val) 16 →
      2048 + n.val ≤ orbit (2048 + n.val) 24 →
      TreeSurvives24 ((2048 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `2304` through `2559`. -/
theorem smallCertificateAll24_chunk_2304 (n : Fin 256) :
    3 ≤ 2304 + n.val →
      2304 + n.val ≤ orbit (2304 + n.val) 8 →
      2304 + n.val ≤ orbit (2304 + n.val) 16 →
      2304 + n.val ≤ orbit (2304 + n.val) 24 →
      TreeSurvives24 ((2304 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `2560` through `2815`. -/
theorem smallCertificateAll24_chunk_2560 (n : Fin 256) :
    3 ≤ 2560 + n.val →
      2560 + n.val ≤ orbit (2560 + n.val) 8 →
      2560 + n.val ≤ orbit (2560 + n.val) 16 →
      2560 + n.val ≤ orbit (2560 + n.val) 24 →
      TreeSurvives24 ((2560 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Finite joint certificate on inputs `2816` through `3018`. -/
theorem smallCertificateAll24_chunk_2816 (n : Fin 203) :
    3 ≤ 2816 + n.val →
      2816 + n.val ≤ orbit (2816 + n.val) 8 →
      2816 + n.val ≤ orbit (2816 + n.val) 16 →
      2816 + n.val ≤ orbit (2816 + n.val) 24 →
      TreeSurvives24 ((2816 + n.val) % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide +revert

/-- Assemble the twelve ordinary-kernel chunks below the uniform threshold. -/
theorem smallCertificateAll24 :
    ∀ n : Fin 3019, 3 ≤ n.val →
      n.val ≤ orbit n.val 8 → n.val ≤ orbit n.val 16 →
      n.val ≤ orbit n.val 24 → TreeSurvives24 (n.val % 16777216) := by
  intro n hn3 hnon8 hnon16 hnon24

  by_cases h0 : n.val < 256
  · have h := smallCertificateAll24_chunk_0 ⟨n.val - 0, by omega⟩
    have heq : 0 + (n.val - 0) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h256 : n.val < 512
  · have h := smallCertificateAll24_chunk_256 ⟨n.val - 256, by omega⟩
    have heq : 256 + (n.val - 256) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h512 : n.val < 768
  · have h := smallCertificateAll24_chunk_512 ⟨n.val - 512, by omega⟩
    have heq : 512 + (n.val - 512) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h768 : n.val < 1024
  · have h := smallCertificateAll24_chunk_768 ⟨n.val - 768, by omega⟩
    have heq : 768 + (n.val - 768) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h1024 : n.val < 1280
  · have h := smallCertificateAll24_chunk_1024 ⟨n.val - 1024, by omega⟩
    have heq : 1024 + (n.val - 1024) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h1280 : n.val < 1536
  · have h := smallCertificateAll24_chunk_1280 ⟨n.val - 1280, by omega⟩
    have heq : 1280 + (n.val - 1280) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h1536 : n.val < 1792
  · have h := smallCertificateAll24_chunk_1536 ⟨n.val - 1536, by omega⟩
    have heq : 1536 + (n.val - 1536) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h1792 : n.val < 2048
  · have h := smallCertificateAll24_chunk_1792 ⟨n.val - 1792, by omega⟩
    have heq : 1792 + (n.val - 1792) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h2048 : n.val < 2304
  · have h := smallCertificateAll24_chunk_2048 ⟨n.val - 2048, by omega⟩
    have heq : 2048 + (n.val - 2048) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h2304 : n.val < 2560
  · have h := smallCertificateAll24_chunk_2304 ⟨n.val - 2304, by omega⟩
    have heq : 2304 + (n.val - 2304) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  by_cases h2560 : n.val < 2816
  · have h := smallCertificateAll24_chunk_2560 ⟨n.val - 2560, by omega⟩
    have heq : 2560 + (n.val - 2560) = n.val := by omega
    rw [heq] at h
    exact h hn3 hnon8 hnon16 hnon24

  have h := smallCertificateAll24_chunk_2816 ⟨n.val - 2816, by omega⟩
  have heq : 2816 + (n.val - 2816) = n.val := by omega
  rw [heq] at h
  exact h hn3 hnon8 hnon16 hnon24

/-- Exact joint reduction: above two, non-descent at all three horizons puts
the input in the three-stage survivor tree. -/
theorem treeSurvives24_of_not_descent {n : ℕ} (hn : 3 ≤ n)
    (hnon8 : n ≤ orbit n 8) (hnon16 : n ≤ orbit n 16)
    (hnon24 : n ≤ orbit n 24) : TreeSurvives24 (n % 16777216) := by
  by_cases hlarge : 3019 ≤ n
  · exact treeSurvives24_of_not_descent_3019 hlarge hnon8 hnon16 hnon24
  · exact smallCertificateAll24 ⟨n, by omega⟩ hn hnon8 hnon16 hnon24

/-- The exact joint cutoff cannot be lowered: `2` is a non-surviving
non-descent example at all three horizons. -/
theorem counterexample_joint_2 :
    2 ≤ orbit 2 8 ∧ 2 ≤ orbit 2 16 ∧ 2 ≤ orbit 2 24 ∧
      ¬ TreeSurvives24 (2 % 16777216) := by
  unfold TreeSurvives24 Survives8 Survives16 Survives24
  decide

end CollatzAdaptiveSieve

namespace CollatzAdaptiveSieve

open Finset

/-- Count the `256 × 65536` grid by its 16-bit low-residue fibers.  The
enumeration used by the predicate is consequently only the 4127 surviving
parent fibers, rather than a blind scan of all `2^24` inputs. -/
theorem count_eq_sum_fibers24 (P R : ℕ → Prop) [DecidablePred P] [DecidablePred R] :
    Nat.count (fun x => R (x % 65536) ∧ P x) 16777216 =
      ∑ r ∈ (range 65536).filter R,
        Nat.count (fun q => P (65536 * q + r)) 256 := by
  let S := {x ∈ range 16777216 | R (x % 65536) ∧ P x}
  let G := ((range 256) ×ˢ (range 65536)).filter
    (fun qr => R qr.2 ∧ P (65536 * qr.1 + qr.2))
  have hcard : S.card = G.card := by
    apply Finset.card_bij (fun x _ => (x / 65536, x % 65536))
    · intro x hx
      simp only [S, mem_filter, mem_range] at hx
      simp only [G, mem_filter, mem_product, mem_range]
      have hdecomp : 65536 * (x / 65536) + x % 65536 = x := Nat.div_add_mod x 65536
      refine ⟨⟨by omega, Nat.mod_lt _ (by decide)⟩, ?_⟩
      simpa only [hdecomp] using hx.2
    · intro x _ y _ hxy
      have hdiv : x / 65536 = y / 65536 := congrArg Prod.fst hxy
      have hmod : x % 65536 = y % 65536 := congrArg Prod.snd hxy
      calc
        x = 65536 * (x / 65536) + x % 65536 := (Nat.div_add_mod x 65536).symm
        _ = 65536 * (y / 65536) + y % 65536 := by rw [hdiv, hmod]
        _ = y := Nat.div_add_mod y 65536
    · intro qr hqr
      simp only [G, mem_filter, mem_product, mem_range] at hqr
      have hmod : (65536 * qr.1 + qr.2) % 65536 = qr.2 := by omega
      refine ⟨65536 * qr.1 + qr.2, ?_, ?_⟩
      · simp only [S, mem_filter, mem_range]
        refine ⟨by omega, ?_⟩
        simpa only [hmod] using hqr.2
      · apply Prod.ext <;> dsimp
        · omega
        · exact hmod
  rw [Nat.count_eq_card_filter_range]
  change S.card = _
  rw [hcard]
  dsimp only [G]
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  have hinner (r : ℕ) :
      (∑ q ∈ range 256, if R r ∧ P (65536 * q + r) then 1 else 0) =
        if R r then Nat.count (fun q => P (65536 * q + r)) 256 else 0 := by
    by_cases hr : R r
    · rw [if_pos hr]
      simp only [hr, true_and]
      rw [Nat.count_eq_card_filter_range, Finset.card_filter]
    · rw [if_neg hr]
      simp only [hr, false_and]
      simp
  simp_rw [hinner]
  rw [← Finset.sum_filter]

/-- Exact children count over one 16-bit parent fiber. -/
def parentFiberCount24 (r : ℕ) : ℕ :=
  Nat.count (fun q => Survives24 (65536 * q + r)) 256

/-- The canonical 24-bit tree count. -/
def TreeN24 : ℕ := Nat.count TreeSurvives24 16777216

/-- The complete tree count is exactly the sum of children over the surviving
16-bit parents.  Filtering this finite sum to an explicit 4127-parent list is
a separate finite-table certification. -/
theorem treeN24_eq_sum_tree16_fibers :
    TreeN24 = ∑ r ∈ (range 65536).filter TreeSurvives16, parentFiberCount24 r := by
  have hpred : (fun x => TreeSurvives16 (x % 65536) ∧ Survives24 x) =
      TreeSurvives24 := by
    funext x
    apply propext
    have hS : cycleOdds x 24 = cycleOdds (x % 16777216) 24 :=
      cycleOdds_eq_of_modEq (Nat.mod_modEq x 16777216).symm
    unfold TreeSurvives16 TreeSurvives24 Survives24
    rw [Nat.mod_mod_of_dvd x (by decide : 256 ∣ 65536), and_assoc, hS]
  unfold TreeN24 parentFiberCount24
  simp only [← hpred]
  exact count_eq_sum_fibers24 Survives24 TreeSurvives16

/-- Once the independently checked exact value is installed, the requested
strict three-percent claim is refuted, not proved. -/
theorem treeN24_not_below_three_percent_of_exact (h : TreeN24 = 559690) :
    ¬ TreeN24 * 100 < 3 * 16777216 := by
  rw [h]
  decide

/-- The true, slightly weaker four-percent bound obtained from the same exact
count. -/
theorem treeN24_below_four_percent_of_exact (h : TreeN24 = 559690) :
    TreeN24 * 100 < 4 * 16777216 := by
  rw [h]
  decide

end CollatzAdaptiveSieve

/-!
# Mersenne horizons, maximal odd runs, and bit balance

Times are zero based: the first `r` iterates are at times `0, ..., r-1`.
No convergence statement is assumed or proved.  Positivity is explicit in bit
balance; without it, `n = 0`, `k = 1` is a counterexample.
-/

set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzLevel11OddRuns

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def orbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Number of odd steps at times strictly before `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if orbit n k % 2 = 0 then 0 else 1

@[simp] theorem orbit_zero (n : ℕ) : orbit n 0 = n := rfl

theorem orbit_succ (n : ℕ) (k : ℕ) :
    orbit n (k + 1) = acceleratedStep (orbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

theorem orbit_succ' (n : ℕ) (k : ℕ) :
    orbit n (k + 1) = orbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

@[simp] theorem orbit_one (n : ℕ) : orbit n 1 = acceleratedStep n := by
  rw [show 1 = 0 + 1 by omega, orbit_succ, orbit_zero]

theorem orbit_add (n m k : ℕ) :
    orbit n (m + k) = orbit (orbit n m) k := by
  simpa [orbit, Nat.add_comm] using
    (Function.iterate_add_apply acceleratedStep k m n)

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

theorem cycleOdds_succ_of_even {n k : ℕ} (h : orbit n k % 2 = 0) :
    cycleOdds n (k + 1) = cycleOdds n k := by
  simp [cycleOdds, h]

theorem cycleOdds_succ_of_odd {n k : ℕ} (h : orbit n k % 2 = 1) :
    cycleOdds n (k + 1) = cycleOdds n k + 1 := by
  simp [cycleOdds, h]

theorem acceleratedStep_of_even {n : ℕ} (hn : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, hn]

theorem acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  simp [acceleratedStep, hnot]

theorem acceleratedStep_of_even_mod {n : ℕ} (hn : n % 2 = 0) :
    acceleratedStep n = n / 2 := by
  exact acceleratedStep_of_even (Nat.even_iff.mpr hn)

theorem acceleratedStep_of_odd_mod {n : ℕ} (hn : n % 2 = 1) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  exact acceleratedStep_of_odd (Nat.odd_iff.mpr hn)

/-- The exact odd-step identity, without division in its conclusion. -/
theorem two_mul_acceleratedStep_of_odd {n : ℕ} (hn : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  rw [acceleratedStep_of_odd hn]
  have heven : Even (3 * n + 1) := by
    obtain ⟨k, rfl⟩ := hn
    exact ⟨3 * k + 2, by ring⟩
  exact Nat.two_mul_div_two_of_even heven

theorem two_mul_acceleratedStep_of_odd_mod {n : ℕ} (hn : n % 2 = 1) :
    2 * acceleratedStep n = 3 * n + 1 := by
  exact two_mul_acceleratedStep_of_odd (Nat.odd_iff.mpr hn)

/-! ## Odd prefixes and the sharp Mersenne obstruction -/

/-- Subtraction-free closed form for an initial run of odd iterates. -/
theorem oddPrefix_data (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (orbit n j)) :
    ∃ m : ℕ, n + 1 = 2 ^ r * m ∧
      orbit n r + 1 = 3 ^ r * m ∧ 0 < m := by
  induction r with
  | zero =>
      exact ⟨n + 1, by simp, by simp, by omega⟩
  | succ r ih =>
      have hprefix : ∀ j < r, Odd (orbit n j) := by
        intro j hj
        exact hodd j (Nat.lt_trans hj (Nat.lt_succ_self r))
      obtain ⟨m, hn, horbit, hmpos⟩ := ih hprefix
      have hxodd : Odd (orbit n r) := hodd r (Nat.lt_succ_self r)
      have hevenSucc : Even (orbit n r + 1) := by
        obtain ⟨a, ha⟩ := hxodd
        refine ⟨a + 1, ?_⟩
        omega
      have hprodOdd : Odd (3 ^ r) := (by decide : Odd 3).pow
      have hmeven : Even m := by
        by_contra hmeven
        have hmodd : Odd m := Nat.not_even_iff_odd.mp hmeven
        have hoddProd : Odd (3 ^ r * m) := hprodOdd.mul hmodd
        rw [← horbit] at hoddProd
        exact (Nat.not_even_iff_odd.mpr hoddProd) hevenSucc
      obtain ⟨q, hq⟩ := hmeven
      have hn' : n + 1 = 2 ^ (r + 1) * q := by
        calc
          n + 1 = 2 ^ r * m := hn
          _ = 2 ^ r * (q + q) := by rw [hq]
          _ = 2 ^ (r + 1) * q := by ring
      have horbit' : orbit n (r + 1) + 1 = 3 ^ (r + 1) * q := by
        have hstep := two_mul_acceleratedStep_of_odd hxodd
        have horbitEq : orbit n r + 1 = 2 * (3 ^ r * q) := by
          calc
            orbit n r + 1 = 3 ^ r * m := horbit
            _ = 3 ^ r * (q + q) := by rw [hq]
            _ = 2 * (3 ^ r * q) := by ring
        rw [orbit_succ]
        have hpow : 3 ^ (r + 1) * q = 3 * (3 ^ r * q) := by ring
        rw [hpow]
        omega
      have hqpos : 0 < q := by
        by_contra hqpos
        have hqzero : q = 0 := Nat.eq_zero_of_not_pos hqpos
        rw [hqzero] at hn'
        simp at hn'
      exact ⟨q, hn', horbit', hqpos⟩

/-- Closed form with natural subtraction, valid because the product is positive. -/
theorem oddPrefix_closedForm (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (orbit n j)) :
    ∃ m : ℕ, n + 1 = 2 ^ r * m ∧
      orbit n r = 3 ^ r * m - 1 ∧ 0 < m := by
  obtain ⟨m, hn, horbit, hm⟩ := oddPrefix_data n r hodd
  exact ⟨m, hn, Nat.eq_sub_of_add_eq horbit, hm⟩

/-- An odd prefix of length `r` forces `2 ^ r ≤ n + 1`. -/
theorem two_pow_le_add_one_of_oddPrefix (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (orbit n j)) :
    2 ^ r ≤ n + 1 := by
  obtain ⟨m, hn, _, hm⟩ := oddPrefix_data n r hodd
  calc
    2 ^ r = 2 ^ r * 1 := by rw [mul_one]
    _ ≤ 2 ^ r * m := Nat.mul_le_mul_left _ hm
    _ = n + 1 := hn.symm

/-- Every initial odd run has length at most the size of its starting value. -/
theorem oddPrefix_le_size (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (orbit n j)) :
    r ≤ Nat.size n := by
  have hlow : 2 ^ r ≤ n + 1 := two_pow_le_add_one_of_oddPrefix n r hodd
  have hhigh : n + 1 ≤ 2 ^ Nat.size n := Nat.lt_size_self n
  have hpow : 2 ^ r ≤ 2 ^ Nat.size n := hlow.trans hhigh
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow

/-- Slightly sharper form using `Nat.size (n+1)`. -/
theorem oddPrefix_lt_size_add_one (n : ℕ) (r : ℕ)
    (hodd : ∀ j < r, Odd (orbit n j)) :
    r < Nat.size (n + 1) :=
  Nat.lt_size.mpr (two_pow_le_add_one_of_oddPrefix n r hodd)

/-- A literally maximal odd prefix ends in an even iterate. -/
theorem even_of_maximalOddPrefix {n : ℕ} {r : ℕ}
    (hodd : ∀ j < r, Odd (orbit n j))
    (hmax : ¬ ∀ j < r + 1, Odd (orbit n j)) :
    Even (orbit n r) := by
  apply Nat.not_odd_iff_even.mp
  intro hxodd
  apply hmax
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjr | hjr
  · simpa [hjr] using hxodd
  · exact hodd j hjr

/-- If the odd prefix reaches the size bound, the next value is even. -/
theorem even_after_oddPrefix_of_eq_size {n : ℕ} {r : ℕ}
    (hodd : ∀ j < r, Odd (orbit n j))
    (hr : r = Nat.size n) : Even (orbit n r) := by
  apply Nat.not_odd_iff_even.mp
  intro hxodd
  have hextended : ∀ j < r + 1, Odd (orbit n j) := by
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjr | hjr
    · simpa [hjr] using hxodd
    · exact hodd j hjr
  have hbound := oddPrefix_le_size n (r + 1) hextended
  omega

/-- An even iterate occurs at one of the positions `0, ..., Nat.size n`. -/
theorem exists_even_orbit_le_size (n : ℕ) :
    ∃ j ≤ Nat.size n, Even (orbit n j) := by
  classical
  by_cases h : ∀ j < Nat.size n + 1, Odd (orbit n j)
  · have hbound := oddPrefix_le_size n (Nat.size n + 1) h
    omega
  · push Not at h
    obtain ⟨j, hj, hnot⟩ := h
    exact ⟨j, by omega, Nat.not_odd_iff_even.mp hnot⟩

/-- In particular, the first `Nat.size n + 1` iterates cannot all be odd. -/
theorem not_all_first_size_add_one_odd (n : ℕ) :
    ¬ ∀ j < Nat.size n + 1, Odd (orbit n j) := by
  intro hodd
  have hbound := oddPrefix_le_size n (Nat.size n + 1) hodd
  omega

/-- The divisibility representation conversely produces an odd prefix. -/
theorem oddPrefix_of_add_one_eq (n : ℕ) (r : ℕ) (m : ℕ)
    (hn : n + 1 = 2 ^ r * m) :
    ∀ j < r, Odd (orbit n j) := by
  induction r generalizing n m with
  | zero =>
      intro j hj
      omega
  | succ r ih =>
      have heven : Even (n + 1) := by
        refine ⟨2 ^ r * m, ?_⟩
        calc
          n + 1 = 2 ^ (r + 1) * m := hn
          _ = (2 ^ r * m) + (2 ^ r * m) := by ring
      have hnodd : Odd n := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hstep : acceleratedStep n + 1 = 2 ^ r * (3 * m) := by
        have htwo := two_mul_acceleratedStep_of_odd hnodd
        have hpow : 2 ^ (r + 1) * m = 2 * (2 ^ r * m) := by ring
        rw [hpow] at hn
        have htarget : 2 ^ r * (3 * m) = 3 * (2 ^ r * m) := by ring
        rw [htarget]
        omega
      intro j hj
      cases j with
      | zero => simpa using hnodd
      | succ j =>
          have hrec := ih (acceleratedStep n) (3 * m) hstep j (by omega)
          have hshift : orbit n (j + 1) = orbit (acceleratedStep n) j := by
            exact Function.iterate_succ_apply acceleratedStep j n
          rw [hshift]
          exact hrec

/-- For every `K`, the Mersenne input `2^K-1` has its first `K` iterates odd. -/
theorem mersenne_oddPrefix (K : ℕ) :
    ∀ j < K, Odd (orbit (2 ^ K - 1) j) := by
  apply oddPrefix_of_add_one_eq (2 ^ K - 1) K 1
  have hp : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
  simpa using Nat.sub_add_cancel hp

/-- Exact bit length of a Mersenne number, including `K = 0`. -/
theorem size_two_pow_sub_one (K : ℕ) : Nat.size (2 ^ K - 1) = K := by
  cases K with
  | zero => decide
  | succ K =>
      apply Nat.le_antisymm
      · apply Nat.size_le.mpr
        have hp : 0 < 2 ^ (K + 1) := Nat.two_pow_pos _
        omega
      · have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
        have hp : 0 < 2 ^ K := Nat.two_pow_pos _
        have hlt : K < Nat.size (2 ^ (K + 1) - 1) := by
          apply Nat.lt_size.mpr
          omega
        omega

/-- The fixed-horizon bound is sharp, and the immediately following value is even. -/
theorem mersenne_attains_size_bound (K : ℕ) :
    (∀ j < K, Odd (orbit (2 ^ K - 1) j)) ∧
      Nat.size (2 ^ K - 1) = K ∧
      Even (orbit (2 ^ K - 1) K) := by
  have hodd := mersenne_oddPrefix K
  have hsize := size_two_pow_sub_one K
  exact ⟨hodd, hsize, even_after_oddPrefix_of_eq_size hodd hsize.symm⟩

/-! ## Maximal odd-run decomposition -/

/-- The first even iterate gives a maximal initial odd run and even endpoint. -/
theorem exists_maximalOddPrefix (n : ℕ) :
    ∃ r ≤ Nat.size n, (∀ j < r, Odd (orbit n j)) ∧ Even (orbit n r) := by
  classical
  obtain ⟨s, hs, hseven⟩ := exists_even_orbit_le_size n
  let h : ∃ j, Even (orbit n j) := ⟨s, hseven⟩
  refine ⟨Nat.find h, (Nat.find_le (h := h) hseven).trans hs, ?_, Nat.find_spec h⟩
  intro j hj
  exact Nat.not_even_iff_odd.mp (Nat.find_min h hj)

/-- Shifted form: an odd run beginning at time `a` has length at most the size
of its current start and terminates at an even iterate. -/
theorem exists_maximalOddRun (n a : ℕ) :
    ∃ r ≤ Nat.size (orbit n a),
      (∀ j < r, Odd (orbit n (a + j))) ∧ Even (orbit n (a + r)) := by
  classical
  obtain ⟨r, hr, hodd, heven⟩ := exists_maximalOddPrefix (orbit n a)
  refine ⟨r, hr, ?_, ?_⟩
  · intro j hj
    rw [orbit_add]
    exact hodd j hj
  · rw [orbit_add]
    exact heven

/-- Every supplied shifted odd run, maximal or not, is bounded by the size of
its current starting value. -/
theorem oddRun_le_size {n a r : ℕ}
    (hodd : ∀ j < r, Odd (orbit n (a + j))) :
    r ≤ Nat.size (orbit n a) := by
  apply oddPrefix_le_size (orbit n a) r
  intro j hj
  have h := hodd j hj
  rwa [orbit_add] at h

/-- A supplied maximal shifted odd run has the expected length bound and even
endpoint, with no unfolding of the first-even construction required. -/
theorem maximalOddRun_spec {n a r : ℕ}
    (hodd : ∀ j < r, Odd (orbit n (a + j)))
    (hmax : ¬ ∀ j < r + 1, Odd (orbit n (a + j))) :
    r ≤ Nat.size (orbit n a) ∧ Even (orbit n (a + r)) := by
  refine ⟨oddRun_le_size hodd, ?_⟩
  have hodd' : ∀ j < r, Odd (orbit (orbit n a) j) := by
    intro j hj
    have h := hodd j hj
    rwa [orbit_add] at h
  have hmax' : ¬ ∀ j < r + 1, Odd (orbit (orbit n a) j) := by
    intro hall
    apply hmax
    intro j hj
    have h := hall j hj
    rwa [orbit_add]
  rw [orbit_add]
  exact even_of_maximalOddPrefix hodd' hmax'

/-- A supplied maximal odd prefix has the same length and endpoint properties. -/
theorem maximalOddPrefix_spec {n r : ℕ}
    (hodd : ∀ j < r, Odd (orbit n j))
    (hmax : ¬ ∀ j < r + 1, Odd (orbit n j)) :
    r ≤ Nat.size n ∧ Even (orbit n r) :=
  ⟨oddPrefix_le_size n r hodd, even_of_maximalOddPrefix hodd hmax⟩

/-! ## Bit balance -/

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : Even n
  · rw [acceleratedStep_of_even h]
    obtain ⟨r, hr⟩ := h
    rw [hr]
    exact Nat.div_pos (by omega) (by norm_num)
  · have ho : Odd n := Nat.not_even_iff_odd.mp h
    rw [acceleratedStep_of_odd ho]
    exact Nat.div_pos (by omega) (by norm_num)

theorem orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [orbit_succ]
      exact acceleratedStep_pos ih

/-- Positive halving decreases bit length by exactly one. -/
theorem size_acceleratedStep_add_one_of_even_pos {n : ℕ} (hn : 0 < n)
    (heven : n % 2 = 0) :
    Nat.size (acceleratedStep n) + 1 = Nat.size n := by
  have hdiv : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
  have htwo : 2 ≤ n := by omega
  have hqpos : 0 < n / 2 := Nat.div_pos htwo (by norm_num)
  have hmul : n / 2 * 2 = n := Nat.div_mul_cancel hdiv
  have hsize : Nat.size n = Nat.size (n / 2) + 1 := by
    calc
      Nat.size n = Nat.size (n / 2 * 2) := congrArg Nat.size hmul.symm
      _ = Nat.size (n / 2) + 1 := by
        simpa [Nat.shiftLeft_eq_mul_pow] using
          (Nat.size_shiftLeft (m := n / 2) (Nat.ne_of_gt hqpos) 1)
  rw [acceleratedStep_of_even_mod heven, hsize]

/-- An odd accelerated step strictly increases its input. -/
theorem lt_acceleratedStep_of_odd {n : ℕ} (hn : n % 2 = 1) :
    n < acceleratedStep n := by
  have hdouble := two_mul_acceleratedStep_of_odd_mod hn
  omega

/-- After an odd step, bit length stays the same or grows by exactly one. -/
theorem size_acceleratedStep_bounds_of_odd_pos {n : ℕ} (_hn : 0 < n)
    (hodd : n % 2 = 1) :
    Nat.size n ≤ Nat.size (acceleratedStep n) ∧
      Nat.size (acceleratedStep n) ≤ Nat.size n + 1 := by
  have hdouble := two_mul_acceleratedStep_of_odd_mod hodd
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

/-- Non-truncated bit balance for a positive start. -/
theorem size_orbit_add_k_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (orbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkpos : 0 < orbit n k := orbit_pos hn k
      by_cases heven : orbit n k % 2 = 0
      · have hsize := size_acceleratedStep_add_one_of_even_pos hkpos heven
        rw [orbit_succ, cycleOdds_succ_of_even heven]
        omega
      · have hodd : orbit n k % 2 = 1 := by omega
        have hsize := (size_acceleratedStep_bounds_of_odd_pos hkpos hodd).2
        rw [orbit_succ, cycleOdds_succ_of_odd hodd]
        omega

/-- Sparse odd steps force a strict bit-length descent. -/
theorem size_orbit_lt_of_two_mul_odds_lt {n k : ℕ} (hn : 0 < n)
    (hsparse : 2 * cycleOdds n k < k) :
    Nat.size (orbit n k) < Nat.size n := by
  have hbound := size_orbit_add_k_le hn k
  omega

/-- Strictly smaller binary size implies strictly smaller numerical value. -/
theorem lt_of_size_lt {a b : ℕ} (h : Nat.size a < Nat.size b) : a < b := by
  by_contra hab
  have hba : b ≤ a := by omega
  exact (Nat.not_le_of_gt h) (Nat.size_le_size hba)

/-! ## Boundary checks -/

theorem adaptive_boundary_tests :
    Even (orbit 0 0) ∧ Even (orbit 1 1) ∧ Even (orbit 2 0) ∧ Even (orbit 3 2) := by
  decide

theorem mersenne_boundary_tests :
    Odd (orbit (2 ^ 1 - 1) 0) ∧
      (∀ j < 5, Odd (orbit (2 ^ 5 - 1) j)) ∧
      Even (orbit (2 ^ 5 - 1) 5) := by
  decide

/-- Positivity cannot be deleted from `size_orbit_add_k_le`. -/
theorem zero_bitBalance_counterexample :
    ¬ Nat.size (orbit 0 1) + 1 ≤ Nat.size 0 + 2 * cycleOdds 0 1 := by
  decide

end CollatzLevel11OddRuns

namespace CollatzAdaptiveSieve

/-- The ordinary, unaccelerated Collatz step. -/
def standardStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Standard orbit, based at time zero. -/
def standardOrbit (n : ℕ) (m : ℕ) : ℕ := standardStep^[m] n

@[simp] theorem standardOrbit_zero (n : ℕ) : standardOrbit n 0 = n := rfl

theorem standardOrbit_succ (n m : ℕ) :
    standardOrbit n (m + 1) = standardStep (standardOrbit n m) := by
  exact Function.iterate_succ_apply' standardStep m n

/-- A positive-time bit-length descent bounded by `W` applied to the initial
binary size. -/
def WindowedBitLengthDescent (W : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ W (Nat.size n) ∧
    Nat.size (orbit n k) < Nat.size n

/-- Carry/overflow non-persistence, with its numerical-descent alternative. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (orbit n k) < Nat.size n ∨ orbit n k < n)

/-- Accelerated convergence.  This definition is not inhabited here. -/
def AcceleratedCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, orbit n k = 1

/-- Standard Collatz convergence.  This definition is not inhabited here. -/
def StandardCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, standardStep^[m] n = 1

/-- The exact positive-start bit-balance statement, proved below.  Positivity
is necessary: the unqualified version fails at `n = 0`, `k = 1`. -/
def OrbitBitBalance : Prop :=
  ∀ n : ℕ, 0 < n → ∀ k : ℕ,
    Nat.size (orbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k

/-- `[X]` The literal linear sparse-odd-window statement.  It is retained only
to state its refutation at `n = 27` below; it is not an open hypothesis. -/
def LinearBitWindowCollatzConjecture : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ,
    1 ≤ k ∧ k ≤ c * Nat.size n ∧ 2 * cycleOdds n k < k

/-- Bit balance and the strict odd-count inequality give strict size descent.
The proof uses natural arithmetic only; in particular there is no off-by-one
conversion between `k` and the number of counted states. -/
theorem size_lt_of_bitBalance {n k : ℕ}
    (hbit : Nat.size (orbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k)
    (hodd : 2 * cycleOdds n k < k) :
    Nat.size (orbit n k) < Nat.size n := by
  omega

/-- A bounded size descent immediately supplies the size alternative of carry
non-persistence.  The window bound is not needed for this implication. -/
theorem carryOverflowNonPersistence_of_windowed {W : ℕ → ℕ}
    (hW : WindowedBitLengthDescent W) : CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hkpos, _hkbound, hdesc⟩ := hW n hn
  exact ⟨k, hkpos, Or.inl hdesc⟩

/-- A smaller binary size implies a smaller natural value. -/
theorem lt_of_size_lt {a b : ℕ} (h : Nat.size a < Nat.size b) : a < b := by
  by_contra hab
  have hba : b ≤ a := by omega
  exact (Nat.not_le_of_gt h) (Nat.size_le_size hba)

/-- Positive-time strict numerical descent at every input greater than one. -/
def StrictNumericalDescent : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ orbit n k < n

theorem strictNumericalDescent_of_carry
    (hcarry : CarryOverflowNonPersistence) : StrictNumericalDescent := by
  intro n hn
  by_cases hn2 : n = 2
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    norm_num [orbit, acceleratedStep]
  · obtain ⟨k, hkpos, hsize | hvalue⟩ := hcarry n (by omega)
    · exact ⟨k, by omega, lt_of_size_lt hsize⟩
    · exact ⟨k, by omega, hvalue⟩

theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  by_cases h : Even n
  · have hstep : acceleratedStep n = n / 2 := by simp [acceleratedStep, h]
    rw [hstep]
    obtain ⟨q, hq⟩ := h
    rw [hq]
    exact Nat.div_pos (by omega) (by norm_num)
  · have hdiv : 0 < (3 * n + 1) / 2 := Nat.div_pos (by omega) (by norm_num)
    simpa [acceleratedStep, h] using hdiv

/-- Positivity is inherited by every accelerated iterate. -/
theorem orbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < orbit n k := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [orbit_succ]
      exact acceleratedStep_pos ih

/-- `[C]` Well-founded numerical descent gives accelerated arrival at one. -/
theorem acceleratedCollatzConjecture_of_carry
    (hcarry : CarryOverflowNonPersistence) : AcceleratedCollatzConjecture := by
  have hdesc := strictNumericalDescent_of_carry hcarry
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      obtain ⟨k, _hkpos, hkn⟩ := hdesc n (by omega)
      obtain ⟨j, hj⟩ := ih (orbit n k) hkn (orbit_pos (by omega) k)
      refine ⟨k + j, ?_⟩
      rw [orbit_add, hj]

/-- `[C]` Accelerated convergence conversely gives carry non-persistence. -/
theorem carryOverflowNonPersistence_of_acceleratedCollatz
    (hconv : AcceleratedCollatzConjecture) : CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hk⟩ := hconv n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [orbit_zero] at hk
    omega
  exact ⟨k, hkpos, Or.inr (by rw [hk]; omega)⟩

/-- Carry is exactly accelerated-Collatz strength.  The separate literal
linear-window proposition is proved false below, not left as an open strengthening. -/
theorem carryOverflowNonPersistence_iff_acceleratedCollatz :
    CarryOverflowNonPersistence ↔ AcceleratedCollatzConjecture :=
  ⟨acceleratedCollatzConjecture_of_carry,
    carryOverflowNonPersistence_of_acceleratedCollatz⟩

/-- Every accelerated state occurs in the standard trajectory. -/
theorem exists_standardOrbit_eq_orbit (n k : ℕ) :
    ∃ m : ℕ, standardOrbit n m = orbit n k := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      by_cases heven : orbit n k % 2 = 0
      · have hEven : Even (orbit n k) := Nat.even_iff.mpr heven
        refine ⟨m + 1, ?_⟩
        rw [standardOrbit_succ, hm, orbit_succ]
        simp [standardStep, acceleratedStep, heven, hEven]
      · have hodd : orbit n k % 2 = 1 := by omega
        have hOdd : Odd (orbit n k) := Nat.odd_iff.mpr hodd
        have hNotEven : ¬ Even (orbit n k) := Nat.not_even_iff_odd.mpr hOdd
        have h3even : (3 * orbit n k + 1) % 2 = 0 := by omega
        refine ⟨m + 2, ?_⟩
        rw [show m + 2 = (m + 1) + 1 by omega]
        rw [standardOrbit_succ, standardOrbit_succ, hm, orbit_succ]
        simp [standardStep, acceleratedStep, hodd, h3even, hNotEven]

/-- A standard state is either an accelerated state or the intermediate state
just after an odd standard step. -/
def StandardView (n m k : ℕ) : Prop :=
  standardOrbit n m = orbit n k ∨
    (orbit n k % 2 = 1 ∧ standardOrbit n m = 3 * orbit n k + 1)

/-- The two-state view holds at every standard time. -/
theorem exists_standardView (n m : ℕ) : ∃ k : ℕ, StandardView n m k := by
  induction m with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      rcases hk with hk | hk
      · by_cases heven : orbit n k % 2 = 0
        · have hEven : Even (orbit n k) := Nat.even_iff.mpr heven
          refine ⟨k + 1, Or.inl ?_⟩
          rw [standardOrbit_succ, hk, orbit_succ]
          simp [standardStep, acceleratedStep, heven, hEven]
        · have hodd : orbit n k % 2 = 1 := by omega
          refine ⟨k, Or.inr ⟨hodd, ?_⟩⟩
          rw [standardOrbit_succ, hk]
          simp [standardStep, hodd]
      · rcases hk with ⟨hodd, hk⟩
        have hOdd : Odd (orbit n k) := Nat.odd_iff.mpr hodd
        have hNotEven : ¬ Even (orbit n k) := Nat.not_even_iff_odd.mpr hOdd
        refine ⟨k + 1, Or.inl ?_⟩
        have h3even : (3 * orbit n k + 1) % 2 = 0 := by omega
        rw [standardOrbit_succ, orbit_succ, hk]
        simp [standardStep, acceleratedStep, h3even, hNotEven]

/-- If a standard trajectory reaches one, the accelerated trajectory reaches
one too. -/
theorem exists_orbit_eq_one_of_standard {n m : ℕ}
    (hm : standardOrbit n m = 1) : ∃ k : ℕ, orbit n k = 1 := by
  obtain ⟨k, hk | hk⟩ := exists_standardView n m
  · exact ⟨k, hk.symm.trans hm⟩
  · rw [hk.2] at hm
    omega

/-- Exact equivalence of the accelerated and standard statements. -/
theorem acceleratedCollatz_iff_standardCollatz :
    AcceleratedCollatzConjecture ↔ StandardCollatzConjecture := by
  constructor
  · intro h n hn
    obtain ⟨k, hk⟩ := h n hn
    obtain ⟨m, hm⟩ := exists_standardOrbit_eq_orbit n k
    exact ⟨m, hm.trans hk⟩
  · intro h n hn
    obtain ⟨m, hm⟩ := h n hn
    exact exists_orbit_eq_one_of_standard hm

/-- At `27`, the accelerated orbit has entered the two-state cycle by time `69`. -/
theorem orbit_27_tail (t : ℕ) :
    orbit 27 (69 + 2 * t) = 2 ∧ orbit 27 (70 + 2 * t) = 1 := by
  induction t with
  | zero => decide
  | succ t ih =>
      have hfirst : orbit 27 (69 + 2 * (t + 1)) = 2 := by
        rw [show 69 + 2 * (t + 1) = (70 + 2 * t) + 1 by omega,
          orbit_succ, ih.2]
        decide
      refine ⟨hfirst, ?_⟩
      rw [show 70 + 2 * (t + 1) = (69 + 2 * (t + 1)) + 1 by omega,
        orbit_succ, hfirst]
      decide

/-- Along that cycle the odd count grows exactly once every two steps. -/
theorem cycleOdds_27_tail (t : ℕ) :
    cycleOdds 27 (69 + 2 * t) = 41 + t ∧
      cycleOdds 27 (70 + 2 * t) = 41 + t := by
  induction t with
  | zero => decide
  | succ t ih =>
      have hfirst : cycleOdds 27 (69 + 2 * (t + 1)) = 41 + (t + 1) := by
        rw [show 69 + 2 * (t + 1) = (70 + 2 * t) + 1 by omega,
          cycleOdds_succ, (orbit_27_tail t).2, ih.2]
        simp
        omega
      refine ⟨hfirst, ?_⟩
      rw [show 70 + 2 * (t + 1) = (69 + 2 * (t + 1)) + 1 by omega,
        cycleOdds_succ, (orbit_27_tail (t + 1)).1, hfirst]
      simp

/-- No time, including the finite prefix, has strictly fewer than half odd states. -/
theorem two_mul_cycleOdds_27_ge (k : ℕ) : k ≤ 2 * cycleOdds 27 k := by
  by_cases hk : k < 69
  · interval_cases k <;> decide
  · let t := (k - 69) / 2
    have hparity : (k - 69) % 2 = 0 ∨ (k - 69) % 2 = 1 := by omega
    rcases hparity with h | h
    · have hrepr : k = 69 + 2 * t := by
        dsimp [t]
        omega
      rw [hrepr, (cycleOdds_27_tail t).1]
      omega
    · have hrepr : k = 70 + 2 * t := by
        dsimp [t]
        omega
      rw [hrepr, (cycleOdds_27_tail t).2]
      omega

/-- `[X]` The global linear-window premise is false at `27`; no conditional
closure from this proposition is retained. -/
theorem not_linearBitWindowCollatzConjecture :
    ¬ LinearBitWindowCollatzConjecture := by
  rintro ⟨c, _hc, hH⟩
  obtain ⟨k, _hkpos, _hkbound, hlow⟩ := hH 27 (by omega)
  exact (Nat.not_lt_of_ge (two_mul_cycleOdds_27_ge k)) hlow

/-- Off-by-one anchors: three takes seven standard steps and five accelerated
steps to reach one. -/
theorem orbit_three_anchor :
    standardOrbit 3 7 = 1 ∧ orbit 3 5 = 1 := by decide

/-- The trivial cycle takes three standard steps and two accelerated steps. -/
theorem orbit_one_two_anchor :
    standardOrbit 1 3 = 1 ∧ orbit 1 2 = 1 := by decide

end CollatzAdaptiveSieve

/-! Independent semantic boundary checks for the Level-11 adaptive sieve.

These are deliberately small ordinary-kernel checks. They do not assert the
exact residue-tree census and do not assert any global Collatz proposition.
-/

set_option warningAsError true

namespace CollatzAdaptiveSieve.StatementAudit

/-- One accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with the input at time zero. -/
def orbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The number of odd states at times `0, ..., k-1`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Odd (orbit n k) then 1 else 0

/-- The literal fixed-time small-descent assertion is false at `27`. -/
theorem fixed24_small_descent_counterexample :
    3 ≤ 27 ∧ 27 < 3019 ∧ 27 ≤ orbit 27 24 ∧ cycleOdds 27 24 = 18 := by
  decide

/-- Thus the cutoff `3019` cannot be presented as a fixed-24-step cutoff for
all inputs. It is a cutoff for the low-odd-count branch, or one must permit a
per-input descent time. -/
theorem not_fixed24_small_descent :
    ¬ (∀ n : ℕ, 3 ≤ n → n < 3019 → orbit n 24 < n) := by
  intro h
  have h27 := h 27 (by omega) (by omega)
  have hvalue : orbit 27 24 = 668 := by decide
  omega

/-- Positivity is indispensable in the unqualified bit-balance inequality. -/
theorem zero_bit_balance_counterexample :
    orbit 0 1 = 0 ∧ cycleOdds 0 1 = 0 ∧
      ¬ (Nat.size (orbit 0 1) + 1 ≤ Nat.size 0 + 2 * cycleOdds 0 1) := by
  decide

/-- The strict odd-count inequality alone does not repair the missing
positivity hypothesis: its antecedent holds at zero, but size descent fails. -/
theorem zero_strict_descent_counterexample :
    2 * cycleOdds 0 1 < 1 ∧
      ¬ Nat.size (orbit 0 1) < Nat.size 0 := by
  decide

/-- Once the bit-balance inequality is available, the strict-descent
arithmetic is exact and needs no non-strict correction. -/
theorem size_lt_of_bit_balance {n k : ℕ}
    (hbalance : Nat.size (orbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k)
    (hstrict : 2 * cycleOdds n k < k) :
    Nat.size (orbit n k) < Nat.size n := by
  omega

/-- At the first positive time the strict odd-count test is exactly parity of
the input. In particular, `k = 1` is valid for every even input. -/
theorem strict_odd_count_at_one_iff_even (n : ℕ) :
    2 * cycleOdds n 1 < 1 ↔ Even n := by
  by_cases hodd : Odd n
  · have heven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp [cycleOdds, orbit, hodd, heven]
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    simp [cycleOdds, orbit, hodd, heven]

/-- Arithmetic behind the corrected density verdict. This theorem is not a
census proof; it records the consequence of the independently computed count
`559690`. -/
theorem three_percent_bound_is_false_for_count_559690 :
    ¬ (559690 * 100 < 3 * 16777216) ∧ 3 * 16777216 < 559690 * 100 := by
  decide

/-- The sharp extremal correction and gap for `k = 24`, `S = 15`. -/
theorem sharp_threshold_arithmetic :
    2 ^ (24 - 15) * (3 ^ 15 - 2 ^ 15) = 7329863168 ∧
      2 ^ 24 - 3 ^ 15 = 2428309 ∧
      2428309 * 3018 < 7329863168 ∧
      7329863168 < 2428309 * 3019 := by
  norm_num

/-- The residue attaining the sharp additive correction bound. -/
theorem sharp_extremal_residue_profile :
    cycleOdds 16776704 24 = 15 ∧
      2 ^ 24 * orbit 16776704 24 =
        3 ^ 15 * 16776704 + 7329863168 := by
  decide


end CollatzAdaptiveSieve.StatementAudit

namespace CollatzAdaptiveSieve

/-- Definitional-step bridge from the independently audited odd-run component. -/
theorem oddRuns_step_eq (n : ℕ) :
    CollatzLevel11OddRuns.acceleratedStep n = acceleratedStep n := rfl

/-- Orbit bridge from the independently audited odd-run component. -/
theorem oddRuns_orbit_eq (n k : ℕ) :
    CollatzLevel11OddRuns.orbit n k = orbit n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [CollatzLevel11OddRuns.orbit_succ, orbit_succ, ih, oddRuns_step_eq]

/-- Odd-count bridge from the independently audited odd-run component. -/
theorem oddRuns_cycleOdds_eq (n k : ℕ) :
    CollatzLevel11OddRuns.cycleOdds n k = cycleOdds n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [CollatzLevel11OddRuns.cycleOdds, cycleOdds, ih, oddRuns_orbit_eq]
      by_cases h : Odd (orbit n k)
      · have hmod : orbit n k % 2 = 1 := Nat.odd_iff.mp h
        simp [h, hmod]
      · have he : Even (orbit n k) := Nat.not_odd_iff_even.mp h
        have hmod : orbit n k % 2 = 0 := Nat.even_iff.mp he
        simp [h, hmod]

/-- Mersenne inputs have the longest possible initial odd run. -/
theorem mersenne_oddPrefix (K : ℕ) :
    ∀ j < K, Odd (orbit (2 ^ K - 1) j) := by
  simpa only [oddRuns_orbit_eq] using CollatzLevel11OddRuns.mersenne_oddPrefix K

/-- Exact size of a Mersenne number, including `K = 0`. -/
theorem size_two_pow_sub_one (K : ℕ) : Nat.size (2 ^ K - 1) = K :=
  CollatzLevel11OddRuns.size_two_pow_sub_one K

/-- An even iterate occurs at one of positions `0, ..., Nat.size n`. -/
theorem exists_even_orbit_le_size (n : ℕ) :
    ∃ j ≤ Nat.size n, Even (orbit n j) := by
  simpa only [oddRuns_orbit_eq] using CollatzLevel11OddRuns.exists_even_orbit_le_size n

/-- No positive input has all of its first `Nat.size n + 1` iterates odd. -/
theorem not_all_first_size_add_one_odd (n : ℕ) :
    ¬ ∀ j < Nat.size n + 1, Odd (orbit n j) := by
  simpa only [oddRuns_orbit_eq] using CollatzLevel11OddRuns.not_all_first_size_add_one_odd n

/-- Shifted maximal odd-run decomposition with an even endpoint. -/
theorem exists_maximalOddRun (n a : ℕ) :
    ∃ r ≤ Nat.size (orbit n a),
      (∀ j < r, Odd (orbit n (a + j))) ∧ Even (orbit n (a + r)) := by
  simpa only [oddRuns_orbit_eq] using CollatzLevel11OddRuns.exists_maximalOddRun n a

/-- Positive-start bit balance, transported from the odd-run component. -/
theorem size_orbit_add_k_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.size (orbit n k) + k ≤ Nat.size n + 2 * cycleOdds n k := by
  simpa only [oddRuns_orbit_eq, oddRuns_cycleOdds_eq] using
    CollatzLevel11OddRuns.size_orbit_add_k_le hn k

/-- Fewer than half odd states force strict binary-size descent. -/
theorem size_orbit_lt_of_two_mul_odds_lt {n k : ℕ} (hn : 0 < n)
    (hsparse : 2 * cycleOdds n k < k) :
    Nat.size (orbit n k) < Nat.size n := by
  have hsparse' : 2 * CollatzLevel11OddRuns.cycleOdds n k < k := by
    rwa [oddRuns_cycleOdds_eq]
  simpa only [oddRuns_orbit_eq, oddRuns_cycleOdds_eq] using
    CollatzLevel11OddRuns.size_orbit_lt_of_two_mul_odds_lt hn hsparse'

/-- The proved canonical positive-start bit-balance proposition. -/
theorem orbitBitBalance : OrbitBitBalance := by
  intro n hn k
  exact size_orbit_add_k_le hn k


end CollatzAdaptiveSieve

set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace CollatzLevel11SmallDescent

/-- One step of the accelerated Collatz map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The forward orbit of the accelerated Collatz map. -/
def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => acceleratedStep (orbit n k)

/-- Number of odd states at times `0, ..., k - 1`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Odd (orbit n k) then 1 else 0

/-- Search incrementally for a later orbit value strictly below `start`.
The arguments `current` and `k` satisfy `current = orbit start k` in all
intended uses; `fuel` bounds the number of further steps inspected. -/
def descentFrom (start current k fuel : ℕ) : Option ℕ :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      if acceleratedStep current < start then some (k + 1)
      else descentFrom start (acceleratedStep current) (k + 1) fuel

/-- Every answer returned by `descentFrom` is a genuine bounded descent time. -/
theorem descentFrom_sound {start current k fuel j : ℕ}
    (hcurrent : current = orbit start k)
    (h : descentFrom start current k fuel = some j) :
    k < j ∧ j ≤ k + fuel ∧ orbit start j < start := by
  induction fuel generalizing current k j with
  | zero => simp [descentFrom] at h
  | succ fuel ih =>
      simp only [descentFrom] at h
      by_cases hd : acceleratedStep current < start
      · rw [if_pos hd] at h
        injection h with hj
        subst j
        refine ⟨by omega, by omega, ?_⟩
        simpa [orbit, ← hcurrent] using hd
      · rw [if_neg hd] at h
        have hcurrent' : acceleratedStep current = orbit start (k + 1) := by
          simp [orbit, ← hcurrent]
        rcases ih hcurrent' h with ⟨hkj, hjfuel, hjdesc⟩
        exact ⟨by omega, by omega, hjdesc⟩

/-- The 81-step search certificate used for inputs below the sharp cutoff. -/
def smallDescentWitness (n : ℕ) : Option ℕ :=
  descentFrom n n 0 81

/-- Ordinary-kernel small-descent certificate on inputs 0 through 255. -/
theorem small_descent_certificate_chunk_0 (n : Fin 256) :
    3 ≤ 0 + n.val → (smallDescentWitness (0 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 256 through 511. -/
theorem small_descent_certificate_chunk_256 (n : Fin 256) :
    3 ≤ 256 + n.val → (smallDescentWitness (256 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 512 through 767. -/
theorem small_descent_certificate_chunk_512 (n : Fin 256) :
    3 ≤ 512 + n.val → (smallDescentWitness (512 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 768 through 1023. -/
theorem small_descent_certificate_chunk_768 (n : Fin 256) :
    3 ≤ 768 + n.val → (smallDescentWitness (768 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 1024 through 1279. -/
theorem small_descent_certificate_chunk_1024 (n : Fin 256) :
    3 ≤ 1024 + n.val → (smallDescentWitness (1024 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 1280 through 1535. -/
theorem small_descent_certificate_chunk_1280 (n : Fin 256) :
    3 ≤ 1280 + n.val → (smallDescentWitness (1280 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 1536 through 1791. -/
theorem small_descent_certificate_chunk_1536 (n : Fin 256) :
    3 ≤ 1536 + n.val → (smallDescentWitness (1536 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 1792 through 2047. -/
theorem small_descent_certificate_chunk_1792 (n : Fin 256) :
    3 ≤ 1792 + n.val → (smallDescentWitness (1792 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 2048 through 2303. -/
theorem small_descent_certificate_chunk_2048 (n : Fin 256) :
    3 ≤ 2048 + n.val → (smallDescentWitness (2048 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 2304 through 2559. -/
theorem small_descent_certificate_chunk_2304 (n : Fin 256) :
    3 ≤ 2304 + n.val → (smallDescentWitness (2304 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 2560 through 2815. -/
theorem small_descent_certificate_chunk_2560 (n : Fin 256) :
    3 ≤ 2560 + n.val → (smallDescentWitness (2560 + n.val)).isSome = true := by
  decide +revert

/-- Ordinary-kernel small-descent certificate on inputs 2816 through 3018. -/
theorem small_descent_certificate_chunk_2816 (n : Fin 203) :
    3 ≤ 2816 + n.val → (smallDescentWitness (2816 + n.val)).isSome = true := by
  decide +revert

/-- Assemble the bounded small-input certificates without a global enumeration. -/
theorem small_descent_certificate (n : ℕ) (hncutoff : n < 3019) (hn : 3 ≤ n) :
    (smallDescentWitness n).isSome = true := by
  by_cases h0 : n < 256
  ·
    have h := small_descent_certificate_chunk_0 ⟨n - 0, by omega⟩
    have heq : 0 + (n - 0) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h256 : n < 512
  ·
    have h := small_descent_certificate_chunk_256 ⟨n - 256, by omega⟩
    have heq : 256 + (n - 256) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h512 : n < 768
  ·
    have h := small_descent_certificate_chunk_512 ⟨n - 512, by omega⟩
    have heq : 512 + (n - 512) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h768 : n < 1024
  ·
    have h := small_descent_certificate_chunk_768 ⟨n - 768, by omega⟩
    have heq : 768 + (n - 768) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h1024 : n < 1280
  ·
    have h := small_descent_certificate_chunk_1024 ⟨n - 1024, by omega⟩
    have heq : 1024 + (n - 1024) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h1280 : n < 1536
  ·
    have h := small_descent_certificate_chunk_1280 ⟨n - 1280, by omega⟩
    have heq : 1280 + (n - 1280) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h1536 : n < 1792
  ·
    have h := small_descent_certificate_chunk_1536 ⟨n - 1536, by omega⟩
    have heq : 1536 + (n - 1536) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h1792 : n < 2048
  ·
    have h := small_descent_certificate_chunk_1792 ⟨n - 1792, by omega⟩
    have heq : 1792 + (n - 1792) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h2048 : n < 2304
  ·
    have h := small_descent_certificate_chunk_2048 ⟨n - 2048, by omega⟩
    have heq : 2048 + (n - 2048) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h2304 : n < 2560
  ·
    have h := small_descent_certificate_chunk_2304 ⟨n - 2304, by omega⟩
    have heq : 2304 + (n - 2304) = n := by omega
    rw [heq] at h
    exact h hn
  by_cases h2560 : n < 2816
  ·
    have h := small_descent_certificate_chunk_2560 ⟨n - 2560, by omega⟩
    have heq : 2560 + (n - 2560) = n := by omega
    rw [heq] at h
    exact h hn
  have h := small_descent_certificate_chunk_2816 ⟨n - 2816, by omega⟩
  have heq : 2816 + (n - 2816) = n := by omega
  rw [heq] at h
  exact h hn

/-- Every integer from 3 through 3018 strictly descends within 81 accelerated
steps. This is a finite theorem, not a Collatz assumption. -/
theorem small_descent {n : ℕ} (hn : 3 ≤ n) (hncutoff : n < 3019) :
    ∃ k, 1 ≤ k ∧ k ≤ 81 ∧ orbit n k < n := by
  have hc := small_descent_certificate n hncutoff hn
  cases hw : smallDescentWitness n with
  | none => simp [hw] at hc
  | some k =>
      have hs := descentFrom_sound (start := n) (current := n) (k := 0)
        (fuel := 81) (j := k) rfl (by simpa [smallDescentWitness] using hw)
      rcases hs with ⟨hk, hk81, hdesc⟩
      exact ⟨k, by omega, by omega, hdesc⟩

end CollatzLevel11SmallDescent

namespace CollatzAdaptiveSieve

/-- Step bridge for the independently chunked finite-descent certificate. -/
theorem smallDescent_step_eq (n : ℕ) :
    CollatzLevel11SmallDescent.acceleratedStep n = acceleratedStep n := rfl

/-- Orbit bridge for the independently chunked finite-descent certificate. -/
theorem smallDescent_orbit_eq (n k : ℕ) :
    CollatzLevel11SmallDescent.orbit n k = orbit n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [CollatzLevel11SmallDescent.orbit, orbit_succ, ih, smallDescent_step_eq]

/-- `[P]` Every input below the sharp uniform cutoff already has a
positive-time numerical descent, with a uniform bound of 81 steps. -/
theorem small_value_descent {n : ℕ} (hn : 3 ≤ n) (hncutoff : n < 3019) :
    ∃ k, 1 ≤ k ∧ k ≤ 81 ∧ orbit n k < n := by
  obtain ⟨k, hk, hk81, hdesc⟩ := CollatzLevel11SmallDescent.small_descent hn hncutoff
  refine ⟨k, hk, hk81, ?_⟩
  simpa only [smallDescent_orbit_eq] using hdesc

end CollatzAdaptiveSieve

/-! Finite count transport for the Level-11 parity-word audit. -/

set_option warningAsError true

namespace CollatzAdaptiveSieve.ParityAudit

/-- Transport a 256-residue count along explicit inverse maps. -/
theorem count_eq_count_of_inverse_maps (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (f g : ℕ → ℕ)
    (hf : ∀ q < 256, f q < 256) (hg : ∀ z < 256, g z < 256)
    (hgf : ∀ q < 256, g (f q) = q) (hfg : ∀ z < 256, f (g z) = z)
    (hPQ : ∀ q < 256, P q ↔ Q (f q)) :
    Nat.count P 256 = Nat.count Q 256 := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun q _ => f q)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨hf q hq.1, (hPQ q hq.1).mp hq.2⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hq₁ hq₂
    have h := congrArg g heq
    rw [hgf q₁ hq₁.1, hgf q₂ hq₂.1] at h
    exact h
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_range] at hz
    refine ⟨g z, ?_, hfg z hz.1⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨hg z hz.1, ?_⟩
    rw [hPQ (g z) (hg z hz.1), hfg z hz.1]
    exact hz.2

/-- Additive complement modulo 256, with no truncated subtraction in the
forward and backward maps themselves. -/
def complement256 (b : ℕ) : ℕ := (256 - b % 256) % 256

/-- Forward affine map on canonical residues modulo 256. -/
def affineForward256 (a b q : ℕ) : ℕ := (a * q + b) % 256

/-- Explicit backward affine map on canonical residues modulo 256. -/
def affineBackward256 (aInv b z : ℕ) : ℕ :=
  (aInv * (z + complement256 b)) % 256

theorem complement256_spec (b : ℕ) : b + complement256 b ≡ 0 [MOD 256] := by
  have hb : b % 256 < 256 := Nat.mod_lt _ (by decide)
  have hd := Nat.div_add_mod b 256
  simp only [complement256, Nat.ModEq]
  by_cases hzero : b % 256 = 0
  · simp [hzero]
  · have hpos : 0 < 256 - b % 256 := by omega
    have hlt : 256 - b % 256 < 256 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- Backward after forward is the identity, given inverse multiplier and
complementary shift modulo 256. -/
theorem affineBackward_forward {a aInv b : ℕ}
    (ha : a * aInv ≡ 1 [MOD 256]) (q : ℕ) :
    affineBackward256 aInv b (affineForward256 a b q) = q % 256 := by
  have hmod : (a * q + b) % 256 ≡ a * q + b [MOD 256] :=
    Nat.mod_modEq _ _
  have h₁ : aInv * ((a * q + b) % 256 + complement256 b) ≡
      aInv * (a * q + b + complement256 b) [MOD 256] :=
    (hmod.add_right (complement256 b)).mul_left aInv
  have h₂ : aInv * (a * q + b + complement256 b) ≡ q [MOD 256] := by
    have hm := (ha.mul_right q).add ((complement256_spec b).mul_left aInv)
    have heq : aInv * (a * q + b + complement256 b) =
        (a * aInv) * q + aInv * (b + complement256 b) := by ring
    rw [heq]
    simpa using hm
  have h := h₁.trans h₂
  simpa only [affineBackward256, affineForward256, Nat.ModEq] using h

/-- Forward after backward is the identity under the same hypotheses. -/
theorem affineForward_backward {a aInv b : ℕ}
    (ha : a * aInv ≡ 1 [MOD 256]) (z : ℕ) :
    affineForward256 a b (affineBackward256 aInv b z) = z % 256 := by
  have hmod : aInv * (z + complement256 b) % 256 ≡
      aInv * (z + complement256 b) [MOD 256] := Nat.mod_modEq _ _
  have h₁ : a * (aInv * (z + complement256 b) % 256) + b ≡
      a * (aInv * (z + complement256 b)) + b [MOD 256] :=
    (hmod.mul_left a).add_right b
  have h₂ : a * (aInv * (z + complement256 b)) + b ≡ z [MOD 256] := by
    have hz := ha.mul_right z
    have hc := (ha.mul_right (complement256 b)).add_right b
    have hc' : 1 * complement256 b + b ≡ 0 [MOD 256] := by
      simpa [Nat.add_comm] using complement256_spec b
    have hc := hc.trans hc'
    have hm := hz.add hc
    have heq : a * (aInv * (z + complement256 b)) + b =
        (a * aInv) * z + ((a * aInv) * complement256 b + b) := by ring
    rw [heq]
    simpa using hm
  have h := h₁.trans h₂
  simpa only [affineBackward256, affineForward256, Nat.ModEq] using h

/-- Powers of three supply the explicit inverse modulo 256. -/
theorem three_pow_inverse_modEq {A : ℕ} (hA : A ≤ 16) :
    3 ^ A * 3 ^ (64 - A) ≡ 1 [MOD 256] := by
  have hpow : 3 ^ A * 3 ^ (64 - A) = 3 ^ 64 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  decide

/-- The affine transport theorem specialized to a power-of-three multiplier. -/
theorem count_three_pow_affine {A b : ℕ} (hA : A ≤ 16)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ q < 256, P q ↔ Q (affineForward256 (3 ^ A) b q)) :
    Nat.count P 256 = Nat.count Q 256 := by
  apply count_eq_count_of_inverse_maps P Q
    (affineForward256 (3 ^ A) b) (affineBackward256 (3 ^ (64 - A)) b)
  · intro q _
    exact Nat.mod_lt _ (by decide)
  · intro z _
    exact Nat.mod_lt _ (by decide)
  · intro q hq
    rw [affineBackward_forward (three_pow_inverse_modEq hA)]
    exact Nat.mod_eq_of_lt hq
  · intro z hz
    rw [affineForward_backward (three_pow_inverse_modEq hA)]
    exact Nat.mod_eq_of_lt hz
  · exact hPQ


end CollatzAdaptiveSieve.ParityAudit

namespace CollatzAdaptiveSieve

open ParityAudit

/-- A 24-step parent fiber count is a suffix count determined only by the
parent's odd count. This avoids deciding all 256 lifts separately. -/
theorem parentFiberCount24_eq_suffix_count (r : ℕ) (hr : r < 65536) :
    parentFiberCount24 r =
      Nat.count (fun z => 16 ≤ cycleOdds r 16 + cycleOdds z 8) 256 := by
  have hA : cycleOdds r 16 ≤ 16 := cycleOdds_le r 16
  unfold parentFiberCount24
  apply count_three_pow_affine (A := cycleOdds r 16) (b := orbit r 16) hA
  intro q _
  have hmod : 65536 * q + r ≡ r [MOD 65536] := by
    simp [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.add_comm]
  have hS16 : cycleOdds (65536 * q + r) 16 = cycleOdds r 16 := by
    apply cycleOdds_eq_of_modEq
    simpa only [show 65536 = 2 ^ 16 by decide] using hmod
  have horbit : orbit (65536 * q + r) 16 =
      3 ^ cycleOdds r 16 * q + orbit r 16 := by
    simpa only [show 65536 = 2 ^ 16 by decide] using orbit_fiber 16 q r hr
  have hword : cycleOdds
      (affineForward256 (3 ^ cycleOdds r 16) (orbit r 16) q) 8 =
      cycleOdds (orbit (65536 * q + r) 16) 8 := by
    apply cycleOdds_eq_of_modEq
    rw [horbit]
    exact Nat.mod_modEq _ _
  unfold Survives24
  rw [show 24 = 16 + 8 by decide, cycleOdds_add, hS16, hword]

/-- The six suffix counts used by all 4127 parent fibers. -/
theorem suffix_count_11 :
    Nat.count (fun z => 16 ≤ 11 + cycleOdds z 8) 256 = 93 := by decide
theorem suffix_count_12 :
    Nat.count (fun z => 16 ≤ 12 + cycleOdds z 8) 256 = 163 := by decide
theorem suffix_count_13 :
    Nat.count (fun z => 16 ≤ 13 + cycleOdds z 8) 256 = 219 := by decide
theorem suffix_count_14 :
    Nat.count (fun z => 16 ≤ 14 + cycleOdds z 8) 256 = 247 := by decide
theorem suffix_count_15 :
    Nat.count (fun z => 16 ≤ 15 + cycleOdds z 8) 256 = 255 := by decide
theorem suffix_count_16 :
    Nat.count (fun z => 16 ≤ 16 + cycleOdds z 8) 256 = 256 := by decide


end CollatzAdaptiveSieve

namespace CollatzAdaptiveSieve

open Finset

/-- Value of a parent fiber after transport to its eight-step suffix word. -/
def suffixValue (A : ℕ) : ℕ :=
  if A = 8 then 1 else if A = 9 then 9 else if A = 10 then 37 else
    if A = 11 then 93 else if A = 12 then 163 else if A = 13 then 219 else
    if A = 14 then 247 else if A = 15 then 255 else if A = 16 then 256 else 0

/-- Every possible parent odd count has the corresponding certified suffix value. -/
theorem parentFiberCount24_eq_suffixValue (r : ℕ) (hr : r < 65536) :
    parentFiberCount24 r = suffixValue (cycleOdds r 16) := by
  rw [parentFiberCount24_eq_suffix_count r hr]
  have hA : cycleOdds r 16 ≤ 16 := cycleOdds_le r 16
  interval_cases hval : cycleOdds r 16 <;>
    norm_num [suffixValue, hval] <;> decide

end CollatzAdaptiveSieve

namespace CollatzAdaptiveSieve

open Finset

/-- Fused executable profile used only to keep finite parent checks small. -/
def fastProfile (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, n)
  | k + 1 =>
      let p := fastProfile n k
      (p.1 + if Odd p.2 then 1 else 0, acceleratedStep p.2)

/-- The fused profile computes exactly the canonical odd count and orbit. -/
theorem fastProfile_eq (n k : ℕ) :
    fastProfile n k = (cycleOdds n k, orbit n k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [fastProfile, cycleOdds, ih, orbit_succ]

/-- Odd-count projection of the fused profile. -/
def fastCycleOdds (n k : ℕ) : ℕ := (fastProfile n k).1

theorem fastCycleOdds_eq (n k : ℕ) : fastCycleOdds n k = cycleOdds n k := by
  rw [fastCycleOdds, fastProfile_eq]

/-- Executable form of the 16-bit parent predicate. -/
def fastTreeSurvives16 (r : ℕ) : Prop :=
  6 ≤ fastCycleOdds (r % 256) 8 ∧ 11 ≤ fastCycleOdds r 16

instance fastTreeSurvives16Decidable (r : ℕ) : Decidable (fastTreeSurvives16 r) :=
  inferInstanceAs (Decidable
    (6 ≤ fastCycleOdds (r % 256) 8 ∧ 11 ≤ fastCycleOdds r 16))

/-- Weighted 16-bit parent, using only the fast executable profile. -/
def weightedParent (r : ℕ) : ℕ :=
  if fastTreeSurvives16 r then suffixValue (fastCycleOdds r 16) else 0

theorem weightedParent_eq (r : ℕ) :
    weightedParent r = if TreeSurvives16 r then suffixValue (cycleOdds r 16) else 0 := by
  simp only [weightedParent, fastTreeSurvives16, fastCycleOdds_eq,
    TreeSurvives16, Survives8, Survives16]
  congr

/-- Split a range sum into consecutive fibers of length `b`. -/
theorem sum_range_mul (f : ℕ → ℕ) (a b : ℕ) :
    (∑ r ∈ range (a * b), f r) = ∑ i ∈ range a, ∑ q ∈ range b, f (b * i + q) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
      congr 1
      apply Finset.sum_congr rfl
      intro q _hq
      rw [Nat.mul_comm]

/-- Subtotal contributed by one consecutive block of 256 possible parents. -/
def parentChunkTotal (a : ℕ) : ℕ :=
  ∑ q ∈ range 256, weightedParent (256 * a + q)

/-- The complete count is the sum of the 256 small parent subtotals. -/
theorem treeN24_eq_parentChunkTotals :
    TreeN24 = ∑ a ∈ range 256, parentChunkTotal a := by
  rw [treeN24_eq_sum_tree16_fibers, Finset.sum_filter]
  calc
    (∑ r ∈ range 65536, if TreeSurvives16 r then parentFiberCount24 r else 0) =
        ∑ r ∈ range 65536, weightedParent r := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [weightedParent_eq]
      by_cases h : TreeSurvives16 r
      · simp only [h, if_pos]
        exact parentFiberCount24_eq_suffixValue r (Finset.mem_range.mp hr)
      · simp [h]
    _ = ∑ a ∈ range 256, parentChunkTotal a := by
      simpa only [show 65536 = 256 * 256 by decide, parentChunkTotal] using
        sum_range_mul weightedParent 256 256

end CollatzAdaptiveSieve

namespace CollatzAdaptiveSieve

open Finset

/-- Kernel subtotal for parent block 0. -/
theorem parentChunkTotal_0 : parentChunkTotal 0 = 3211 := by decide
/-- Kernel subtotal for parent block 1. -/
theorem parentChunkTotal_1 : parentChunkTotal 1 = 1536 := by decide
/-- Kernel subtotal for parent block 2. -/
theorem parentChunkTotal_2 : parentChunkTotal 2 = 2044 := by decide
/-- Kernel subtotal for parent block 3. -/
theorem parentChunkTotal_3 : parentChunkTotal 3 = 2141 := by decide
/-- Kernel subtotal for parent block 4. -/
theorem parentChunkTotal_4 : parentChunkTotal 4 = 1774 := by decide
/-- Kernel subtotal for parent block 5. -/
theorem parentChunkTotal_5 : parentChunkTotal 5 = 2998 := by decide
/-- Kernel subtotal for parent block 6. -/
theorem parentChunkTotal_6 : parentChunkTotal 6 = 1913 := by decide
/-- Kernel subtotal for parent block 7. -/
theorem parentChunkTotal_7 : parentChunkTotal 7 = 2835 := by decide
/-- Kernel subtotal for parent block 8. -/
theorem parentChunkTotal_8 : parentChunkTotal 8 = 2430 := by decide
/-- Kernel subtotal for parent block 9. -/
theorem parentChunkTotal_9 : parentChunkTotal 9 = 2235 := by decide
/-- Kernel subtotal for parent block 10. -/
theorem parentChunkTotal_10 : parentChunkTotal 10 = 2216 := by decide
/-- Kernel subtotal for parent block 11. -/
theorem parentChunkTotal_11 : parentChunkTotal 11 = 2105 := by decide
/-- Kernel subtotal for parent block 12. -/
theorem parentChunkTotal_12 : parentChunkTotal 12 = 2015 := by decide
/-- Kernel subtotal for parent block 13. -/
theorem parentChunkTotal_13 : parentChunkTotal 13 = 2010 := by decide
/-- Kernel subtotal for parent block 14. -/
theorem parentChunkTotal_14 : parentChunkTotal 14 = 2398 := by decide
/-- Kernel subtotal for parent block 15. -/
theorem parentChunkTotal_15 : parentChunkTotal 15 = 2407 := by decide
/-- Kernel subtotal for parent block 16. -/
theorem parentChunkTotal_16 : parentChunkTotal 16 = 2267 := by decide
/-- Kernel subtotal for parent block 17. -/
theorem parentChunkTotal_17 : parentChunkTotal 17 = 2263 := by decide
/-- Kernel subtotal for parent block 18. -/
theorem parentChunkTotal_18 : parentChunkTotal 18 = 1652 := by decide
/-- Kernel subtotal for parent block 19. -/
theorem parentChunkTotal_19 : parentChunkTotal 19 = 2047 := by decide
/-- Kernel subtotal for parent block 20. -/
theorem parentChunkTotal_20 : parentChunkTotal 20 = 2076 := by decide
/-- Kernel subtotal for parent block 21. -/
theorem parentChunkTotal_21 : parentChunkTotal 21 = 2202 := by decide
/-- Kernel subtotal for parent block 22. -/
theorem parentChunkTotal_22 : parentChunkTotal 22 = 2407 := by decide
/-- Kernel subtotal for parent block 23. -/
theorem parentChunkTotal_23 : parentChunkTotal 23 = 2044 := by decide
/-- Kernel subtotal for parent block 24. -/
theorem parentChunkTotal_24 : parentChunkTotal 24 = 2462 := by decide
/-- Kernel subtotal for parent block 25. -/
theorem parentChunkTotal_25 : parentChunkTotal 25 = 2164 := by decide
/-- Kernel subtotal for parent block 26. -/
theorem parentChunkTotal_26 : parentChunkTotal 26 = 2123 := by decide
/-- Kernel subtotal for parent block 27. -/
theorem parentChunkTotal_27 : parentChunkTotal 27 = 1871 := by decide
/-- Kernel subtotal for parent block 28. -/
theorem parentChunkTotal_28 : parentChunkTotal 28 = 2393 := by decide
/-- Kernel subtotal for parent block 29. -/
theorem parentChunkTotal_29 : parentChunkTotal 29 = 2118 := by decide
/-- Kernel subtotal for parent block 30. -/
theorem parentChunkTotal_30 : parentChunkTotal 30 = 1765 := by decide
/-- Kernel subtotal for parent block 31. -/
theorem parentChunkTotal_31 : parentChunkTotal 31 = 2458 := by decide
/-- Kernel subtotal for parent block 32. -/
theorem parentChunkTotal_32 : parentChunkTotal 32 = 2951 := by decide
/-- Kernel subtotal for parent block 33. -/
theorem parentChunkTotal_33 : parentChunkTotal 33 = 1834 := by decide
/-- Kernel subtotal for parent block 34. -/
theorem parentChunkTotal_34 : parentChunkTotal 34 = 1844 := by decide
/-- Kernel subtotal for parent block 35. -/
theorem parentChunkTotal_35 : parentChunkTotal 35 = 2421 := by decide
/-- Kernel subtotal for parent block 36. -/
theorem parentChunkTotal_36 : parentChunkTotal 36 = 1778 := by decide
/-- Kernel subtotal for parent block 37. -/
theorem parentChunkTotal_37 : parentChunkTotal 37 = 2700 := by decide
/-- Kernel subtotal for parent block 38. -/
theorem parentChunkTotal_38 : parentChunkTotal 38 = 1797 := by decide
/-- Kernel subtotal for parent block 39. -/
theorem parentChunkTotal_39 : parentChunkTotal 39 = 2179 := by decide
/-- Kernel subtotal for parent block 40. -/
theorem parentChunkTotal_40 : parentChunkTotal 40 = 2648 := by decide
/-- Kernel subtotal for parent block 41. -/
theorem parentChunkTotal_41 : parentChunkTotal 41 = 1569 := by decide
/-- Kernel subtotal for parent block 42. -/
theorem parentChunkTotal_42 : parentChunkTotal 42 = 2188 := by decide
/-- Kernel subtotal for parent block 43. -/
theorem parentChunkTotal_43 : parentChunkTotal 43 = 1928 := by decide
/-- Kernel subtotal for parent block 44. -/
theorem parentChunkTotal_44 : parentChunkTotal 44 = 2868 := by decide
/-- Kernel subtotal for parent block 45. -/
theorem parentChunkTotal_45 : parentChunkTotal 45 = 1755 := by decide
/-- Kernel subtotal for parent block 46. -/
theorem parentChunkTotal_46 : parentChunkTotal 46 = 2421 := by decide
/-- Kernel subtotal for parent block 47. -/
theorem parentChunkTotal_47 : parentChunkTotal 47 = 2070 := by decide
/-- Kernel subtotal for parent block 48. -/
theorem parentChunkTotal_48 : parentChunkTotal 48 = 2337 := by decide
/-- Kernel subtotal for parent block 49. -/
theorem parentChunkTotal_49 : parentChunkTotal 49 = 1745 := by decide
/-- Kernel subtotal for parent block 50. -/
theorem parentChunkTotal_50 : parentChunkTotal 50 = 2426 := by decide
/-- Kernel subtotal for parent block 51. -/
theorem parentChunkTotal_51 : parentChunkTotal 51 = 1419 := by decide
/-- Kernel subtotal for parent block 52. -/
theorem parentChunkTotal_52 : parentChunkTotal 52 = 2319 := by decide
/-- Kernel subtotal for parent block 53. -/
theorem parentChunkTotal_53 : parentChunkTotal 53 = 2290 := by decide
/-- Kernel subtotal for parent block 54. -/
theorem parentChunkTotal_54 : parentChunkTotal 54 = 1941 := by decide
/-- Kernel subtotal for parent block 55. -/
theorem parentChunkTotal_55 : parentChunkTotal 55 = 1830 := by decide
/-- Kernel subtotal for parent block 56. -/
theorem parentChunkTotal_56 : parentChunkTotal 56 = 2272 := by decide
/-- Kernel subtotal for parent block 57. -/
theorem parentChunkTotal_57 : parentChunkTotal 57 = 2863 := by decide
/-- Kernel subtotal for parent block 58. -/
theorem parentChunkTotal_58 : parentChunkTotal 58 = 1741 := by decide
/-- Kernel subtotal for parent block 59. -/
theorem parentChunkTotal_59 : parentChunkTotal 59 = 2192 := by decide
/-- Kernel subtotal for parent block 60. -/
theorem parentChunkTotal_60 : parentChunkTotal 60 = 2272 := by decide
/-- Kernel subtotal for parent block 61. -/
theorem parentChunkTotal_61 : parentChunkTotal 61 = 1727 := by decide
/-- Kernel subtotal for parent block 62. -/
theorem parentChunkTotal_62 : parentChunkTotal 62 = 2477 := by decide
/-- Kernel subtotal for parent block 63. -/
theorem parentChunkTotal_63 : parentChunkTotal 63 = 2472 := by decide
/-- Kernel subtotal for parent block 64. -/
theorem parentChunkTotal_64 : parentChunkTotal 64 = 2290 := by decide
/-- Kernel subtotal for parent block 65. -/
theorem parentChunkTotal_65 : parentChunkTotal 65 = 1648 := by decide
/-- Kernel subtotal for parent block 66. -/
theorem parentChunkTotal_66 : parentChunkTotal 66 = 1466 := by decide
/-- Kernel subtotal for parent block 67. -/
theorem parentChunkTotal_67 : parentChunkTotal 67 = 2877 := by decide
/-- Kernel subtotal for parent block 68. -/
theorem parentChunkTotal_68 : parentChunkTotal 68 = 1876 := by decide
/-- Kernel subtotal for parent block 69. -/
theorem parentChunkTotal_69 : parentChunkTotal 69 = 2812 := by decide
/-- Kernel subtotal for parent block 70. -/
theorem parentChunkTotal_70 : parentChunkTotal 70 = 2323 := by decide
/-- Kernel subtotal for parent block 71. -/
theorem parentChunkTotal_71 : parentChunkTotal 71 = 2398 := by decide
/-- Kernel subtotal for parent block 72. -/
theorem parentChunkTotal_72 : parentChunkTotal 72 = 2532 := by decide
/-- Kernel subtotal for parent block 73. -/
theorem parentChunkTotal_73 : parentChunkTotal 73 = 1666 := by decide
/-- Kernel subtotal for parent block 74. -/
theorem parentChunkTotal_74 : parentChunkTotal 74 = 1173 := by decide
/-- Kernel subtotal for parent block 75. -/
theorem parentChunkTotal_75 : parentChunkTotal 75 = 1983 := by decide
/-- Kernel subtotal for parent block 76. -/
theorem parentChunkTotal_76 : parentChunkTotal 76 = 2570 := by decide
/-- Kernel subtotal for parent block 77. -/
theorem parentChunkTotal_77 : parentChunkTotal 77 = 2430 := by decide
/-- Kernel subtotal for parent block 78. -/
theorem parentChunkTotal_78 : parentChunkTotal 78 = 2975 := by decide
/-- Kernel subtotal for parent block 79. -/
theorem parentChunkTotal_79 : parentChunkTotal 79 = 2403 := by decide
/-- Kernel subtotal for parent block 80. -/
theorem parentChunkTotal_80 : parentChunkTotal 80 = 1987 := by decide
/-- Kernel subtotal for parent block 81. -/
theorem parentChunkTotal_81 : parentChunkTotal 81 = 2234 := by decide
/-- Kernel subtotal for parent block 82. -/
theorem parentChunkTotal_82 : parentChunkTotal 82 = 1927 := by decide
/-- Kernel subtotal for parent block 83. -/
theorem parentChunkTotal_83 : parentChunkTotal 83 = 2100 := by decide
/-- Kernel subtotal for parent block 84. -/
theorem parentChunkTotal_84 : parentChunkTotal 84 = 1848 := by decide
/-- Kernel subtotal for parent block 85. -/
theorem parentChunkTotal_85 : parentChunkTotal 85 = 2677 := by decide
/-- Kernel subtotal for parent block 86. -/
theorem parentChunkTotal_86 : parentChunkTotal 86 = 2104 := by decide
/-- Kernel subtotal for parent block 87. -/
theorem parentChunkTotal_87 : parentChunkTotal 87 = 1718 := by decide
/-- Kernel subtotal for parent block 88. -/
theorem parentChunkTotal_88 : parentChunkTotal 88 = 2640 := by decide
/-- Kernel subtotal for parent block 89. -/
theorem parentChunkTotal_89 : parentChunkTotal 89 = 2462 := by decide
/-- Kernel subtotal for parent block 90. -/
theorem parentChunkTotal_90 : parentChunkTotal 90 = 2337 := by decide
/-- Kernel subtotal for parent block 91. -/
theorem parentChunkTotal_91 : parentChunkTotal 91 = 2216 := by decide
/-- Kernel subtotal for parent block 92. -/
theorem parentChunkTotal_92 : parentChunkTotal 92 = 1555 := by decide
/-- Kernel subtotal for parent block 93. -/
theorem parentChunkTotal_93 : parentChunkTotal 93 = 1848 := by decide
/-- Kernel subtotal for parent block 94. -/
theorem parentChunkTotal_94 : parentChunkTotal 94 = 2514 := by decide
/-- Kernel subtotal for parent block 95. -/
theorem parentChunkTotal_95 : parentChunkTotal 95 = 1983 := by decide
/-- Kernel subtotal for parent block 96. -/
theorem parentChunkTotal_96 : parentChunkTotal 96 = 2603 := by decide
/-- Kernel subtotal for parent block 97. -/
theorem parentChunkTotal_97 : parentChunkTotal 97 = 2169 := by decide
/-- Kernel subtotal for parent block 98. -/
theorem parentChunkTotal_98 : parentChunkTotal 98 = 2151 := by decide
/-- Kernel subtotal for parent block 99. -/
theorem parentChunkTotal_99 : parentChunkTotal 99 = 1149 := by decide
/-- Kernel subtotal for parent block 100. -/
theorem parentChunkTotal_100 : parentChunkTotal 100 = 1834 := by decide
/-- Kernel subtotal for parent block 101. -/
theorem parentChunkTotal_101 : parentChunkTotal 101 = 3240 := by decide
/-- Kernel subtotal for parent block 102. -/
theorem parentChunkTotal_102 : parentChunkTotal 102 = 1848 := by decide
/-- Kernel subtotal for parent block 103. -/
theorem parentChunkTotal_103 : parentChunkTotal 103 = 1791 := by decide
/-- Kernel subtotal for parent block 104. -/
theorem parentChunkTotal_104 : parentChunkTotal 104 = 2891 := by decide
/-- Kernel subtotal for parent block 105. -/
theorem parentChunkTotal_105 : parentChunkTotal 105 = 2438 := by decide
/-- Kernel subtotal for parent block 106. -/
theorem parentChunkTotal_106 : parentChunkTotal 106 = 2067 := by decide
/-- Kernel subtotal for parent block 107. -/
theorem parentChunkTotal_107 : parentChunkTotal 107 = 2108 := by decide
/-- Kernel subtotal for parent block 108. -/
theorem parentChunkTotal_108 : parentChunkTotal 108 = 1774 := by decide
/-- Kernel subtotal for parent block 109. -/
theorem parentChunkTotal_109 : parentChunkTotal 109 = 1964 := by decide
/-- Kernel subtotal for parent block 110. -/
theorem parentChunkTotal_110 : parentChunkTotal 110 = 2247 := by decide
/-- Kernel subtotal for parent block 111. -/
theorem parentChunkTotal_111 : parentChunkTotal 111 = 2254 := by decide
/-- Kernel subtotal for parent block 112. -/
theorem parentChunkTotal_112 : parentChunkTotal 112 = 2383 := by decide
/-- Kernel subtotal for parent block 113. -/
theorem parentChunkTotal_113 : parentChunkTotal 113 = 2183 := by decide
/-- Kernel subtotal for parent block 114. -/
theorem parentChunkTotal_114 : parentChunkTotal 114 = 2533 := by decide
/-- Kernel subtotal for parent block 115. -/
theorem parentChunkTotal_115 : parentChunkTotal 115 = 1867 := by decide
/-- Kernel subtotal for parent block 116. -/
theorem parentChunkTotal_116 : parentChunkTotal 116 = 2079 := by decide
/-- Kernel subtotal for parent block 117. -/
theorem parentChunkTotal_117 : parentChunkTotal 117 = 2989 := by decide
/-- Kernel subtotal for parent block 118. -/
theorem parentChunkTotal_118 : parentChunkTotal 118 = 2579 := by decide
/-- Kernel subtotal for parent block 119. -/
theorem parentChunkTotal_119 : parentChunkTotal 119 = 1396 := by decide
/-- Kernel subtotal for parent block 120. -/
theorem parentChunkTotal_120 : parentChunkTotal 120 = 1862 := by decide
/-- Kernel subtotal for parent block 121. -/
theorem parentChunkTotal_121 : parentChunkTotal 121 = 2072 := by decide
/-- Kernel subtotal for parent block 122. -/
theorem parentChunkTotal_122 : parentChunkTotal 122 = 1620 := by decide
/-- Kernel subtotal for parent block 123. -/
theorem parentChunkTotal_123 : parentChunkTotal 123 = 2416 := by decide
/-- Kernel subtotal for parent block 124. -/
theorem parentChunkTotal_124 : parentChunkTotal 124 = 2565 := by decide
/-- Kernel subtotal for parent block 125. -/
theorem parentChunkTotal_125 : parentChunkTotal 125 = 2416 := by decide
/-- Kernel subtotal for parent block 126. -/
theorem parentChunkTotal_126 : parentChunkTotal 126 = 2705 := by decide
/-- Kernel subtotal for parent block 127. -/
theorem parentChunkTotal_127 : parentChunkTotal 127 = 2262 := by decide
/-- Kernel subtotal for parent block 128. -/
theorem parentChunkTotal_128 : parentChunkTotal 128 = 2309 := by decide
/-- Kernel subtotal for parent block 129. -/
theorem parentChunkTotal_129 : parentChunkTotal 129 = 1638 := by decide
/-- Kernel subtotal for parent block 130. -/
theorem parentChunkTotal_130 : parentChunkTotal 130 = 2034 := by decide
/-- Kernel subtotal for parent block 131. -/
theorem parentChunkTotal_131 : parentChunkTotal 131 = 2277 := by decide
/-- Kernel subtotal for parent block 132. -/
theorem parentChunkTotal_132 : parentChunkTotal 132 = 2346 := by decide
/-- Kernel subtotal for parent block 133. -/
theorem parentChunkTotal_133 : parentChunkTotal 133 = 2593 := by decide
/-- Kernel subtotal for parent block 134. -/
theorem parentChunkTotal_134 : parentChunkTotal 134 = 2025 := by decide
/-- Kernel subtotal for parent block 135. -/
theorem parentChunkTotal_135 : parentChunkTotal 135 = 2351 := by decide
/-- Kernel subtotal for parent block 136. -/
theorem parentChunkTotal_136 : parentChunkTotal 136 = 2212 := by decide
/-- Kernel subtotal for parent block 137. -/
theorem parentChunkTotal_137 : parentChunkTotal 137 = 2597 := by decide
/-- Kernel subtotal for parent block 138. -/
theorem parentChunkTotal_138 : parentChunkTotal 138 = 1503 := by decide
/-- Kernel subtotal for parent block 139. -/
theorem parentChunkTotal_139 : parentChunkTotal 139 = 2430 := by decide
/-- Kernel subtotal for parent block 140. -/
theorem parentChunkTotal_140 : parentChunkTotal 140 = 2719 := by decide
/-- Kernel subtotal for parent block 141. -/
theorem parentChunkTotal_141 : parentChunkTotal 141 = 1662 := by decide
/-- Kernel subtotal for parent block 142. -/
theorem parentChunkTotal_142 : parentChunkTotal 142 = 2691 := by decide
/-- Kernel subtotal for parent block 143. -/
theorem parentChunkTotal_143 : parentChunkTotal 143 = 1737 := by decide
/-- Kernel subtotal for parent block 144. -/
theorem parentChunkTotal_144 : parentChunkTotal 144 = 2113 := by decide
/-- Kernel subtotal for parent block 145. -/
theorem parentChunkTotal_145 : parentChunkTotal 145 = 2412 := by decide
/-- Kernel subtotal for parent block 146. -/
theorem parentChunkTotal_146 : parentChunkTotal 146 = 1685 := by decide
/-- Kernel subtotal for parent block 147. -/
theorem parentChunkTotal_147 : parentChunkTotal 147 = 1764 := by decide
/-- Kernel subtotal for parent block 148. -/
theorem parentChunkTotal_148 : parentChunkTotal 148 = 2202 := by decide
/-- Kernel subtotal for parent block 149. -/
theorem parentChunkTotal_149 : parentChunkTotal 149 = 1844 := by decide
/-- Kernel subtotal for parent block 150. -/
theorem parentChunkTotal_150 : parentChunkTotal 150 = 2281 := by decide
/-- Kernel subtotal for parent block 151. -/
theorem parentChunkTotal_151 : parentChunkTotal 151 = 2015 := by decide
/-- Kernel subtotal for parent block 152. -/
theorem parentChunkTotal_152 : parentChunkTotal 152 = 3035 := by decide
/-- Kernel subtotal for parent block 153. -/
theorem parentChunkTotal_153 : parentChunkTotal 153 = 2403 := by decide
/-- Kernel subtotal for parent block 154. -/
theorem parentChunkTotal_154 : parentChunkTotal 154 = 1559 := by decide
/-- Kernel subtotal for parent block 155. -/
theorem parentChunkTotal_155 : parentChunkTotal 155 = 2052 := by decide
/-- Kernel subtotal for parent block 156. -/
theorem parentChunkTotal_156 : parentChunkTotal 156 = 2053 := by decide
/-- Kernel subtotal for parent block 157. -/
theorem parentChunkTotal_157 : parentChunkTotal 157 = 1800 := by decide
/-- Kernel subtotal for parent block 158. -/
theorem parentChunkTotal_158 : parentChunkTotal 158 = 2498 := by decide
/-- Kernel subtotal for parent block 159. -/
theorem parentChunkTotal_159 : parentChunkTotal 159 = 2397 := by decide
/-- Kernel subtotal for parent block 160. -/
theorem parentChunkTotal_160 : parentChunkTotal 160 = 2193 := by decide
/-- Kernel subtotal for parent block 161. -/
theorem parentChunkTotal_161 : parentChunkTotal 161 = 2630 := by decide
/-- Kernel subtotal for parent block 162. -/
theorem parentChunkTotal_162 : parentChunkTotal 162 = 1359 := by decide
/-- Kernel subtotal for parent block 163. -/
theorem parentChunkTotal_163 : parentChunkTotal 163 = 2574 := by decide
/-- Kernel subtotal for parent block 164. -/
theorem parentChunkTotal_164 : parentChunkTotal 164 = 1782 := by decide
/-- Kernel subtotal for parent block 165. -/
theorem parentChunkTotal_165 : parentChunkTotal 165 = 2578 := by decide
/-- Kernel subtotal for parent block 166. -/
theorem parentChunkTotal_166 : parentChunkTotal 166 = 2211 := by decide
/-- Kernel subtotal for parent block 167. -/
theorem parentChunkTotal_167 : parentChunkTotal 167 = 2338 := by decide
/-- Kernel subtotal for parent block 168. -/
theorem parentChunkTotal_168 : parentChunkTotal 168 = 2696 := by decide
/-- Kernel subtotal for parent block 169. -/
theorem parentChunkTotal_169 : parentChunkTotal 169 = 1960 := by decide
/-- Kernel subtotal for parent block 170. -/
theorem parentChunkTotal_170 : parentChunkTotal 170 = 2302 := by decide
/-- Kernel subtotal for parent block 171. -/
theorem parentChunkTotal_171 : parentChunkTotal 171 = 2099 := by decide
/-- Kernel subtotal for parent block 172. -/
theorem parentChunkTotal_172 : parentChunkTotal 172 = 2667 := by decide
/-- Kernel subtotal for parent block 173. -/
theorem parentChunkTotal_173 : parentChunkTotal 173 = 1937 := by decide
/-- Kernel subtotal for parent block 174. -/
theorem parentChunkTotal_174 : parentChunkTotal 174 = 2458 := by decide
/-- Kernel subtotal for parent block 175. -/
theorem parentChunkTotal_175 : parentChunkTotal 175 = 2607 := by decide
/-- Kernel subtotal for parent block 176. -/
theorem parentChunkTotal_176 : parentChunkTotal 176 = 2230 := by decide
/-- Kernel subtotal for parent block 177. -/
theorem parentChunkTotal_177 : parentChunkTotal 177 = 2123 := by decide
/-- Kernel subtotal for parent block 178. -/
theorem parentChunkTotal_178 : parentChunkTotal 178 = 2114 := by decide
/-- Kernel subtotal for parent block 179. -/
theorem parentChunkTotal_179 : parentChunkTotal 179 = 1396 := by decide
/-- Kernel subtotal for parent block 180. -/
theorem parentChunkTotal_180 : parentChunkTotal 180 = 2812 := by decide
/-- Kernel subtotal for parent block 181. -/
theorem parentChunkTotal_181 : parentChunkTotal 181 = 2001 := by decide
/-- Kernel subtotal for parent block 182. -/
theorem parentChunkTotal_182 : parentChunkTotal 182 = 1974 := by decide
/-- Kernel subtotal for parent block 183. -/
theorem parentChunkTotal_183 : parentChunkTotal 183 = 2006 := by decide
/-- Kernel subtotal for parent block 184. -/
theorem parentChunkTotal_184 : parentChunkTotal 184 = 2067 := by decide
/-- Kernel subtotal for parent block 185. -/
theorem parentChunkTotal_185 : parentChunkTotal 185 = 2258 := by decide
/-- Kernel subtotal for parent block 186. -/
theorem parentChunkTotal_186 : parentChunkTotal 186 = 2011 := by decide
/-- Kernel subtotal for parent block 187. -/
theorem parentChunkTotal_187 : parentChunkTotal 187 = 2626 := by decide
/-- Kernel subtotal for parent block 188. -/
theorem parentChunkTotal_188 : parentChunkTotal 188 = 2523 := by decide
/-- Kernel subtotal for parent block 189. -/
theorem parentChunkTotal_189 : parentChunkTotal 189 = 2369 := by decide
/-- Kernel subtotal for parent block 190. -/
theorem parentChunkTotal_190 : parentChunkTotal 190 = 1615 := by decide
/-- Kernel subtotal for parent block 191. -/
theorem parentChunkTotal_191 : parentChunkTotal 191 = 2490 := by decide
/-- Kernel subtotal for parent block 192. -/
theorem parentChunkTotal_192 : parentChunkTotal 192 = 2197 := by decide
/-- Kernel subtotal for parent block 193. -/
theorem parentChunkTotal_193 : parentChunkTotal 193 = 1578 := by decide
/-- Kernel subtotal for parent block 194. -/
theorem parentChunkTotal_194 : parentChunkTotal 194 = 2616 := by decide
/-- Kernel subtotal for parent block 195. -/
theorem parentChunkTotal_195 : parentChunkTotal 195 = 2439 := by decide
/-- Kernel subtotal for parent block 196. -/
theorem parentChunkTotal_196 : parentChunkTotal 196 = 2230 := by decide
/-- Kernel subtotal for parent block 197. -/
theorem parentChunkTotal_197 : parentChunkTotal 197 = 2598 := by decide
/-- Kernel subtotal for parent block 198. -/
theorem parentChunkTotal_198 : parentChunkTotal 198 = 1475 := by decide
/-- Kernel subtotal for parent block 199. -/
theorem parentChunkTotal_199 : parentChunkTotal 199 = 2145 := by decide
/-- Kernel subtotal for parent block 200. -/
theorem parentChunkTotal_200 : parentChunkTotal 200 = 2035 := by decide
/-- Kernel subtotal for parent block 201. -/
theorem parentChunkTotal_201 : parentChunkTotal 201 = 2393 := by decide
/-- Kernel subtotal for parent block 202. -/
theorem parentChunkTotal_202 : parentChunkTotal 202 = 1954 := by decide
/-- Kernel subtotal for parent block 203. -/
theorem parentChunkTotal_203 : parentChunkTotal 203 = 2160 := by decide
/-- Kernel subtotal for parent block 204. -/
theorem parentChunkTotal_204 : parentChunkTotal 204 = 2361 := by decide
/-- Kernel subtotal for parent block 205. -/
theorem parentChunkTotal_205 : parentChunkTotal 205 = 1857 := by decide
/-- Kernel subtotal for parent block 206. -/
theorem parentChunkTotal_206 : parentChunkTotal 206 = 2565 := by decide
/-- Kernel subtotal for parent block 207. -/
theorem parentChunkTotal_207 : parentChunkTotal 207 = 2188 := by decide
/-- Kernel subtotal for parent block 208. -/
theorem parentChunkTotal_208 : parentChunkTotal 208 = 2127 := by decide
/-- Kernel subtotal for parent block 209. -/
theorem parentChunkTotal_209 : parentChunkTotal 209 = 2100 := by decide
/-- Kernel subtotal for parent block 210. -/
theorem parentChunkTotal_210 : parentChunkTotal 210 = 2174 := by decide
/-- Kernel subtotal for parent block 211. -/
theorem parentChunkTotal_211 : parentChunkTotal 211 = 1923 := by decide
/-- Kernel subtotal for parent block 212. -/
theorem parentChunkTotal_212 : parentChunkTotal 212 = 1708 := by decide
/-- Kernel subtotal for parent block 213. -/
theorem parentChunkTotal_213 : parentChunkTotal 213 = 2407 := by decide
/-- Kernel subtotal for parent block 214. -/
theorem parentChunkTotal_214 : parentChunkTotal 214 = 2430 := by decide
/-- Kernel subtotal for parent block 215. -/
theorem parentChunkTotal_215 : parentChunkTotal 215 = 2123 := by decide
/-- Kernel subtotal for parent block 216. -/
theorem parentChunkTotal_216 : parentChunkTotal 216 = 2235 := by decide
/-- Kernel subtotal for parent block 217. -/
theorem parentChunkTotal_217 : parentChunkTotal 217 = 1811 := by decide
/-- Kernel subtotal for parent block 218. -/
theorem parentChunkTotal_218 : parentChunkTotal 218 = 2262 := by decide
/-- Kernel subtotal for parent block 219. -/
theorem parentChunkTotal_219 : parentChunkTotal 219 = 1327 := by decide
/-- Kernel subtotal for parent block 220. -/
theorem parentChunkTotal_220 : parentChunkTotal 220 = 1959 := by decide
/-- Kernel subtotal for parent block 221. -/
theorem parentChunkTotal_221 : parentChunkTotal 221 = 2486 := by decide
/-- Kernel subtotal for parent block 222. -/
theorem parentChunkTotal_222 : parentChunkTotal 222 = 2962 := by decide
/-- Kernel subtotal for parent block 223. -/
theorem parentChunkTotal_223 : parentChunkTotal 223 = 2342 := by decide
/-- Kernel subtotal for parent block 224. -/
theorem parentChunkTotal_224 : parentChunkTotal 224 = 2555 := by decide
/-- Kernel subtotal for parent block 225. -/
theorem parentChunkTotal_225 : parentChunkTotal 225 = 1792 := by decide
/-- Kernel subtotal for parent block 226. -/
theorem parentChunkTotal_226 : parentChunkTotal 226 = 1681 := by decide
/-- Kernel subtotal for parent block 227. -/
theorem parentChunkTotal_227 : parentChunkTotal 227 = 1922 := by decide
/-- Kernel subtotal for parent block 228. -/
theorem parentChunkTotal_228 : parentChunkTotal 228 = 2090 := by decide
/-- Kernel subtotal for parent block 229. -/
theorem parentChunkTotal_229 : parentChunkTotal 229 = 3068 := by decide
/-- Kernel subtotal for parent block 230. -/
theorem parentChunkTotal_230 : parentChunkTotal 230 = 2430 := by decide
/-- Kernel subtotal for parent block 231. -/
theorem parentChunkTotal_231 : parentChunkTotal 231 = 1583 := by decide
/-- Kernel subtotal for parent block 232. -/
theorem parentChunkTotal_232 : parentChunkTotal 232 = 1792 := by decide
/-- Kernel subtotal for parent block 233. -/
theorem parentChunkTotal_233 : parentChunkTotal 233 = 2389 := by decide
/-- Kernel subtotal for parent block 234. -/
theorem parentChunkTotal_234 : parentChunkTotal 234 = 2244 := by decide
/-- Kernel subtotal for parent block 235. -/
theorem parentChunkTotal_235 : parentChunkTotal 235 = 2286 := by decide
/-- Kernel subtotal for parent block 236. -/
theorem parentChunkTotal_236 : parentChunkTotal 236 = 2216 := by decide
/-- Kernel subtotal for parent block 237. -/
theorem parentChunkTotal_237 : parentChunkTotal 237 = 2383 := by decide
/-- Kernel subtotal for parent block 238. -/
theorem parentChunkTotal_238 : parentChunkTotal 238 = 2174 := by decide
/-- Kernel subtotal for parent block 239. -/
theorem parentChunkTotal_239 : parentChunkTotal 239 = 2010 := by decide
/-- Kernel subtotal for parent block 240. -/
theorem parentChunkTotal_240 : parentChunkTotal 240 = 2090 := by decide
/-- Kernel subtotal for parent block 241. -/
theorem parentChunkTotal_241 : parentChunkTotal 241 = 2016 := by decide
/-- Kernel subtotal for parent block 242. -/
theorem parentChunkTotal_242 : parentChunkTotal 242 = 2751 := by decide
/-- Kernel subtotal for parent block 243. -/
theorem parentChunkTotal_243 : parentChunkTotal 243 = 2090 := by decide
/-- Kernel subtotal for parent block 244. -/
theorem parentChunkTotal_244 : parentChunkTotal 244 = 1946 := by decide
/-- Kernel subtotal for parent block 245. -/
theorem parentChunkTotal_245 : parentChunkTotal 245 = 2677 := by decide
/-- Kernel subtotal for parent block 246. -/
theorem parentChunkTotal_246 : parentChunkTotal 246 = 2267 := by decide
/-- Kernel subtotal for parent block 247. -/
theorem parentChunkTotal_247 : parentChunkTotal 247 = 1867 := by decide
/-- Kernel subtotal for parent block 248. -/
theorem parentChunkTotal_248 : parentChunkTotal 248 = 1963 := by decide
/-- Kernel subtotal for parent block 249. -/
theorem parentChunkTotal_249 : parentChunkTotal 249 = 2751 := by decide
/-- Kernel subtotal for parent block 250. -/
theorem parentChunkTotal_250 : parentChunkTotal 250 = 1764 := by decide
/-- Kernel subtotal for parent block 251. -/
theorem parentChunkTotal_251 : parentChunkTotal 251 = 2058 := by decide
/-- Kernel subtotal for parent block 252. -/
theorem parentChunkTotal_252 : parentChunkTotal 252 = 2327 := by decide
/-- Kernel subtotal for parent block 253. -/
theorem parentChunkTotal_253 : parentChunkTotal 253 = 2445 := by decide
/-- Kernel subtotal for parent block 254. -/
theorem parentChunkTotal_254 : parentChunkTotal 254 = 2343 := by decide
/-- Kernel subtotal for parent block 255. -/
theorem parentChunkTotal_255 : parentChunkTotal 255 = 2429 := by decide

/-- Sum of the independently certified parent subtotals. -/
theorem parentChunkTotals_sum : (∑ a ∈ range 256, parentChunkTotal a) = 559690 := by
  norm_num [Finset.sum_range_succ, parentChunkTotal_0, parentChunkTotal_1, parentChunkTotal_2, parentChunkTotal_3, parentChunkTotal_4, parentChunkTotal_5, parentChunkTotal_6, parentChunkTotal_7, parentChunkTotal_8, parentChunkTotal_9, parentChunkTotal_10, parentChunkTotal_11, parentChunkTotal_12, parentChunkTotal_13, parentChunkTotal_14, parentChunkTotal_15, parentChunkTotal_16, parentChunkTotal_17, parentChunkTotal_18, parentChunkTotal_19, parentChunkTotal_20, parentChunkTotal_21, parentChunkTotal_22, parentChunkTotal_23, parentChunkTotal_24, parentChunkTotal_25, parentChunkTotal_26, parentChunkTotal_27, parentChunkTotal_28, parentChunkTotal_29, parentChunkTotal_30, parentChunkTotal_31, parentChunkTotal_32, parentChunkTotal_33, parentChunkTotal_34, parentChunkTotal_35, parentChunkTotal_36, parentChunkTotal_37, parentChunkTotal_38, parentChunkTotal_39, parentChunkTotal_40, parentChunkTotal_41, parentChunkTotal_42, parentChunkTotal_43, parentChunkTotal_44, parentChunkTotal_45, parentChunkTotal_46, parentChunkTotal_47, parentChunkTotal_48, parentChunkTotal_49, parentChunkTotal_50, parentChunkTotal_51, parentChunkTotal_52, parentChunkTotal_53, parentChunkTotal_54, parentChunkTotal_55, parentChunkTotal_56, parentChunkTotal_57, parentChunkTotal_58, parentChunkTotal_59, parentChunkTotal_60, parentChunkTotal_61, parentChunkTotal_62, parentChunkTotal_63, parentChunkTotal_64, parentChunkTotal_65, parentChunkTotal_66, parentChunkTotal_67, parentChunkTotal_68, parentChunkTotal_69, parentChunkTotal_70, parentChunkTotal_71, parentChunkTotal_72, parentChunkTotal_73, parentChunkTotal_74, parentChunkTotal_75, parentChunkTotal_76, parentChunkTotal_77, parentChunkTotal_78, parentChunkTotal_79, parentChunkTotal_80, parentChunkTotal_81, parentChunkTotal_82, parentChunkTotal_83, parentChunkTotal_84, parentChunkTotal_85, parentChunkTotal_86, parentChunkTotal_87, parentChunkTotal_88, parentChunkTotal_89, parentChunkTotal_90, parentChunkTotal_91, parentChunkTotal_92, parentChunkTotal_93, parentChunkTotal_94, parentChunkTotal_95, parentChunkTotal_96, parentChunkTotal_97, parentChunkTotal_98, parentChunkTotal_99, parentChunkTotal_100, parentChunkTotal_101, parentChunkTotal_102, parentChunkTotal_103, parentChunkTotal_104, parentChunkTotal_105, parentChunkTotal_106, parentChunkTotal_107, parentChunkTotal_108, parentChunkTotal_109, parentChunkTotal_110, parentChunkTotal_111, parentChunkTotal_112, parentChunkTotal_113, parentChunkTotal_114, parentChunkTotal_115, parentChunkTotal_116, parentChunkTotal_117, parentChunkTotal_118, parentChunkTotal_119, parentChunkTotal_120, parentChunkTotal_121, parentChunkTotal_122, parentChunkTotal_123, parentChunkTotal_124, parentChunkTotal_125, parentChunkTotal_126, parentChunkTotal_127, parentChunkTotal_128, parentChunkTotal_129, parentChunkTotal_130, parentChunkTotal_131, parentChunkTotal_132, parentChunkTotal_133, parentChunkTotal_134, parentChunkTotal_135, parentChunkTotal_136, parentChunkTotal_137, parentChunkTotal_138, parentChunkTotal_139, parentChunkTotal_140, parentChunkTotal_141, parentChunkTotal_142, parentChunkTotal_143, parentChunkTotal_144, parentChunkTotal_145, parentChunkTotal_146, parentChunkTotal_147, parentChunkTotal_148, parentChunkTotal_149, parentChunkTotal_150, parentChunkTotal_151, parentChunkTotal_152, parentChunkTotal_153, parentChunkTotal_154, parentChunkTotal_155, parentChunkTotal_156, parentChunkTotal_157, parentChunkTotal_158, parentChunkTotal_159, parentChunkTotal_160, parentChunkTotal_161, parentChunkTotal_162, parentChunkTotal_163, parentChunkTotal_164, parentChunkTotal_165, parentChunkTotal_166, parentChunkTotal_167, parentChunkTotal_168, parentChunkTotal_169, parentChunkTotal_170, parentChunkTotal_171, parentChunkTotal_172, parentChunkTotal_173, parentChunkTotal_174, parentChunkTotal_175, parentChunkTotal_176, parentChunkTotal_177, parentChunkTotal_178, parentChunkTotal_179, parentChunkTotal_180, parentChunkTotal_181, parentChunkTotal_182, parentChunkTotal_183, parentChunkTotal_184, parentChunkTotal_185, parentChunkTotal_186, parentChunkTotal_187, parentChunkTotal_188, parentChunkTotal_189, parentChunkTotal_190, parentChunkTotal_191, parentChunkTotal_192, parentChunkTotal_193, parentChunkTotal_194, parentChunkTotal_195, parentChunkTotal_196, parentChunkTotal_197, parentChunkTotal_198, parentChunkTotal_199, parentChunkTotal_200, parentChunkTotal_201, parentChunkTotal_202, parentChunkTotal_203, parentChunkTotal_204, parentChunkTotal_205, parentChunkTotal_206, parentChunkTotal_207, parentChunkTotal_208, parentChunkTotal_209, parentChunkTotal_210, parentChunkTotal_211, parentChunkTotal_212, parentChunkTotal_213, parentChunkTotal_214, parentChunkTotal_215, parentChunkTotal_216, parentChunkTotal_217, parentChunkTotal_218, parentChunkTotal_219, parentChunkTotal_220, parentChunkTotal_221, parentChunkTotal_222, parentChunkTotal_223, parentChunkTotal_224, parentChunkTotal_225, parentChunkTotal_226, parentChunkTotal_227, parentChunkTotal_228, parentChunkTotal_229, parentChunkTotal_230, parentChunkTotal_231, parentChunkTotal_232, parentChunkTotal_233, parentChunkTotal_234, parentChunkTotal_235, parentChunkTotal_236, parentChunkTotal_237, parentChunkTotal_238, parentChunkTotal_239, parentChunkTotal_240, parentChunkTotal_241, parentChunkTotal_242, parentChunkTotal_243, parentChunkTotal_244, parentChunkTotal_245, parentChunkTotal_246, parentChunkTotal_247, parentChunkTotal_248, parentChunkTotal_249, parentChunkTotal_250, parentChunkTotal_251, parentChunkTotal_252, parentChunkTotal_253, parentChunkTotal_254, parentChunkTotal_255]

/-- Exact tree count, certified without any global residue enumeration. -/
theorem treeN24_exact : TreeN24 = 559690 :=
  treeN24_eq_parentChunkTotals.trans parentChunkTotals_sum

/-- The requested strict three-percent inequality is false. -/
theorem treeN24_not_below_three_percent :
    ¬ TreeN24 * 100 < 3 * 16777216 := by
  rw [treeN24_exact]
  decide

/-- Exact margin by which the proposed inequality fails. -/
theorem treeN24_three_percent_margin :
    TreeN24 * 100 - 3 * 16777216 = 5637352 := by
  rw [treeN24_exact]

/-- A true strict four-percent density bound. -/
theorem treeN24_below_four_percent : TreeN24 * 100 < 4 * 16777216 := by
  rw [treeN24_exact]
  decide

end CollatzAdaptiveSieve
