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

/-- Every surviving parent has its certified suffix value.  The parent
hypothesis is essential: unrestricted low odd counts have other suffix counts. -/
theorem parentFiberCount24_eq_suffixValue (r : ℕ) (hr : r < 65536)
    (hparent : TreeSurvives16 r) :
    parentFiberCount24 r = suffixValue (cycleOdds r 16) := by
  rw [parentFiberCount24_eq_suffix_count r hr]
  have hlower : 11 ≤ cycleOdds r 16 := hparent.2
  have hupper : cycleOdds r 16 ≤ 16 := cycleOdds_le r 16
  interval_cases hval : cycleOdds r 16 <;>
    norm_num [suffixValue, hval, suffix_count_11, suffix_count_12,
      suffix_count_13, suffix_count_14, suffix_count_15, suffix_count_16]

/-! Chunked ordinary-kernel certification of the exact parent-weight sum.
Each block inspects 1024 sixteen-bit residues.  The 256 lifts of a
surviving parent have already been reduced to `suffixValue`; no `2^24`
enumeration and no `native_decide` occurs. -/

/-- Weight contributed by a sixteen-bit parent residue. -/
def treeParentWeight (r : ℕ) : ℕ :=
  if TreeSurvives16 r then suffixValue (cycleOdds r 16) else 0

/-- One block of 1024 consecutive parent weights. -/
def treeParentWeightBlock (b : ℕ) : ℕ :=
  ∑ r ∈ range 1024, treeParentWeight (b * 1024 + r)

/-- The fiber count rewritten as an unfiltered parent-weight sum. -/
theorem treeN24_eq_sum_treeParentWeight :
    TreeN24 = ∑ r ∈ range 65536, treeParentWeight r := by
  rw [treeN24_eq_sum_tree16_fibers]
  calc
    (∑ r ∈ (range 65536).filter TreeSurvives16, parentFiberCount24 r) =
        ∑ r ∈ (range 65536).filter TreeSurvives16,
          suffixValue (cycleOdds r 16) := by
      apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      exact parentFiberCount24_eq_suffixValue r hr.1 hr.2
    _ = ∑ r ∈ range 65536, treeParentWeight r := by
      rw [Finset.sum_filter]
      rfl

/-- Split a range sum into consecutive blocks of equal length. -/
theorem sum_range_blocks (f : ℕ → ℕ) (B N : ℕ) :
    (∑ r ∈ range (N * B), f r) =
      ∑ b ∈ range N, ∑ r ∈ range B, f (b * B + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Ordinary-kernel certificate for parent block `0`. -/
theorem treeParentWeight_block_0 : treeParentWeightBlock 0 = 8932 := by
  decide

/-- Ordinary-kernel certificate for parent block `1`. -/
theorem treeParentWeight_block_1 : treeParentWeightBlock 1 = 9520 := by
  decide

/-- Ordinary-kernel certificate for parent block `2`. -/
theorem treeParentWeight_block_2 : treeParentWeightBlock 2 = 8986 := by
  decide

/-- Ordinary-kernel certificate for parent block `3`. -/
theorem treeParentWeight_block_3 : treeParentWeightBlock 3 = 8830 := by
  decide

/-- Ordinary-kernel certificate for parent block `4`. -/
theorem treeParentWeight_block_4 : treeParentWeightBlock 4 = 8229 := by
  decide

/-- Ordinary-kernel certificate for parent block `5`. -/
theorem treeParentWeight_block_5 : treeParentWeightBlock 5 = 8729 := by
  decide

/-- Ordinary-kernel certificate for parent block `6`. -/
theorem treeParentWeight_block_6 : treeParentWeightBlock 6 = 8620 := by
  decide

/-- Ordinary-kernel certificate for parent block `7`. -/
theorem treeParentWeight_block_7 : treeParentWeightBlock 7 = 8734 := by
  decide

/-- Ordinary-kernel certificate for parent block `8`. -/
theorem treeParentWeight_block_8 : treeParentWeightBlock 8 = 9050 := by
  decide

/-- Ordinary-kernel certificate for parent block `9`. -/
theorem treeParentWeight_block_9 : treeParentWeightBlock 9 = 8454 := by
  decide

/-- Ordinary-kernel certificate for parent block `10`. -/
theorem treeParentWeight_block_10 : treeParentWeightBlock 10 = 8333 := by
  decide

/-- Ordinary-kernel certificate for parent block `11`. -/
theorem treeParentWeight_block_11 : treeParentWeightBlock 11 = 9114 := by
  decide

/-- Ordinary-kernel certificate for parent block `12`. -/
theorem treeParentWeight_block_12 : treeParentWeightBlock 12 = 7927 := by
  decide

/-- Ordinary-kernel certificate for parent block `13`. -/
theorem treeParentWeight_block_13 : treeParentWeightBlock 13 = 8380 := by
  decide

/-- Ordinary-kernel certificate for parent block `14`. -/
theorem treeParentWeight_block_14 : treeParentWeightBlock 14 = 9068 := by
  decide

/-- Ordinary-kernel certificate for parent block `15`. -/
theorem treeParentWeight_block_15 : treeParentWeightBlock 15 = 8948 := by
  decide

/-- Ordinary-kernel certificate for parent block `16`. -/
theorem treeParentWeight_block_16 : treeParentWeightBlock 16 = 8281 := by
  decide

/-- Ordinary-kernel certificate for parent block `17`. -/
theorem treeParentWeight_block_17 : treeParentWeightBlock 17 = 9409 := by
  decide

/-- Ordinary-kernel certificate for parent block `18`. -/
theorem treeParentWeight_block_18 : treeParentWeightBlock 18 = 7354 := by
  decide

/-- Ordinary-kernel certificate for parent block `19`. -/
theorem treeParentWeight_block_19 : treeParentWeightBlock 19 = 10378 := by
  decide

/-- Ordinary-kernel certificate for parent block `20`. -/
theorem treeParentWeight_block_20 : treeParentWeightBlock 20 = 8248 := by
  decide

/-- Ordinary-kernel certificate for parent block `21`. -/
theorem treeParentWeight_block_21 : treeParentWeightBlock 21 = 8347 := by
  decide

/-- Ordinary-kernel certificate for parent block `22`. -/
theorem treeParentWeight_block_22 : treeParentWeightBlock 22 = 9655 := by
  decide

/-- Ordinary-kernel certificate for parent block `23`. -/
theorem treeParentWeight_block_23 : treeParentWeightBlock 23 = 7900 := by
  decide

/-- Ordinary-kernel certificate for parent block `24`. -/
theorem treeParentWeight_block_24 : treeParentWeightBlock 24 = 8072 := by
  decide

/-- Ordinary-kernel certificate for parent block `25`. -/
theorem treeParentWeight_block_25 : treeParentWeightBlock 25 = 8713 := by
  decide

/-- Ordinary-kernel certificate for parent block `26`. -/
theorem treeParentWeight_block_26 : treeParentWeightBlock 26 = 9504 := by
  decide

/-- Ordinary-kernel certificate for parent block `27`. -/
theorem treeParentWeight_block_27 : treeParentWeightBlock 27 = 8239 := by
  decide

/-- Ordinary-kernel certificate for parent block `28`. -/
theorem treeParentWeight_block_28 : treeParentWeightBlock 28 = 8966 := by
  decide

/-- Ordinary-kernel certificate for parent block `29`. -/
theorem treeParentWeight_block_29 : treeParentWeightBlock 29 = 9043 := by
  decide

/-- Ordinary-kernel certificate for parent block `30`. -/
theorem treeParentWeight_block_30 : treeParentWeightBlock 30 = 7970 := by
  decide

/-- Ordinary-kernel certificate for parent block `31`. -/
theorem treeParentWeight_block_31 : treeParentWeightBlock 31 = 9948 := by
  decide

/-- Ordinary-kernel certificate for parent block `32`. -/
theorem treeParentWeight_block_32 : treeParentWeightBlock 32 = 8258 := by
  decide

/-- Ordinary-kernel certificate for parent block `33`. -/
theorem treeParentWeight_block_33 : treeParentWeightBlock 33 = 9315 := by
  decide

/-- Ordinary-kernel certificate for parent block `34`. -/
theorem treeParentWeight_block_34 : treeParentWeightBlock 34 = 8742 := by
  decide

/-- Ordinary-kernel certificate for parent block `35`. -/
theorem treeParentWeight_block_35 : treeParentWeightBlock 35 = 8809 := by
  decide

/-- Ordinary-kernel certificate for parent block `36`. -/
theorem treeParentWeight_block_36 : treeParentWeightBlock 36 = 7974 := by
  decide

/-- Ordinary-kernel certificate for parent block `37`. -/
theorem treeParentWeight_block_37 : treeParentWeightBlock 37 = 8342 := by
  decide

/-- Ordinary-kernel certificate for parent block `38`. -/
theorem treeParentWeight_block_38 : treeParentWeightBlock 38 = 9049 := by
  decide

/-- Ordinary-kernel certificate for parent block `39`. -/
theorem treeParentWeight_block_39 : treeParentWeightBlock 39 = 8748 := by
  decide

/-- Ordinary-kernel certificate for parent block `40`. -/
theorem treeParentWeight_block_40 : treeParentWeightBlock 40 = 8756 := by
  decide

/-- Ordinary-kernel certificate for parent block `41`. -/
theorem treeParentWeight_block_41 : treeParentWeightBlock 41 = 8909 := by
  decide

/-- Ordinary-kernel certificate for parent block `42`. -/
theorem treeParentWeight_block_42 : treeParentWeightBlock 42 = 9057 := by
  decide

/-- Ordinary-kernel certificate for parent block `43`. -/
theorem treeParentWeight_block_43 : treeParentWeightBlock 43 = 9669 := by
  decide

/-- Ordinary-kernel certificate for parent block `44`. -/
theorem treeParentWeight_block_44 : treeParentWeightBlock 44 = 7863 := by
  decide

/-- Ordinary-kernel certificate for parent block `45`. -/
theorem treeParentWeight_block_45 : treeParentWeightBlock 45 = 8793 := by
  decide

/-- Ordinary-kernel certificate for parent block `46`. -/
theorem treeParentWeight_block_46 : treeParentWeightBlock 46 = 8962 := by
  decide

/-- Ordinary-kernel certificate for parent block `47`. -/
theorem treeParentWeight_block_47 : treeParentWeightBlock 47 = 8997 := by
  decide

/-- Ordinary-kernel certificate for parent block `48`. -/
theorem treeParentWeight_block_48 : treeParentWeightBlock 48 = 8830 := by
  decide

/-- Ordinary-kernel certificate for parent block `49`. -/
theorem treeParentWeight_block_49 : treeParentWeightBlock 49 = 8448 := by
  decide

/-- Ordinary-kernel certificate for parent block `50`. -/
theorem treeParentWeight_block_50 : treeParentWeightBlock 50 = 8542 := by
  decide

/-- Ordinary-kernel certificate for parent block `51`. -/
theorem treeParentWeight_block_51 : treeParentWeightBlock 51 = 8971 := by
  decide

/-- Ordinary-kernel certificate for parent block `52`. -/
theorem treeParentWeight_block_52 : treeParentWeightBlock 52 = 8324 := by
  decide

/-- Ordinary-kernel certificate for parent block `53`. -/
theorem treeParentWeight_block_53 : treeParentWeightBlock 53 = 8668 := by
  decide

/-- Ordinary-kernel certificate for parent block `54`. -/
theorem treeParentWeight_block_54 : treeParentWeightBlock 54 = 7635 := by
  decide

/-- Ordinary-kernel certificate for parent block `55`. -/
theorem treeParentWeight_block_55 : treeParentWeightBlock 55 = 9749 := by
  decide

/-- Ordinary-kernel certificate for parent block `56`. -/
theorem treeParentWeight_block_56 : treeParentWeightBlock 56 = 7950 := by
  decide

/-- Ordinary-kernel certificate for parent block `57`. -/
theorem treeParentWeight_block_57 : treeParentWeightBlock 57 = 9171 := by
  decide

/-- Ordinary-kernel certificate for parent block `58`. -/
theorem treeParentWeight_block_58 : treeParentWeightBlock 58 = 8711 := by
  decide

/-- Ordinary-kernel certificate for parent block `59`. -/
theorem treeParentWeight_block_59 : treeParentWeightBlock 59 = 8783 := by
  decide

/-- Ordinary-kernel certificate for parent block `60`. -/
theorem treeParentWeight_block_60 : treeParentWeightBlock 60 = 8947 := by
  decide

/-- Ordinary-kernel certificate for parent block `61`. -/
theorem treeParentWeight_block_61 : treeParentWeightBlock 61 = 8757 := by
  decide

/-- Ordinary-kernel certificate for parent block `62`. -/
theorem treeParentWeight_block_62 : treeParentWeightBlock 62 = 8536 := by
  decide

/-- Ordinary-kernel certificate for parent block `63`. -/
theorem treeParentWeight_block_63 : treeParentWeightBlock 63 = 9544 := by
  decide

/-- Exact kernel-certified tree count, assembled from 64 small blocks. -/
theorem treeN24_exact : TreeN24 = 559690 := by
  calc
    TreeN24 = ∑ r ∈ range 65536, treeParentWeight r :=
      treeN24_eq_sum_treeParentWeight
    _ = ∑ b ∈ range 64, treeParentWeightBlock b := by
      rw [show 65536 = 64 * 1024 by norm_num]
      exact sum_range_blocks treeParentWeight 1024 64
    _ = 559690 := by
      norm_num [Finset.sum_range_succ, treeParentWeight_block_0, treeParentWeight_block_1, treeParentWeight_block_2, treeParentWeight_block_3, treeParentWeight_block_4, treeParentWeight_block_5, treeParentWeight_block_6, treeParentWeight_block_7, treeParentWeight_block_8, treeParentWeight_block_9, treeParentWeight_block_10, treeParentWeight_block_11, treeParentWeight_block_12, treeParentWeight_block_13, treeParentWeight_block_14, treeParentWeight_block_15, treeParentWeight_block_16, treeParentWeight_block_17, treeParentWeight_block_18, treeParentWeight_block_19, treeParentWeight_block_20, treeParentWeight_block_21, treeParentWeight_block_22, treeParentWeight_block_23, treeParentWeight_block_24, treeParentWeight_block_25, treeParentWeight_block_26, treeParentWeight_block_27, treeParentWeight_block_28, treeParentWeight_block_29, treeParentWeight_block_30, treeParentWeight_block_31, treeParentWeight_block_32, treeParentWeight_block_33, treeParentWeight_block_34, treeParentWeight_block_35, treeParentWeight_block_36, treeParentWeight_block_37, treeParentWeight_block_38, treeParentWeight_block_39, treeParentWeight_block_40, treeParentWeight_block_41, treeParentWeight_block_42, treeParentWeight_block_43, treeParentWeight_block_44, treeParentWeight_block_45, treeParentWeight_block_46, treeParentWeight_block_47, treeParentWeight_block_48, treeParentWeight_block_49, treeParentWeight_block_50, treeParentWeight_block_51, treeParentWeight_block_52, treeParentWeight_block_53, treeParentWeight_block_54, treeParentWeight_block_55, treeParentWeight_block_56, treeParentWeight_block_57, treeParentWeight_block_58, treeParentWeight_block_59, treeParentWeight_block_60, treeParentWeight_block_61, treeParentWeight_block_62, treeParentWeight_block_63]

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
