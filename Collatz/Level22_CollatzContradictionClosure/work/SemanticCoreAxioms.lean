import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-!
# Shared Collatz semantic core

Chronological words record `true` for odd accelerated inputs.  This component
reproves the Level-20/21 semantics using only `Mathlib`; it asserts neither
bridge premise.  Proposition-valued declarations are `abbrev`, not `def`.
-/

namespace CollatzContradictionClosure

/-- One accelerated Collatz step; an odd step includes its first halving. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting value. -/
def acceleratedOrbit (n k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The Boolean parity observable, with `true` meaning odd. -/
def parityBit (n : ℕ) : Bool := decide (Odd n)

/-- The infinite chronological parity vector of an accelerated orbit. -/
def parityVector (n j : ℕ) : Bool := parityBit (acceleratedOrbit n j)

/-- The first `k` orbit parities in chronological order. -/
def parityWord (n k : ℕ) : List Bool :=
  List.ofFn (fun j : Fin k => parityVector n j.val)

/-- Number of odd inputs to the first `k` accelerated steps. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

/-- The additive constant in the exact accelerated affine formula. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Even (acceleratedOrbit n k) then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl
@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl
@[simp] theorem cycleCorrection_zero (n : ℕ) : cycleCorrection n 0 = 0 := rfl

@[simp] theorem parityWord_zero (n : ℕ) : parityWord n 0 = [] := by
  simp [parityWord]

@[simp] theorem parityWord_length (n k : ℕ) : (parityWord n k).length = k := by
  simp [parityWord]

theorem acceleratedOrbit_succ (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- End extension by the parity of the last input. -/
theorem parityWord_succ (n k : ℕ) :
    parityWord n (k + 1) = parityWord n k ++ [parityVector n k] := by
  simpa [parityWord, List.concat_eq_append] using
    (List.ofFn_succ' (fun j : Fin (k + 1) => parityVector n j.val))

@[simp] theorem parityBit_of_odd {n : ℕ} (h : Odd n) : parityBit n = true := by
  simp [parityBit, h]

@[simp] theorem parityBit_of_even {n : ℕ} (h : Even n) : parityBit n = false := by
  have hn : ¬Odd n := Nat.not_odd_iff_even.mpr h
  simp [parityBit, hn]

/-- The odd count is exactly the number of `true` entries in the word. -/
theorem cycleOdds_eq_count_true (n k : ℕ) :
    cycleOdds n k = (parityWord n k).count true := by
  induction k with
  | zero => simp [cycleOdds, parityWord]
  | succ k ih =>
      rw [cycleOdds, parityWord_succ, List.count_append]
      by_cases h : Even (acceleratedOrbit n k)
      · have hn : ¬Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
        simp [ih, parityVector, parityBit, h, hn]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        simp [ih, parityVector, parityBit, h, ho]

/-- Update `(elapsed time, correction)` by one chronological Boolean bit. -/
def wordNext (tc : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (tc.1 + 1, if b = true then 3 * tc.2 + 2 ^ tc.1 else tc.2)

/-- Fold an entire chronological word from time zero and correction zero. -/
def wordData (w : List Bool) : ℕ × ℕ := w.foldl wordNext (0, 0)

/-- Odd count determined by a word alone. -/
def wordOdds (w : List Bool) : ℕ := (List.count true w)

/-- Natural correction determined by a word alone. -/
def wordCorrection (w : List Bool) : ℕ := (wordData w).2

@[simp] theorem wordData_nil : wordData [] = (0, 0) := rfl
@[simp] theorem wordOdds_nil : wordOdds [] = 0 := rfl
@[simp] theorem wordCorrection_nil : wordCorrection [] = 0 := rfl

theorem wordData_snoc (w : List Bool) (b : Bool) :
    wordData (w ++ [b]) = wordNext (wordData w) b := by
  simp [wordData, List.foldl_append]

/-- The first fold component is elapsed time, for every initial state. -/
theorem foldl_wordNext_fst (w : List Bool) (t c : ℕ) :
    (w.foldl wordNext (t, c)).1 = t + w.length := by
  induction w generalizing t c with
  | nil => rfl
  | cons b w ih =>
      simp only [List.foldl_cons, wordNext, List.length_cons]
      rw [ih]
      omega

@[simp] theorem wordData_time (w : List Bool) : (wordData w).1 = w.length := by
  change (w.foldl wordNext (0, 0)).1 = w.length
  rw [← Nat.zero_add w.length]
  exact foldl_wordNext_fst w 0 0

theorem wordOdds_snoc (w : List Bool) (b : Bool) :
    wordOdds (w ++ [b]) = wordOdds w + if b = true then 1 else 0 := by
  cases b <;> simp [wordOdds, List.count_append]

theorem wordCorrection_snoc (w : List Bool) (b : Bool) :
    wordCorrection (w ++ [b]) =
      if b = true then 3 * wordCorrection w + 2 ^ w.length else wordCorrection w := by
  simp [wordCorrection, wordData_snoc, wordNext]

/-- The orbit correction likewise factors through its chronological word. -/
theorem cycleCorrection_eq_wordCorrection (n : ℕ) :
    ∀ k : ℕ, cycleCorrection n k = wordCorrection (parityWord n k) := by
  intro k
  induction k with
  | zero => simp [cycleCorrection, wordCorrection, wordData, parityWord]
  | succ k ih =>
      rw [parityWord_succ, wordCorrection_snoc]
      by_cases h : Even (acceleratedOrbit n k)
      · have hn : ¬Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr h
        have hb : parityVector n k = false := by
          simp [parityVector, parityBit, hn]
        simp [cycleCorrection, h, hb, ih]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp h
        have hb : parityVector n k = true := by
          simp [parityVector, parityBit, ho]
        simp [cycleCorrection, h, hb, ih]

/-- Exact doubling equation for an even accelerated step. -/
theorem two_mul_acceleratedStep_of_even {n : ℕ} (h : Even n) :
    2 * acceleratedStep n = n := by
  have hdiv : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp h)
  simp only [acceleratedStep, h, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- Exact doubling equation for an odd accelerated step. -/
theorem two_mul_acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    2 * acceleratedStep n = 3 * n + 1 := by
  have hn : ¬Even n := Nat.not_even_iff_odd.mpr h
  have hmod : n % 2 ≠ 0 := fun hm => hn (Nat.even_iff.mpr hm)
  have hdiv : 2 ∣ 3 * n + 1 := by
    apply Nat.dvd_iff_mod_eq_zero.mpr
    omega
  simp only [acceleratedStep, hn, ↓reduceIte]
  exact Nat.mul_div_cancel' hdiv

/-- The exact affine equation over the naturals. -/
theorem affine_identity (n : ℕ) :
    ∀ k : ℕ, 2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · rw [acceleratedOrbit_succ]
        simp only [cycleOdds, cycleCorrection, h, ↓reduceIte, Nat.add_zero]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * acceleratedOrbit n k := by
            rw [two_mul_acceleratedStep_of_even h]
          _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := ih
      · rw [acceleratedOrbit_succ]
        simp only [cycleOdds, cycleCorrection, h, ↓reduceIte]
        calc
          2 ^ (k + 1) * acceleratedStep (acceleratedOrbit n k) =
              2 ^ k * (2 * acceleratedStep (acceleratedOrbit n k)) := by ring
          _ = 2 ^ k * (3 * acceleratedOrbit n k + 1) := by
            rw [two_mul_acceleratedStep_of_odd (Nat.not_even_iff_odd.mp h)]
          _ = 3 * (2 ^ k * acceleratedOrbit n k) + 2 ^ k := by ring
          _ = 3 * (3 ^ cycleOdds n k * n + cycleCorrection n k) + 2 ^ k := by
            rw [ih]
          _ = 3 ^ (cycleOdds n k + 1) * n +
              (3 * cycleCorrection n k + 2 ^ k) := by ring

/-- The exact minimal-counterexample predicate used by Level 20. -/
abbrev IsMinimalCounterexample (n : ℕ) : Prop :=
  3 ≤ n ∧
    (∀ k : ℕ, 1 ≤ k → n ≤ acceleratedOrbit n k) ∧
    (∀ m : ℕ, 3 ≤ m → m < n → ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit m k < m)

/-- Binary size at least two follows from the lower bound three. -/
theorem two_le_size_of_three_le {n : ℕ} (hn : 3 ≤ n) : 2 ≤ Nat.size n := by
  have hmono := Nat.size_le_size (show 2 ≤ n by omega)
  have hsize : Nat.size 2 = 2 := by decide
  omega

/-- The two exact binary-size bounds, including the positive-size hypothesis. -/
theorem size_bounds {n L : ℕ} (hsize : Nat.size n = L) (hL : 1 ≤ L) :
    2 ^ (L - 1) ≤ n ∧ n < 2 ^ L := by
  constructor
  · exact Nat.lt_size.mp (by omega)
  · simpa [hsize] using Nat.lt_size_self n

theorem size_lt_two_pow {n L k : ℕ} (hsize : Nat.size n = L) (hLk : L ≤ k) :
    n < 2 ^ k := by
  have hn : n < 2 ^ L := by simpa [hsize] using Nat.lt_size_self n
  exact hn.trans_le (Nat.pow_le_pow_right (by decide) hLk)

/-! ## Signed Gauss residue -/

/-- The signed residue class `-inverse * correction`, where the inverse is
computed by `Nat.gcdA` in the order `gcdA (3 ^ S) (2 ^ k)`. -/
def gaussClass (w : List Bool) : ZMod (2 ^ w.length) :=
  -(Nat.gcdA (3 ^ (List.count true w)) (2 ^ w.length) : ZMod (2 ^ w.length)) *
    (wordCorrection w : ZMod (2 ^ w.length))

/-- The least nonnegative representative of `gaussClass`. -/
def gaussCanonicalResidue (w : List Bool) : ℕ := (gaussClass w).val

/-- Powers of three and two are coprime, with the orientation used by `gcdA`. -/
theorem three_pow_coprime_two_pow (S k : ℕ) :
    Nat.Coprime (3 ^ S) (2 ^ k) := by
  exact ((show Nat.Coprime 3 2 by norm_num [Nat.Coprime]).pow_left S).pow_right k

/-- Bézout's identity makes `Nat.gcdA` a left inverse modulo `2 ^ k`. -/
theorem three_pow_mul_gcdA (S k : ℕ) :
    ((3 ^ S : ℕ) : ZMod (2 ^ k)) *
      (Nat.gcdA (3 ^ S) (2 ^ k) : ZMod (2 ^ k)) = 1 := by
  have h := CharP.intCast_mul_natCast_gcdA_eq_gcd
    (R := ZMod (2 ^ k)) (p := 2 ^ k) (3 ^ S)
  have hcop := three_pow_coprime_two_pow S k
  simpa [hcop] using h

/-- The canonical residue has the requested strict upper bound, also at `k=0`. -/
theorem gaussCanonicalResidue_lt (w : List Bool) :
    gaussCanonicalResidue w < 2 ^ w.length := by
  let : NeZero (2 ^ w.length) := ⟨by positivity⟩
  exact ZMod.val_lt _

/-- Explicit integer-remainder form, exposing both the `gcdA` orientation and
the outer negative sign. -/
theorem gaussCanonicalResidue_eq_emod (w : List Bool) :
    (gaussCanonicalResidue w : ℤ) =
      (-(Nat.gcdA (3 ^ (List.count true w)) (2 ^ w.length)) * (wordCorrection w : ℤ)) %
        (2 ^ w.length : ℤ) := by
  let : NeZero (2 ^ w.length) := ⟨by positivity⟩
  simpa [gaussCanonicalResidue, gaussClass] using
    (ZMod.val_intCast (n := 2 ^ w.length)
      (-(Nat.gcdA (3 ^ (List.count true w)) (2 ^ w.length)) * (wordCorrection w : ℤ)))

/-- The defining affine congruence of the Gauss residue. -/
theorem gaussCanonicalResidue_modEq (w : List Bool) :
    3 ^ (List.count true w) * gaussCanonicalResidue w + wordCorrection w ≡
      0 [MOD 2 ^ w.length] := by
  let : NeZero (2 ^ w.length) := ⟨by positivity⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero]
  rw [gaussCanonicalResidue, ZMod.natCast_zmod_val]
  let a : ZMod (2 ^ w.length) := ((3 ^ (List.count true w) : ℕ) : ZMod (2 ^ w.length))
  let u : ZMod (2 ^ w.length) :=
    (Nat.gcdA (3 ^ (List.count true w)) (2 ^ w.length) : ZMod (2 ^ w.length))
  let c : ZMod (2 ^ w.length) := (wordCorrection w : ZMod (2 ^ w.length))
  have hinv : a * u = 1 := three_pow_mul_gcdA (List.count true w) w.length
  change a * (-u * c) + c = 0
  calc
    a * (-u * c) + c = -(a * u) * c + c := by ring
    _ = 0 := by rw [hinv]; ring

@[simp] theorem gaussCanonicalResidue_nil : gaussCanonicalResidue [] = 0 := by
  have h := gaussCanonicalResidue_lt []
  simp only [List.length_nil, pow_zero] at h
  omega

/-- A second solution in the canonical interval is the Gauss residue. -/
theorem eq_gaussCanonicalResidue_of_modEq {w : List Bool} {n : ℕ}
    (hnmod : 3 ^ (List.count true w) * n + wordCorrection w ≡ 0 [MOD 2 ^ w.length])
    (hn : n < 2 ^ w.length) :
    n = gaussCanonicalResidue w := by
  have hcancel : 3 ^ (List.count true w) * n ≡
      3 ^ (List.count true w) * gaussCanonicalResidue w [MOD 2 ^ w.length] :=
    Nat.ModEq.add_right_cancel' (wordCorrection w)
      (hnmod.trans (gaussCanonicalResidue_modEq w).symm)
  have hcop : Nat.gcd (2 ^ w.length) (3 ^ (List.count true w)) = 1 := by
    rw [Nat.gcd_comm]
    exact three_pow_coprime_two_pow (List.count true w) w.length
  have hmod : n ≡ gaussCanonicalResidue w [MOD 2 ^ w.length] :=
    Nat.ModEq.cancel_left_of_coprime hcop hcancel
  exact hmod.eq_of_lt_of_lt hn (gaussCanonicalResidue_lt w)

/-- Affine-identity version of modular uniqueness. -/
theorem eq_gaussCanonicalResidue_of_affine {w : List Bool} {n q : ℕ}
    (haffine : 2 ^ w.length * q = 3 ^ (List.count true w) * n + wordCorrection w)
    (hn : n < 2 ^ w.length) :
    n = gaussCanonicalResidue w := by
  apply eq_gaussCanonicalResidue_of_modEq _ hn
  apply Nat.modEq_zero_iff_dvd.mpr
  exact ⟨q, haffine.symm⟩

/-- The complete parity word of `n` reconstructs `n` whenever its binary size
fits in the word length. In particular, the case `n=k=0` is included. -/
theorem gaussCanonicalResidue_parityWord {n k : ℕ} (hk : Nat.size n ≤ k) :
    gaussCanonicalResidue (parityWord n k) = n := by
  symm
  apply eq_gaussCanonicalResidue_of_affine (q := acceleratedOrbit n k)
  · rw [parityWord_length, ← cycleOdds_eq_count_true n k,
      ← cycleCorrection_eq_wordCorrection n k]
    exact affine_identity n k
  · exact size_lt_two_pow rfl (by simpa using hk)

/-- The reconstructed residue lies in the binary-size shell of its input. -/
theorem gaussCanonicalResidue_mem_size_shell {n L k : ℕ}
    (hsize : Nat.size n = L) (hL : 1 ≤ L) (hLk : L ≤ k) :
    2 ^ (L - 1) ≤ gaussCanonicalResidue (parityWord n k) ∧
      gaussCanonicalResidue (parityWord n k) < 2 ^ L := by
  have hk : Nat.size n ≤ k := by omega
  rw [gaussCanonicalResidue_parityWord hk]
  exact size_bounds hsize hL

/-- All binary digits at or above the input size vanish after reconstruction. -/
theorem gaussCanonicalResidue_high_bits {n k : ℕ} (hk : Nat.size n ≤ k) :
    ∀ j : ℕ, Nat.size n ≤ j →
      Nat.testBit (gaussCanonicalResidue (parityWord n k)) j = false := by
  rw [gaussCanonicalResidue_parityWord hk]
  intro j hj
  apply Nat.testBit_eq_false_of_lt
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) hj)

/-- Size-shell and high-bit statement specialized to a minimal counterexample. -/
theorem minimalCounterexample_gauss_shell_and_high_bits {n k : ℕ}
    (hn : IsMinimalCounterexample n) (hk : Nat.size n ≤ k) :
    (2 ^ (Nat.size n - 1) ≤ gaussCanonicalResidue (parityWord n k) ∧
      gaussCanonicalResidue (parityWord n k) < 2 ^ Nat.size n) ∧
    ∀ j : ℕ, Nat.size n ≤ j →
      Nat.testBit (gaussCanonicalResidue (parityWord n k)) j = false := by
  have hsize : 1 ≤ Nat.size n := by
    have h := two_le_size_of_three_le hn.1
    omega
  exact ⟨gaussCanonicalResidue_mem_size_shell rfl hsize hk,
    gaussCanonicalResidue_high_bits hk⟩

/-! ## Finite tails and reaching one -/

theorem acceleratedOrbit_succ_apply (n k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedOrbit (acceleratedStep n) k := by
  exact Function.iterate_succ_apply acceleratedStep k n

@[simp] theorem acceleratedOrbit_one (n : ℕ) :
    acceleratedOrbit n 1 = acceleratedStep n := by
  exact acceleratedOrbit_succ n 0

theorem acceleratedOrbit_add (n j k : ℕ) :
    acceleratedOrbit n (j + k) = acceleratedOrbit (acceleratedOrbit n j) k := by
  simpa only [acceleratedOrbit, Nat.add_comm] using
    Function.iterate_add_apply acceleratedStep k j n

theorem acceleratedStep_of_even {n : ℕ} (h : Even n) :
    acceleratedStep n = n / 2 := by
  simp [acceleratedStep, h]

theorem acceleratedStep_of_odd {n : ℕ} (h : Odd n) :
    acceleratedStep n = (3 * n + 1) / 2 := by
  have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
  simp [acceleratedStep, hn]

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

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  simp [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedOrbit_zero_start (k : ℕ) : acceleratedOrbit 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [acceleratedOrbit_succ, ih, acceleratedStep_zero]

@[simp] theorem acceleratedOrbit_two_one : acceleratedOrbit 2 1 = 1 := by
  simp

/-- Reaching one means that some accelerated iterate is exactly one.
In particular, merely dropping below the initial value is not enough. -/
abbrev ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Nonreaching is the negation of the existence of an iterate equal to one. -/
abbrev NeverReachesOne (n : ℕ) : Prop := ¬ ReachesOne n

theorem reachesOne_iff_exists (n : ℕ) :
    ReachesOne n ↔ ∃ k : ℕ, acceleratedOrbit n k = 1 := Iff.rfl

theorem neverReachesOne_iff_forall_orbit_ne_one (n : ℕ) :
    NeverReachesOne n ↔ ∀ k : ℕ, acceleratedOrbit n k ≠ 1 := by
  constructor
  · intro h k hk
    exact h ⟨k, hk⟩
  · intro h hr
    obtain ⟨k, hk⟩ := hr
    exact h k hk

theorem neverReachesOne_zero : NeverReachesOne 0 := by
  rw [neverReachesOne_iff_forall_orbit_ne_one]
  intro k
  rw [acceleratedOrbit_zero_start]
  norm_num

theorem reachesOne_of_orbit_eq_one {n k : ℕ}
    (h : acceleratedOrbit n k = 1) : ReachesOne n := ⟨k, h⟩

/-- If a tail reaches one, then so does the original orbit. -/
theorem reachesOne_of_tail {n k : ℕ}
    (h : ReachesOne (acceleratedOrbit n k)) : ReachesOne n := by
  obtain ⟨j, hj⟩ := h
  exact ⟨k + j, (acceleratedOrbit_add n k j).trans hj⟩

/-- A tail of a nonreaching orbit is nonreaching. -/
theorem neverReachesOne_tail {n : ℕ} (h : NeverReachesOne n) (k : ℕ) :
    NeverReachesOne (acceleratedOrbit n k) := by
  intro htail
  exact h (reachesOne_of_tail htail)

theorem neverReachesOne_of_orbit_eq {n k m : ℕ}
    (h : NeverReachesOne n) (hm : acceleratedOrbit n k = m) :
    NeverReachesOne m := by
  subst m
  exact neverReachesOne_tail h k

theorem reachesOne_one : ReachesOne 1 := ⟨0, acceleratedOrbit_zero 1⟩

theorem reachesOne_two : ReachesOne 2 := ⟨1, acceleratedOrbit_two_one⟩

/-- Reaching one is preserved by one forward accelerated step.  The time-zero
case uses the genuine cycle `1 ↦ 2 ↦ 1`. -/
theorem reachesOne_step {n : ℕ} (h : ReachesOne n) :
    ReachesOne (acceleratedStep n) := by
  obtain ⟨j, hj⟩ := h
  cases j with
  | zero =>
      have hn : n = 1 := by simpa using hj
      subst n
      simpa only [acceleratedStep_one] using reachesOne_two
  | succ j =>
      refine ⟨j, ?_⟩
      rw [← acceleratedOrbit_succ_apply]
      exact hj

/-- Reaching one is preserved by every forward tail. -/
theorem reachesOne_orbit {n : ℕ} (h : ReachesOne n) (k : ℕ) :
    ReachesOne (acceleratedOrbit n k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [acceleratedOrbit_succ]
      exact reachesOne_step ih

/-- Reaching one is invariant under taking any finite tail. -/
theorem reachesOne_tail_iff (n k : ℕ) :
    ReachesOne (acceleratedOrbit n k) ↔ ReachesOne n := by
  constructor
  · exact reachesOne_of_tail
  · intro h
    exact reachesOne_orbit h k

/-- Nonreaching is invariant under taking any finite tail. -/
theorem neverReachesOne_tail_iff (n k : ℕ) :
    NeverReachesOne (acceleratedOrbit n k) ↔ NeverReachesOne n := by
  unfold NeverReachesOne
  exact not_congr (reachesOne_tail_iff n k)

theorem reachesOne_of_orbit_eq_two {n k : ℕ}
    (h : acceleratedOrbit n k = 2) : ReachesOne n := by
  refine ⟨k + 1, ?_⟩
  rw [acceleratedOrbit_succ, h, acceleratedStep_two]

theorem reachesOne_of_orbit_eq_one_or_two {n k : ℕ}
    (h : acceleratedOrbit n k = 1 ∨ acceleratedOrbit n k = 2) : ReachesOne n := by
  cases h with
  | inl h1 => exact reachesOne_of_orbit_eq_one h1
  | inr h2 => exact reachesOne_of_orbit_eq_two h2

/-- A positive orbit value below three is one or two, and hence reaches one. -/
theorem reachesOne_of_orbit_lt_three {n k : ℕ} (hn : 0 < n)
    (h : acceleratedOrbit n k < 3) : ReachesOne n := by
  have hkpos : 0 < acceleratedOrbit n k := acceleratedOrbit_pos hn k
  have hk12 : acceleratedOrbit n k = 1 ∨ acceleratedOrbit n k = 2 := by omega
  exact reachesOne_of_orbit_eq_one_or_two hk12

/-- For an initial value at least three, reaching one supplies a drop at a
strictly positive time. -/
theorem exists_pos_orbit_lt_of_reachesOne {n : ℕ} (hn : 3 ≤ n)
    (h : ReachesOne n) : ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n := by
  obtain ⟨k, hk⟩ := h
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, by omega⟩

/-- Positive-time non-drop rules out reaching one for an initial value at least
three.  The converse is not asserted: a nonreaching orbit may enter another
nontrivial cycle after dropping below its initial value. -/
theorem neverReachesOne_of_forall_le_orbit {n : ℕ} (hn : 3 ≤ n)
    (hnd : ∀ k : ℕ, 1 ≤ k → n ≤ acceleratedOrbit n k) : NeverReachesOne n := by
  intro hr
  obtain ⟨k, hk, hdrop⟩ := exists_pos_orbit_lt_of_reachesOne hn hr
  have hle := hnd k hk
  omega

/-! ## Word-form arithmetic and conditional predicates -/

/-- Affine equation exposed entirely in terms of the chronological word. -/
theorem affine_identity_word (n k : ℕ) :
    2 ^ (parityWord n k).length * acceleratedOrbit n k =
      3 ^ (parityWord n k).count true * n +
        wordCorrection (parityWord n k) := by
  rw [parityWord_length, ← cycleOdds_eq_count_true,
    ← cycleCorrection_eq_wordCorrection]
  exact affine_identity n k

/-- Non-drop at an endpoint gives the untruncated natural correction bound. -/
theorem correction_lower_bound_of_le_orbit {n k : ℕ}
    (hnd : n ≤ acceleratedOrbit n k) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  have hmain : 2 ^ k * n ≤ 3 ^ cycleOdds n k * n + cycleCorrection n k := by
    calc
      2 ^ k * n ≤ 2 ^ k * acceleratedOrbit n k :=
        Nat.mul_le_mul_left _ hnd
      _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := affine_identity n k
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  simpa [Nat.add_comm] using hmain

/-- A word is rebel when its odd count wins against its length. -/
abbrev IsRebelWord (w : List Bool) : Prop :=
  2 ^ w.length ≤ 3 ^ (List.count true w)

/-- Non-rebellion of an orbit word is exactly the strict growth inequality. -/
theorem not_isRebelWord_parityWord_iff {n k : ℕ} :
    ¬ IsRebelWord (parityWord n k) ↔ 3 ^ cycleOdds n k < 2 ^ k := by
  simp only [IsRebelWord, parityWord_length, cycleOdds_eq_count_true, not_le]

/-- The exact Level-21 fixed-shell non-trapping frontier.

This is only a predicate.  No theorem in this component asserts it.
-/
abbrev FiniteSupportNonTrapping : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∃ K1 : ℕ, L ≤ K1 ∧
    ∀ k : ℕ, K1 ≤ k → ∀ w : List Bool, w.length = k →
      IsRebelWord w →
        ¬ (2 ^ (L - 1) ≤ gaussCanonicalResidue w ∧
          gaussCanonicalResidue w < 2 ^ L)

end CollatzContradictionClosure
#print axioms CollatzContradictionClosure.affine_identity
#print axioms CollatzContradictionClosure.gaussCanonicalResidue_parityWord
#print axioms CollatzContradictionClosure.reachesOne_of_orbit_lt_three
#print axioms CollatzContradictionClosure.exists_pos_orbit_lt_of_reachesOne
