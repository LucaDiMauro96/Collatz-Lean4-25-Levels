import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-!
# Direction C: parity words and the signed Gauss canonical residue

This file is self-contained apart from `Mathlib`. A chronological word records
`true` for an odd accelerated input. The Gauss residue is the `ZMod.val` of
`-gcdA * correction`, hence the least nonnegative representative.
-/

namespace CollatzMinimalBridge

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

/-- The conditional minimal-counterexample predicate used by Level 20. -/
def IsMinimalCounterexample (n : ℕ) : Prop :=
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

end CollatzMinimalBridge




/-
Direction A additions, extracted from the accepted Direction A development.
The canonical orbit, affine identity, minimality predicate and size API live in
IntegrationCore.lean; this fragment adds only non-duplicate declarations.
-/

namespace CollatzMinimalBridge

theorem cycleOdds_le (n k : ℕ) : cycleOdds n k ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · simpa [cycleOdds, h] using ih.trans (Nat.le_succ k)
      · simpa [cycleOdds, h] using Nat.succ_le_succ ih

theorem cycleOdds_monotone (n : ℕ) : Monotone (cycleOdds n) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases h : Even (acceleratedOrbit n k) <;> simp [cycleOdds, h]

theorem two_mul_acceleratedStep (n : ℕ) :
    2 * acceleratedStep n = if Even n then n else 3 * n + 1 := by
  by_cases h : Even n
  · simp [acceleratedStep, h, Nat.two_mul_div_two_of_even h]
  · have hOdd : Odd n := Nat.not_even_iff_odd.mp h
    have hn : n % 2 = 1 := Nat.odd_iff.mp hOdd
    have hEven : Even (3 * n + 1) := by
      rw [Nat.even_iff]
      omega
    simp [acceleratedStep, h, Nat.two_mul_div_two_of_even hEven]

/-- Level 19-compatible name for the affine identity. -/
theorem two_pow_mul_orbit_eq_three_pow_mul_add_correction (n k : ℕ) :
    2 ^ k * acceleratedOrbit n k =
      3 ^ cycleOdds n k * n + cycleCorrection n k :=
  affine_identity n k

/-- The odd-step recurrence for the sharp correction cap. -/
theorem correctionCap_odd (S k : ℕ) (hSk : S ≤ k) :
    (3 ^ (S + 1) - 2 ^ (S + 1)) * 2 ^ (k + 1 - (S + 1)) =
      3 * ((3 ^ S - 2 ^ S) * 2 ^ (k - S)) + 2 ^ k := by
  have h23 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
  have hsub : 3 ^ (S + 1) - 2 ^ (S + 1) = 3 * (3 ^ S - 2 ^ S) + 2 ^ S := by
    simp only [pow_succ]
    omega
  have hpow : 2 ^ S * 2 ^ (k - S) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hSk]
  rw [show k + 1 - (S + 1) = k - S by omega, hsub, add_mul, ← mul_assoc, hpow]

/-- The sharp uniform bound on the affine correction. -/
theorem cycleCorrection_le (n k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
      by_cases h : Even (acceleratedOrbit n k)
      · simp only [cycleOdds, cycleCorrection, if_pos h, Nat.add_zero]
        exact ih.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · simp only [cycleOdds, cycleCorrection, if_neg h]
        rw [correctionCap_odd (cycleOdds n k) k hSk]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 ih) (2 ^ k)

/-- Level 19-compatible name for the sharp correction bound. -/
theorem cycleCorrection_bound (n k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) :=
  cycleCorrection_le n k

/-- Natural-subtraction lower bound for an affine no-drop inequality. -/
theorem affine_tsub_mul_le {p q n c : ℕ}
    (h : p * n ≤ q * n + c) : (p - q) * n ≤ c := by
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  simpa [Nat.add_comm] using h

/-- Strict affine descent in additive form.  There is no subtraction and no
hypothesis comparing `p` and `q`. -/
theorem affine_endpoint_lt_iff_add {p q n x c : ℕ} (hp : 0 < p)
    (haff : p * x = q * n + c) : x < n ↔ c + q * n < p * n := by
  constructor
  · intro hx
    have hlt : p * x < p * n := (Nat.mul_lt_mul_left hp).2 hx
    rw [haff] at hlt
    simpa [Nat.add_comm] using hlt
  · intro hc
    apply (Nat.mul_lt_mul_left hp).1
    rw [haff]
    simpa [Nat.add_comm] using hc

/-- Exact additive characterization of accelerated-orbit descent.  In
particular it applies for every `n ≥ 1` and `k ≥ 1`; those hypotheses are not
needed. -/
theorem orbit_lt_iff_correction_add_three_pow_mul_lt (n k : ℕ) :
    acceleratedOrbit n k < n ↔
      cycleCorrection n k + 3 ^ cycleOdds n k * n < 2 ^ k * n := by
  exact affine_endpoint_lt_iff_add (by positivity) (affine_identity n k)

/-- In the nonnegative-gap regime, strict descent is exactly the strict
correction bound. -/
theorem affine_endpoint_lt_iff_tsub {p q n x c : ℕ} (hp : 0 < p)
    (hqp : q ≤ p) (haff : p * x = q * n + c) :
    x < n ↔ c < (p - q) * n := by
  have hsub : (p - q) * n + q * n = p * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hqp]
  constructor
  · intro hx
    have hlt : p * x < p * n := (Nat.mul_lt_mul_left hp).2 hx
    rw [haff] at hlt
    omega
  · intro hc
    apply (Nat.mul_lt_mul_left hp).1
    rw [haff]
    omega

/-- Exact natural-subtraction characterization under the requested strict
power inequality. -/
theorem orbit_lt_iff_correction_lt_of_three_pow_lt (n k : ℕ)
    (hgap : 3 ^ cycleOdds n k < 2 ^ k) :
    acceleratedOrbit n k < n ↔
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n := by
  exact affine_endpoint_lt_iff_tsub (by positivity) hgap.le (affine_identity n k)

/-- The same characterization with a non-strict power hypothesis. -/
theorem orbit_lt_iff_correction_lt (n k : ℕ)
    (hgap : 3 ^ cycleOdds n k ≤ 2 ^ k) :
    acceleratedOrbit n k < n ↔
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n := by
  exact affine_endpoint_lt_iff_tsub (by positivity) hgap (affine_identity n k)

/-- A minimal counterexample has the explicit correction lower bound at every
horizon.  The `k = 0` case is trivial and is included. -/
theorem minimal_counterexample_correction_lower_bound {n k : ℕ}
    (hmin : IsMinimalCounterexample n) :
    (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  by_cases hk : k = 0
  · subst k
    simp
  · apply affine_tsub_mul_le
    calc
      2 ^ k * n ≤ 2 ^ k * acceleratedOrbit n k :=
        Nat.mul_le_mul_left _ (hmin.2.1 k (by omega))
      _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := affine_identity n k

/-- Lower binary-size bound, copied from Level 20. -/
theorem size_eq_lower_bound {n L : ℕ} (hL : 1 ≤ L) (hsize : Nat.size n = L) :
    2 ^ (L - 1) ≤ n := by
  exact Nat.lt_size.mp (by omega)

/-- Combining minimality, the sharp cap, and the size-shell lower bound. -/
theorem minimal_counterexample_shell_gap_le_cap {n k L : ℕ}
    (hmin : IsMinimalCounterexample n) (hsize : Nat.size n = L) (hL : 1 ≤ L) :
    (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1) ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        2 ^ (k - cycleOdds n k) := by
  have hshell : 2 ^ (L - 1) ≤ n := size_eq_lower_bound hL hsize
  have hmul :
      (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1) ≤
        (2 ^ k - 3 ^ cycleOdds n k) * n :=
    Nat.mul_le_mul_left _ hshell
  exact hmul.trans ((minimal_counterexample_correction_lower_bound hmin).trans
    (cycleCorrection_le n k))

/-- Thus every step with cap strictly below the shell-scaled gap is excluded. -/
theorem minimal_counterexample_not_cap_lt_shell_gap {n k L : ℕ}
    (hmin : IsMinimalCounterexample n) (hsize : Nat.size n = L) (hL : 1 ≤ L) :
    ¬ ((3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k) <
        (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1)) := by
  exact not_lt_of_ge (minimal_counterexample_shell_gap_le_cap hmin hsize hL)

/-- The shell exclusion specialized to the counterexample's own binary size. -/
theorem minimal_counterexample_not_cap_lt_own_shell_gap {n k : ℕ}
    (hmin : IsMinimalCounterexample n) :
    ¬ ((3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k) <
        (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (Nat.size n - 1)) := by
  apply minimal_counterexample_not_cap_lt_shell_gap hmin rfl
  have hsize := two_le_size_of_three_le hmin.1
  omega

end CollatzMinimalBridge


/-
Direction B: bounded odd counts and divergence for a no-descent orbit.

Integration prerequisites inside `CollatzMinimalBridge`:
  `acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `cycleOdds_monotone`,
  `affine_identity`, `IsMinimalCounterexample`, and Direction A's
  `orbit_lt_iff_correction_add_three_pow_mul_lt`.
This file is a namespace fragment: concatenate it after Direction A's core.
No open arithmetic assertion (in particular, NonTrapping) is used.
-/

namespace CollatzMinimalBridge

/-- Bounded natural-valued monotone sequences of odd counts stabilize. -/
theorem cycleOdds_eventually_constant_of_bounded {n B : ℕ}
    (hbound : ∀ k, cycleOdds n k ≤ B) :
    ∃ S N : ℕ, ∀ k ≥ N, cycleOdds n k = S := by
  exact converges_of_monotone_of_bounded (cycleOdds_monotone n) hbound

/-- Once the odd count is constant, every later input is even, so the
correction is constant as well. -/
theorem cycleCorrection_eventually_constant_of_bounded {n B : ℕ}
    (hbound : ∀ k, cycleOdds n k ≤ B) :
    ∃ N : ℕ,
      (∀ k ≥ N, cycleOdds n k = cycleOdds n N) ∧
      (∀ k ≥ N, cycleCorrection n k = cycleCorrection n N) := by
  obtain ⟨S, N, hS⟩ := cycleOdds_eventually_constant_of_bounded (n := n) hbound
  have hSN : cycleOdds n N = S := hS N le_rfl
  refine ⟨N, ?_, ?_⟩
  · intro k hk
    exact (hS k hk).trans hSN.symm
  · intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
        have hk' : N ≤ k + 1 := by omega
        have heven : Even (acceleratedOrbit n k) := by
          by_contra hne
          have hrec : cycleOdds n (k + 1) = cycleOdds n k + 1 := by
            simp [cycleOdds, hne]
          have hSk := hS k hk
          have hSk' := hS (k + 1) hk'
          omega
        simpa [cycleCorrection, heven] using ih

/-- The affine numerator is eventually constant when the odd count is bounded. -/
theorem affine_numerator_eventually_constant_of_bounded {n B : ℕ}
    (hbound : ∀ k, cycleOdds n k ≤ B) :
    ∃ A N : ℕ, ∀ k ≥ N,
      3 ^ cycleOdds n k * n + cycleCorrection n k = A := by
  obtain ⟨N, hodds, hcorrection⟩ :=
    cycleCorrection_eventually_constant_of_bounded (n := n) hbound
  refine ⟨3 ^ cycleOdds n N * n + cycleCorrection n N, N, ?_⟩
  intro k hk
  rw [hodds k hk, hcorrection k hk]

/-- The requested bounded-odds descent wrapper.  The bound on `S` is an
explicit interface hypothesis; the strict additive inequality is the actual
arithmetic descent criterion. -/
theorem bounded_odds_forces_descent {n k S_max : ℕ}
    (_hS : cycleOdds n k ≤ S_max)
    (hlt : cycleCorrection n k + 3 ^ cycleOdds n k * n < 2 ^ k * n) :
    acceleratedOrbit n k < n := by
  exact (orbit_lt_iff_correction_add_three_pow_mul_lt n k).2 hlt

/-- A minimal counterexample has no positive-time bounded-odds descent witness. -/
theorem minimal_counterexample_no_bounded_odds_descent {n k S_max : ℕ}
    (hmin : IsMinimalCounterexample n) (hk : 1 ≤ k)
    (hS : cycleOdds n k ≤ S_max)
    (hlt : cycleCorrection n k + 3 ^ cycleOdds n k * n < 2 ^ k * n) :
    False := by
  exact (not_lt_of_ge (hmin.2.1 k hk)) (bounded_odds_forces_descent hS hlt)

/-- Existential form of the preceding obstruction. -/
theorem minimal_counterexample_not_exists_bounded_odds_descent {n S_max : ℕ}
    (hmin : IsMinimalCounterexample n) :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ cycleOdds n k ≤ S_max ∧
      cycleCorrection n k + 3 ^ cycleOdds n k * n < 2 ^ k * n := by
  rintro ⟨k, hk, hS, hlt⟩
  exact minimal_counterexample_no_bounded_odds_descent hmin hk hS hlt

/-- Large-time arithmetic turns a global odd-count bound into an actual
positive-time descent.  The explicit time is positive, lies in the stable
region, and makes `2^k*n` larger than the constant affine numerator. -/
theorem exists_descent_of_bounded_cycleOdds {n B : ℕ} (hn : 1 ≤ n)
    (hbound : ∀ k, cycleOdds n k ≤ B) :
    ∃ k : ℕ, 1 ≤ k ∧ acceleratedOrbit n k < n := by
  obtain ⟨A, N, hA⟩ := affine_numerator_eventually_constant_of_bounded (n := n) hbound
  let k := N + Nat.size A + 1
  have hNk : N ≤ k := by
    dsimp [k]
    omega
  have hk : 1 ≤ k := by
    dsimp [k]
    omega
  have hpow : 2 ^ (Nat.size A) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega)
  have hnmul : 2 ^ k ≤ 2 ^ k * n := by
    simpa using Nat.mul_le_mul_left (2 ^ k) hn
  have hAlt : A < 2 ^ k * n :=
    (Nat.lt_size_self A).trans_le (hpow.trans hnmul)
  refine ⟨k, hk, bounded_odds_forces_descent (S_max := B) (hbound k) ?_⟩
  calc
    cycleCorrection n k + 3 ^ cycleOdds n k * n =
        3 ^ cycleOdds n k * n + cycleCorrection n k := Nat.add_comm _ _
    _ = A := hA k hNk
    _ < 2 ^ k * n := hAlt

/-- A positive no-descent orbit has unbounded odd counts. -/
theorem tendsto_cycleOdds_of_no_descent {n : ℕ} (hn : 1 ≤ n)
    (hno : ∀ k : ℕ, 1 ≤ k → n ≤ acceleratedOrbit n k) :
    Filter.Tendsto (cycleOdds n) Filter.atTop Filter.atTop := by
  apply (cycleOdds_monotone n).tendsto_atTop_atTop
  intro B
  by_contra h
  have hbound : ∀ k, cycleOdds n k ≤ B := by
    intro k
    by_contra hk
    exact h ⟨k, by omega⟩
  obtain ⟨k, hk, hdrop⟩ := exists_descent_of_bounded_cycleOdds hn hbound
  exact (not_lt_of_ge (hno k hk)) hdrop

/-- In particular, the odd count along a hypothetical minimal counterexample
tends to infinity.  This is proved and does not assume NonTrapping. -/
theorem tendsto_cycleOdds_minimalCounterexample {n : ℕ}
    (hmin : IsMinimalCounterexample n) :
    Filter.Tendsto (cycleOdds n) Filter.atTop Filter.atTop := by
  exact tendsto_cycleOdds_of_no_descent ((by decide : 1 ≤ 3).trans hmin.1) hmin.2.1

end CollatzMinimalBridge


/-!
Direction D: realized parity-word finsets and natural-number certificates.

Integration prerequisites in `CollatzMinimalBridge`:
`cycleOdds`, `parityWord`, `parityWord_length`, `cycleOdds_eq_count_true`, and
`gaussCanonicalResidue`. The final module owns the sole `import Mathlib` and
`set_option warningAsError true`; this fragment deliberately has no import.

The Gauss correctness theorem is an explicit hypothesis of the generic bridge.
The adapter should supply C's theorem
`n < 2^k → gaussCanonicalResidue (parityWord n k) = n`.
No `Fin.univ` enumeration or filtering occurs here.
-/

namespace CollatzMinimalBridge

/-- A word is rebel when its odd count wins against its length. -/
def IsRebelWord (w : List Bool) : Prop :=
  2 ^ w.length ≤ 3 ^ (List.count true w)

/-- All words realized by canonical representatives below `2^k`.

This is a semantic finset built from `List.range`; numeric certificates below
use only the much smaller shell ranges, never this whole list. -/
def realizedParityWords (k : ℕ) : Finset (List Bool) :=
  (List.range (2 ^ k)).toFinset.image (fun n => parityWord n k)

/-- Realized rebel words whose signed Gauss representative lies in one shell. -/
noncomputable def gaussRebelWordSet (L k : ℕ) : Finset (List Bool) := by
  classical
  exact (realizedParityWords k).filter (fun w =>
    IsRebelWord w ∧
      2 ^ (L - 1) ≤ gaussCanonicalResidue w ∧
      gaussCanonicalResidue w < 2 ^ L)

/-- Cardinality of the realized-word certificate set. -/
noncomputable def gaussRebelWordCount (L k : ℕ) : ℕ :=
  (gaussRebelWordSet L k).card

/-- Natural shell representatives whose parity words are rebel. -/
def rebelShellResidues (L k : ℕ) : Finset ℕ :=
  (List.range' (2 ^ (L - 1)) (2 ^ (L - 1))).toFinset.filter
    (fun n => 2 ^ k ≤ 3 ^ cycleOdds n k)

/-- The efficient, closed natural-number computation used by all certificates. -/
def gaussRebelWordNatCount (L k : ℕ) : ℕ :=
  (List.range' (2 ^ (L - 1)) (2 ^ (L - 1))).countP
    (fun n => decide (2 ^ k ≤ 3 ^ cycleOdds n k))

@[simp] theorem mem_rebelShellResidues {n L k : ℕ} :
    n ∈ rebelShellResidues L k ↔
      n ∈ List.range' (2 ^ (L - 1)) (2 ^ (L - 1)) ∧
        2 ^ k ≤ 3 ^ cycleOdds n k := by
  simp [rebelShellResidues]

/-- The list counter is definitionally the cardinality of the natural finset. -/
theorem rebelShellResidues_card_eq_natCount (L k : ℕ) :
    (rebelShellResidues L k).card = gaussRebelWordNatCount L k := by
  unfold rebelShellResidues gaussRebelWordNatCount
  exact (List.nodup_range' (s := 2 ^ (L - 1)) (n := 2 ^ (L - 1))).card_eq_countP
    (P := fun n : ℕ => 2 ^ k ≤ 3 ^ cycleOdds n k)

/-- A positive shell has upper endpoint twice its lower endpoint. -/
theorem two_pow_shell_eq {L : ℕ} (hL : 1 ≤ L) :
    2 ^ L = 2 * 2 ^ (L - 1) := by
  calc
    2 ^ L = 2 ^ (L - 1 + 1) := by rw [show L - 1 + 1 = L by omega]
    _ = 2 ^ (L - 1) * 2 := Nat.pow_succ _ _
    _ = 2 * 2 ^ (L - 1) := Nat.mul_comm _ _

/-- Every natural representative in the auxiliary set lies below `2^L`. -/
theorem mem_rebelShellResidues_lt_two_pow {n L k : ℕ} (hL : 1 ≤ L)
    (hn : n ∈ rebelShellResidues L k) : n < 2 ^ L := by
  have hpow := two_pow_shell_eq hL
  have hmem := (mem_rebelShellResidues.mp hn).1
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hmem
  omega

/-- The zero shell is empty; no auxiliary natural-count formula is claimed there. -/
theorem gaussRebelWordSet_zero_left (k : ℕ) : gaussRebelWordSet 0 k = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  rw [gaussRebelWordSet, Finset.mem_filter] at hw
  rcases hw with ⟨_, _, hlo, hhi⟩
  simp only [Nat.zero_sub, pow_zero] at hlo hhi
  omega

/-- Bijection between natural shell representatives and realized rebel words.

The map in the forward direction is `n ↦ parityWord n k`; Gauss correctness
makes `w ↦ gaussCanonicalResidue w` its inverse. -/
theorem gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss
    {L k : ℕ} (hL : 1 ≤ L) (hLk : L ≤ k)
    (hgauss : ∀ n, n < 2 ^ k →
      gaussCanonicalResidue (parityWord n k) = n) :
    (gaussRebelWordSet L k).card = (rebelShellResidues L k).card := by
  classical
  have hpowle : 2 ^ L ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hLk
  symm
  refine Finset.card_bij (fun n _ => parityWord n k) ?_ ?_ ?_
  · intro n hn
    have hdata := mem_rebelShellResidues.mp hn
    have hlo := List.left_le_of_mem_range' hdata.1
    have hupper := mem_rebelShellResidues_lt_two_pow hL hn
    have hnk : n < 2 ^ k := hupper.trans_le hpowle
    rw [gaussRebelWordSet, Finset.mem_filter]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [realizedParityWords, Finset.mem_image]
      exact ⟨n, List.mem_toFinset.mpr (List.mem_range.mpr hnk), rfl⟩
    · rw [IsRebelWord, parityWord_length, ← cycleOdds_eq_count_true]
      exact hdata.2
    · rw [hgauss n hnk]
      exact hlo
    · rw [hgauss n hnk]
      exact hupper
  · intro a ha b hb hab
    have ha2k : a < 2 ^ k :=
      (mem_rebelShellResidues_lt_two_pow hL ha).trans_le hpowle
    have hb2k : b < 2 ^ k :=
      (mem_rebelShellResidues_lt_two_pow hL hb).trans_le hpowle
    have h := congrArg gaussCanonicalResidue hab
    rw [hgauss a ha2k, hgauss b hb2k] at h
    exact h
  · intro w hw
    rw [gaussRebelWordSet, Finset.mem_filter] at hw
    rcases hw with ⟨hwreal, hwrebel, hwlo, hwhi⟩
    rw [realizedParityWords, Finset.mem_image] at hwreal
    obtain ⟨n, hn, rfl⟩ := hwreal
    have hnk : n < 2 ^ k := List.mem_range.mp (List.mem_toFinset.mp hn)
    have hgn := hgauss n hnk
    rw [hgn] at hwlo hwhi
    rw [IsRebelWord, parityWord_length, ← cycleOdds_eq_count_true] at hwrebel
    refine ⟨n, mem_rebelShellResidues.mpr ⟨?_, hwrebel⟩, rfl⟩
    apply List.mem_range'.mpr
    have hpow := two_pow_shell_eq hL
    exact ⟨n - 2 ^ (L - 1), by omega, by omega⟩

/-- Conditional semantic bridge, with the precise Gauss dependency exposed. -/
theorem gaussRebelWordCount_eq_natCount_of_gauss {L k : ℕ}
    (hL : 1 ≤ L) (hLk : L ≤ k)
    (hgauss : ∀ n, n < 2 ^ k →
      gaussCanonicalResidue (parityWord n k) = n) :
    gaussRebelWordCount L k = gaussRebelWordNatCount L k := by
  unfold gaussRebelWordCount
  rw [gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss hL hLk hgauss]
  exact rebelShellResidues_card_eq_natCount L k

/-- Unconditional bridge using C's `gaussCanonicalResidue_parityWord`. -/
theorem gaussRebelWordCount_eq_natCount {L k : ℕ}
    (hL : 1 ≤ L) (hLk : L ≤ k) :
    gaussRebelWordCount L k = gaussRebelWordNatCount L k := by
  apply gaussRebelWordCount_eq_natCount_of_gauss hL hLk
  intro n hn
  exact gaussCanonicalResidue_parityWord (Nat.size_le.mpr hn)

end CollatzMinimalBridge


/-! Ordinary-decide natural certificates; insert after D_GaussWordEquivalence. -/

namespace CollatzMinimalBridge

/-- Exact natural shell counts at depth 1. -/
theorem gaussRebelWordNatCount_1_1 :
    gaussRebelWordNatCount 1 1 = 1 := by decide

/-- Exact natural shell counts at depth 2. -/
theorem gaussRebelWordNatCount_1_2 :
    gaussRebelWordNatCount 1 2 = 0 := by decide
theorem gaussRebelWordNatCount_2_2 :
    gaussRebelWordNatCount 2 2 = 1 := by decide

/-- Exact natural shell counts at depth 3. -/
theorem gaussRebelWordNatCount_1_3 :
    gaussRebelWordNatCount 1 3 = 1 := by decide
theorem gaussRebelWordNatCount_2_3 :
    gaussRebelWordNatCount 2 3 = 1 := by decide
theorem gaussRebelWordNatCount_3_3 :
    gaussRebelWordNatCount 3 3 = 2 := by decide

/-- Exact natural shell counts at depth 4. -/
theorem gaussRebelWordNatCount_1_4 :
    gaussRebelWordNatCount 1 4 = 0 := by decide
theorem gaussRebelWordNatCount_2_4 :
    gaussRebelWordNatCount 2 4 = 0 := by decide
theorem gaussRebelWordNatCount_3_4 :
    gaussRebelWordNatCount 3 4 = 1 := by decide
theorem gaussRebelWordNatCount_4_4 :
    gaussRebelWordNatCount 4 4 = 4 := by decide

/-- Exact natural shell counts at depth 5. -/
theorem gaussRebelWordNatCount_1_5 :
    gaussRebelWordNatCount 1 5 = 0 := by decide
theorem gaussRebelWordNatCount_2_5 :
    gaussRebelWordNatCount 2 5 = 0 := by decide
theorem gaussRebelWordNatCount_3_5 :
    gaussRebelWordNatCount 3 5 = 1 := by decide
theorem gaussRebelWordNatCount_4_5 :
    gaussRebelWordNatCount 4 5 = 2 := by decide
theorem gaussRebelWordNatCount_5_5 :
    gaussRebelWordNatCount 5 5 = 3 := by decide

/-- Exact natural shell counts at depth 6. -/
theorem gaussRebelWordNatCount_1_6 :
    gaussRebelWordNatCount 1 6 = 0 := by decide
theorem gaussRebelWordNatCount_2_6 :
    gaussRebelWordNatCount 2 6 = 0 := by decide
theorem gaussRebelWordNatCount_3_6 :
    gaussRebelWordNatCount 3 6 = 1 := by decide
theorem gaussRebelWordNatCount_4_6 :
    gaussRebelWordNatCount 4 6 = 3 := by decide
theorem gaussRebelWordNatCount_5_6 :
    gaussRebelWordNatCount 5 6 = 5 := by decide
theorem gaussRebelWordNatCount_6_6 :
    gaussRebelWordNatCount 6 6 = 13 := by decide

/-- Exact natural shell counts at depth 7. -/
theorem gaussRebelWordNatCount_1_7 :
    gaussRebelWordNatCount 1 7 = 0 := by decide
theorem gaussRebelWordNatCount_2_7 :
    gaussRebelWordNatCount 2 7 = 0 := by decide
theorem gaussRebelWordNatCount_3_7 :
    gaussRebelWordNatCount 3 7 = 0 := by decide
theorem gaussRebelWordNatCount_4_7 :
    gaussRebelWordNatCount 4 7 = 1 := by decide
theorem gaussRebelWordNatCount_5_7 :
    gaussRebelWordNatCount 5 7 = 2 := by decide
theorem gaussRebelWordNatCount_6_7 :
    gaussRebelWordNatCount 6 7 = 7 := by decide
theorem gaussRebelWordNatCount_7_7 :
    gaussRebelWordNatCount 7 7 = 19 := by decide

/-- Exact natural shell counts at depth 8. -/
theorem gaussRebelWordNatCount_1_8 :
    gaussRebelWordNatCount 1 8 = 0 := by decide
theorem gaussRebelWordNatCount_2_8 :
    gaussRebelWordNatCount 2 8 = 0 := by decide
theorem gaussRebelWordNatCount_3_8 :
    gaussRebelWordNatCount 3 8 = 0 := by decide
theorem gaussRebelWordNatCount_4_8 :
    gaussRebelWordNatCount 4 8 = 0 := by decide
theorem gaussRebelWordNatCount_5_8 :
    gaussRebelWordNatCount 5 8 = 2 := by decide
theorem gaussRebelWordNatCount_6_8 :
    gaussRebelWordNatCount 6 8 = 6 := by decide
theorem gaussRebelWordNatCount_7_8 :
    gaussRebelWordNatCount 7 8 = 9 := by decide
theorem gaussRebelWordNatCount_8_8 :
    gaussRebelWordNatCount 8 8 = 20 := by decide

/-- Exact natural shell counts at depth 9. -/
theorem gaussRebelWordNatCount_1_9 :
    gaussRebelWordNatCount 1 9 = 0 := by decide
theorem gaussRebelWordNatCount_2_9 :
    gaussRebelWordNatCount 2 9 = 0 := by decide
theorem gaussRebelWordNatCount_3_9 :
    gaussRebelWordNatCount 3 9 = 0 := by decide
theorem gaussRebelWordNatCount_4_9 :
    gaussRebelWordNatCount 4 9 = 0 := by decide
theorem gaussRebelWordNatCount_5_9 :
    gaussRebelWordNatCount 5 9 = 2 := by decide
theorem gaussRebelWordNatCount_6_9 :
    gaussRebelWordNatCount 6 9 = 6 := by decide
theorem gaussRebelWordNatCount_7_9 :
    gaussRebelWordNatCount 7 9 = 19 := by decide
theorem gaussRebelWordNatCount_8_9 :
    gaussRebelWordNatCount 8 9 = 34 := by decide
theorem gaussRebelWordNatCount_9_9 :
    gaussRebelWordNatCount 9 9 = 69 := by decide

/-- Exact natural shell counts at depth 10. -/
theorem gaussRebelWordNatCount_1_10 :
    gaussRebelWordNatCount 1 10 = 0 := by decide
theorem gaussRebelWordNatCount_2_10 :
    gaussRebelWordNatCount 2 10 = 0 := by decide
theorem gaussRebelWordNatCount_3_10 :
    gaussRebelWordNatCount 3 10 = 0 := by decide
theorem gaussRebelWordNatCount_4_10 :
    gaussRebelWordNatCount 4 10 = 0 := by decide
theorem gaussRebelWordNatCount_5_10 :
    gaussRebelWordNatCount 5 10 = 2 := by decide
theorem gaussRebelWordNatCount_6_10 :
    gaussRebelWordNatCount 6 10 = 6 := by decide
theorem gaussRebelWordNatCount_7_10 :
    gaussRebelWordNatCount 7 10 = 15 := by decide
theorem gaussRebelWordNatCount_8_10 :
    gaussRebelWordNatCount 8 10 = 22 := by decide
theorem gaussRebelWordNatCount_9_10 :
    gaussRebelWordNatCount 9 10 = 45 := by decide
theorem gaussRebelWordNatCount_10_10 :
    gaussRebelWordNatCount 10 10 = 86 := by decide

/-- Exact natural shell counts at depth 11. -/
theorem gaussRebelWordNatCount_1_11 :
    gaussRebelWordNatCount 1 11 = 0 := by decide
theorem gaussRebelWordNatCount_2_11 :
    gaussRebelWordNatCount 2 11 = 0 := by decide
theorem gaussRebelWordNatCount_3_11 :
    gaussRebelWordNatCount 3 11 = 0 := by decide
theorem gaussRebelWordNatCount_4_11 :
    gaussRebelWordNatCount 4 11 = 0 := by decide
theorem gaussRebelWordNatCount_5_11 :
    gaussRebelWordNatCount 5 11 = 2 := by decide
theorem gaussRebelWordNatCount_6_11 :
    gaussRebelWordNatCount 6 11 = 7 := by decide
theorem gaussRebelWordNatCount_7_11 :
    gaussRebelWordNatCount 7 11 = 20 := by decide
theorem gaussRebelWordNatCount_8_11 :
    gaussRebelWordNatCount 8 11 = 46 := by decide
theorem gaussRebelWordNatCount_9_11 :
    gaussRebelWordNatCount 9 11 = 71 := by decide
theorem gaussRebelWordNatCount_10_11 :
    gaussRebelWordNatCount 10 11 = 139 := by decide
theorem gaussRebelWordNatCount_11_11 :
    gaussRebelWordNatCount 11 11 = 277 := by decide

/-- Exact natural shell counts at depth 12. -/
theorem gaussRebelWordNatCount_1_12 :
    gaussRebelWordNatCount 1 12 = 0 := by decide
theorem gaussRebelWordNatCount_2_12 :
    gaussRebelWordNatCount 2 12 = 0 := by decide
theorem gaussRebelWordNatCount_3_12 :
    gaussRebelWordNatCount 3 12 = 0 := by decide
theorem gaussRebelWordNatCount_4_12 :
    gaussRebelWordNatCount 4 12 = 0 := by decide
theorem gaussRebelWordNatCount_5_12 :
    gaussRebelWordNatCount 5 12 = 2 := by decide
theorem gaussRebelWordNatCount_6_12 :
    gaussRebelWordNatCount 6 12 = 6 := by decide
theorem gaussRebelWordNatCount_7_12 :
    gaussRebelWordNatCount 7 12 = 19 := by decide
theorem gaussRebelWordNatCount_8_12 :
    gaussRebelWordNatCount 8 12 = 32 := by decide
theorem gaussRebelWordNatCount_9_12 :
    gaussRebelWordNatCount 9 12 = 51 := by decide
theorem gaussRebelWordNatCount_10_12 :
    gaussRebelWordNatCount 10 12 = 98 := by decide
theorem gaussRebelWordNatCount_11_12 :
    gaussRebelWordNatCount 11 12 = 199 := by decide
theorem gaussRebelWordNatCount_12_12 :
    gaussRebelWordNatCount 12 12 = 387 := by decide

end CollatzMinimalBridge


/-! Realized-word certificates, transferred from the natural computations. -/

namespace CollatzMinimalBridge

/-- Exact realized-word counts at depth 1. -/
theorem gaussRebelWordCount_1_1 :
    gaussRebelWordCount 1 1 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_1

/-- Exact realized-word counts at depth 2. -/
theorem gaussRebelWordCount_1_2 :
    gaussRebelWordCount 1 2 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_2
theorem gaussRebelWordCount_2_2 :
    gaussRebelWordCount 2 2 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_2

/-- Exact realized-word counts at depth 3. -/
theorem gaussRebelWordCount_1_3 :
    gaussRebelWordCount 1 3 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_3
theorem gaussRebelWordCount_2_3 :
    gaussRebelWordCount 2 3 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_3
theorem gaussRebelWordCount_3_3 :
    gaussRebelWordCount 3 3 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_3

/-- Exact realized-word counts at depth 4. -/
theorem gaussRebelWordCount_1_4 :
    gaussRebelWordCount 1 4 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_4
theorem gaussRebelWordCount_2_4 :
    gaussRebelWordCount 2 4 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_4
theorem gaussRebelWordCount_3_4 :
    gaussRebelWordCount 3 4 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_4
theorem gaussRebelWordCount_4_4 :
    gaussRebelWordCount 4 4 = 4 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_4

/-- Exact realized-word counts at depth 5. -/
theorem gaussRebelWordCount_1_5 :
    gaussRebelWordCount 1 5 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_5
theorem gaussRebelWordCount_2_5 :
    gaussRebelWordCount 2 5 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_5
theorem gaussRebelWordCount_3_5 :
    gaussRebelWordCount 3 5 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_5
theorem gaussRebelWordCount_4_5 :
    gaussRebelWordCount 4 5 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_5
theorem gaussRebelWordCount_5_5 :
    gaussRebelWordCount 5 5 = 3 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_5

/-- Exact realized-word counts at depth 6. -/
theorem gaussRebelWordCount_1_6 :
    gaussRebelWordCount 1 6 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_6
theorem gaussRebelWordCount_2_6 :
    gaussRebelWordCount 2 6 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_6
theorem gaussRebelWordCount_3_6 :
    gaussRebelWordCount 3 6 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_6
theorem gaussRebelWordCount_4_6 :
    gaussRebelWordCount 4 6 = 3 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_6
theorem gaussRebelWordCount_5_6 :
    gaussRebelWordCount 5 6 = 5 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_6
theorem gaussRebelWordCount_6_6 :
    gaussRebelWordCount 6 6 = 13 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_6

/-- Exact realized-word counts at depth 7. -/
theorem gaussRebelWordCount_1_7 :
    gaussRebelWordCount 1 7 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_7
theorem gaussRebelWordCount_2_7 :
    gaussRebelWordCount 2 7 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_7
theorem gaussRebelWordCount_3_7 :
    gaussRebelWordCount 3 7 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_7
theorem gaussRebelWordCount_4_7 :
    gaussRebelWordCount 4 7 = 1 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_7
theorem gaussRebelWordCount_5_7 :
    gaussRebelWordCount 5 7 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_7
theorem gaussRebelWordCount_6_7 :
    gaussRebelWordCount 6 7 = 7 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_7
theorem gaussRebelWordCount_7_7 :
    gaussRebelWordCount 7 7 = 19 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_7

/-- Exact realized-word counts at depth 8. -/
theorem gaussRebelWordCount_1_8 :
    gaussRebelWordCount 1 8 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_8
theorem gaussRebelWordCount_2_8 :
    gaussRebelWordCount 2 8 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_8
theorem gaussRebelWordCount_3_8 :
    gaussRebelWordCount 3 8 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_8
theorem gaussRebelWordCount_4_8 :
    gaussRebelWordCount 4 8 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_8
theorem gaussRebelWordCount_5_8 :
    gaussRebelWordCount 5 8 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_8
theorem gaussRebelWordCount_6_8 :
    gaussRebelWordCount 6 8 = 6 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_8
theorem gaussRebelWordCount_7_8 :
    gaussRebelWordCount 7 8 = 9 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_8
theorem gaussRebelWordCount_8_8 :
    gaussRebelWordCount 8 8 = 20 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_8

/-- Exact realized-word counts at depth 9. -/
theorem gaussRebelWordCount_1_9 :
    gaussRebelWordCount 1 9 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_9
theorem gaussRebelWordCount_2_9 :
    gaussRebelWordCount 2 9 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_9
theorem gaussRebelWordCount_3_9 :
    gaussRebelWordCount 3 9 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_9
theorem gaussRebelWordCount_4_9 :
    gaussRebelWordCount 4 9 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_9
theorem gaussRebelWordCount_5_9 :
    gaussRebelWordCount 5 9 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_9
theorem gaussRebelWordCount_6_9 :
    gaussRebelWordCount 6 9 = 6 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_9
theorem gaussRebelWordCount_7_9 :
    gaussRebelWordCount 7 9 = 19 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_9
theorem gaussRebelWordCount_8_9 :
    gaussRebelWordCount 8 9 = 34 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_9
theorem gaussRebelWordCount_9_9 :
    gaussRebelWordCount 9 9 = 69 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_9_9

/-- Exact realized-word counts at depth 10. -/
theorem gaussRebelWordCount_1_10 :
    gaussRebelWordCount 1 10 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_10
theorem gaussRebelWordCount_2_10 :
    gaussRebelWordCount 2 10 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_10
theorem gaussRebelWordCount_3_10 :
    gaussRebelWordCount 3 10 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_10
theorem gaussRebelWordCount_4_10 :
    gaussRebelWordCount 4 10 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_10
theorem gaussRebelWordCount_5_10 :
    gaussRebelWordCount 5 10 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_10
theorem gaussRebelWordCount_6_10 :
    gaussRebelWordCount 6 10 = 6 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_10
theorem gaussRebelWordCount_7_10 :
    gaussRebelWordCount 7 10 = 15 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_10
theorem gaussRebelWordCount_8_10 :
    gaussRebelWordCount 8 10 = 22 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_10
theorem gaussRebelWordCount_9_10 :
    gaussRebelWordCount 9 10 = 45 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_9_10
theorem gaussRebelWordCount_10_10 :
    gaussRebelWordCount 10 10 = 86 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_10_10

/-- Exact realized-word counts at depth 11. -/
theorem gaussRebelWordCount_1_11 :
    gaussRebelWordCount 1 11 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_11
theorem gaussRebelWordCount_2_11 :
    gaussRebelWordCount 2 11 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_11
theorem gaussRebelWordCount_3_11 :
    gaussRebelWordCount 3 11 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_11
theorem gaussRebelWordCount_4_11 :
    gaussRebelWordCount 4 11 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_11
theorem gaussRebelWordCount_5_11 :
    gaussRebelWordCount 5 11 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_11
theorem gaussRebelWordCount_6_11 :
    gaussRebelWordCount 6 11 = 7 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_11
theorem gaussRebelWordCount_7_11 :
    gaussRebelWordCount 7 11 = 20 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_11
theorem gaussRebelWordCount_8_11 :
    gaussRebelWordCount 8 11 = 46 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_11
theorem gaussRebelWordCount_9_11 :
    gaussRebelWordCount 9 11 = 71 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_9_11
theorem gaussRebelWordCount_10_11 :
    gaussRebelWordCount 10 11 = 139 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_10_11
theorem gaussRebelWordCount_11_11 :
    gaussRebelWordCount 11 11 = 277 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_11_11

/-- Exact realized-word counts at depth 12. -/
theorem gaussRebelWordCount_1_12 :
    gaussRebelWordCount 1 12 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_1_12
theorem gaussRebelWordCount_2_12 :
    gaussRebelWordCount 2 12 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_2_12
theorem gaussRebelWordCount_3_12 :
    gaussRebelWordCount 3 12 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_3_12
theorem gaussRebelWordCount_4_12 :
    gaussRebelWordCount 4 12 = 0 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_4_12
theorem gaussRebelWordCount_5_12 :
    gaussRebelWordCount 5 12 = 2 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_5_12
theorem gaussRebelWordCount_6_12 :
    gaussRebelWordCount 6 12 = 6 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_6_12
theorem gaussRebelWordCount_7_12 :
    gaussRebelWordCount 7 12 = 19 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_7_12
theorem gaussRebelWordCount_8_12 :
    gaussRebelWordCount 8 12 = 32 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_8_12
theorem gaussRebelWordCount_9_12 :
    gaussRebelWordCount 9 12 = 51 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_9_12
theorem gaussRebelWordCount_10_12 :
    gaussRebelWordCount 10 12 = 98 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_10_12
theorem gaussRebelWordCount_11_12 :
    gaussRebelWordCount 11 12 = 199 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_11_12
theorem gaussRebelWordCount_12_12 :
    gaussRebelWordCount 12 12 = 387 := by
  exact (gaussRebelWordCount_eq_natCount (by decide) (by decide)).trans
    gaussRebelWordNatCount_12_12

/-- The zero shell is empty, including at depth zero. -/
theorem gaussRebelWordCount_edge_L0_k0 : gaussRebelWordCount 0 0 = 0 := by
  simp [gaussRebelWordCount, gaussRebelWordSet_zero_left]

/-- At depth zero every realized word is empty, so its residue is below one
and cannot meet the positive lower endpoint of shell one. -/
theorem gaussRebelWordSet_one_zero : gaussRebelWordSet 1 0 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  rw [gaussRebelWordSet, Finset.mem_filter] at hw
  rcases hw with ⟨hwreal, _hwrebel, hlo, _hhi⟩
  rw [realizedParityWords, Finset.mem_image] at hwreal
  obtain ⟨n, _hn, rfl⟩ := hwreal
  simp at hlo

/-- At depth zero the only word is empty and has Gauss residue zero. -/
theorem gaussRebelWordCount_edge_L1_k0 : gaussRebelWordCount 1 0 = 0 := by
  simp [gaussRebelWordCount, gaussRebelWordSet_one_zero]

end CollatzMinimalBridge


/- Integration patch for Direction D: every length-k word is realized.
Place after C and D_GaussWordEquivalence, before the numeric certificates.
No finite-universe enumeration is used in this proof. -/
namespace CollatzMinimalBridge

/-- The parity vector produced by a canonical residue below `2^k`. -/
def parityVectorResidue (k : ℕ) (n : Fin (2 ^ k)) : Fin k → Bool :=
  fun j => parityVector n.val j.val

/-- Gauss reconstruction makes residue parity vectors injective. -/
theorem parityVectorResidue_injective (k : ℕ) :
    Function.Injective (parityVectorResidue k) := by
  intro a b hab
  apply Fin.ext
  have hword : parityWord a.val k = parityWord b.val k := by
    exact congrArg (fun f : Fin k → Bool => List.ofFn f) hab
  have haR : gaussCanonicalResidue (parityWord a.val k) = a.val :=
    gaussCanonicalResidue_parityWord (Nat.size_le.mpr a.isLt)
  have hbR : gaussCanonicalResidue (parityWord b.val k) = b.val :=
    gaussCanonicalResidue_parityWord (Nat.size_le.mpr b.isLt)
  calc
    a.val = gaussCanonicalResidue (parityWord a.val k) := haR.symm
    _ = gaussCanonicalResidue (parityWord b.val k) := congrArg _ hword
    _ = b.val := hbR

/-- Equal finite cardinalities turn that injectivity into surjectivity. -/
theorem parityVectorResidue_surjective (k : ℕ) :
    Function.Surjective (parityVectorResidue k) := by
  have hcard : Fintype.card (Fin (2 ^ k)) = Fintype.card (Fin k → Bool) := by
    simp
  exact ((Fintype.bijective_iff_injective_and_card (parityVectorResidue k)).2
    ⟨parityVectorResidue_injective k, hcard⟩).2

/-- Every Boolean list of length `k` is the parity word of a residue below `2^k`. -/
theorem exists_parityWord_eq_of_length (w : List Bool) {k : ℕ}
    (hw : w.length = k) :
    ∃ n : Fin (2 ^ k), parityWord n.val k = w := by
  let f : Fin k → Bool := fun j => w.get (Fin.cast hw.symm j)
  obtain ⟨n, hn⟩ := parityVectorResidue_surjective k f
  refine ⟨n, ?_⟩
  have hofn : List.ofFn f = w := by
    dsimp [f]
    exact (List.ofFn_congr hw (List.get w)).symm.trans (List.ofFn_get w)
  exact (congrArg (fun g : Fin k → Bool => List.ofFn g) hn).trans hofn

/-- The arbitrary-word inverse of Gauss reconstruction. -/
theorem parityWord_gaussCanonicalResidue (w : List Bool) :
    parityWord (gaussCanonicalResidue w) w.length = w := by
  obtain ⟨n, hn⟩ := exists_parityWord_eq_of_length w rfl
  have hR : gaussCanonicalResidue w = n.val := by
    calc
      gaussCanonicalResidue w =
          gaussCanonicalResidue (parityWord n.val w.length) :=
        congrArg gaussCanonicalResidue hn.symm
      _ = n.val := gaussCanonicalResidue_parityWord (Nat.size_le.mpr n.isLt)
  rw [hR]
  exact hn

/-- D's realized-word finset is exactly the length-`k` Boolean words. -/
@[simp] theorem mem_realizedParityWords_iff {w : List Bool} {k : ℕ} :
    w ∈ realizedParityWords k ↔ w.length = k := by
  constructor
  · intro hw
    rw [realizedParityWords, Finset.mem_image] at hw
    obtain ⟨n, hn, rfl⟩ := hw
    exact parityWord_length n k
  · intro hw
    rw [realizedParityWords, Finset.mem_image]
    refine ⟨gaussCanonicalResidue w, ?_, ?_⟩
    · apply List.mem_toFinset.mpr
      apply List.mem_range.mpr
      simpa [hw] using gaussCanonicalResidue_lt w
    · simpa [hw] using parityWord_gaussCanonicalResidue w

/-- Exact membership in D's counted set: no realized-word restriction remains. -/
@[simp] theorem mem_gaussRebelWordSet_iff {w : List Bool} {L k : ℕ} :
    w ∈ gaussRebelWordSet L k ↔
      w.length = k ∧ IsRebelWord w ∧
        2 ^ (L - 1) ≤ gaussCanonicalResidue w ∧
          gaussCanonicalResidue w < 2 ^ L := by
  simp only [gaussRebelWordSet, Finset.mem_filter, mem_realizedParityWords_iff]

end CollatzMinimalBridge


/-! The exact 30 empty realized-word shell pairs. -/

namespace CollatzMinimalBridge

theorem gaussRebelWordSet_empty_1_2 :
    gaussRebelWordSet 1 2 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_2
theorem gaussRebelWordSet_empty_1_4 :
    gaussRebelWordSet 1 4 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_4
theorem gaussRebelWordSet_empty_2_4 :
    gaussRebelWordSet 2 4 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_2_4
theorem gaussRebelWordSet_empty_1_5 :
    gaussRebelWordSet 1 5 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_5
theorem gaussRebelWordSet_empty_2_5 :
    gaussRebelWordSet 2 5 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_2_5
theorem gaussRebelWordSet_empty_1_6 :
    gaussRebelWordSet 1 6 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_6
theorem gaussRebelWordSet_empty_2_6 :
    gaussRebelWordSet 2 6 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_2_6
theorem gaussRebelWordSet_empty_1_7 :
    gaussRebelWordSet 1 7 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_7
theorem gaussRebelWordSet_empty_2_7 :
    gaussRebelWordSet 2 7 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_2_7
theorem gaussRebelWordSet_empty_3_7 :
    gaussRebelWordSet 3 7 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_3_7
theorem gaussRebelWordSet_empty_1_8 :
    gaussRebelWordSet 1 8 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_8
theorem gaussRebelWordSet_empty_2_8 :
    gaussRebelWordSet 2 8 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_2_8
theorem gaussRebelWordSet_empty_3_8 :
    gaussRebelWordSet 3 8 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_3_8
theorem gaussRebelWordSet_empty_4_8 :
    gaussRebelWordSet 4 8 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_4_8
theorem gaussRebelWordSet_empty_1_9 :
    gaussRebelWordSet 1 9 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_9
theorem gaussRebelWordSet_empty_2_9 :
    gaussRebelWordSet 2 9 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_2_9
theorem gaussRebelWordSet_empty_3_9 :
    gaussRebelWordSet 3 9 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_3_9
theorem gaussRebelWordSet_empty_4_9 :
    gaussRebelWordSet 4 9 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_4_9
theorem gaussRebelWordSet_empty_1_10 :
    gaussRebelWordSet 1 10 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_10
theorem gaussRebelWordSet_empty_2_10 :
    gaussRebelWordSet 2 10 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_2_10
theorem gaussRebelWordSet_empty_3_10 :
    gaussRebelWordSet 3 10 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_3_10
theorem gaussRebelWordSet_empty_4_10 :
    gaussRebelWordSet 4 10 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_4_10
theorem gaussRebelWordSet_empty_1_11 :
    gaussRebelWordSet 1 11 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_11
theorem gaussRebelWordSet_empty_2_11 :
    gaussRebelWordSet 2 11 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_2_11
theorem gaussRebelWordSet_empty_3_11 :
    gaussRebelWordSet 3 11 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_3_11
theorem gaussRebelWordSet_empty_4_11 :
    gaussRebelWordSet 4 11 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_4_11
theorem gaussRebelWordSet_empty_1_12 :
    gaussRebelWordSet 1 12 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_1_12
theorem gaussRebelWordSet_empty_2_12 :
    gaussRebelWordSet 2 12 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_2_12
theorem gaussRebelWordSet_empty_3_12 :
    gaussRebelWordSet 3 12 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_3_12
theorem gaussRebelWordSet_empty_4_12 :
    gaussRebelWordSet 4 12 = ∅ := by
  apply Finset.card_eq_zero.mp
  exact gaussRebelWordCount_4_12
end CollatzMinimalBridge


/- Direction E: finite-support non-trapping and its conditional consequences.

Integration prerequisites already in `CollatzMinimalBridge`:
`parityWord`, `parityWord_length`, `cycleOdds_eq_count_true`,
`gaussCanonicalResidue`, `gaussCanonicalResidue_parityWord`,
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `affine_identity`, and
`IsMinimalCounterexample`.  This scope-balanced fragment adds no imports or
options and is concatenated after those prerequisites.
-/

namespace CollatzMinimalBridge

/-- The exact fixed-shell non-trapping frontier.  This is a hypothesis of the
conditional results below, never a theorem asserted by this component. -/
def FiniteSupportNonTrapping : Prop :=
  ∀ L : ℕ, 2 ≤ L → ∃ K1 : ℕ, L ≤ K1 ∧
    ∀ k : ℕ, K1 ≤ k → ∀ ω : List Bool, ω.length = k →
      IsRebelWord ω →
        ¬ (2 ^ (L - 1) ≤ gaussCanonicalResidue ω ∧
          gaussCanonicalResidue ω < 2 ^ L)

/-- For a parity word, non-rebellion is exactly the strict large-`k`
arithmetic inequality. -/
theorem not_isRebelWord_parityWord_iff {n k : ℕ} :
    ¬ IsRebelWord (parityWord n k) ↔ 3 ^ cycleOdds n k < 2 ^ k := by
  simp only [IsRebelWord, parityWord_length, cycleOdds_eq_count_true, not_le]

/-- NonTrapping gives a uniform cutoff after which every parity word of the
fixed integer `n` is non-rebel.  Only `2 ≤ n` is needed here. -/
theorem eventually_not_isRebelWord_parityWord
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      ¬ IsRebelWord (parityWord n k) := by
  have hsizeTwo : Nat.size 2 = 2 := by decide
  have hmono := Nat.size_le_size hn
  have hL : 2 ≤ Nat.size n := by omega
  obtain ⟨K1, hLK1, hout⟩ := hnontrapping (Nat.size n) hL
  refine ⟨K1, by omega, ?_⟩
  intro k hK1k hrebel
  have hLk : Nat.size n ≤ k := hLK1.trans hK1k
  have hR : gaussCanonicalResidue (parityWord n k) = n :=
    gaussCanonicalResidue_parityWord hLk
  have hlo : 2 ^ (Nat.size n - 1) ≤ n := by
    apply Nat.lt_size.mp
    omega
  have hhi : n < 2 ^ Nat.size n := Nat.lt_size_self n
  exact (hout k hK1k (parityWord n k) (parityWord_length n k) hrebel)
    (by rw [hR]; exact ⟨hlo, hhi⟩)

/-- Orbit arithmetic form of the same eventual conclusion. -/
theorem eventually_nonrebel_growth_of_nonTrapping
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ} (hn : 2 ≤ n) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      3 ^ cycleOdds n k < 2 ^ k := by
  obtain ⟨K, hK, hout⟩ :=
    eventually_not_isRebelWord_parityWord hnontrapping hn
  refine ⟨K, hK, ?_⟩
  intro k hk
  exact not_isRebelWord_parityWord_iff.mp (hout k hk)

/-- Additive form of the correction lower bound.  In the rebel case the
truncated factor is zero, so no rebel hypothesis is needed for this Nat
statement; the strict growth inequality is kept separately in the main API. -/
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

/-- A minimal counterexample has a positive-time cutoff after which every
step is non-rebel and satisfies the correction lower bound. -/
theorem minimalCounterexample_eventually_nonrebel_correction
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, K ≤ k →
      3 ^ cycleOdds n k < 2 ^ k ∧
        (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
  obtain ⟨K, hK, hout⟩ :=
    eventually_nonrebel_growth_of_nonTrapping hnontrapping (n := n) (by have h3 := hn.1; omega : 2 ≤ n)
  refine ⟨K, hK, ?_⟩
  intro k hk
  have hgrowth := hout k hk
  refine ⟨hgrowth, correction_lower_bound_of_le_orbit ?_⟩
  exact hn.2.1 k (by omega)

/-- Under NonTrapping, a minimal counterexample has only finitely many rebel
steps.  The bound is the cutoff supplied by its own binary size shell. -/
theorem minimalCounterexample_rebelSteps_finite
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    {k : ℕ | IsRebelWord (parityWord n k)}.Finite := by
  obtain ⟨K, _hK, hout⟩ :=
    eventually_not_isRebelWord_parityWord hnontrapping (n := n) (by have h3 := hn.1; omega : 2 ≤ n)
  apply (Set.finite_le_nat K).subset
  intro k hk
  by_cases hle : k ≤ K
  · exact hle
  · exact (hout k (by omega) hk).elim

/-- In particular, the rebel steps cannot be infinite. -/
theorem minimalCounterexample_rebelSteps_not_infinite
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    ¬ {k : ℕ | IsRebelWord (parityWord n k)}.Infinite := by
  intro hinfinite
  exact hinfinite (minimalCounterexample_rebelSteps_finite hnontrapping hn)

/-- Stronger than infinitude of bare non-rebel steps: there are infinitely
many positive times carrying both the strict growth inequality and the
correction lower bound. -/
theorem minimalCounterexample_correctedNonrebelSteps_infinite
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    {k : ℕ | 1 ≤ k ∧
      3 ^ cycleOdds n k < 2 ^ k ∧
        (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k}.Infinite := by
  obtain ⟨K, hK, hout⟩ :=
    minimalCounterexample_eventually_nonrebel_correction hnontrapping hn
  apply Set.infinite_of_forall_exists_gt
  intro a
  have hKa : K ≤ max K (a + 1) := le_max_left _ _
  have hk := hout (max K (a + 1)) hKa
  refine ⟨max K (a + 1), ⟨hK.trans hKa, hk.1, hk.2⟩, ?_⟩
  exact (Nat.lt_succ_self a).trans_le (le_max_right _ _)

/-- Bare non-rebel parity words are infinite as well. -/
theorem minimalCounterexample_nonrebelSteps_infinite
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    {k : ℕ | ¬ IsRebelWord (parityWord n k)}.Infinite := by
  apply Set.Infinite.mono
      (s := {k : ℕ | 1 ≤ k ∧
        3 ^ cycleOdds n k < 2 ^ k ∧
          (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k})
      (fun k hk => not_isRebelWord_parityWord_iff.mpr hk.2.1)
  exact minimalCounterexample_correctedNonrebelSteps_infinite hnontrapping hn

end CollatzMinimalBridge


/- Exact-source audit generated by work/make_axiom_audit.py. -/
#print axioms CollatzMinimalBridge.acceleratedStep
#print axioms CollatzMinimalBridge.acceleratedOrbit
#print axioms CollatzMinimalBridge.parityBit
#print axioms CollatzMinimalBridge.parityVector
#print axioms CollatzMinimalBridge.parityWord
#print axioms CollatzMinimalBridge.cycleOdds
#print axioms CollatzMinimalBridge.cycleCorrection
#print axioms CollatzMinimalBridge.acceleratedOrbit_zero
#print axioms CollatzMinimalBridge.cycleOdds_zero
#print axioms CollatzMinimalBridge.cycleCorrection_zero
#print axioms CollatzMinimalBridge.parityWord_zero
#print axioms CollatzMinimalBridge.parityWord_length
#print axioms CollatzMinimalBridge.acceleratedOrbit_succ
#print axioms CollatzMinimalBridge.parityWord_succ
#print axioms CollatzMinimalBridge.parityBit_of_odd
#print axioms CollatzMinimalBridge.parityBit_of_even
#print axioms CollatzMinimalBridge.cycleOdds_eq_count_true
#print axioms CollatzMinimalBridge.wordNext
#print axioms CollatzMinimalBridge.wordData
#print axioms CollatzMinimalBridge.wordOdds
#print axioms CollatzMinimalBridge.wordCorrection
#print axioms CollatzMinimalBridge.wordData_nil
#print axioms CollatzMinimalBridge.wordOdds_nil
#print axioms CollatzMinimalBridge.wordCorrection_nil
#print axioms CollatzMinimalBridge.wordData_snoc
#print axioms CollatzMinimalBridge.foldl_wordNext_fst
#print axioms CollatzMinimalBridge.wordData_time
#print axioms CollatzMinimalBridge.wordOdds_snoc
#print axioms CollatzMinimalBridge.wordCorrection_snoc
#print axioms CollatzMinimalBridge.cycleCorrection_eq_wordCorrection
#print axioms CollatzMinimalBridge.two_mul_acceleratedStep_of_even
#print axioms CollatzMinimalBridge.two_mul_acceleratedStep_of_odd
#print axioms CollatzMinimalBridge.affine_identity
#print axioms CollatzMinimalBridge.IsMinimalCounterexample
#print axioms CollatzMinimalBridge.two_le_size_of_three_le
#print axioms CollatzMinimalBridge.size_bounds
#print axioms CollatzMinimalBridge.size_lt_two_pow
#print axioms CollatzMinimalBridge.gaussClass
#print axioms CollatzMinimalBridge.gaussCanonicalResidue
#print axioms CollatzMinimalBridge.three_pow_coprime_two_pow
#print axioms CollatzMinimalBridge.three_pow_mul_gcdA
#print axioms CollatzMinimalBridge.gaussCanonicalResidue_lt
#print axioms CollatzMinimalBridge.gaussCanonicalResidue_eq_emod
#print axioms CollatzMinimalBridge.gaussCanonicalResidue_modEq
#print axioms CollatzMinimalBridge.gaussCanonicalResidue_nil
#print axioms CollatzMinimalBridge.eq_gaussCanonicalResidue_of_modEq
#print axioms CollatzMinimalBridge.eq_gaussCanonicalResidue_of_affine
#print axioms CollatzMinimalBridge.gaussCanonicalResidue_parityWord
#print axioms CollatzMinimalBridge.gaussCanonicalResidue_mem_size_shell
#print axioms CollatzMinimalBridge.gaussCanonicalResidue_high_bits
#print axioms CollatzMinimalBridge.minimalCounterexample_gauss_shell_and_high_bits
#print axioms CollatzMinimalBridge.cycleOdds_le
#print axioms CollatzMinimalBridge.cycleOdds_monotone
#print axioms CollatzMinimalBridge.two_mul_acceleratedStep
#print axioms CollatzMinimalBridge.two_pow_mul_orbit_eq_three_pow_mul_add_correction
#print axioms CollatzMinimalBridge.correctionCap_odd
#print axioms CollatzMinimalBridge.cycleCorrection_le
#print axioms CollatzMinimalBridge.cycleCorrection_bound
#print axioms CollatzMinimalBridge.affine_tsub_mul_le
#print axioms CollatzMinimalBridge.affine_endpoint_lt_iff_add
#print axioms CollatzMinimalBridge.orbit_lt_iff_correction_add_three_pow_mul_lt
#print axioms CollatzMinimalBridge.affine_endpoint_lt_iff_tsub
#print axioms CollatzMinimalBridge.orbit_lt_iff_correction_lt_of_three_pow_lt
#print axioms CollatzMinimalBridge.orbit_lt_iff_correction_lt
#print axioms CollatzMinimalBridge.minimal_counterexample_correction_lower_bound
#print axioms CollatzMinimalBridge.size_eq_lower_bound
#print axioms CollatzMinimalBridge.minimal_counterexample_shell_gap_le_cap
#print axioms CollatzMinimalBridge.minimal_counterexample_not_cap_lt_shell_gap
#print axioms CollatzMinimalBridge.minimal_counterexample_not_cap_lt_own_shell_gap
#print axioms CollatzMinimalBridge.cycleOdds_eventually_constant_of_bounded
#print axioms CollatzMinimalBridge.cycleCorrection_eventually_constant_of_bounded
#print axioms CollatzMinimalBridge.affine_numerator_eventually_constant_of_bounded
#print axioms CollatzMinimalBridge.bounded_odds_forces_descent
#print axioms CollatzMinimalBridge.minimal_counterexample_no_bounded_odds_descent
#print axioms CollatzMinimalBridge.minimal_counterexample_not_exists_bounded_odds_descent
#print axioms CollatzMinimalBridge.exists_descent_of_bounded_cycleOdds
#print axioms CollatzMinimalBridge.tendsto_cycleOdds_of_no_descent
#print axioms CollatzMinimalBridge.tendsto_cycleOdds_minimalCounterexample
#print axioms CollatzMinimalBridge.IsRebelWord
#print axioms CollatzMinimalBridge.realizedParityWords
#print axioms CollatzMinimalBridge.gaussRebelWordSet
#print axioms CollatzMinimalBridge.gaussRebelWordCount
#print axioms CollatzMinimalBridge.rebelShellResidues
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount
#print axioms CollatzMinimalBridge.mem_rebelShellResidues
#print axioms CollatzMinimalBridge.rebelShellResidues_card_eq_natCount
#print axioms CollatzMinimalBridge.two_pow_shell_eq
#print axioms CollatzMinimalBridge.mem_rebelShellResidues_lt_two_pow
#print axioms CollatzMinimalBridge.gaussRebelWordSet_zero_left
#print axioms CollatzMinimalBridge.gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss
#print axioms CollatzMinimalBridge.gaussRebelWordCount_eq_natCount_of_gauss
#print axioms CollatzMinimalBridge.gaussRebelWordCount_eq_natCount
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_1
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_2
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_2
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_3
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_3
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_3
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_4
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_4
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_4
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_4_4
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_5
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_5
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_5
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_4_5
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_5_5
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_6
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_6
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_6
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_4_6
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_5_6
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_6_6
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_7
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_7
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_7
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_4_7
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_5_7
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_6_7
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_7_7
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_8
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_8
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_8
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_4_8
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_5_8
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_6_8
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_7_8
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_8_8
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_9
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_9
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_9
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_4_9
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_5_9
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_6_9
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_7_9
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_8_9
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_9_9
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_4_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_5_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_6_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_7_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_8_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_9_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_10_10
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_4_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_5_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_6_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_7_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_8_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_9_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_10_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_11_11
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_1_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_2_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_3_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_4_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_5_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_6_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_7_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_8_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_9_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_10_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_11_12
#print axioms CollatzMinimalBridge.gaussRebelWordNatCount_12_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_1
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_2
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_2
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_3
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_3
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_3
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_4
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_4
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_4
#print axioms CollatzMinimalBridge.gaussRebelWordCount_4_4
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_5
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_5
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_5
#print axioms CollatzMinimalBridge.gaussRebelWordCount_4_5
#print axioms CollatzMinimalBridge.gaussRebelWordCount_5_5
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_6
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_6
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_6
#print axioms CollatzMinimalBridge.gaussRebelWordCount_4_6
#print axioms CollatzMinimalBridge.gaussRebelWordCount_5_6
#print axioms CollatzMinimalBridge.gaussRebelWordCount_6_6
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_7
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_7
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_7
#print axioms CollatzMinimalBridge.gaussRebelWordCount_4_7
#print axioms CollatzMinimalBridge.gaussRebelWordCount_5_7
#print axioms CollatzMinimalBridge.gaussRebelWordCount_6_7
#print axioms CollatzMinimalBridge.gaussRebelWordCount_7_7
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_8
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_8
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_8
#print axioms CollatzMinimalBridge.gaussRebelWordCount_4_8
#print axioms CollatzMinimalBridge.gaussRebelWordCount_5_8
#print axioms CollatzMinimalBridge.gaussRebelWordCount_6_8
#print axioms CollatzMinimalBridge.gaussRebelWordCount_7_8
#print axioms CollatzMinimalBridge.gaussRebelWordCount_8_8
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_9
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_9
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_9
#print axioms CollatzMinimalBridge.gaussRebelWordCount_4_9
#print axioms CollatzMinimalBridge.gaussRebelWordCount_5_9
#print axioms CollatzMinimalBridge.gaussRebelWordCount_6_9
#print axioms CollatzMinimalBridge.gaussRebelWordCount_7_9
#print axioms CollatzMinimalBridge.gaussRebelWordCount_8_9
#print axioms CollatzMinimalBridge.gaussRebelWordCount_9_9
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_4_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_5_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_6_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_7_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_8_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_9_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_10_10
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_4_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_5_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_6_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_7_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_8_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_9_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_10_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_11_11
#print axioms CollatzMinimalBridge.gaussRebelWordCount_1_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_2_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_3_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_4_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_5_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_6_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_7_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_8_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_9_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_10_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_11_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_12_12
#print axioms CollatzMinimalBridge.gaussRebelWordCount_edge_L0_k0
#print axioms CollatzMinimalBridge.gaussRebelWordSet_one_zero
#print axioms CollatzMinimalBridge.gaussRebelWordCount_edge_L1_k0
#print axioms CollatzMinimalBridge.parityVectorResidue
#print axioms CollatzMinimalBridge.parityVectorResidue_injective
#print axioms CollatzMinimalBridge.parityVectorResidue_surjective
#print axioms CollatzMinimalBridge.exists_parityWord_eq_of_length
#print axioms CollatzMinimalBridge.parityWord_gaussCanonicalResidue
#print axioms CollatzMinimalBridge.mem_realizedParityWords_iff
#print axioms CollatzMinimalBridge.mem_gaussRebelWordSet_iff
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_2
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_4
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_2_4
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_5
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_2_5
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_6
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_2_6
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_7
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_2_7
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_3_7
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_8
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_2_8
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_3_8
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_4_8
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_9
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_2_9
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_3_9
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_4_9
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_10
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_2_10
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_3_10
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_4_10
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_11
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_2_11
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_3_11
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_4_11
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_1_12
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_2_12
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_3_12
#print axioms CollatzMinimalBridge.gaussRebelWordSet_empty_4_12
#print axioms CollatzMinimalBridge.FiniteSupportNonTrapping
#print axioms CollatzMinimalBridge.not_isRebelWord_parityWord_iff
#print axioms CollatzMinimalBridge.eventually_not_isRebelWord_parityWord
#print axioms CollatzMinimalBridge.eventually_nonrebel_growth_of_nonTrapping
#print axioms CollatzMinimalBridge.correction_lower_bound_of_le_orbit
#print axioms CollatzMinimalBridge.minimalCounterexample_eventually_nonrebel_correction
#print axioms CollatzMinimalBridge.minimalCounterexample_rebelSteps_finite
#print axioms CollatzMinimalBridge.minimalCounterexample_rebelSteps_not_infinite
#print axioms CollatzMinimalBridge.minimalCounterexample_correctedNonrebelSteps_infinite
#print axioms CollatzMinimalBridge.minimalCounterexample_nonrebelSteps_infinite
