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

namespace CollatzGaussClosure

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

end CollatzGaussClosure




/-
Direction A additions, extracted from the accepted Direction A development.
The canonical orbit, affine identity, minimality predicate and size API live in
IntegrationCore.lean; this fragment adds only non-duplicate declarations.
-/

namespace CollatzGaussClosure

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

end CollatzGaussClosure


/-
Direction B: bounded odd counts and divergence for a no-descent orbit.

Integration prerequisites inside `CollatzGaussClosure`:
  `acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `cycleOdds_monotone`,
  `affine_identity`, `IsMinimalCounterexample`, and Direction A's
  `orbit_lt_iff_correction_add_three_pow_mul_lt`.
This file is a namespace fragment: concatenate it after Direction A's core.
No open arithmetic assertion (in particular, NonTrapping) is used.
-/

namespace CollatzGaussClosure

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

end CollatzGaussClosure


/-!
Direction D: realized parity-word finsets and natural-number certificates.

Integration prerequisites in `CollatzGaussClosure`:
`cycleOdds`, `parityWord`, `parityWord_length`, `cycleOdds_eq_count_true`, and
`gaussCanonicalResidue`. The final module owns the sole `import Mathlib` and
`set_option warningAsError true`; this fragment deliberately has no import.

The Gauss correctness theorem is an explicit hypothesis of the generic bridge.
The adapter should supply C's theorem
`n < 2^k → gaussCanonicalResidue (parityWord n k) = n`.
No `Fin.univ` enumeration or filtering occurs here.
-/

namespace CollatzGaussClosure

/-- A word is rebel when its odd count wins against its length. -/
abbrev IsRebelWord (w : List Bool) : Prop :=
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

end CollatzGaussClosure


/-! Ordinary-decide natural certificates; insert after D_GaussWordEquivalence. -/

namespace CollatzGaussClosure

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

end CollatzGaussClosure


/-! Realized-word certificates, transferred from the natural computations. -/

namespace CollatzGaussClosure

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

end CollatzGaussClosure


/- Integration patch for Direction D: every length-k word is realized.
Place after C and D_GaussWordEquivalence, before the numeric certificates.
No finite-universe enumeration is used in this proof. -/
namespace CollatzGaussClosure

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

end CollatzGaussClosure


/-! The exact 30 empty realized-word shell pairs. -/

namespace CollatzGaussClosure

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
end CollatzGaussClosure


/- Direction E: finite-support non-trapping and its conditional consequences.

Integration prerequisites already in `CollatzGaussClosure`:
`parityWord`, `parityWord_length`, `cycleOdds_eq_count_true`,
`gaussCanonicalResidue`, `gaussCanonicalResidue_parityWord`,
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `affine_identity`, and
`IsMinimalCounterexample`.  This scope-balanced fragment adds no imports or
options and is concatenated after those prerequisites.
-/

namespace CollatzGaussClosure

/-- The exact fixed-shell non-trapping frontier.  This is a hypothesis of the
conditional results below, never a theorem asserted by this component. -/
abbrev FiniteSupportNonTrapping : Prop :=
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

end CollatzGaussClosure


namespace CollatzGaussClosure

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

end CollatzGaussClosure




namespace CollatzGaussClosure

abbrev ReachesOne (n : ℕ) : Prop := ∃ k : ℕ, acceleratedOrbit n k = 1

/-- Nonreaching is the negation of the existence of an iterate equal to one. -/
abbrev NeverReachesOne (n : ℕ) : Prop := ¬ ReachesOne n

/-- Linear-time bounded search: the orbit is traversed only once. -/
def reachesOneFuel (n : ℕ) : ℕ → Bool
  | 0 => n == 1
  | fuel + 1 => n == 1 || reachesOneFuel (acceleratedStep n) fuel

theorem reachesOne_of_reachesOneFuel {n fuel : ℕ}
    (h : reachesOneFuel n fuel = true) : ReachesOne n := by
  induction fuel generalizing n with
  | zero =>
      simp only [reachesOneFuel, beq_iff_eq] at h
      subst n
      exact ⟨0, rfl⟩
  | succ fuel ih =>
      simp only [reachesOneFuel, Bool.or_eq_true, beq_iff_eq] at h
      cases h with
      | inl hn =>
          subst n
          exact ⟨0, rfl⟩
      | inr htail =>
          obtain ⟨k, hk⟩ := ih (n := acceleratedStep n) htail
          exact ⟨k + 1, (Function.iterate_succ_apply acceleratedStep k n).trans hk⟩

/-- Kernel certificate for the 256-value chunk starting at 1. -/
theorem reachesOneFuel_all_1_256 :
    (List.range' 1 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 257. -/
theorem reachesOneFuel_all_257_256 :
    (List.range' 257 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 513. -/
theorem reachesOneFuel_all_513_256 :
    (List.range' 513 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 769. -/
theorem reachesOneFuel_all_769_256 :
    (List.range' 769 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 1025. -/
theorem reachesOneFuel_all_1025_256 :
    (List.range' 1025 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 1281. -/
theorem reachesOneFuel_all_1281_256 :
    (List.range' 1281 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 1537. -/
theorem reachesOneFuel_all_1537_256 :
    (List.range' 1537 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 1793. -/
theorem reachesOneFuel_all_1793_256 :
    (List.range' 1793 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 2049. -/
theorem reachesOneFuel_all_2049_256 :
    (List.range' 2049 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 2305. -/
theorem reachesOneFuel_all_2305_256 :
    (List.range' 2305 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 2561. -/
theorem reachesOneFuel_all_2561_256 :
    (List.range' 2561 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 2817. -/
theorem reachesOneFuel_all_2817_256 :
    (List.range' 2817 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 3073. -/
theorem reachesOneFuel_all_3073_256 :
    (List.range' 3073 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 3329. -/
theorem reachesOneFuel_all_3329_256 :
    (List.range' 3329 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 3585. -/
theorem reachesOneFuel_all_3585_256 :
    (List.range' 3585 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Kernel certificate for the 256-value chunk starting at 3841. -/
theorem reachesOneFuel_all_3841_256 :
    (List.range' 3841 256).all (fun n => reachesOneFuel n 150) = true := by
  decide

/-- Membership soundness for any 256-value chunk. -/
theorem reachesOne_of_mem_fuel_chunk {start n : ℕ}
    (hcert : (List.range' start 256).all (fun n => reachesOneFuel n 150) = true)
    (hn : n ∈ List.range' start 256) : ReachesOne n := by
  rw [List.all_eq_true] at hcert
  exact reachesOne_of_reachesOneFuel (hcert n hn)

/-- Every positive integer through 4096 reaches one, by sixteen separate
ordinary-decide kernel certificates. -/
theorem reachesOne_of_pos_of_le_4096 {n : ℕ} (hn : 1 ≤ n) (hmax : n ≤ 4096) :
    ReachesOne n := by
  by_cases h256 : n ≤ 256
  · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1_256
      (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  · by_cases h512 : n ≤ 512
    · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_257_256
        (List.mem_range'.mpr ⟨n - 257, by omega, by omega⟩)
    · by_cases h768 : n ≤ 768
      · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_513_256
          (List.mem_range'.mpr ⟨n - 513, by omega, by omega⟩)
      · by_cases h1024 : n ≤ 1024
        · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_769_256
            (List.mem_range'.mpr ⟨n - 769, by omega, by omega⟩)
        · by_cases h1280 : n ≤ 1280
          · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1025_256
              (List.mem_range'.mpr ⟨n - 1025, by omega, by omega⟩)
          · by_cases h1536 : n ≤ 1536
            · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1281_256
                (List.mem_range'.mpr ⟨n - 1281, by omega, by omega⟩)
            · by_cases h1792 : n ≤ 1792
              · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1537_256
                  (List.mem_range'.mpr ⟨n - 1537, by omega, by omega⟩)
              · by_cases h2048 : n ≤ 2048
                · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_1793_256
                    (List.mem_range'.mpr ⟨n - 1793, by omega, by omega⟩)
                · by_cases h2304 : n ≤ 2304
                  · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_2049_256
                      (List.mem_range'.mpr ⟨n - 2049, by omega, by omega⟩)
                  · by_cases h2560 : n ≤ 2560
                    · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_2305_256
                        (List.mem_range'.mpr ⟨n - 2305, by omega, by omega⟩)
                    · by_cases h2816 : n ≤ 2816
                      · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_2561_256
                          (List.mem_range'.mpr ⟨n - 2561, by omega, by omega⟩)
                      · by_cases h3072 : n ≤ 3072
                        · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_2817_256
                            (List.mem_range'.mpr ⟨n - 2817, by omega, by omega⟩)
                        · by_cases h3328 : n ≤ 3328
                          · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_3073_256
                              (List.mem_range'.mpr ⟨n - 3073, by omega, by omega⟩)
                          · by_cases h3584 : n ≤ 3584
                            · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_3329_256
                                (List.mem_range'.mpr ⟨n - 3329, by omega, by omega⟩)
                            · by_cases h3840 : n ≤ 3840
                              · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_3585_256
                                  (List.mem_range'.mpr ⟨n - 3585, by omega, by omega⟩)
                              · exact reachesOne_of_mem_fuel_chunk reachesOneFuel_all_3841_256
                                  (List.mem_range'.mpr ⟨n - 3841, by omega, by omega⟩)


end CollatzGaussClosure


namespace CollatzGaussClosure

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

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- A hypothetical minimal counterexample lies above the certified range. -/
theorem minimalCounterexample_4097_le {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 4097 ≤ n := by
  by_contra hnot
  have hmax : n ≤ 4096 := by omega
  have hn : 1 ≤ n := by omega
  obtain ⟨k, hk⟩ := reachesOne_of_pos_of_le_4096 hn hmax
  by_cases hk0 : k = 0
  · subst k
    simp only [acceleratedOrbit_zero] at hk
    have hthree := hmin.1
    omega
  · have hkpos : 1 ≤ k := by omega
    have hdrop : acceleratedOrbit n k < n := by
      have hthree := hmin.1
      omega
    exact (not_lt_of_ge (hmin.2.1 k hkpos)) hdrop

/-- Consequently its binary size is at least thirteen. -/
theorem minimalCounterexample_thirteen_le_size {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 13 ≤ Nat.size n := by
  have hmono := Nat.size_le_size (show 4096 ≤ n by
    have hlarge := minimalCounterexample_4097_le hmin
    omega)
  have hsize : Nat.size 4096 = 13 := by decide
  omega

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- From some cutoff at least as large as the binary size, every chronological
parity word is rebel. -/
abbrev DefinitiveRebelBranch (n : ℕ) : Prop :=
  ∃ K0 : ℕ, Nat.size n ≤ K0 ∧
    ∀ k : ℕ, K0 ≤ k → IsRebelWord (parityWord n k)

/-- Arbitrarily late times have strict non-rebel growth together with the
minimal-counterexample correction lower bound. -/
abbrev CompensatedOscillatingBranch (n : ℕ) : Prop :=
  ∀ K0 : ℕ, ∃ k : ℕ, K0 ≤ k ∧
    3 ^ cycleOdds n k < 2 ^ k ∧
      (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k

/-- Every minimal counterexample lies in at least one of the two specified
branches.  No non-trapping or non-compensation premise is used. -/
theorem minimal_counterexample_dichotomy {n : ℕ}
    (hmin : IsMinimalCounterexample n) :
    DefinitiveRebelBranch n ∨ CompensatedOscillatingBranch n := by
  classical
  by_cases hdefinitive : DefinitiveRebelBranch n
  · exact Or.inl hdefinitive
  · right
    intro K0
    have hnot : ¬ ∀ k : ℕ, max K0 (Nat.size n) ≤ k →
        IsRebelWord (parityWord n k) := by
      intro hall
      apply hdefinitive
      exact ⟨max K0 (Nat.size n), le_max_right _ _, hall⟩
    obtain ⟨k, hk⟩ := not_forall.mp hnot
    have hkbound : max K0 (Nat.size n) ≤ k := (Classical.not_imp.mp hk).1
    have hnrebel : ¬ IsRebelWord (parityWord n k) := (Classical.not_imp.mp hk).2
    have hgrowth : 3 ^ cycleOdds n k < 2 ^ k := by
      simpa only [IsRebelWord, parityWord_length, cycleOdds_eq_count_true,
        not_le] using hnrebel
    exact ⟨k, (le_max_left K0 (Nat.size n)).trans hkbound, hgrowth,
      minimal_counterexample_correction_lower_bound hmin⟩

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Non-trapping in the binary-size shell contradicts a definitive rebel branch.

At `k = max K0 K1`, the branch supplies a rebel word.  Gauss reconstruction is
valid because `Nat.size n ≤ K1 ≤ k`, and puts its residue in precisely the shell
that non-trapping excludes. -/
theorem no_definitive_rebel_branch_of_nonTrapping
    (hnontrapping : FiniteSupportNonTrapping) {n : ℕ}
    (hn : IsMinimalCounterexample n) :
    ¬ DefinitiveRebelBranch n := by
  intro hdefinitive
  obtain ⟨K0, _, hrebel⟩ := hdefinitive
  have hsize : 2 ≤ Nat.size n := two_le_size_of_three_le hn.1
  obtain ⟨K1, hsizeK1, hout⟩ := hnontrapping (Nat.size n) hsize
  let k := max K0 K1
  have hK0k : K0 ≤ k := le_max_left _ _
  have hK1k : K1 ≤ k := le_max_right _ _
  have hsizek : Nat.size n ≤ k := hsizeK1.trans hK1k
  exact (hout k hK1k (parityWord n k) (parityWord_length n k) (hrebel k hK0k))
    (gaussCanonicalResidue_mem_size_shell (n := n) (L := Nat.size n) (k := k)
      rfl (by omega) hsizek)


end CollatzGaussClosure


/-!
# Conditional contradiction closure

This fragment is intended to follow the canonical orbit semantics and the
Level-22 dichotomy/non-trapping components in the same sole-`Mathlib` module.
It asserts neither `FiniteSupportNonTrapping` nor `OscillatingNonCompensation`.
Both occur explicitly as arguments of the two final theorems.
-/

namespace CollatzGaussClosure

/-- A nonreaching integer in the nontrivial range. -/
abbrev NonreachingFromThree (n : ℕ) : Prop :=
  3 ≤ n ∧ NeverReachesOne n

/-- The least nonreaching integer at least three, under an explicit existence
hypothesis.  This is a numerical definition, so `noncomputable def` is used;
all propositional declarations in this component are `abbrev` or theorems. -/
noncomputable def minimalNonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) : ℕ :=
  @Nat.find NonreachingFromThree (Classical.decPred _) h

theorem minimalNonreaching_spec
    (h : ∃ n : ℕ, NonreachingFromThree n) :
    NonreachingFromThree (minimalNonreaching h) := by
  exact @Nat.find_spec NonreachingFromThree (Classical.decPred _) h

theorem minimalNonreaching_three_le
    (h : ∃ n : ℕ, NonreachingFromThree n) : 3 ≤ minimalNonreaching h :=
  (minimalNonreaching_spec h).1

theorem minimalNonreaching_neverReachesOne
    (h : ∃ n : ℕ, NonreachingFromThree n) : NeverReachesOne (minimalNonreaching h) :=
  (minimalNonreaching_spec h).2

theorem not_nonreachingFromThree_of_lt_minimal
    (h : ∃ n : ℕ, NonreachingFromThree n) {m : ℕ}
    (hm : m < minimalNonreaching h) : ¬ NonreachingFromThree m := by
  exact @Nat.find_min NonreachingFromThree (Classical.decPred _) h m hm

theorem minimalNonreaching_le_of_nonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) {m : ℕ}
    (hm : NonreachingFromThree m) : minimalNonreaching h ≤ m := by
  exact @Nat.find_min' NonreachingFromThree (Classical.decPred _) h m hm

/-- The least nonreaching witness has no descent, at any time.  If an orbit
value below the minimum is at least three, its nonreaching tail contradicts
`Nat.find_min`.  Otherwise positivity puts it at one or two, so the original
orbit reaches one. -/
theorem minimalNonreaching_le_orbit
    (h : ∃ n : ℕ, NonreachingFromThree n) (k : ℕ) :
    minimalNonreaching h ≤ acceleratedOrbit (minimalNonreaching h) k := by
  apply Nat.le_of_not_gt
  intro hdrop
  by_cases hm : 3 ≤ acceleratedOrbit (minimalNonreaching h) k
  · exact (not_nonreachingFromThree_of_lt_minimal h hdrop)
      ⟨hm, neverReachesOne_tail (minimalNonreaching_neverReachesOne h) k⟩
  · have hlt : acceleratedOrbit (minimalNonreaching h) k < 3 := by omega
    have hreach : ReachesOne (minimalNonreaching h) :=
      reachesOne_of_orbit_lt_three (k := k)
        (by have hthree := minimalNonreaching_three_le h; omega) hlt
    exact (minimalNonreaching_neverReachesOne h) hreach

/-- Every smaller integer at least three reaches one. -/
theorem reachesOne_of_lt_minimalNonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) {m : ℕ}
    (hm : 3 ≤ m) (hmlt : m < minimalNonreaching h) : ReachesOne m := by
  classical
  by_contra hnreach
  exact (not_nonreachingFromThree_of_lt_minimal h hmlt) ⟨hm, hnreach⟩

/-- The `Nat.find` minimum satisfies exactly the sealed Level-20 predicate. -/
theorem minimalNonreaching_isMinimalCounterexample
    (h : ∃ n : ℕ, NonreachingFromThree n) :
    IsMinimalCounterexample (minimalNonreaching h) := by
  refine ⟨minimalNonreaching_three_le h, ?_, ?_⟩
  · intro k _hk
    exact minimalNonreaching_le_orbit h k
  · intro m hm hmlt
    exact exists_pos_orbit_lt_of_reachesOne hm
      (reachesOne_of_lt_minimalNonreaching h hm hmlt)

/-- Conditional existence only: this theorem does not assert that a
nonreaching Collatz orbit exists. -/
theorem exists_minimalCounterexample_of_nonreaching
    (h : ∃ n : ℕ, NonreachingFromThree n) :
    ∃ n : ℕ, IsMinimalCounterexample n ∧ NeverReachesOne n :=
  ⟨minimalNonreaching h, minimalNonreaching_isMinimalCounterexample h,
    minimalNonreaching_neverReachesOne h⟩

/-- The second open frontier: every hypothetical minimal counterexample fails
to have arbitrarily late compensated oscillating times.  This is only an
abbreviation for a proposition, never an asserted theorem. -/
abbrev OscillatingNonCompensation : Prop :=
  ∀ n : ℕ, 3 ≤ n → IsMinimalCounterexample n →
    ¬ CompensatedOscillatingBranch n

/-- The two explicit bridge premises rule out every minimal counterexample.
The definitive branch is excluded by non-trapping and Gauss reconstruction;
the compensated oscillating branch is excluded by the second premise. -/
theorem no_minimal_counterexample_of_bridge
    (hnontrapping : FiniteSupportNonTrapping)
    (hosc : OscillatingNonCompensation) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n := by
  rintro ⟨n, hn⟩
  rcases minimal_counterexample_dichotomy hn with hdefinitive | hcompensated
  · exact no_definitive_rebel_branch_of_nonTrapping hnontrapping hn hdefinitive
  · exact hosc n hn.1 hn hcompensated

/-- Conditional Collatz closure for every positive integer.  After the direct
cases one and two, a counterexample would provide a nonreaching witness at
least three.  Its `Nat.find` minimum is a minimal counterexample, contradicting
`no_minimal_counterexample_of_bridge`. -/
theorem collatz_reaches_one_of_bridge
    (hnontrapping : FiniteSupportNonTrapping)
    (hosc : OscillatingNonCompensation) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  classical
  intro n hn
  by_cases hn1 : n = 1
  · subst n
    exact reachesOne_one
  by_cases hn2 : n = 2
  · subst n
    exact reachesOne_two
  have hn3 : 3 ≤ n := by omega
  by_contra hnever
  have hex : ∃ m : ℕ, NonreachingFromThree m := ⟨n, hn3, hnever⟩
  obtain ⟨m, hm, _hmnever⟩ := exists_minimalCounterexample_of_nonreaching hex
  exact no_minimal_counterexample_of_bridge hnontrapping hosc ⟨m, hm⟩

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Membership of the Gauss representative in a binary size shell. -/
abbrev GaussInShell (L : ℕ) (w : List Bool) : Prop :=
  2 ^ (L - 1) ≤ gaussCanonicalResidue w ∧ gaussCanonicalResidue w < 2 ^ L

/-- Semantic emptiness rules out every arbitrary word in the corresponding
shell, using the all-words membership characterization. -/
theorem not_gaussInShell_of_set_empty {L k : ℕ} {w : List Bool}
    (hempty : gaussRebelWordSet L k = ∅) (hwlen : w.length = k)
    (hwrebel : IsRebelWord w) : ¬ GaussInShell L w := by
  intro hshell
  have hw : w ∈ gaussRebelWordSet L k :=
    mem_gaussRebelWordSet_iff.mpr ⟨hwlen, hwrebel, hshell⟩
  rw [hempty] at hw
  simp at hw

/-- The certified empty shells with L=2 and 4≤k≤12. -/
theorem gaussRebelWordSet_two_empty_of_bounds {k : ℕ}
    (hk4 : 4 ≤ k) (hk12 : k ≤ 12) : gaussRebelWordSet 2 k = ∅ := by
  interval_cases k
  · exact gaussRebelWordSet_empty_2_4
  · exact gaussRebelWordSet_empty_2_5
  · exact gaussRebelWordSet_empty_2_6
  · exact gaussRebelWordSet_empty_2_7
  · exact gaussRebelWordSet_empty_2_8
  · exact gaussRebelWordSet_empty_2_9
  · exact gaussRebelWordSet_empty_2_10
  · exact gaussRebelWordSet_empty_2_11
  · exact gaussRebelWordSet_empty_2_12

/-- The certified empty shells with L=3 and 7≤k≤12. -/
theorem gaussRebelWordSet_three_empty_of_bounds {k : ℕ}
    (hk7 : 7 ≤ k) (hk12 : k ≤ 12) : gaussRebelWordSet 3 k = ∅ := by
  interval_cases k
  · exact gaussRebelWordSet_empty_3_7
  · exact gaussRebelWordSet_empty_3_8
  · exact gaussRebelWordSet_empty_3_9
  · exact gaussRebelWordSet_empty_3_10
  · exact gaussRebelWordSet_empty_3_11
  · exact gaussRebelWordSet_empty_3_12

/-- The certified empty shells with L=4 and 8≤k≤12. -/
theorem gaussRebelWordSet_four_empty_of_bounds {k : ℕ}
    (hk8 : 8 ≤ k) (hk12 : k ≤ 12) : gaussRebelWordSet 4 k = ∅ := by
  interval_cases k
  · exact gaussRebelWordSet_empty_4_8
  · exact gaussRebelWordSet_empty_4_9
  · exact gaussRebelWordSet_empty_4_10
  · exact gaussRebelWordSet_empty_4_11
  · exact gaussRebelWordSet_empty_4_12

/-- Explicit finite cutoffs. The fallback 13 is outside the certified window
and is not used as non-vacuous evidence for NonTrapping. -/
def finiteSupportCutoff (L : ℕ) : ℕ :=
  if L = 2 then 4 else if L = 3 then 7 else if L = 4 then 8 else 13

/-- Non-vacuous finite NonTrapping compatibility for the three shells where
the data actually prove a vanishing cutoff. -/
theorem no_rebel_shell_of_finiteSupportCutoff {L k : ℕ}
    (hL2 : 2 ≤ L) (hL4 : L ≤ 4) (hkcut : finiteSupportCutoff L ≤ k)
    (hk12 : k ≤ 12) (w : List Bool) (hwlen : w.length = k)
    (hwrebel : IsRebelWord w) : ¬ GaussInShell L w := by
  interval_cases L
  · apply not_gaussInShell_of_set_empty
      (gaussRebelWordSet_two_empty_of_bounds (by simpa [finiteSupportCutoff] using hkcut) hk12)
      hwlen hwrebel
  · apply not_gaussInShell_of_set_empty
      (gaussRebelWordSet_three_empty_of_bounds (by simpa [finiteSupportCutoff] using hkcut) hk12)
      hwlen hwrebel
  · apply not_gaussInShell_of_set_empty
      (gaussRebelWordSet_four_empty_of_bounds (by simpa [finiteSupportCutoff] using hkcut) hk12)
      hwlen hwrebel

/-- For every L=5,...,12, a rebel word remains in shell L at k=12. Thus no
cutoff ≤12 annihilates these shells throughout the finite window. -/
theorem gaussRebelWordSet_nonempty_at_twelve_of_five_le {L : ℕ}
    (hL5 : 5 ≤ L) (hL12 : L ≤ 12) : gaussRebelWordSet L 12 ≠ ∅ := by
  intro hempty
  have hzero : (gaussRebelWordSet L 12).card = 0 := Finset.card_eq_zero.mpr hempty
  have hpos : 0 < gaussRebelWordCount L 12 := by
    interval_cases L
    · have h := gaussRebelWordCount_5_12
      omega
    · have h := gaussRebelWordCount_6_12
      omega
    · have h := gaussRebelWordCount_7_12
      omega
    · have h := gaussRebelWordCount_8_12
      omega
    · have h := gaussRebelWordCount_9_12
      omega
    · have h := gaussRebelWordCount_10_12
      omega
    · have h := gaussRebelWordCount_11_12
      omega
    · have h := gaussRebelWordCount_12_12
      omega
  rw [gaussRebelWordCount] at hpos
  omega

/-- The exact non-vacuous finite compatibility package. This is not a global
consistency claim about either asymptotic bridge premise. -/
abbrev FiniteSupportCompatibilityThrough12 : Prop :=
  (∀ L k : ℕ, 2 ≤ L → L ≤ 4 → finiteSupportCutoff L ≤ k → k ≤ 12 →
    ∀ w : List Bool, w.length = k → IsRebelWord w → ¬ GaussInShell L w) ∧
  (∀ L : ℕ, 5 ≤ L → L ≤ 12 → gaussRebelWordSet L 12 ≠ ∅)

/-- Kernel proof of the finite compatibility package. -/
theorem finiteSupportCompatibilityThrough12 : FiniteSupportCompatibilityThrough12 := by
  constructor
  · intro L k hL2 hL4 hkcut hk12 w hwlen hwrebel
    exact no_rebel_shell_of_finiteSupportCutoff hL2 hL4 hkcut hk12 w hwlen hwrebel
  · intro L hL5 hL12
    exact gaussRebelWordSet_nonempty_at_twelve_of_five_le hL5 hL12

end CollatzGaussClosure


namespace CollatzGaussClosure

/- Direction D additions for the coordinator's compiled 16-chunk certificate.
Insert inside `namespace CollatzGaussClosure`, after `SmallFuel.inc.lean`
(or after the corresponding section of `IntegrationCore.lean`).  This fragment
does not redefine `reachesOneFuel`, `reachesOne_of_reachesOneFuel`, any chunk
certificate, or `reachesOne_of_pos_of_le_4096`.  No import/namespace opener is
needed here. -/

/-- Generic bounded soundness: fuel `f` inspects exactly times `0, ..., f`. -/
theorem reachesOneFuel_bounded_sound {n fuel : ℕ}
    (h : reachesOneFuel n fuel = true) :
    ∃ k : ℕ, k ≤ fuel ∧ acceleratedOrbit n k = 1 := by
  induction fuel generalizing n with
  | zero =>
      simp only [reachesOneFuel, beq_iff_eq] at h
      exact ⟨0, Nat.le_refl 0, by simpa using h⟩
  | succ fuel ih =>
      simp only [reachesOneFuel, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with hn | htail
      · exact ⟨0, Nat.zero_le _, by simpa using hn⟩
      · obtain ⟨k, hk, hone⟩ := ih (n := acceleratedStep n) htail
        refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
        exact (Function.iterate_succ_apply acceleratedStep k n).trans hone

/-- Bounded membership soundness for any certified 256-value chunk. -/
theorem reachesOneFuel_bounded_of_mem_fuel_chunk {start n : ℕ}
    (hcert : (List.range' start 256).all (fun n => reachesOneFuel n 150) = true)
    (hn : n ∈ List.range' start 256) :
    ∃ k : ℕ, k ≤ 150 ∧ acceleratedOrbit n k = 1 := by
  rw [List.all_eq_true] at hcert
  exact reachesOneFuel_bounded_sound (hcert n hn)

/- The already integrated `minimalCounterexample_4097_le` and
`minimalCounterexample_thirteen_le_size` are the canonical final names for the
two range/size consequences.  They are intentionally not duplicated here. -/

/-- The uniform fuel bound is computationally sharp: fuel 149 inspects only
through time 149 and fails at 3711, while fuel 150 succeeds.  These Boolean
facts are not presented as a semantic firstness theorem; the exact external
audit independently checks every earlier orbit value. -/
theorem reachesOneFuel_sharp_3711 :
    reachesOneFuel 3711 149 = false ∧ reachesOneFuel 3711 150 = true := by
  decide


end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Every positive integer through 4096 has a hitting time at most 150,
extracted from the sixteen kernel certificates without a new search. -/
theorem exists_hit_time_le_150_of_pos_of_le_4096 {n : ℕ}
    (hn : 1 ≤ n) (hmax : n ≤ 4096) :
    ∃ k : ℕ, k ≤ 150 ∧ acceleratedOrbit n k = 1 := by
  by_cases h256 : n ≤ 256
  · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1_256
      (List.mem_range'.mpr ⟨n - 1, by omega, by omega⟩)
  · by_cases h512 : n ≤ 512
    · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_257_256
        (List.mem_range'.mpr ⟨n - 257, by omega, by omega⟩)
    · by_cases h768 : n ≤ 768
      · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_513_256
          (List.mem_range'.mpr ⟨n - 513, by omega, by omega⟩)
      · by_cases h1024 : n ≤ 1024
        · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_769_256
            (List.mem_range'.mpr ⟨n - 769, by omega, by omega⟩)
        · by_cases h1280 : n ≤ 1280
          · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1025_256
              (List.mem_range'.mpr ⟨n - 1025, by omega, by omega⟩)
          · by_cases h1536 : n ≤ 1536
            · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1281_256
                (List.mem_range'.mpr ⟨n - 1281, by omega, by omega⟩)
            · by_cases h1792 : n ≤ 1792
              · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1537_256
                  (List.mem_range'.mpr ⟨n - 1537, by omega, by omega⟩)
              · by_cases h2048 : n ≤ 2048
                · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_1793_256
                    (List.mem_range'.mpr ⟨n - 1793, by omega, by omega⟩)
                · by_cases h2304 : n ≤ 2304
                  · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_2049_256
                      (List.mem_range'.mpr ⟨n - 2049, by omega, by omega⟩)
                  · by_cases h2560 : n ≤ 2560
                    · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_2305_256
                        (List.mem_range'.mpr ⟨n - 2305, by omega, by omega⟩)
                    · by_cases h2816 : n ≤ 2816
                      · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_2561_256
                          (List.mem_range'.mpr ⟨n - 2561, by omega, by omega⟩)
                      · by_cases h3072 : n ≤ 3072
                        · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_2817_256
                            (List.mem_range'.mpr ⟨n - 2817, by omega, by omega⟩)
                        · by_cases h3328 : n ≤ 3328
                          · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_3073_256
                              (List.mem_range'.mpr ⟨n - 3073, by omega, by omega⟩)
                          · by_cases h3584 : n ≤ 3584
                            · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_3329_256
                                (List.mem_range'.mpr ⟨n - 3329, by omega, by omega⟩)
                            · by_cases h3840 : n ≤ 3840
                              · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_3585_256
                                  (List.mem_range'.mpr ⟨n - 3585, by omega, by omega⟩)
                              · exact reachesOneFuel_bounded_of_mem_fuel_chunk reachesOneFuel_all_3841_256
                                  (List.mem_range'.mpr ⟨n - 3841, by omega, by omega⟩)

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Absence of strict non-rebel correction/descent windows for every
hypothetical large minimal counterexample. This is an explicit open frontier,
not an assertion proved by this module. -/
abbrev NoCompensatedDropWindow : Prop :=
  ∀ n : ℕ, 4097 ≤ n → IsMinimalCounterexample n →
    ∀ k : ℕ, 1 ≤ k → 3 ^ cycleOdds n k < 2 ^ k →
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n

/-- A no-window premise eliminates the compensated oscillating branch. -/
theorem noCompensatedDropWindow_implies_oscillatingNonCompensation
    (hwindow : NoCompensatedDropWindow) : OscillatingNonCompensation := by
  intro n _hn3 hmin hcomp
  have hlarge : 4097 ≤ n := minimalCounterexample_4097_le hmin
  obtain ⟨k, hk, hgap, hlower⟩ := hcomp 1
  have hdesc := hwindow n hlarge hmin k hk hgap
  exact (not_lt_of_ge hlower) hdesc

/-- API alias for the no-window elimination of oscillation. -/
theorem oscillatingNonCompensation_of_noCompensatedDropWindow
    (hwindow : NoCompensatedDropWindow) : OscillatingNonCompensation :=
  noCompensatedDropWindow_implies_oscillatingNonCompensation hwindow

/-- The single NonTrapping/no-window bridge to Collatz, conditional on both
explicit premises. -/
theorem collatz_of_single_nonTrapping_and_noCompWindow
    (hnontrapping : FiniteSupportNonTrapping)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  exact collatz_reaches_one_of_bridge hnontrapping
    (noCompensatedDropWindow_implies_oscillatingNonCompensation hwindow)

/-- Every small nontrivial integer has a positive-time strict non-rebel
correction/descent window at most 150. -/
theorem exists_nonCompensatedDropWindow_of_three_le_le_4096 {n : ℕ}
    (hn3 : 3 ≤ n) (hnmax : n ≤ 4096) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 150 ∧
      3 ^ cycleOdds n k < 2 ^ k ∧
      cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n := by
  obtain ⟨k, hk150, hk1⟩ := exists_hit_time_le_150_of_pos_of_le_4096
    (by omega) hnmax
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk1
    omega
  have hdrop : acceleratedOrbit n k < n := by omega
  have hadd := (orbit_lt_iff_correction_add_three_pow_mul_lt n k).mp hdrop
  have hmul : 3 ^ cycleOdds n k * n < 2 ^ k * n := by omega
  have hgap : 3 ^ cycleOdds n k < 2 ^ k :=
    (Nat.mul_lt_mul_right (show 0 < n by omega)).mp hmul
  have hstrict := (orbit_lt_iff_correction_lt_of_three_pow_lt n k hgap).mp hdrop
  exact ⟨k, hkpos, hk150, hgap, hstrict⟩

end CollatzGaussClosure


/-
Direction A: exact weighted odd sum, geometric cap, odd-last bound, and
finite even-tail freezes.

Integration prerequisites in namespace `CollatzContradictionClosure`:
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `cycleOdds_monotone`,
`cycleOdds_le`, and `cycleCorrection_le`.
-/

namespace CollatzGaussClosure


/-- The chronological contribution of time `j` to the correction through time `k`. -/
def weightedOddTerm (n k j : ℕ) : ℕ :=
  if Odd (acceleratedOrbit n j) then
    3 ^ (cycleOdds n k - 1 - cycleOdds n j) * 2 ^ j
  else 0

/-- The exact finite weighted sum over the odd inputs before time `k`. -/
def weightedOddSum (n k : ℕ) : ℕ :=
  ((List.range k).map (weightedOddTerm n k)).sum

/-- Before an odd input at time `j`, fewer odds have occurred than by any later time `k`. -/
theorem cycleOdds_lt_of_odd_of_lt {n j k : ℕ} (hjk : j < k)
    (hj : Odd (acceleratedOrbit n j)) : cycleOdds n j < cycleOdds n k := by
  have hne : ¬ Even (acceleratedOrbit n j) := Nat.not_even_iff_odd.mpr hj
  have hstep : cycleOdds n (j + 1) = cycleOdds n j + 1 := by
    simp [cycleOdds, hne]
  have hmono : cycleOdds n (j + 1) ≤ cycleOdds n k :=
    cycleOdds_monotone n (by omega)
  omega

/-- An even last step leaves every earlier weighted term unchanged. -/
theorem weightedOddTerm_succ_of_even (n k j : ℕ)
    (hk : Even (acceleratedOrbit n k)) :
    weightedOddTerm n (k + 1) j = weightedOddTerm n k j := by
  simp [weightedOddTerm, cycleOdds, hk]

/-- An odd last step triples every earlier weighted term. -/
theorem weightedOddTerm_succ_of_odd {n j k : ℕ} (hjk : j < k)
    (hk : Odd (acceleratedOrbit n k)) :
    weightedOddTerm n (k + 1) j = 3 * weightedOddTerm n k j := by
  have hne : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr hk
  by_cases hj : Odd (acceleratedOrbit n j)
  · have hSj : cycleOdds n j < cycleOdds n k := cycleOdds_lt_of_odd_of_lt hjk hj
    have hexp : cycleOdds n (k + 1) - 1 - cycleOdds n j =
        (cycleOdds n k - 1 - cycleOdds n j) + 1 := by
      simp only [cycleOdds, hne, ↓reduceIte]
      omega
    simp only [weightedOddTerm, hj, if_pos, hexp, pow_succ]
    ring
  · simp [weightedOddTerm, hj]

/-- The new term at an odd last step is exactly `2 ^ k`. -/
theorem weightedOddTerm_succ_self_of_odd (n k : ℕ)
    (hk : Odd (acceleratedOrbit n k)) : weightedOddTerm n (k + 1) k = 2 ^ k := by
  have hne : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr hk
  have hexp : cycleOdds n (k + 1) - 1 - cycleOdds n k = 0 := by
    simp only [cycleOdds, hne, ↓reduceIte]
    omega
  simp [weightedOddTerm, hk, hexp]

/-- The new term at an even last step is zero. -/
theorem weightedOddTerm_succ_self_of_even (n k : ℕ)
    (hk : Even (acceleratedOrbit n k)) : weightedOddTerm n (k + 1) k = 0 := by
  have hno : ¬ Odd (acceleratedOrbit n k) := Nat.not_odd_iff_even.mpr hk
  simp [weightedOddTerm, hno]

/-- Even-step recurrence for the weighted sum. -/
theorem weightedOddSum_succ_of_even (n k : ℕ)
    (hk : Even (acceleratedOrbit n k)) :
    weightedOddSum n (k + 1) = weightedOddSum n k := by
  unfold weightedOddSum
  rw [List.sum_range_succ]
  have hterms : ((List.range k).map (weightedOddTerm n (k + 1))).sum =
      ((List.range k).map (weightedOddTerm n k)).sum := by
    congr 1
    apply List.map_congr_left
    intro j _
    exact weightedOddTerm_succ_of_even n k j hk
  rw [hterms, weightedOddTerm_succ_self_of_even n k hk, add_zero]

/-- Odd-step recurrence for the weighted sum. -/
theorem weightedOddSum_succ_of_odd (n k : ℕ)
    (hk : Odd (acceleratedOrbit n k)) :
    weightedOddSum n (k + 1) = 3 * weightedOddSum n k + 2 ^ k := by
  unfold weightedOddSum
  rw [List.sum_range_succ]
  have hterms : ((List.range k).map (weightedOddTerm n (k + 1))).sum =
      3 * ((List.range k).map (weightedOddTerm n k)).sum := by
    calc
      ((List.range k).map (weightedOddTerm n (k + 1))).sum =
          ((List.range k).map (fun j => 3 * weightedOddTerm n k j)).sum := by
        congr 1
        apply List.map_congr_left
        intro j hj
        exact weightedOddTerm_succ_of_odd (List.mem_range.mp hj) hk
      _ = 3 * ((List.range k).map (weightedOddTerm n k)).sum := by
        rw [List.sum_map_mul_left]
  rw [hterms, weightedOddTerm_succ_self_of_odd n k hk]

/-- Euler's exact correction formula as a chronological weighted odd sum. -/
theorem cycleCorrection_eq_weighted_odd_sum (n k : ℕ) :
    cycleCorrection n k = weightedOddSum n k := by
  induction k with
  | zero => simp [weightedOddSum]
  | succ k ih =>
      by_cases hk : Even (acceleratedOrbit n k)
      · simp only [cycleCorrection, hk, ↓reduceIte]
        rw [weightedOddSum_succ_of_even n k hk, ih]
      · have ho : Odd (acceleratedOrbit n k) := Nat.not_even_iff_odd.mp hk
        simp only [cycleCorrection, hk, ↓reduceIte]
        rw [weightedOddSum_succ_of_odd n k ho, ih]

/-- Cross-multiplied geometric correction bound, with no natural subtraction on the right exponent. -/
theorem cycleCorrection_mul_two_pow_le_geometric (n k : ℕ) :
    cycleCorrection n k * 2 ^ cycleOdds n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k := by
  have hSk : cycleOdds n k ≤ k := cycleOdds_le n k
  calc
    cycleCorrection n k * 2 ^ cycleOdds n k ≤
        ((3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
          2 ^ (k - cycleOdds n k)) * 2 ^ cycleOdds n k :=
      Nat.mul_le_mul_right _ (cycleCorrection_le n k)
    _ = (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) *
        (2 ^ (k - cycleOdds n k) * 2 ^ cycleOdds n k) := by ring
    _ = (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hSk]

/-- The existing sharp cap in the truncated-exponent form used by the window estimates. -/
theorem cycleCorrection_le_truncated_geometric (n k : ℕ) :
    cycleCorrection n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ (k - cycleOdds n k) :=
  cycleCorrection_le n k

/-- If the last accelerated input is odd, its contribution alone gives the lower bound. -/
theorem two_pow_le_cycleCorrection_succ_of_odd (n k : ℕ)
    (hk : Odd (acceleratedOrbit n k)) : 2 ^ k ≤ cycleCorrection n (k + 1) := by
  have hne : ¬ Even (acceleratedOrbit n k) := Nat.not_even_iff_odd.mpr hk
  simp only [cycleCorrection, hne, ↓reduceIte]
  omega

/-- Positive-time form of the odd-last lower bound. -/
theorem two_pow_pred_le_cycleCorrection_of_odd_last {n k : ℕ} (hk : 1 ≤ k)
    (hodd : Odd (acceleratedOrbit n (k - 1))) : 2 ^ (k - 1) ≤ cycleCorrection n k := by
  cases k with
  | zero => omega
  | succ k => simpa using two_pow_le_cycleCorrection_succ_of_odd n k hodd

/-- The odd count is frozen over a finite tail all of whose inputs are even. -/
theorem cycleOdds_add_of_even_tail (n k m : ℕ)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    cycleOdds n (k + m) = cycleOdds n k := by
  induction m with
  | zero => simp
  | succ m ih =>
      have heven : Even (acceleratedOrbit n (k + m)) := htail m (by omega)
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      simp only [cycleOdds, heven, ↓reduceIte, Nat.add_zero]
      exact ih (fun j hj => htail j (by omega))

/-- The correction is frozen over a finite tail all of whose inputs are even. -/
theorem cycleCorrection_add_of_even_tail (n k m : ℕ)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    cycleCorrection n (k + m) = cycleCorrection n k := by
  induction m with
  | zero => simp
  | succ m ih =>
      have heven : Even (acceleratedOrbit n (k + m)) := htail m (by omega)
      rw [show k + (m + 1) = (k + m) + 1 by omega]
      simp only [cycleCorrection, heven, ↓reduceIte]
      exact ih (fun j hj => htail j (by omega))

/-- `List.range` interface for the finite even-tail correction freeze. -/
theorem cycleCorrection_add_of_range_even_tail (n k m : ℕ)
    (htail : ∀ j ∈ List.range m, Even (acceleratedOrbit n (k + j))) :
    cycleCorrection n (k + m) = cycleCorrection n k :=
  cycleCorrection_add_of_even_tail n k m (fun j hj => htail j (List.mem_range.mpr hj))

/-- Public geometric-window form of the cross-multiplied correction bound. -/
theorem cycleCorrection_le_geometric_window (n k : ℕ) :
    cycleCorrection n k * 2 ^ cycleOdds n k ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k :=
  cycleCorrection_mul_two_pow_le_geometric n k

/-- Public odd-last-step lower bound. -/
theorem cycleCorrection_odd_last_step {n k : ℕ} (hk : 1 ≤ k)
    (hodd : Odd (acceleratedOrbit n (k - 1))) :
    2 ^ (k - 1) ≤ cycleCorrection n k :=
  two_pow_pred_le_cycleCorrection_of_odd_last hk hodd

/-- Public even-tail correction freeze. -/
theorem cycleCorrection_freeze_on_even_tail (n k m : ℕ)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    cycleCorrection n (k + m) = cycleCorrection n k :=
  cycleCorrection_add_of_even_tail n k m htail

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- The affine numerator is frozen, not rescaled, over a finite even tail. -/
theorem affine_identity_even_tail (n k m : ℕ)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    2 ^ (k + m) * acceleratedOrbit n (k + m) =
      3 ^ cycleOdds n k * n + cycleCorrection n k := by
  rw [affine_identity, cycleOdds_add_of_even_tail n k m htail,
    cycleCorrection_add_of_even_tail n k m htail]

/-- A minimal counterexample cannot have the strict unscaled inequality along
an even tail: at positive total time it would contradict non-drop. -/
theorem minimalCounterexample_no_even_tail_drop_window {n k m : ℕ}
    (hmin : IsMinimalCounterexample n)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j))) :
    ¬ (3 ^ cycleOdds n k * n + cycleCorrection n k < 2 ^ (k + m) * n) := by
  intro hlt
  by_cases hkm : k + m = 0
  · have hk : k = 0 := by omega
    have hm : m = 0 := by omega
    subst k
    subst m
    simp at hlt
  · have hnon := hmin.2.1 (k + m) (by omega)
    have hmul := Nat.mul_le_mul_left (2 ^ (k + m)) hnon
    rw [affine_identity_even_tail n k m htail] at hmul
    exact (not_lt_of_ge hmul) hlt

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Squaring lifts a congruence for an odd base from `2^k` to `2^(k+1)`. -/
theorem odd_pow_modEq_two_pow_succ {a e k : ℕ} (ha : Odd a)
    (h : a ^ e ≡ 1 [MOD 2 ^ k]) :
    a ^ (2 * e) ≡ 1 [MOD 2 ^ (k + 1)] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  simp only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] at h ⊢
  rw [pow_succ, show (a : ℤ) ^ (2 * e) = ((a : ℤ) ^ e) ^ 2 by
    rw [mul_comm, pow_mul]]
  have htwo : (2 : ℤ) ∣ (a : ℤ) ^ e + 1 := by
    have hodd : Odd ((a ^ e : ℕ) : ℤ) := ha.pow.natCast
    simpa only [Nat.cast_pow] using hodd.add_one.two_dvd
  have hfactor :
      (1 - (a : ℤ) ^ e) * ((a : ℤ) ^ e + 1) =
        1 - ((a : ℤ) ^ e) ^ 2 := by
    ring
  rw [← hfactor]
  exact mul_dvd_mul h htwo

/-- The base congruence for the power-of-three lifting family. -/
theorem three_sq_modEq_eight : 3 ^ 2 ≡ 1 [MOD 8] := by
  decide

/-- For `k ≥ 3`, the `2^(k-2)`-th power of three is one modulo `2^k`. -/
theorem three_pow_two_pow_sub_two_modEq (k : ℕ) (hk : 3 ≤ k) :
    3 ^ (2 ^ (k - 2)) ≡ 1 [MOD 2 ^ k] := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hexponent : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
        ring
      rw [hexponent]
      exact odd_pow_modEq_two_pow_succ (by decide : Odd 3) ih

/-- The lower bound is necessary: the truncated-exponent statement fails at `k = 2`. -/
theorem three_pow_two_pow_sub_two_not_modEq_two :
    ¬ (3 ^ (2 ^ (2 - 2)) ≡ 1 [MOD 2 ^ 2]) := by
  decide

end CollatzGaussClosure


-- Direction E fragment. Append after the locally reused Level22 source.
-- The final module owns the sole `import Mathlib` and the warning options.

namespace CollatzGaussClosure


/-- The least natural threshold for a compensated drop along a word.
For a non-rebel word the denominator is positive; on rebel words this total
function has the irrelevant value `wordCorrection w / 0 + 1`. -/
def nonCompensationCritical (w : List Bool) : ℕ :=
  wordCorrection w / (2 ^ w.length - 3 ^ (List.count true w)) + 1

/-- A non-rebel word has a strictly positive natural-number gap. -/
theorem gap_pos_of_not_isRebelWord {w : List Bool}
    (hw : ¬ IsRebelWord w) :
    0 < 2 ^ w.length - 3 ^ (List.count true w) := by
  exact Nat.sub_pos_of_lt (Nat.lt_of_not_ge hw)

/-- Exact threshold form of compensated descent, assuming a positive gap. -/
theorem wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le
    (w : List Bool) (n : ℕ)
    (hgap : 0 < 2 ^ w.length - 3 ^ (List.count true w)) :
    wordCorrection w < (2 ^ w.length - 3 ^ (List.count true w)) * n ↔
      nonCompensationCritical w ≤ n := by
  unfold nonCompensationCritical
  rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hgap, Nat.mul_comm n]

/-- Exact threshold form of compensated descent for a non-rebel word. -/
theorem wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le_of_not_rebel
    (w : List Bool) (n : ℕ) (hw : ¬ IsRebelWord w) :
    wordCorrection w < (2 ^ w.length - 3 ^ (List.count true w)) * n ↔
      nonCompensationCritical w ≤ n := by
  exact wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le w n
    (gap_pos_of_not_isRebelWord hw)

/-- All Boolean words of a prescribed length, built by chronological snoc. -/
def boolWords : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (boolWords k).flatMap (fun w => [w ++ [false], w ++ [true]])

/-- Membership in the recursive enumeration is exactly the length condition. -/
theorem mem_boolWords_iff (w : List Bool) (k : ℕ) :
    w ∈ boolWords k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [boolWords]
  | succ k ih =>
      constructor
      · intro h
        simp only [boolWords, List.mem_flatMap, List.mem_cons] at h
        obtain ⟨v, hv, hw⟩ := h
        have hvlen := (ih v).1 hv
        rcases hw with rfl | rfl | hnil
        · simp [hvlen]
        · simp [hvlen]
        · simp at hnil
      · intro hlen
        rw [boolWords, List.mem_flatMap]
        obtain rfl | ⟨v, b, rfl⟩ := List.eq_nil_or_concat' w
        · simp at hlen
        · have hv : v.length = k := by simpa using hlen
          refine ⟨v, (ih v).2 hv, ?_⟩
          cases b <;> simp

/-- The maximum of a natural-number list, with zero as the empty maximum. -/
def natListMax (xs : List ℕ) : ℕ := xs.foldr max 0

/-- Every entry is bounded by the fold maximum. -/
theorem le_natListMax {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) :
    x ≤ natListMax xs := by
  exact List.le_max_of_le' 0 hx (Nat.le_refl x)

/-- A common upper bound for all entries bounds the fold maximum. -/
theorem natListMax_le (xs : List ℕ) (bound : ℕ)
    (h : ∀ x ∈ xs, x ≤ bound) : natListMax xs ≤ bound := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      rw [natListMax, List.foldr_cons]
      exact max_le (h x List.mem_cons_self)
        (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Rebel words are discarded from the correction maximum. -/
def nonRebelCorrection (w : List Bool) : ℕ :=
  if IsRebelWord w then 0 else wordCorrection w

/-- Critical scores of rebel words are discarded by assigning them zero. -/
def nonRebelCritical (w : List Bool) : ℕ :=
  if IsRebelWord w then 0 else nonCompensationCritical w

/-- The two metrics computed together in one traversal of the words. -/
def wordMetrics (w : List Bool) : ℕ × ℕ :=
  (nonRebelCorrection w, nonRebelCritical w)

/-- Componentwise maximum for pairs of natural metrics. -/
def pairMax (x y : ℕ × ℕ) : ℕ × ℕ :=
  (max x.1 y.1, max x.2 y.2)

/-- Componentwise maximum of the two metrics in a single fold. -/
def maxWordMetrics (k : ℕ) : ℕ × ℕ :=
  ((boolWords k).map wordMetrics).foldr pairMax (0, 0)

/-- The exact correction maximum among non-rebel words of a fixed length. -/
def maxWordCorrection (k : ℕ) : ℕ :=
  (maxWordMetrics k).1

/-- The exact critical maximum among non-rebel words of a fixed length. -/
def maxNonCompensationCritical (k : ℕ) : ℕ :=
  (maxWordMetrics k).2

/-- The first metric is bounded by the joint fold maximum. -/
theorem le_pairFoldMax_left {xs : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : x ∈ xs) : x.1 ≤ (xs.foldr pairMax (0, 0)).1 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons, pairMax]
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)

/-- The second metric is bounded by the joint fold maximum. -/
theorem le_pairFoldMax_right {xs : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (hx : x ∈ xs) : x.2 ≤ (xs.foldr pairMax (0, 0)).2 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons, pairMax]
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)

/-- The discarded-or-correction score is bounded by the depth maximum. -/
theorem nonRebelCorrection_le_maxWordCorrection {w : List Bool} {k : ℕ}
    (hw : w ∈ boolWords k) : nonRebelCorrection w ≤ maxWordCorrection k := by
  exact le_pairFoldMax_left (List.mem_map_of_mem (f := wordMetrics) hw)

/-- In particular, the depth maximum bounds every non-rebel correction. -/
theorem wordCorrection_le_maxWordCorrection_of_not_rebel {w : List Bool} {k : ℕ}
    (hw : w ∈ boolWords k) (hwrebel : ¬ IsRebelWord w) :
    wordCorrection w ≤ maxWordCorrection k := by
  have hle := nonRebelCorrection_le_maxWordCorrection hw
  simpa [nonRebelCorrection, hwrebel] using hle

/-- The depth maximum bounds every discarded-or-critical score. -/
theorem nonRebelCritical_le_maxNonCompensationCritical {w : List Bool} {k : ℕ}
    (hw : w ∈ boolWords k) : nonRebelCritical w ≤ maxNonCompensationCritical k := by
  exact le_pairFoldMax_right (List.mem_map_of_mem (f := wordMetrics) hw)

/-- In particular, the depth maximum bounds every non-rebel critical value. -/
theorem nonCompensationCritical_le_maxNonCompensationCritical
    {w : List Bool} {k : ℕ} (hw : w ∈ boolWords k)
    (hwrebel : ¬ IsRebelWord w) :
    nonCompensationCritical w ≤ maxNonCompensationCritical k := by
  have hle := nonRebelCritical_le_maxNonCompensationCritical hw
  simpa [nonRebelCritical, hwrebel] using hle

end CollatzGaussClosure


-- Direction E joint certificates: one ordinary-decide proof per depth.

namespace CollatzGaussClosure

/-- Joint non-rebel maxima at depth 0, computed in one fold. -/
theorem maxWordMetrics_0 : maxWordMetrics 0 = (0, 0) := by decide

/-- Joint non-rebel maxima at depth 1, computed in one fold. -/
theorem maxWordMetrics_1 : maxWordMetrics 1 = (0, 1) := by decide

/-- Joint non-rebel maxima at depth 2, computed in one fold. -/
theorem maxWordMetrics_2 : maxWordMetrics 2 = (2, 3) := by decide

/-- Joint non-rebel maxima at depth 3, computed in one fold. -/
theorem maxWordMetrics_3 : maxWordMetrics 3 = (4, 1) := by decide

/-- Joint non-rebel maxima at depth 4, computed in one fold. -/
theorem maxWordMetrics_4 : maxWordMetrics 4 = (20, 3) := by decide

/-- Joint non-rebel maxima at depth 5, computed in one fold. -/
theorem maxWordMetrics_5 : maxWordMetrics 5 = (76, 16) := by decide

/-- Joint non-rebel maxima at depth 6, computed in one fold. -/
theorem maxWordMetrics_6 : maxWordMetrics 6 = (152, 5) := by decide

/-- Joint non-rebel maxima at depth 7, computed in one fold. -/
theorem maxWordMetrics_7 : maxWordMetrics 7 = (520, 12) := by decide

/-- Joint non-rebel maxima at depth 8, computed in one fold. -/
theorem maxWordMetrics_8 : maxWordMetrics 8 = (1688, 130) := by decide

/-- Joint non-rebel maxima at depth 9, computed in one fold. -/
theorem maxWordMetrics_9 : maxWordMetrics 9 = (3376, 13) := by decide

/-- Joint non-rebel maxima at depth 10, computed in one fold. -/
theorem maxWordMetrics_10 : maxWordMetrics 10 = (10640, 37) := by decide

/-- Joint non-rebel maxima at depth 11, computed in one fold. -/
theorem maxWordMetrics_11 : maxWordMetrics 11 = (21280, 17) := by decide

/-- Joint non-rebel maxima at depth 12, computed in one fold. -/
theorem maxWordMetrics_12 : maxWordMetrics 12 = (65888, 35) := by decide

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Uniform Euler descent below the size-shell correction bound. -/
theorem uniform_euler_drop_criterion {n L k : ℕ}
    (hL : 13 ≤ L) (hsize : Nat.size n = L)
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1)) :
    acceleratedOrbit n k < n := by
  have hsizePos : 1 ≤ L := by omega
  have hlower := size_bounds hsize hsizePos
  have hmul := Nat.mul_le_mul_left (2 ^ k - 3 ^ cycleOdds n k) hlower.1
  have hstrict : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * n :=
    hc.trans_le hmul
  exact (orbit_lt_iff_correction_lt_of_three_pow_lt n k hgap).mpr hstrict

/-- The same criterion is incompatible with minimal positive-time non-drop. -/
theorem minimalCounterexample_euler_contradiction {n L k : ℕ}
    (hL : 13 ≤ L) (hsize : Nat.size n = L)
    (hmin : IsMinimalCounterexample n) (hk : 1 ≤ k)
    (hgap : 3 ^ cycleOdds n k < 2 ^ k)
    (hc : cycleCorrection n k < (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1)) :
    False := by
  have hdrop := uniform_euler_drop_criterion hL hsize hgap hc
  exact (not_lt_of_ge (hmin.2.1 k hk)) hdrop

/-- Uniform compensation band from the minimal lower bound and geometric cap. -/
theorem uniform_large_n_compensation_band {n L k : ℕ}
    (hL : 13 ≤ L) (hsize : Nat.size n = L)
    (hmin : IsMinimalCounterexample n) (hk : 1 ≤ k)
    (hgap : 3 ^ cycleOdds n k < 2 ^ k) :
    (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1 + cycleOdds n k) ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k := by
  have hsizePos : 1 ≤ L := by omega
  have hlower := size_bounds hsize hsizePos
  have hmain : 2 ^ k * n ≤ 3 ^ cycleOdds n k * n + cycleCorrection n k := by
    calc
      2 ^ k * n ≤ 2 ^ k * acceleratedOrbit n k :=
        Nat.mul_le_mul_left _ (hmin.2.1 k hk)
      _ = 3 ^ cycleOdds n k * n + cycleCorrection n k := affine_identity n k
  have hsub : (2 ^ k - 3 ^ cycleOdds n k) * n + 3 ^ cycleOdds n k * n =
      2 ^ k * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hgap.le]
  have hminimal : (2 ^ k - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    omega
  have hmul : (2 ^ k - 3 ^ cycleOdds n k) * 2 ^ (L - 1) ≤ cycleCorrection n k :=
    (Nat.mul_le_mul_left (2 ^ k - 3 ^ cycleOdds n k) hlower.1).trans hminimal
  have hpow := Nat.mul_le_mul_right (2 ^ cycleOdds n k) hmul
  have hcap := cycleCorrection_le_geometric_window n k
  have hle := hpow.trans hcap
  simpa [Nat.mul_assoc, ← pow_add] using hle

/-- The same uniform band after an even tail: only the left time exponent moves. -/
theorem uniform_large_n_compensation_band_even_tail {n L k m : ℕ}
    (hL : 13 ≤ L) (hsize : Nat.size n = L)
    (hmin : IsMinimalCounterexample n) (hk : 1 ≤ k)
    (htail : ∀ j < m, Even (acceleratedOrbit n (k + j)))
    (hgap : 3 ^ cycleOdds n k < 2 ^ k) :
    (2 ^ (k + m) - 3 ^ cycleOdds n k) * 2 ^ (L - 1 + cycleOdds n k) ≤
      (3 ^ cycleOdds n k - 2 ^ cycleOdds n k) * 2 ^ k := by
  have hsizePos : 1 ≤ L := by omega
  have hlower := size_bounds hsize hsizePos
  have hnon := hmin.2.1 (k + m) (by omega)
  have hgap' : 3 ^ cycleOdds n k < 2 ^ (k + m) :=
    hgap.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k m))
  have hmain : 2 ^ (k + m) * n ≤ 3 ^ cycleOdds n k * n + cycleCorrection n k := by
    calc
      2 ^ (k + m) * n ≤ 2 ^ (k + m) * acceleratedOrbit n (k + m) :=
        Nat.mul_le_mul_left _ hnon
      _ = 3 ^ cycleOdds n k * n + cycleCorrection n k :=
        affine_identity_even_tail n k m htail
  have hsub : (2 ^ (k + m) - 3 ^ cycleOdds n k) * n + 3 ^ cycleOdds n k * n =
      2 ^ (k + m) * n := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hgap'.le]
  have hminimal : (2 ^ (k + m) - 3 ^ cycleOdds n k) * n ≤ cycleCorrection n k := by
    rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
    omega
  have hmul : (2 ^ (k + m) - 3 ^ cycleOdds n k) * 2 ^ (L - 1) ≤
      cycleCorrection n k :=
    (Nat.mul_le_mul_left (2 ^ (k + m) - 3 ^ cycleOdds n k) hlower.1).trans hminimal
  have hpow := Nat.mul_le_mul_right (2 ^ cycleOdds n k) hmul
  have hcap := cycleCorrection_le_geometric_window n k
  have hle := hpow.trans hcap
  simpa [Nat.mul_assoc, ← pow_add] using hle


end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Reachability with an explicit accelerated-orbit time bound. -/
abbrev ReachesOneWithin24 (n fuel : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ fuel ∧ acceleratedOrbit n k = 1

/-- Boolean fuel soundness, with the same bound as the fuel search. -/
theorem reachesOneWithin24_of_reachesOneFuel {n fuel : ℕ}
    (h : reachesOneFuel n fuel = true) : ReachesOneWithin24 n fuel := by
  exact reachesOneFuel_bounded_sound h

/-- Forgetting a certified time bound gives ordinary reachability. -/
theorem reachesOne_of_reachesOneWithin24 {n fuel : ℕ}
    (h : ReachesOneWithin24 n fuel) : ReachesOne n := by
  obtain ⟨k, _hk, hk⟩ := h
  exact ⟨k, hk⟩

/-- A certified hitting time remains certified after weakening its bound. -/
theorem reachesOneWithin24_mono {n fuel bound : ℕ}
    (h : ReachesOneWithin24 n fuel) (hfuel : fuel ≤ bound) :
    ReachesOneWithin24 n bound := by
  obtain ⟨k, hk, horbit⟩ := h
  exact ⟨k, hk.trans hfuel, horbit⟩

/-- Generic soundness of a finite fuel-certified contiguous chunk. -/
theorem reachesOneWithin24_of_mem_fuel_chunk {start len fuel n : ℕ}
    (hcert : (List.range' start len).all
      (fun m => reachesOneFuel m fuel) = true)
    (hn : n ∈ List.range' start len) : ReachesOneWithin24 n fuel := by
  rw [List.all_eq_true] at hcert
  exact reachesOneWithin24_of_reachesOneFuel (hcert n hn)

/-- Generic unbounded soundness of a finite fuel-certified contiguous chunk. -/
theorem reachesOne_of_mem_fuel_chunk_24 {start len fuel n : ℕ}
    (hcert : (List.range' start len).all
      (fun m => reachesOneFuel m fuel) = true)
    (hn : n ∈ List.range' start len) : ReachesOne n := by
  exact reachesOne_of_reachesOneWithin24
    (reachesOneWithin24_of_mem_fuel_chunk hcert hn)

/-- The sixteen sealed 256-value chunks certify a time bound of 150 through 4096. -/
theorem reachesOneWithin24_150_of_pos_of_le_4096 {n : ℕ}
    (hn : 1 ≤ n) (hmax : n ≤ 4096) : ReachesOneWithin24 n 150 := by
  exact exists_hit_time_le_150_of_pos_of_le_4096 hn hmax

/-- The sixteen sealed chunks give ordinary reachability through 4096. -/
theorem tower24_reachesOne_of_pos_of_le_4096 {n : ℕ}
    (hn : 1 ≤ n) (hmax : n ≤ 4096) : ReachesOne n := by
  exact reachesOne_of_pos_of_le_4096 hn hmax

/-- A hypothetical minimal counterexample lies beyond the certified range. -/
theorem tower24_minimalCounterexample_4097_le {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 4097 ≤ n := by
  exact minimalCounterexample_4097_le hmin

/-- A hypothetical minimal counterexample has binary size at least thirteen. -/
theorem tower24_minimalCounterexample_thirteen_le_size {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 13 ≤ Nat.size n := by
  exact minimalCounterexample_thirteen_le_size hmin

/-- The range and size interfaces used by the uniform Level24 laws. -/
theorem tower24_minimalCounterexample_range_and_size {n : ℕ}
    (hmin : IsMinimalCounterexample n) : 4097 ≤ n ∧ 13 ≤ Nat.size n := by
  exact ⟨tower24_minimalCounterexample_4097_le hmin,
    tower24_minimalCounterexample_thirteen_le_size hmin⟩

/-- Final conditional master theorem: both asymptotic frontiers remain explicit. -/
theorem collatz_master_theorem_24
    (hnontrapping : FiniteSupportNonTrapping)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  exact collatz_of_single_nonTrapping_and_noCompWindow hnontrapping hwindow

/-- Under both frontiers, no minimal counterexample exists. -/
theorem no_minimalCounterexample_24
    (hnontrapping : FiniteSupportNonTrapping)
    (hwindow : NoCompensatedDropWindow) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n := by
  exact no_minimal_counterexample_of_bridge hnontrapping
    (noCompensatedDropWindow_implies_oscillatingNonCompensation hwindow)

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- A positive power-of-two multiple, diminished by one, is odd. -/
theorem odd_three_pow_mul_two_pow_succ_sub_one (j r : ℕ) :
    Odd (3 ^ j * 2 ^ (r + 1) - 1) := by
  have hfactor : 3 ^ j * 2 ^ (r + 1) =
      2 * (3 ^ j * 2 ^ r) := by
    rw [pow_succ]
    ring
  rw [hfactor, Nat.odd_iff]
  have hpos : 0 < 3 ^ j * 2 ^ r := by positivity
  omega

/-- The all-odd accelerated orbit in coordinates with no truncated time
subtraction: after `j` steps the remaining power of two has exponent `r`. -/
theorem acceleratedOrbit_two_pow_add_sub_one (j r : ℕ) :
    acceleratedOrbit (2 ^ (j + r) - 1) j = 3 ^ j * 2 ^ r - 1 := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
      rw [show j + 1 + r = j + (r + 1) by omega]
      rw [acceleratedOrbit_succ, ih (r + 1)]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [two_mul_acceleratedStep_of_odd
        (odd_three_pow_mul_two_pow_succ_sub_one j r)]
      have hposleft : 0 < 3 ^ (j + 1) * 2 ^ r := by positivity
      have hposright : 0 < 3 ^ j * 2 ^ (r + 1) := by positivity
      have hpow : 2 * (3 ^ (j + 1) * 2 ^ r) =
          3 * (3 ^ j * 2 ^ (r + 1)) := by
        rw [pow_succ, pow_succ]
        ring
      omega

/-- Closed form of the accelerated orbit from `2^k-1`, valid through time
`k`; at the terminal time the right side is `3^k-1`. -/
theorem uniform_acceleratedOrbit_two_pow_sub_one {k j : ℕ} (hj : j ≤ k) :
    acceleratedOrbit (2 ^ k - 1) j = 3 ^ j * 2 ^ (k - j) - 1 := by
  simpa only [Nat.add_sub_of_le hj] using
    (acceleratedOrbit_two_pow_add_sub_one j (k - j))

/-- Every input before time `k` is odd, so the first `k` parities from
`2^k-1` are all `true`. -/
theorem parityWord_two_pow_sub_one (k : ℕ) :
    parityWord (2 ^ k - 1) k = List.replicate k true := by
  unfold parityWord
  rw [← List.ofFn_const k true]
  apply congrArg (fun f : Fin k → Bool => List.ofFn f)
  funext j
  have hj : j.val ≤ k := Nat.le_of_lt j.isLt
  have hpos : 0 < k - j.val := Nat.sub_pos_of_lt j.isLt
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hodd : Odd (acceleratedOrbit (2 ^ k - 1) j.val) := by
    rw [uniform_acceleratedOrbit_two_pow_sub_one hj, hr]
    exact odd_three_pow_mul_two_pow_succ_sub_one j.val r
  exact parityBit_of_odd hodd

/-- Gauss reconstruction evaluates the all-`true` word to the maximal
canonical residue, including the empty word at depth zero. -/
@[simp] theorem gaussCanonicalResidue_replicate_true (k : ℕ) :
    gaussCanonicalResidue (List.replicate k true) = 2 ^ k - 1 := by
  have hp : 0 < 2 ^ k := by positivity
  have hlt : 2 ^ k - 1 < 2 ^ k := by omega
  have hsize : Nat.size (2 ^ k - 1) ≤ k := Nat.size_le.mpr hlt
  have hrecon := gaussCanonicalResidue_parityWord
    (n := 2 ^ k - 1) (k := k) hsize
  rwa [parityWord_two_pow_sub_one k] at hrecon

/-- A word of length at least `L+1` consisting entirely of `true` bits
cannot occur for an input of binary size `L`. -/
theorem uniform_all_true_escape_for_any_L {n L k : ℕ}
    (hsize : Nat.size n = L) (hL : 2 ≤ L) (hk : L + 1 ≤ k) :
    parityWord n k ≠ List.replicate k true := by
  intro hword
  have hnk : Nat.size n ≤ k := by omega
  have hrecon := gaussCanonicalResidue_parityWord (n := n) (k := k) hnk
  rw [hword, gaussCanonicalResidue_replicate_true k] at hrecon
  have hnlt : n < 2 ^ L := (size_bounds hsize (by omega)).2
  have hpow : 2 ^ (L + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide) hk
  have hsucc : 2 ^ (L + 1) = 2 * 2 ^ L := by
    rw [pow_succ]
    ring
  have hp : 0 < 2 ^ L := by positivity
  omega

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- The all-true residue reaches or exceeds `2^L` for every `k ≥ L+1`. -/
theorem gaussCanonicalResidue_replicate_true_ge_two_pow {L k : ℕ}
    (hL : 2 ≤ L) (hk : L + 1 ≤ k) :
    2 ^ L ≤ gaussCanonicalResidue (List.replicate k true) := by
  rw [gaussCanonicalResidue_replicate_true]
  have hpow : 2 ^ L ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have htwo : 2 ≤ 2 ^ (k - 1) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k - 1 by omega)
    simpa using h
  have hnext : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  omega

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Squaring lifts the critical half-period residue to the next power of two. -/
theorem odd_pow_critical_modEq_two_pow_succ {a e k : ℕ} (ha : Odd a)
    (hk : 3 ≤ k) (h : a ^ e ≡ 1 + 2 ^ (k - 1) [MOD 2 ^ k]) :
    a ^ (2 * e) ≡ 1 + 2 ^ k [MOD 2 ^ (k + 1)] := by
  rw [Nat.modEq_iff_dvd] at h ⊢
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h ⊢
  rw [show (a : ℤ) ^ (2 * e) = ((a : ℤ) ^ e) ^ 2 by
    rw [mul_comm, pow_mul]]
  have hevenPow : Even (2 ^ (k - 1)) :=
    (show Even (2 : ℕ) by decide).pow_of_ne_zero (by omega)
  have hbOdd : Odd (((1 + 2 ^ (k - 1) : ℕ) : ℤ)) :=
    hevenPow.one_add.natCast
  have haOdd : Odd ((a ^ e : ℕ) : ℤ) := ha.pow.natCast
  have htwo : (2 : ℤ) ∣ (1 + (2 : ℤ) ^ (k - 1)) + (a : ℤ) ^ e := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      (hbOdd.add_odd haOdd).two_dvd
  have hmain : (2 : ℤ) ^ (k + 1) ∣
      ((1 + (2 : ℤ) ^ (k - 1)) - (a : ℤ) ^ e) *
        ((1 + (2 : ℤ) ^ (k - 1)) + (a : ℤ) ^ e) := by
    rw [pow_succ]
    exact mul_dvd_mul h htwo
  have htail : (2 : ℤ) ^ (k + 1) ∣ ((2 : ℤ) ^ (k - 1)) ^ 2 := by
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have hkpow : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by
    calc
      (2 : ℤ) ^ k = (2 : ℤ) ^ (k - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (k - 1) := by rw [pow_succ]; ring
  have hfactor :
      ((1 + (2 : ℤ) ^ (k - 1)) - (a : ℤ) ^ e) *
          ((1 + (2 : ℤ) ^ (k - 1)) + (a : ℤ) ^ e) -
        ((2 : ℤ) ^ (k - 1)) ^ 2 =
      1 + (2 : ℤ) ^ k - ((a : ℤ) ^ e) ^ 2 := by
    rw [hkpow]
    ring
  rw [← hfactor]
  exact dvd_sub hmain htail

/-- The corrected critical congruence, valid from modulus `2^4` onwards. -/
theorem three_pow_critical_modEq (k : ℕ) (hk : 4 ≤ k) :
    3 ^ (2 ^ (k - 3)) ≡ 1 + 2 ^ (k - 1) [MOD 2 ^ k] := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hexponent : 2 ^ (k + 1 - 3) = 2 * 2 ^ (k - 3) := by
        rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ]
        ring
      rw [hexponent]
      have he : k + 1 - 1 = k := by omega
      simpa only [he] using
        odd_pow_critical_modEq_two_pow_succ (a := 3) (e := 2 ^ (k - 3))
          (k := k) (by decide) (by omega) ih

/-- Descriptive exponent-named alias for the corrected critical congruence. -/
theorem three_pow_two_pow_sub_three_modEq (k : ℕ) (hk : 4 ≤ k) :
    3 ^ (2 ^ (k - 3)) ≡ 1 + 2 ^ (k - 1) [MOD 2 ^ k] :=
  three_pow_critical_modEq k hk

/-- The originally requested extension to `k = 3` is false: `3 ≢ 5 [MOD 8]`. -/
theorem three_pow_critical_not_modEq_three :
    ¬ (3 ^ (2 ^ (3 - 3)) ≡ 1 + 2 ^ (3 - 1) [MOD 2 ^ 3]) := by
  decide

/-- Bounded injectivity of powers of three, in congruence form. -/
theorem three_pow_inj_mod_pow2_modEq (k : ℕ) (hk : 3 ≤ k) :
    ∀ {i j : ℕ}, i < 2 ^ (k - 2) → j < 2 ^ (k - 2) →
      3 ^ i ≡ 3 ^ j [MOD 2 ^ k] → i = j := by
  induction k, hk using Nat.le_induction with
  | base =>
      intro i j hi hj h
      have hi' : i = 0 ∨ i = 1 := by omega
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      · rfl
      · norm_num [Nat.ModEq] at h
      · norm_num [Nat.ModEq] at h
      · rfl
  | succ k hk ih =>
      intro i j hi hj h
      have hexponent : 2 ^ (k + 1 - 2) = 2 * 2 ^ (k - 2) := by
        rw [show k + 1 - 2 = (k - 2) + 1 by omega, pow_succ]
        ring
      rw [hexponent] at hi hj
      let q : ℕ := 2 ^ (k - 2)
      change i < 2 * q at hi
      change j < 2 * q at hj
      have hcrit : 3 ^ q ≡ 1 + 2 ^ k [MOD 2 ^ (k + 1)] := by
        dsimp only [q]
        have he : k + 1 - 3 = k - 2 := by omega
        have hs : k + 1 - 1 = k := by omega
        simpa only [he, hs] using three_pow_critical_modEq (k + 1) (by omega)
      have hhighlow : ∀ r s : ℕ, r < q → s < q →
          3 ^ (q + r) ≡ 3 ^ s [MOD 2 ^ (k + 1)] → False := by
        intro r s hr hs hmix
        rw [pow_add] at hmix
        have hmix' : 3 ^ q * 3 ^ r ≡ 3 ^ s [MOD 2 ^ (k + 1)] := by
          simpa only [pow_add, Nat.pow_succ, pow_one] using hmix
        have hmixed : (1 + 2 ^ k) * 3 ^ r ≡ 3 ^ s [MOD 2 ^ (k + 1)] :=
          (hcrit.mul_right (3 ^ r)).symm.trans hmix' 
        have hmod := hmixed.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
        have hzeroSmall : 2 ^ k * 3 ^ r ≡ 0 [MOD 2 ^ k] :=
          Nat.modEq_zero_iff_dvd.mpr ⟨3 ^ r, rfl⟩
        have hleft : (1 + 2 ^ k) * 3 ^ r ≡ 3 ^ r [MOD 2 ^ k] := by
          rw [add_mul, one_mul]
          have h := (Nat.ModEq.refl (n := 2 ^ k) (3 ^ r)).add hzeroSmall
          simp only [Nat.add_zero] at h
          exact h
        have hrs : r = s := ih hr hs (hleft.symm.trans hmod)
        subst s
        have hsum : 2 ^ k * 3 ^ r + 3 ^ r ≡ 0 + 3 ^ r [MOD 2 ^ (k + 1)] := by
          rw [show 2 ^ k * 3 ^ r + 3 ^ r = (1 + 2 ^ k) * 3 ^ r by ring]
          convert hmixed using 1 ; simp only [Nat.zero_add]
        have hzero : 2 ^ k * 3 ^ r ≡ 0 [MOD 2 ^ (k + 1)] :=
          Nat.ModEq.add_right_cancel' (3 ^ r) hsum
        have hcop : Nat.gcd (2 ^ (k + 1)) (3 ^ r) = 1 := by
          rw [Nat.gcd_comm]
          exact three_pow_coprime_two_pow r (k + 1)
        have hbad : 2 ^ k ≡ 0 [MOD 2 ^ (k + 1)] :=
          Nat.ModEq.cancel_left_of_coprime (c := 3 ^ r) hcop
            (by simpa [Nat.mul_comm] using hzero)
        have hdvd : 2 ^ (k + 1) ∣ 2 ^ k := Nat.modEq_zero_iff_dvd.mp hbad
        have hle : 2 ^ (k + 1) ≤ 2 ^ k := Nat.le_of_dvd (by positivity) hdvd
        have hlt : 2 ^ k < 2 ^ (k + 1) := by
          rw [pow_succ]
          have hp : 0 < 2 ^ k := by positivity
          omega
        omega
      by_cases hiHigh : q ≤ i
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hiHigh
        have hr : r < q := by omega
        by_cases hjHigh : q ≤ j
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjHigh
          have hs : s < q := by omega
          rw [pow_add, pow_add] at h
          have h' : 3 ^ q * 3 ^ r ≡ 3 ^ q * 3 ^ s [MOD 2 ^ (k + 1)] := by
            simpa only [pow_add, Nat.pow_succ, pow_one] using h
          have hcop : Nat.gcd (2 ^ (k + 1)) (3 ^ q) = 1 := by
            rw [Nat.gcd_comm]
            exact three_pow_coprime_two_pow q (k + 1)
          have hcancel : 3 ^ r ≡ 3 ^ s [MOD 2 ^ (k + 1)] :=
            Nat.ModEq.cancel_left_of_coprime hcop h'
          have hmod := hcancel.of_dvd (pow_dvd_pow 2 (Nat.le_succ k))
          have hrs : r = s := ih hr hs hmod
          rw [hrs]
        · have hjlow : j < q := by omega
          exact (hhighlow r j hr hjlow h).elim
      · have hilow : i < q := by omega
        by_cases hjHigh : q ≤ j
        · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjHigh
          have hs : s < q := by omega
          exact (hhighlow s i hs hilow h.symm).elim
        · have hjlow : j < q := by omega
          exact ih hilow hjlow (h.of_dvd (pow_dvd_pow 2 (Nat.le_succ k)))

/-- Bounded injectivity with implicit modulus and exponent parameters. -/
theorem three_pow_inj_mod_pow2 {k i j : ℕ} (hk : 3 ≤ k)
    (hi : i < 2 ^ (k - 2)) (hj : j < 2 ^ (k - 2))
    (hij : 3 ^ i ≡ 3 ^ j [MOD 2 ^ k]) : i = j :=
  three_pow_inj_mod_pow2_modEq k hk hi hj hij

/-- Bounded injectivity of the actual least residues modulo a power of two. -/
theorem three_pow_inj_mod_pow2_mod {k i j : ℕ} (hk : 3 ≤ k)
    (hi : i < 2 ^ (k - 2)) (hj : j < 2 ^ (k - 2))
    (h : 3 ^ i % 2 ^ k = 3 ^ j % 2 ^ k) : i = j := by
  exact three_pow_inj_mod_pow2_modEq k hk hi hj h

/-- No positive exponent below `2^(k-2)` is a period of three modulo `2^k`. -/
theorem three_pow_not_modEq_one_of_pos_of_lt {k j : ℕ} (hk : 3 ≤ k)
    (hj : 0 < j) (hjlt : j < 2 ^ (k - 2)) :
    ¬ (3 ^ j ≡ 1 [MOD 2 ^ k]) := by
  intro h
  have hzero : 3 ^ j ≡ 3 ^ 0 [MOD 2 ^ k] := by simpa using h
  have heq : j = 0 :=
    three_pow_inj_mod_pow2_modEq k hk hjlt (by positivity) hzero
  omega

/-- The exact maximal-order assertion, without using `orderOf`. -/
theorem three_pow_maximal_order_mod_pow2 (k : ℕ) (hk : 3 ≤ k) :
    3 ^ (2 ^ (k - 2)) ≡ 1 [MOD 2 ^ k] ∧
      ∀ j : ℕ, 0 < j → j < 2 ^ (k - 2) →
        ¬ (3 ^ j ≡ 1 [MOD 2 ^ k]) := by
  exact ⟨three_pow_two_pow_sub_two_modEq k hk,
    fun j hj hjlt => three_pow_not_modEq_one_of_pos_of_lt hk hj hjlt⟩

/-- The critical half-period power is not congruent to one. -/
theorem three_pow_critical_not_modEq_one (k : ℕ) (hk : 4 ≤ k) :
    ¬ (3 ^ (2 ^ (k - 3)) ≡ 1 [MOD 2 ^ k]) := by
  refine three_pow_not_modEq_one_of_pos_of_lt (k := k) (j := 2 ^ (k - 3))
    (by omega) (by positivity) ?_
  rw [show k - 2 = (k - 3) + 1 by omega, pow_succ]
  have hp : 0 < 2 ^ (k - 3) := by positivity
  omega

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- A natural below twice the modulus has only two lifts of a fixed canonical
residue. -/
theorem gauss_eq_or_eq_add_of_modEq {x r m : ℕ}
    (hmod : x ≡ r [MOD m]) (hr : r < m) (hx : x < m * 2) :
    x = r ∨ x = r + m := by
  rcases le_total x r with hxr | hrx
  · exact Or.inl (hmod.eq_of_lt_of_lt (hxr.trans_lt hr) hr)
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hrx).mp hmod.symm
    have ht2 : t < 2 := by
      by_contra! h
      have hmul : m * 2 ≤ m * t := Nat.mul_le_mul_left m h
      have hle : m * 2 ≤ x := by
        calc
          m * 2 ≤ m * t := hmul
          _ ≤ r + m * t := Nat.le_add_left _ _
          _ = x := ht.symm
      exact (not_le_of_gt hx) hle
    have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · exact Or.inl (by simpa using ht)
    · exact Or.inr (by simpa using ht)

/-- Appending either bit does not change the Gauss residue modulo the original
modulus.  In the `true` case, one factor `3` and then `3 ^ S` are cancelled
using coprimality with the power-of-two modulus. -/
theorem gaussCanonicalResidue_snoc_modEq (w : List Bool) (b : Bool) :
    gaussCanonicalResidue (w ++ [b]) ≡ gaussCanonicalResidue w
      [MOD 2 ^ w.length] := by
  have hr := gaussCanonicalResidue_modEq w
  have hcop : Nat.gcd (2 ^ w.length) (3 ^ (List.count true w)) = 1 := by
    rw [Nat.gcd_comm]
    exact three_pow_coprime_two_pow (List.count true w) w.length
  have hdvd : 2 ^ w.length ∣ 2 ^ (w.length + 1) :=
    ⟨2, by rw [pow_succ]⟩
  have finish {x : ℕ}
      (hx : 3 ^ (List.count true w) * x + wordCorrection w ≡ 0 [MOD 2 ^ w.length]) :
      x ≡ gaussCanonicalResidue w [MOD 2 ^ w.length] := by
    have hmul : 3 ^ (List.count true w) * x ≡
        3 ^ (List.count true w) * gaussCanonicalResidue w [MOD 2 ^ w.length] :=
      Nat.ModEq.add_right_cancel' (wordCorrection w) (hx.trans hr.symm)
    exact Nat.ModEq.cancel_left_of_coprime hcop hmul
  cases b with
  | false =>
      apply finish
      apply Nat.ModEq.of_dvd hdvd
      simpa [wordCorrection_snoc] using
        (gaussCanonicalResidue_modEq (w ++ [false]))
  | true =>
      apply finish
      have hs : 3 ^ ((List.count true w) + 1) * gaussCanonicalResidue (w ++ [true]) +
          (3 * wordCorrection w + 2 ^ w.length) ≡ 0 [MOD 2 ^ (w.length + 1)] := by
        simpa [wordCorrection_snoc] using
          (gaussCanonicalResidue_modEq (w ++ [true]))
      have hs0 := hs.of_dvd hdvd
      have hs0' : 3 ^ ((List.count true w) + 1) * gaussCanonicalResidue (w ++ [true]) +
          3 * wordCorrection w + 2 ^ w.length ≡ 0 [MOD 2 ^ w.length] := by
        simpa [Nat.add_assoc] using hs0
      have hs1 : 3 ^ ((List.count true w) + 1) * gaussCanonicalResidue (w ++ [true]) +
          3 * wordCorrection w ≡ 0 [MOD 2 ^ w.length] :=
        (Nat.add_modEq_right).symm.trans hs0'
      have hs2 : 3 * (3 ^ (List.count true w) * gaussCanonicalResidue (w ++ [true]) +
          wordCorrection w) ≡ 0 [MOD 2 ^ w.length] := by
        rw [pow_succ] at hs1
        convert hs1 using 1 ; ring
      have hcop3 : Nat.gcd (2 ^ w.length) 3 = 1 := by
        rw [Nat.gcd_comm]
        simpa using three_pow_coprime_two_pow 1 w.length
      apply Nat.ModEq.cancel_left_of_coprime hcop3
      simpa using hs2

/-- The appended Gauss residue is either the old residue or its other canonical
lift by `2 ^ w.length`. -/
theorem gaussCanonicalResidue_snoc_eq_or_eq_add (w : List Bool) (b : Bool) :
    gaussCanonicalResidue (w ++ [b]) = gaussCanonicalResidue w ∨
      gaussCanonicalResidue (w ++ [b]) =
        gaussCanonicalResidue w + 2 ^ w.length := by
  have hx : gaussCanonicalResidue (w ++ [b]) < 2 ^ w.length * 2 := by
    simpa [pow_succ] using gaussCanonicalResidue_lt (w ++ [b])
  exact gauss_eq_or_eq_add_of_modEq
    (gaussCanonicalResidue_snoc_modEq w b) (gaussCanonicalResidue_lt w) hx

/-- Appending `b` leaves the residue unchanged exactly when `b` is the next
parity bit of the old residue's orbit. -/
theorem gaussCanonicalResidue_snoc_eq_self_iff (w : List Bool) (b : Bool) :
    gaussCanonicalResidue (w ++ [b]) = gaussCanonicalResidue w ↔
      parityVector (gaussCanonicalResidue w) w.length = b := by
  constructor
  · intro h
    have hword := parityWord_gaussCanonicalResidue (w ++ [b])
    rw [h] at hword
    simp only [List.length_append, List.length_singleton] at hword
    rw [parityWord_succ, parityWord_gaussCanonicalResidue] at hword
    exact (List.append_singleton_inj.mp hword).2
  · intro hbit
    have hword : parityWord (gaussCanonicalResidue w) (w.length + 1) = w ++ [b] := by
      rw [parityWord_succ, parityWord_gaussCanonicalResidue, hbit]
    have hsize : Nat.size (gaussCanonicalResidue w) ≤ w.length + 1 :=
      (Nat.size_le.mpr (gaussCanonicalResidue_lt w)).trans (Nat.le_succ w.length)
    calc
      gaussCanonicalResidue (w ++ [b]) =
          gaussCanonicalResidue
            (parityWord (gaussCanonicalResidue w) (w.length + 1)) :=
        congrArg gaussCanonicalResidue hword.symm
      _ = gaussCanonicalResidue w := gaussCanonicalResidue_parityWord hsize

/-- Uniform update by one appended Boolean, expressed through the next parity
bit of the old canonical residue. -/
theorem gaussCanonicalResidue_snoc_update (w : List Bool) (b : Bool) :
    gaussCanonicalResidue (w ++ [b]) =
      if parityVector (gaussCanonicalResidue w) w.length = b then
        gaussCanonicalResidue w
      else gaussCanonicalResidue w + 2 ^ w.length := by
  by_cases h : parityVector (gaussCanonicalResidue w) w.length = b
  · rw [if_pos h]
    exact (gaussCanonicalResidue_snoc_eq_self_iff w b).2 h
  · rw [if_neg h]
    rcases gaussCanonicalResidue_snoc_eq_or_eq_add w b with heq | heq
    · exact (h ((gaussCanonicalResidue_snoc_eq_self_iff w b).1 heq)).elim
    · exact heq

/-- Exact false-snoc law: the other lift is selected exactly on an odd next
input. -/
theorem gaussCanonicalResidue_snoc_false (w : List Bool) :
    gaussCanonicalResidue (w ++ [false]) = gaussCanonicalResidue w +
      (if Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length) then
        2 ^ w.length else 0) := by
  by_cases h : Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length)
  · have hbit : parityVector (gaussCanonicalResidue w) w.length = true :=
      parityBit_of_odd h
    simp [gaussCanonicalResidue_snoc_update, hbit, h]
  · have hbit : parityVector (gaussCanonicalResidue w) w.length = false :=
      parityBit_of_even (Nat.not_odd_iff_even.mp h)
    simp [gaussCanonicalResidue_snoc_update, hbit, h]

/-- Defining affine congruence for a true-snoc word. -/
theorem gaussCanonicalResidue_snoc_true_congr (w : List Bool) :
    3 ^ ((List.count true w) + 1) * gaussCanonicalResidue (w ++ [true]) +
      3 * wordCorrection w + 2 ^ w.length ≡ 0 [MOD 2 ^ (w.length + 1)] := by
  simpa [wordCorrection_snoc, Nat.add_assoc] using
    (gaussCanonicalResidue_modEq (w ++ [true]))

/-- A true append is stationary exactly when the next accelerated input is
odd. -/
theorem gaussCanonicalResidue_snoc_true_eq_self_iff (w : List Bool) :
    gaussCanonicalResidue (w ++ [true]) = gaussCanonicalResidue w ↔
      Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length) := by
  rw [gaussCanonicalResidue_snoc_eq_self_iff]
  change decide (Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length)) = true ↔
    Odd (acceleratedOrbit (gaussCanonicalResidue w) w.length)
  exact decide_eq_true_iff

end CollatzGaussClosure


-- Optional Level 24 arithmetic certificates. Append after the reused Level 23 API.
-- This fragment deliberately has no import and has not been compiled by member m2.

namespace CollatzGaussClosure

/-- The unshifted critical formula is false at the boundary `k = 3`. -/
theorem audit_critical_formula_k3_false :
    ¬ (3 ^ (2 ^ (3 - 3)) ≡ 1 + 2 ^ (3 - 1) [MOD 2 ^ 3]) := by
  decide

/-- The full-order power is already one at the same modulus, not the critical residue. -/
theorem audit_full_order_factor_same_modulus_k4_false :
    ¬ (3 ^ (2 ^ (4 - 2)) ≡ 1 + 2 ^ (4 - 1) [MOD 2 ^ 4]) := by
  decide

/-- This is the correctly shifted modulus and residue for the induction factor. -/
theorem audit_shifted_critical_factor_k3 :
    3 ^ (2 ^ (3 - 2)) ≡ 1 + 2 ^ 3 [MOD 2 ^ (3 + 1)] := by
  decide

/-- A Gauss word whose next orbit input is odd. -/
theorem audit_gauss_true_false_residue :
    gaussCanonicalResidue [true, false] = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq (w := [true, false]) (n := 1)
  · decide
  · decide

/-- Extending that word by `false` adds `2^2` to its canonical residue. -/
theorem audit_gauss_true_false_snoc_false :
    gaussCanonicalResidue [true, false, false] = 5 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq (w := [true, false, false]) (n := 5)
  · decide
  · decide

/-- Extending the same word by `true` leaves its canonical residue stationary. -/
theorem audit_gauss_true_false_snoc_true :
    gaussCanonicalResidue [true, false, true] = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq (w := [true, false, true]) (n := 1)
  · decide
  · decide

/-- The next orbit input in the preceding two certificates is indeed odd. -/
theorem audit_gauss_true_false_next_orbit :
    acceleratedOrbit 1 2 = 1 := by
  decide

/-- The length-three all-true word has canonical residue `2^3 - 1`. -/
theorem audit_all_true_residue_k3 :
    gaussCanonicalResidue [true, true, true] = 7 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq (w := [true, true, true]) (n := 7)
  · decide
  · decide

/-- Replacing `L + 1 ≤ k` by `L ≤ k` makes the all-true escape statement false. -/
theorem audit_all_true_escape_weakening_k_eq_L :
    Nat.size 3 = 2 ∧ parityWord 3 2 = [true, true] := by
  decide

/-- Size and a positive gap alone do not imply the compensation band: non-drop is essential. -/
theorem audit_euler_band_requires_nonDrop :
    Nat.size 4097 = 13 ∧
      cycleOdds 4097 2 = 1 ∧
      cycleCorrection 4097 2 = 1 ∧
      3 ^ cycleOdds 4097 2 < 2 ^ 2 ∧
      acceleratedOrbit 4097 2 < 4097 ∧
      (3 ^ cycleOdds 4097 2 - 2 ^ cycleOdds 4097 2) * 2 ^ 2 <
        (2 ^ 2 - 3 ^ cycleOdds 4097 2) * 2 ^ (13 - 1 + cycleOdds 4097 2) := by
  decide

/-- The even-tail band likewise needs endpoint non-drop; its cap remains at original `k`. -/
theorem audit_even_tail_band_requires_nonDrop :
    Nat.size 4097 = 13 ∧
      cycleOdds 4097 1 = 1 ∧
      cycleCorrection 4097 1 = 1 ∧
      Even (acceleratedOrbit 4097 1) ∧
      acceleratedOrbit 4097 2 < 4097 ∧
      (3 ^ cycleOdds 4097 1 - 2 ^ cycleOdds 4097 1) * 2 ^ 1 <
        (2 ^ (1 + 1) - 3 ^ cycleOdds 4097 1) *
          2 ^ (13 - 1 + cycleOdds 4097 1) := by
  decide

end CollatzGaussClosure


/- Integration fragment: place after the sealed Level24 declarations, in the
same namespace (or rename that namespace uniformly with the autonomous base).
It contains only theorems and ordinary comments. -/

namespace CollatzGaussClosure

/-- Time shifting commutes with taking a parity observable. -/
theorem parityVector_add (n k j : ℕ) :
    parityVector n (k + j) = parityVector (acceleratedOrbit n k) j := by
  simp only [parityVector, acceleratedOrbit_add]

/-- The canonical residue is stationary under an appended word exactly when
that word is the chronological parity word of the shifted orbit. -/
theorem gaussCanonicalResidue_append_eq_self_iff (w0 w1 : List Bool) :
    gaussCanonicalResidue (w0 ++ w1) = gaussCanonicalResidue w0 ↔
      parityWord (acceleratedOrbit (gaussCanonicalResidue w0) w0.length)
        w1.length = w1 := by
  induction w1 using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      have hlen : w0.length ≤ (w0 ++ w).length := by simp
      have hn0lt : gaussCanonicalResidue w0 < 2 ^ (w0 ++ w).length :=
        (gaussCanonicalResidue_lt w0).trans_le
          (Nat.pow_le_pow_right (by decide) hlen)
      rw [← List.append_assoc]
      simp only [List.length_append, List.length_singleton]
      rw [parityWord_succ]
      constructor
      · intro h
        have hmod := gaussCanonicalResidue_snoc_modEq (w0 ++ w) b
        rw [h] at hmod
        have hv : gaussCanonicalResidue (w0 ++ w) = gaussCanonicalResidue w0 :=
          (hmod.eq_of_lt_of_lt hn0lt (gaussCanonicalResidue_lt (w0 ++ w))).symm
        have hstationary :
            gaussCanonicalResidue ((w0 ++ w) ++ [b]) =
              gaussCanonicalResidue (w0 ++ w) := h.trans hv.symm
        have hbit :=
          (gaussCanonicalResidue_snoc_eq_self_iff (w0 ++ w) b).mp hstationary
        apply List.append_singleton_inj.mpr
        refine ⟨ih.mp hv, ?_⟩
        rw [hv] at hbit
        simpa only [List.length_append, parityVector_add] using hbit
      · intro h
        have hparts := List.append_singleton_inj.mp h
        have hv : gaussCanonicalResidue (w0 ++ w) = gaussCanonicalResidue w0 :=
          ih.mpr hparts.1
        have hbit : parityVector (gaussCanonicalResidue (w0 ++ w))
            (w0 ++ w).length = b := by
          rw [hv]
          simpa only [List.length_append, parityVector_add] using hparts.2
        exact ((gaussCanonicalResidue_snoc_eq_self_iff (w0 ++ w) b).mpr hbit).trans hv

/-- Prefix coherence with explicit length and residue parameters. -/
theorem gaussCanonicalResidue_append_eq_iff
    (w0 w1 : List Bool) {k0 m n0 : ℕ}
    (hk0 : w0.length = k0) (hm : w1.length = m)
    (hn0 : n0 = gaussCanonicalResidue w0) :
    gaussCanonicalResidue (w0 ++ w1) = n0 ↔
      parityWord (acceleratedOrbit n0 k0) m = w1 := by
  subst k0
  subst m
  subst n0
  exact gaussCanonicalResidue_append_eq_self_iff w0 w1

end CollatzGaussClosure


/-
Integration fragment: insert after the autonomous Level24 base, whose sealed
namespace and affine API are CollatzGaussClosure.  No import is repeated
here.  Every declaration is uniform; the five audit certificates use only
small kernel decide.
-/

namespace CollatzGaussClosure

/-- Membership in a binary power shell determines `Nat.size`.  This direction
needs no lower bound on `L`; at `L = 0` its hypotheses are contradictory. -/
theorem level25_size_eq_of_shell {n L : ℕ}
    (hlo : 2 ^ (L - 1) ≤ n) (hhi : n < 2 ^ L) :
    Nat.size n = L := by
  have hlower : L - 1 < Nat.size n := Nat.lt_size.mpr hlo
  have hupper : Nat.size n ≤ L := Nat.size_le.mpr hhi
  omega

/-- For positive `L`, binary size is exactly membership in its power shell. -/
theorem level25_size_eq_iff_shell {n L : ℕ} (hL : 1 ≤ L) :
    Nat.size n = L ↔ 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L := by
  constructor
  · intro hsize
    subst L
    constructor
    · apply Nat.lt_size.mp
      omega
    · exact Nat.lt_size_self n
  · rintro ⟨hlo, hhi⟩
    exact level25_size_eq_of_shell hlo hhi

/-- Negated form of the exact size/shell characterization. -/
theorem level25_size_ne_iff_not_shell {n L : ℕ} (hL : 1 ≤ L) :
    Nat.size n ≠ L ↔ ¬(2 ^ (L - 1) ≤ n ∧ n < 2 ^ L) :=
  not_congr (level25_size_eq_iff_shell hL)

/-- A positive natural divisible by `d` is at least `d`. -/
theorem level25_le_of_dvd {d x : ℕ} (hx : 0 < x) (hd : d ∣ x) : d ≤ x :=
  Nat.le_of_dvd hx hd

/-- No positive natural strictly below `d` is divisible by `d`. -/
theorem level25_not_dvd_of_pos_of_lt {d x : ℕ}
    (hx : 0 < x) (hlt : x < d) : ¬d ∣ x := by
  intro hd
  have hle : d ≤ x := Nat.le_of_dvd hx hd
  omega

/-- Divisibility of `x + 1` by a power of two supplies the matching lower
bound, without any separate positivity proof at the use site. -/
theorem level25_two_pow_le_of_dvd_add_one {x m : ℕ}
    (hd : 2 ^ m ∣ x + 1) : 2 ^ m ≤ x + 1 :=
  Nat.le_of_dvd (by omega) hd

/-- If only a non-strict upper bound is available, positive divisibility
forces equality at the divisor rather than a contradiction. -/
theorem level25_eq_of_dvd_of_le {d x : ℕ}
    (hx : 0 < x) (hle : x ≤ d) (hd : d ∣ x) : x = d :=
  Nat.le_antisymm hle (Nat.le_of_dvd hx hd)

/-- The strict upper-bound/divisibility contradiction needed for all-true
suffixes, packaged without natural subtraction. -/
theorem level25_not_two_pow_dvd_add_one_of_lt {x m : ℕ}
    (hlt : x + 1 < 2 ^ m) : ¬2 ^ m ∣ x + 1 := by
  intro hd
  have hle : 2 ^ m ≤ x + 1 := level25_two_pow_le_of_dvd_add_one hd
  omega

/-- Integer analogue of the positive-dividend divisor bound. -/
theorem level25_int_not_dvd_of_pos_of_lt {d x : ℤ}
    (hx : 0 < x) (hlt : x < d) : ¬d ∣ x := by
  intro hd
  have hle : d ≤ x := Int.le_of_dvd hx hd
  exact (not_lt_of_ge hle) hlt

/-- Cast a natural affine equality to the integers without introducing
subtraction or changing any term. -/
theorem level25_int_affine_of_nat {p q x n c : ℕ}
    (h : p * x = q * n + c) :
    (p : ℤ) * (x : ℤ) = (q : ℤ) * (n : ℤ) + (c : ℤ) := by
  exact_mod_cast h

/-- Exact integer form of the sealed Level24 accelerated affine identity. -/
theorem level25_affine_identity_int (n k : ℕ) :
    (2 : ℤ) ^ k * (acceleratedOrbit n k : ℤ) =
      (3 : ℤ) ^ cycleOdds n k * (n : ℤ) + (cycleCorrection n k : ℤ) := by
  have h := congrArg (fun x : ℕ => (x : ℤ)) (affine_identity n k)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using h

/-- The correction cap casts to integer subtraction; no side condition on
`S ≤ k` is needed because the elapsed-time exponent remains `k - S` on both
sides.  The natural subtraction `3 ^ S - 2 ^ S` is licensed by `2 ≤ 3`. -/
theorem level25_correctionCap_cast (S k : ℕ) :
    (((3 ^ S - 2 ^ S) * 2 ^ (k - S) : ℕ) : ℤ) =
      ((3 : ℤ) ^ S - 2 ^ S) * 2 ^ (k - S) := by
  have h23 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
  simp only [Nat.cast_mul, Nat.cast_sub h23, Nat.cast_pow, Nat.cast_ofNat]

/-- Cast the natural affine gap to an integer gap under its exact order
hypothesis. -/
theorem level25_affineGap_cast {S k : ℕ} (hgap : 3 ^ S ≤ 2 ^ k) :
    ((2 ^ k - 3 ^ S : ℕ) : ℤ) = (2 : ℤ) ^ k - (3 : ℤ) ^ S := by
  simp only [Nat.cast_sub hgap, Nat.cast_pow, Nat.cast_ofNat]

/-- Reassemble a power of two after splitting its exponent, avoiding any
truncated additive correction. -/
theorem level25_two_pow_sub_mul {S k : ℕ} (hSk : S ≤ k) :
    2 ^ (k - S) * 2 ^ S = 2 ^ k := by
  rw [← pow_add, Nat.sub_add_cancel hSk]

/-- Boundary certificate: the full size/shell equivalence cannot drop
`1 ≤ L`; its left side is true and its right side false at `n = L = 0`. -/
theorem level25_audit_shell_equivalence_needs_positive_L :
    Nat.size 0 = 0 ∧ ¬(2 ^ (0 - 1) ≤ 0 ∧ 0 < 2 ^ (0 : ℕ)) := by decide

/-- Boundary certificate: the upper shell inequality alone does not determine
size; here `0 < 2 ^ 2` but `Nat.size 0 ≠ 2`. -/
theorem level25_audit_shell_needs_lower_bound :
    0 < 2 ^ (2 : ℕ) ∧ Nat.size 0 ≠ 2 := by decide

/-- Boundary certificate: the lower shell inequality alone does not determine
size; here `2 ^ (2 - 1) ≤ 4` but `Nat.size 4 ≠ 2`. -/
theorem level25_audit_shell_needs_upper_bound :
    2 ^ (2 - 1) ≤ (4 : ℕ) ∧ Nat.size 4 ≠ 2 := by decide

/-- Boundary certificate: positivity of the dividend is essential to the
divisor lower bound, since every natural divides zero. -/
theorem level25_audit_divisor_bound_needs_positive_dividend :
    (2 : ℕ) ∣ 0 ∧ ¬2 ≤ 0 := by decide

/-- Boundary certificate: strictness of `x + 1 < 2 ^ m` cannot be relaxed to
`≤`; equality at `x = 7`, `m = 3` is compatible with divisibility. -/
theorem level25_audit_power_bound_must_be_strict :
    7 + 1 ≤ 2 ^ (3 : ℕ) ∧ 2 ^ (3 : ℕ) ∣ 7 + 1 := by decide

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Gauss reconstruction computes the input modulo the word modulus, without
any binary-size hypothesis. -/
theorem gaussCanonicalResidue_parityWord_mod (n k : ℕ) :
    gaussCanonicalResidue (parityWord n k) = n % 2 ^ k := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
  · have hzero : 2 ^ k * acceleratedOrbit n k ≡ 0 [MOD 2 ^ k] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨acceleratedOrbit n k, rfl⟩
    have hrecCycle : 3 ^ cycleOdds n k * n + cycleCorrection n k ≡
        0 [MOD 2 ^ k] := by
      rw [← affine_identity n k]
      exact hzero
    have hrec : 3 ^ (List.count true (parityWord n k)) * n +
        wordCorrection (parityWord n k) ≡ 0 [MOD 2 ^ k] := by
      simpa only [cycleOdds_eq_count_true, cycleCorrection_eq_wordCorrection] using
        hrecCycle
    have hmod := ((Nat.mod_modEq n (2 ^ k)).mul_left
      (3 ^ (List.count true (parityWord n k)))).add_right
        (wordCorrection (parityWord n k))
    simpa only [parityWord_length] using hmod.trans hrec
  · simpa only [parityWord_length] using
      (Nat.mod_lt n (by positivity : 0 < 2 ^ k))

/-- Two inputs have the same length-`k` parity word exactly when they agree
modulo `2^k`. -/
theorem parityWord_eq_parityWord_iff_modEq (n m k : ℕ) :
    parityWord n k = parityWord m k ↔ n ≡ m [MOD 2 ^ k] := by
  constructor
  · intro h
    have hr := congrArg gaussCanonicalResidue h
    rw [gaussCanonicalResidue_parityWord_mod,
      gaussCanonicalResidue_parityWord_mod] at hr
    exact hr
  · intro h
    have hR : gaussCanonicalResidue (parityWord n k) =
        gaussCanonicalResidue (parityWord m k) := by
      rw [gaussCanonicalResidue_parityWord_mod,
        gaussCanonicalResidue_parityWord_mod]
      exact h
    calc
      parityWord n k =
          parityWord (gaussCanonicalResidue (parityWord n k)) k := by
        symm
        simpa only [parityWord_length] using
          parityWord_gaussCanonicalResidue (parityWord n k)
      _ = parityWord (gaussCanonicalResidue (parityWord m k)) k := by rw [hR]
      _ = parityWord m k := by
        simpa only [parityWord_length] using
          parityWord_gaussCanonicalResidue (parityWord m k)

/-- Length-`k` parity words are injective on the canonical interval. -/
theorem parityWord_injective_of_lt_two_pow {n m k : ℕ}
    (hn : n < 2 ^ k) (hm : m < 2 ^ k)
    (h : parityWord n k = parityWord m k) : n = m :=
  ((parityWord_eq_parityWord_iff_modEq n m k).mp h).eq_of_lt_of_lt hn hm

/-- The Gauss residue is the explicit canonical inverse of the parity-word
map: an arbitrary word is realized exactly by its residue's congruence class. -/
theorem parityWord_eq_iff_modEq_gaussCanonicalResidue (n : ℕ) (w : List Bool) :
    parityWord n w.length = w ↔
      n ≡ gaussCanonicalResidue w [MOD 2 ^ w.length] := by
  constructor
  · intro h
    have hr := gaussCanonicalResidue_parityWord_mod n w.length
    rw [h] at hr
    change n % 2 ^ w.length = gaussCanonicalResidue w % 2 ^ w.length
    rw [Nat.mod_eq_of_lt (gaussCanonicalResidue_lt w)]
    exact hr.symm
  · intro h
    calc
      parityWord n w.length = parityWord (gaussCanonicalResidue w) w.length :=
        (parityWord_eq_parityWord_iff_modEq n (gaussCanonicalResidue w)
          w.length).mpr h
      _ = w := parityWord_gaussCanonicalResidue w

/-- A parity word at time `j+k` splits into the prefix and the word of the
orbit at time `j`. -/
theorem parityWord_add (n j k : ℕ) :
    parityWord n (j + k) =
      parityWord n j ++ parityWord (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        parityWord n (j + (k + 1)) =
            parityWord n (j + k) ++ [parityVector n (j + k)] := by
          rw [show j + (k + 1) = (j + k) + 1 by omega, parityWord_succ]
        _ = (parityWord n j ++ parityWord (acceleratedOrbit n j) k) ++
            [parityVector n (j + k)] := by rw [ih]
        _ = parityWord n j ++ parityWord (acceleratedOrbit n j) (k + 1) := by
          simp only [parityWord_succ, ← List.append_assoc, parityVector,
            acceleratedOrbit_add]

/-- With the first block fixed, a second copy of `w` occurs exactly when the
time-`w.length` orbit returns to the Gauss residue modulo the block modulus. -/
theorem parityWord_double_iff_modEq_orbit {n : ℕ} (w : List Bool)
    (hfirst : parityWord n w.length = w) :
    parityWord n (w.length + w.length) = w ++ w ↔
      acceleratedOrbit n w.length ≡ gaussCanonicalResidue w
        [MOD 2 ^ w.length] := by
  rw [parityWord_add, hfirst, List.append_right_inj]
  exact parityWord_eq_iff_modEq_gaussCanonicalResidue
    (acceleratedOrbit n w.length) w

/-- Exact affine transport across all lifts of one parity-word residue.  The
formula is additive and uses no truncated subtraction. -/
theorem acceleratedOrbit_eq_of_parityWord {n k : ℕ} {w : List Bool}
    (hword : parityWord n k = w) :
    acceleratedOrbit n k =
      acceleratedOrbit (gaussCanonicalResidue w) k +
        3 ^ (List.count true w) * (n / 2 ^ k) := by
  have hlen : w.length = k := by
    simp only [← hword, parityWord_length]
  have hR : gaussCanonicalResidue w = n % 2 ^ k := by
    rw [← hword]
    exact gaussCanonicalResidue_parityWord_mod n k
  have hwordR : parityWord (gaussCanonicalResidue w) k = w := by
    rw [← hlen]
    exact parityWord_gaussCanonicalResidue w
  have hS : cycleOdds n k = List.count true w := by
    rw [cycleOdds_eq_count_true, hword]
  have hC : cycleCorrection n k = wordCorrection w := by
    rw [cycleCorrection_eq_wordCorrection, hword]
  have hSR : cycleOdds (gaussCanonicalResidue w) k = List.count true w := by
    rw [cycleOdds_eq_count_true, hwordR]
  have hCR : cycleCorrection (gaussCanonicalResidue w) k = wordCorrection w := by
    rw [cycleCorrection_eq_wordCorrection, hwordR]
  have hdecomp : n = gaussCanonicalResidue w + 2 ^ k * (n / 2 ^ k) := by
    calc
      n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
      _ = gaussCanonicalResidue w + 2 ^ k * (n / 2 ^ k) := by
        rw [← hR]
        ring
  have haffR : 2 ^ k * acceleratedOrbit (gaussCanonicalResidue w) k =
      3 ^ (List.count true w) * gaussCanonicalResidue w + wordCorrection w := by
    calc
      2 ^ k * acceleratedOrbit (gaussCanonicalResidue w) k =
          3 ^ cycleOdds (gaussCanonicalResidue w) k * gaussCanonicalResidue w +
            cycleCorrection (gaussCanonicalResidue w) k :=
        affine_identity (gaussCanonicalResidue w) k
      _ = 3 ^ (List.count true w) * gaussCanonicalResidue w +
          wordCorrection w := by rw [hSR, hCR]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k)
  calc
    2 ^ k * acceleratedOrbit n k =
        3 ^ cycleOdds n k * n + cycleCorrection n k := affine_identity n k
    _ = 3 ^ (List.count true w) * n + wordCorrection w := by rw [hS, hC]
    _ = 3 ^ (List.count true w) *
        (gaussCanonicalResidue w + 2 ^ k * (n / 2 ^ k)) + wordCorrection w := by
      rw [← hdecomp]
    _ = (3 ^ (List.count true w) * gaussCanonicalResidue w + wordCorrection w) +
        2 ^ k * (3 ^ (List.count true w) * (n / 2 ^ k)) := by ring
    _ = 2 ^ k * acceleratedOrbit (gaussCanonicalResidue w) k +
        2 ^ k * (3 ^ (List.count true w) * (n / 2 ^ k)) := by rw [← haffR]
    _ = 2 ^ k * (acceleratedOrbit (gaussCanonicalResidue w) k +
        3 ^ (List.count true w) * (n / 2 ^ k)) := by ring

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Small independent kernel certificate: zero has three even inputs. -/
theorem parityWord_zero_three :
    parityWord 0 3 = [false, false, false] := by decide

/-- Small independent kernel certificate: eight has the same three inputs. -/
theorem parityWord_eight_three :
    parityWord 8 3 = [false, false, false] := by decide

/-- Reconstruction at unbounded input returns the residue, not the input. -/
theorem gaussCanonicalResidue_parityWord_eight_three :
    gaussCanonicalResidue (parityWord 8 3) = 0 := by decide

/-- The unbounded injectivity strengthening is false already at depth three. -/
theorem parityWord_unbounded_injectivity_counterexample :
    parityWord 0 3 = parityWord 8 3 ∧ 0 ≠ 8 := by decide

/-- The unbounded reconstruction strengthening is false at the same input. -/
theorem not_gaussCanonicalResidue_parityWord_eq_self_unbounded :
    ¬ ∀ n k : ℕ, gaussCanonicalResidue (parityWord n k) = n := by
  intro h
  have h8 := h 8 3
  rw [gaussCanonicalResidue_parityWord_eight_three] at h8
  norm_num at h8

end CollatzGaussClosure


-- Append after the renamed Level 24 API.  No Lean/Lake invocation was made.
-- The namespace below assumes the autonomous base rename CollatzGaussClosure
-- to CollatzGaussClosure.

namespace CollatzGaussClosure

/-- A parity word at time `k + m` splits into its prefix and the word of the
time-`k` orbit. -/
theorem parityWord_add_25 (n k m : ℕ) :
    parityWord n (k + m) = parityWord n k ++ parityWord (acceleratedOrbit n k) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hbit : parityVector n (k + m) =
          parityVector (acceleratedOrbit n k) m := by
        simpa [parityVector] using congrArg parityBit (acceleratedOrbit_add n k m)
      rw [show k + (m + 1) = (k + m) + 1 by omega,
        parityWord_succ n (k + m), ih,
        parityWord_succ (acceleratedOrbit n k) m, hbit, List.append_assoc]

/-- The correction has a subtraction-free geometric cap. -/
theorem cycleCorrection_add_two_pow_le_three_pow_25 (n k : ℕ) :
    cycleCorrection n k + 2 ^ k ≤ 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases h : Even (acceleratedOrbit n k)
      · simp only [cycleCorrection, h, ↓reduceIte, pow_succ]
        have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
        omega
      · simp only [cycleCorrection, h, ↓reduceIte, pow_succ]
        nlinarith [ih]

/-- An all-`true` parity word of length `m` forces `n + 1` to be divisible by
`2^m`.  The proof uses only the affine and Gauss congruences and coprime
cancellation; no binary-size hypothesis is needed. -/
theorem two_pow_dvd_add_one_of_parityWord_eq_replicate_true_25 {n m : ℕ}
    (hword : parityWord n m = List.replicate m true) :
    2 ^ m ∣ n + 1 := by
  have hxmod : 3 ^ cycleOdds n m * n + cycleCorrection n m ≡
      0 [MOD 2 ^ m] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    exact ⟨acceleratedOrbit n m, (affine_identity n m).symm⟩
  rw [cycleOdds_eq_count_true, cycleCorrection_eq_wordCorrection, hword,
    List.count_replicate_self] at hxmod
  have hrmod := gaussCanonicalResidue_modEq (List.replicate m true)
  rw [List.count_replicate_self, gaussCanonicalResidue_replicate_true,
    List.length_replicate] at hrmod
  have hmul : 3 ^ m * n ≡ 3 ^ m * (2 ^ m - 1) [MOD 2 ^ m] :=
    Nat.ModEq.add_right_cancel' (wordCorrection (List.replicate m true))
      (hxmod.trans hrmod.symm)
  have hcop : Nat.gcd (2 ^ m) (3 ^ m) = 1 := by
    rw [Nat.gcd_comm]
    exact three_pow_coprime_two_pow m m
  have hmod : n ≡ 2 ^ m - 1 [MOD 2 ^ m] :=
    Nat.ModEq.cancel_left_of_coprime hcop hmul
  have hp : 0 < 2 ^ m := by positivity
  have hzero : (2 ^ m - 1) + 1 ≡ 0 [MOD 2 ^ m] := by
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.modulus_modEq_zero
  exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right 1 hmod).trans hzero)

/-- The affine identity and the additive correction cap give a coarse bound on
`orbit + 1`, with no truncated subtraction. -/
theorem two_pow_mul_orbit_add_one_le_25 (n k : ℕ) :
    2 ^ k * (acceleratedOrbit n k + 1) ≤ 3 ^ k * (n + 1) := by
  have hS : cycleOdds n k ≤ k := cycleOdds_le n k
  have hthree : 3 ^ cycleOdds n k ≤ 3 ^ k :=
    Nat.pow_le_pow_right (by decide) hS
  have hcorrection := cycleCorrection_add_two_pow_le_three_pow_25 n k
  calc
    2 ^ k * (acceleratedOrbit n k + 1) =
        3 ^ cycleOdds n k * n + (cycleCorrection n k + 2 ^ k) := by
      simp only [mul_add, mul_one, affine_identity, Nat.add_assoc]
    _ ≤ 3 ^ k * n + 3 ^ k :=
      Nat.add_le_add (Nat.mul_le_mul_right n hthree) hcorrection
    _ = 3 ^ k * (n + 1) := by rw [mul_add, mul_one]

/-- Arithmetic core of the suffix escape.  A canonical full parity word with a
sufficiently long all-`true` suffix cannot start below `2^L`. -/
theorem not_lt_two_pow_of_parityWord_append_replicate_true_25
    {n : ℕ} {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hm : k0 + L + 1 ≤ m)
    (hword : parityWord n (k0 + m) = w0 ++ List.replicate m true)
    (hn : n < 2 ^ L) : False := by
  have hcat : parityWord n k0 ++ parityWord (acceleratedOrbit n k0) m =
      w0 ++ List.replicate m true :=
    (parityWord_add_25 n k0 m).symm.trans hword
  have hlen : (parityWord n k0).length = w0.length := by simp [hw0]
  have hsuffix : parityWord (acceleratedOrbit n k0) m = List.replicate m true :=
    (List.append_inj hcat hlen).2
  have hdvd : 2 ^ m ∣ acceleratedOrbit n k0 + 1 :=
    two_pow_dvd_add_one_of_parityWord_eq_replicate_true_25 hsuffix
  have hlow : 2 ^ m ≤ acceleratedOrbit n k0 + 1 :=
    Nat.le_of_dvd (by omega) hdvd
  have hpowlow : 2 ^ (k0 + m) ≤ 2 ^ k0 * (acceleratedOrbit n k0 + 1) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hlow
  have hthree : 3 ^ k0 ≤ 2 ^ (2 * k0) := by
    calc
      3 ^ k0 ≤ 4 ^ k0 := Nat.pow_le_pow_left (by decide) k0
      _ = (2 ^ 2) ^ k0 := by norm_num
      _ = 2 ^ (2 * k0) := (pow_mul 2 2 k0).symm
  have hn1 : n + 1 ≤ 2 ^ L := by omega
  have hupper : 2 ^ k0 * (acceleratedOrbit n k0 + 1) ≤ 2 ^ (2 * k0 + L) := by
    calc
      2 ^ k0 * (acceleratedOrbit n k0 + 1) ≤ 3 ^ k0 * (n + 1) :=
        two_pow_mul_orbit_add_one_le_25 n k0
      _ ≤ 3 ^ k0 * 2 ^ L := Nat.mul_le_mul_left _ hn1
      _ ≤ 2 ^ (2 * k0) * 2 ^ L := Nat.mul_le_mul_right _ hthree
      _ = 2 ^ (2 * k0 + L) := by rw [pow_add]
  have hexponent : 2 * k0 + L < k0 + m := by omega
  have hstrict : 2 ^ (2 * k0 + L) < 2 ^ (k0 + m) :=
    Nat.pow_lt_pow_right (by decide) hexponent
  exact (not_lt_of_ge (hpowlow.trans hupper)) hstrict

/-- Sharp uniform cutoff for an arbitrary prefix followed by an all-`true`
suffix.  In particular the final residue is outside every shell below `2^L`. -/
theorem two_pow_le_gaussCanonicalResidue_append_replicate_true_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hm : k0 + L + 1 ≤ m) :
    2 ^ L ≤ gaussCanonicalResidue (w0 ++ List.replicate m true) := by
  by_contra! hn
  apply not_lt_two_pow_of_parityWord_append_replicate_true_25 hw0 hm ?_ hn
  have hword := parityWord_gaussCanonicalResidue (w0 ++ List.replicate m true)
  simpa [hw0] using hword

/-- Strong size-shell form, with a cutoff strictly smaller than the requested
Level 25 cutoff. -/
theorem gaussCanonicalResidue_append_replicate_true_size_ne_strong_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hL : 2 ≤ L) (hm : k0 + L + 1 ≤ m) :
    Nat.size (gaussCanonicalResidue (w0 ++ List.replicate m true)) ≠ L := by
  have hge := two_pow_le_gaussCanonicalResidue_append_replicate_true_25 hw0 hm
  intro hsize
  have hlt := (size_bounds hsize (by omega)).2
  exact (not_lt_of_ge hge) hlt

/-- Requested Level 25 uniform all-`true` suffix escape. -/
theorem gaussCanonicalResidue_append_replicate_true_size_ne_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hL : 2 ≤ L) (hm : 3 * k0 + L + 2 ≤ m) :
    Nat.size (gaussCanonicalResidue (w0 ++ List.replicate m true)) ≠ L := by
  apply gaussCanonicalResidue_append_replicate_true_size_ne_strong_25 hw0 hL
  omega

/-- Equivalent open-shell formulation at the stronger cutoff. -/
theorem gaussCanonicalResidue_append_replicate_true_not_mem_shell_25
    {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hm : k0 + L + 1 ≤ m) :
    ¬ (2 ^ (L - 1) ≤ gaussCanonicalResidue (w0 ++ List.replicate m true) ∧
      gaussCanonicalResidue (w0 ++ List.replicate m true) < 2 ^ L) := by
  rintro ⟨-, hlt⟩
  exact (not_lt_of_ge
    (two_pow_le_gaussCanonicalResidue_append_replicate_true_25 hw0 hm)) hlt

/-- The strengthened cutoff cannot be weakened to `m ≥ k0 + L`: at `k0 = 0`,
`L = m = 2`, the residue is `3`, whose binary size is `2`. -/
theorem audit_suffix_escape_weakening_k0_zero_L2_25 :
    gaussCanonicalResidue ([] ++ List.replicate 2 true) = 3 ∧
      Nat.size 3 = 2 ∧ (2 : ℕ) = 0 + 2 := by
  have hR : gaussCanonicalResidue (List.replicate 2 true) = 3 := by
    norm_num [gaussCanonicalResidue_replicate_true]
  rw [List.nil_append, hR]
  decide

end CollatzGaussClosure


-- Integration fragment for the autonomous Level25 file.
-- Append after the sealed Level24 Gauss API; this reopens its namespace.
-- The surrounding file owns its library header and options.

namespace CollatzGaussClosure

def periodicBlockRepeat (u : List Bool) : ℕ → List Bool
  | 0 => []
  | t + 1 => periodicBlockRepeat u t ++ u

def periodicPrefix (u : List Bool) (k : ℕ) : List Bool :=
  periodicBlockRepeat u (k / u.length) ++ u.take (k % u.length)

theorem foldl_wordNext_snd_periodic (v : List Bool) (tc : ℕ × ℕ) :
    (v.foldl wordNext tc).2 =
      3 ^ (List.count true v) * tc.2 + 2 ^ tc.1 * wordCorrection v := by
  induction v generalizing tc with
  | nil => simp [wordCorrection, wordData]
  | cons b v ih =>
      change (v.foldl wordNext (wordNext tc b)).2 =
        3 ^ (List.count true (b :: v)) * tc.2 +
          2 ^ tc.1 * (v.foldl wordNext (wordNext (0, 0) b)).2
      rw [ih (wordNext tc b), ih (wordNext (0, 0) b)]
      cases b <;> simp [wordNext, pow_succ] <;> ring

theorem wordCorrection_append_periodic (w v : List Bool) :
    wordCorrection (w ++ v) =
      3 ^ (List.count true v) * wordCorrection w +
        2 ^ w.length * wordCorrection v := by
  simp only [wordCorrection, wordData, List.foldl_append]
  rw [foldl_wordNext_snd_periodic, foldl_wordNext_fst]
  simp
  rfl

@[simp] theorem periodicBlockRepeat_nil (u : List Bool) :
    periodicBlockRepeat u 0 = [] := rfl

theorem periodicBlockRepeat_succ (u : List Bool) (t : ℕ) :
    periodicBlockRepeat u (t + 1) = periodicBlockRepeat u t ++ u := rfl

theorem periodicBlockRepeat_length (u : List Bool) :
    ∀ t : ℕ, (periodicBlockRepeat u t).length = t * u.length := by
  intro t
  induction t with
  | zero => simp [periodicBlockRepeat]
  | succ t ih => simp [periodicBlockRepeat, ih, Nat.succ_mul]

theorem periodicBlockRepeat_count (u : List Bool) :
    ∀ t : ℕ, List.count true (periodicBlockRepeat u t) =
      t * List.count true u := by
  intro t
  induction t with
  | zero => simp [periodicBlockRepeat]
  | succ t ih => simp [periodicBlockRepeat, ih, List.count_append, Nat.succ_mul]

theorem periodicBlockRepeat_correction_add (u : List Bool) (d : ℕ)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9) :
    ∀ t : ℕ, wordCorrection (periodicBlockRepeat u t) +
      d * 2 ^ (t * u.length) = d * 9 ^ t := by
  intro t
  induction t with
  | zero => simp [periodicBlockRepeat]
  | succ t ih =>
      calc
        wordCorrection (periodicBlockRepeat u (t + 1)) +
            d * 2 ^ ((t + 1) * u.length) =
          9 * wordCorrection (periodicBlockRepeat u t) +
            2 ^ (t * u.length) * (wordCorrection u + d * 2 ^ u.length) := by
              rw [periodicBlockRepeat, wordCorrection_append_periodic,
                periodicBlockRepeat_length, huCount]
              rw [Nat.succ_mul, pow_add]
              ring
        _ = 9 * wordCorrection (periodicBlockRepeat u t) +
            2 ^ (t * u.length) * (d * 9) := by rw [huCorr]
        _ = 9 * (wordCorrection (periodicBlockRepeat u t) +
            d * 2 ^ (t * u.length)) := by ring
        _ = 9 * (d * 9 ^ t) := by rw [ih]
        _ = d * 9 ^ (t + 1) := by rw [pow_succ]; ring

theorem periodicBlockRepeat_append_residue_dvd
    (u v : List Bool) (d e t : ℕ)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hv : 3 ^ (List.count true v) * d =
      wordCorrection v + 2 ^ v.length * e) :
    2 ^ (t * u.length + v.length) ∣
      gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d := by
  have hlen : (periodicBlockRepeat u t ++ v).length =
      t * u.length + v.length := by
    rw [List.length_append, periodicBlockRepeat_length]
  have hcount : List.count true (periodicBlockRepeat u t ++ v) =
      2 * t + List.count true v := by
    rw [List.count_append, periodicBlockRepeat_count, huCount]
    omega
  have hCw : wordCorrection (periodicBlockRepeat u t ++ v) =
      3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
        2 ^ (t * u.length) * wordCorrection v := by
    rw [wordCorrection_append_periodic, periodicBlockRepeat_length]
  have hCblock := periodicBlockRepeat_correction_add u d huCount huCorr t
  have hGauss := gaussCanonicalResidue_modEq (periodicBlockRepeat u t ++ v)
  rw [hlen, hcount, hCw] at hGauss
  have hH : 2 ^ (t * u.length + v.length) ∣
      3 ^ (2 * t + List.count true v) *
          gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
        (3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * wordCorrection v) :=
    Nat.modEq_zero_iff_dvd.mp hGauss
  have hthree : 3 ^ (2 * t) = 9 ^ t := by
    rw [pow_mul]
    norm_num
  have hkey :
      (3 ^ (2 * t + List.count true v) *
          gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
        (3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * wordCorrection v)) +
          2 ^ (t * u.length + v.length) * e =
        3 ^ (2 * t + List.count true v) *
          (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) := by
    calc
      (3 ^ (2 * t + List.count true v) *
          gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
        (3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * wordCorrection v)) +
          2 ^ (t * u.length + v.length) * e =
        3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) *
            (wordCorrection v + 2 ^ v.length * e) := by
              rw [pow_add]
              ring
      _ = 3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) * wordCorrection (periodicBlockRepeat u t) +
          2 ^ (t * u.length) * (3 ^ (List.count true v) * d) := by rw [← hv]
      _ = 3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) *
            (wordCorrection (periodicBlockRepeat u t) +
              d * 2 ^ (t * u.length)) := by ring
      _ = 3 ^ (2 * t + List.count true v) *
            gaussCanonicalResidue (periodicBlockRepeat u t ++ v) +
          3 ^ (List.count true v) * (d * 9 ^ t) := by rw [hCblock]
      _ = 3 ^ (2 * t + List.count true v) *
          (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) := by
            rw [← hthree, pow_add]
            ring
  have hX : 2 ^ (t * u.length + v.length) ∣
      3 ^ (2 * t + List.count true v) *
        (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) := by
    rw [← hkey]
    exact dvd_add hH (dvd_mul_right _ _)
  have hcop : Nat.gcd (2 ^ (t * u.length + v.length))
      (3 ^ (2 * t + List.count true v)) = 1 := by
    rw [Nat.gcd_comm]
    exact three_pow_coprime_two_pow _ _
  have hmod : 3 ^ (2 * t + List.count true v) *
        (gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d) ≡
      3 ^ (2 * t + List.count true v) * 0
        [MOD 2 ^ (t * u.length + v.length)] := by
    simpa using Nat.modEq_zero_iff_dvd.mpr hX
  have hdmod : gaussCanonicalResidue (periodicBlockRepeat u t ++ v) + d ≡
      0 [MOD 2 ^ (t * u.length + v.length)] := by
    have hcancel := Nat.ModEq.cancel_left_of_coprime hcop hmod
    simpa using hcancel
  exact Nat.modEq_zero_iff_dvd.mp hdmod

theorem periodicPrefix_length (u : List Bool) (hp : 0 < u.length) (k : ℕ) :
    (periodicPrefix u k).length = k := by
  have hr : k % u.length < u.length := Nat.mod_lt _ hp
  rw [periodicPrefix, List.length_append, periodicBlockRepeat_length,
    List.length_take, Nat.min_eq_left hr.le]
  exact Nat.div_add_mod' k u.length

theorem periodicPrefix_residue_dvd (u : List Bool) (d : ℕ)
    (hp : 0 < u.length)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix u k) + d := by
  have hr : k % u.length < u.length := Nat.mod_lt _ hp
  obtain ⟨e, he⟩ := hprefix (k % u.length) hr
  have hv : 3 ^ (List.count true (u.take (k % u.length))) * d =
      wordCorrection (u.take (k % u.length)) +
        2 ^ (u.take (k % u.length)).length * e := by
    rw [List.length_take, Nat.min_eq_left hr.le]
    exact he
  have h := periodicBlockRepeat_append_residue_dvd
    u (u.take (k % u.length)) d e (k / u.length) huCount huCorr hv
  rw [List.length_take, Nat.min_eq_left hr.le, Nat.div_add_mod'] at h
  exact h

theorem periodicPrefix_residue_eq_bound (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {N k : ℕ} (hN : gaussCanonicalResidue (periodicPrefix u k) = N) :
    2 ^ k ≤ N + d := by
  rw [← hN]
  exact Nat.le_of_dvd (by omega)
    (periodicPrefix_residue_dvd u d hp huCount huCorr hprefix k)

theorem periodicPrefix_residue_add_eq (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {k : ℕ} (hdk : d ≤ 2 ^ k) :
    gaussCanonicalResidue (periodicPrefix u k) + d = 2 ^ k := by
  have hlt := gaussCanonicalResidue_lt (periodicPrefix u k)
  rw [periodicPrefix_length u hp k] at hlt
  apply Nat.eq_of_dvd_of_lt_two_mul (by omega)
    (periodicPrefix_residue_dvd u d hp huCount huCorr hprefix k)
  calc
    gaussCanonicalResidue (periodicPrefix u k) + d < 2 ^ k + d :=
      Nat.add_lt_add_right hlt d
    _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left hdk _
    _ = 2 * 2 ^ k := by ring

theorem periodicPrefix_residue_eq_inj (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {N j k : ℕ} (hdj : d ≤ 2 ^ j) (hdk : d ≤ 2 ^ k)
    (hj : gaussCanonicalResidue (periodicPrefix u j) = N)
    (hk : gaussCanonicalResidue (periodicPrefix u k) = N) : j = k := by
  have hj' := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdj
  have hk' := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdk
  rw [hj] at hj'
  rw [hk] at hk'
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  exact hj'.symm.trans hk'

theorem periodicPrefix_shell_escape (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {L k : ℕ} (hcut : 2 ^ L + d ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix u k) := by
  have hdk : d ≤ 2 ^ k := by
    have hL : 0 < 2 ^ L := by positivity
    omega
  have h := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdk
  omega

theorem periodicPrefix_mem_own_shell (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {k : ℕ} (hk : 1 ≤ k) (hdd : 2 * d ≤ 2 ^ k) :
    2 ^ (k - 1) ≤ gaussCanonicalResidue (periodicPrefix u k) ∧
      gaussCanonicalResidue (periodicPrefix u k) < 2 ^ k := by
  have hdk : d ≤ 2 ^ k := by omega
  have h := periodicPrefix_residue_add_eq u d hp hd huCount huCorr hprefix hdk
  have hlt := gaussCanonicalResidue_lt (periodicPrefix u k)
  rw [periodicPrefix_length u hp k] at hlt
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    calc
      2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 2 ^ (k - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (k - 1) := by ring
  constructor <;> omega

theorem periodicPrefix_size (u : List Bool) (d : ℕ)
    (hp : 0 < u.length) (hd : 0 < d)
    (huCount : List.count true u = 2)
    (huCorr : wordCorrection u + d * 2 ^ u.length = d * 9)
    (hprefix : ∀ r : ℕ, r < u.length → ∃ e : ℕ,
      3 ^ (List.count true (u.take r)) * d =
        wordCorrection (u.take r) + 2 ^ r * e)
    {k : ℕ} (hk : 1 ≤ k) (hdd : 2 * d ≤ 2 ^ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix u k)) = k := by
  have h := periodicPrefix_mem_own_shell u d hp hd huCount huCorr hprefix hk hdd
  have hupper : Nat.size (gaussCanonicalResidue (periodicPrefix u k)) ≤ k :=
    Nat.size_le.mpr h.2
  have hlower : k - 1 < Nat.size (gaussCanonicalResidue (periodicPrefix u k)) :=
    Nat.lt_size.mpr h.1
  omega

theorem periodicBlockRepeat_isRebel (u : List Bool)
    (huCount : List.count true u = 2) (huPow : 2 ^ u.length ≤ 9) (t : ℕ) :
    IsRebelWord (periodicBlockRepeat u t) := by
  unfold IsRebelWord
  rw [periodicBlockRepeat_length, periodicBlockRepeat_count, huCount]
  calc
    2 ^ (t * u.length) = (2 ^ u.length) ^ t := by rw [Nat.mul_comm, pow_mul]
    _ ≤ 9 ^ t := Nat.pow_le_pow_left huPow t
    _ = 3 ^ (t * 2) := by rw [Nat.mul_comm, pow_mul]; norm_num

-- Finite prefix witnesses for the four requested blocks.
theorem periodicPrefixData_TT :
    ∀ r : ℕ, r < [true, true].length → ∃ e : ℕ,
      3 ^ (List.count true ([true, true].take r)) * 1 =
        wordCorrection ([true, true].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 := by simp at hr; omega
  rcases hr' with rfl | rfl
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩

theorem periodicPrefixData_TTF :
    ∀ r : ℕ, r < [true, true, false].length → ∃ e : ℕ,
      3 ^ (List.count true ([true, true, false].take r)) * 5 =
        wordCorrection ([true, true, false].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨10, by decide⟩

theorem periodicPrefixData_TFT :
    ∀ r : ℕ, r < [true, false, true].length → ∃ e : ℕ,
      3 ^ (List.count true ([true, false, true].take r)) * 7 =
        wordCorrection ([true, false, true].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨7, by decide⟩
  · exact ⟨10, by decide⟩
  · exact ⟨5, by decide⟩

theorem periodicPrefixData_FTT :
    ∀ r : ℕ, r < [false, true, true].length → ∃ e : ℕ,
      3 ^ (List.count true ([false, true, true].take r)) * 10 =
        wordCorrection ([false, true, true].take r) + 2 ^ r * e := by
  intro r hr
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 := by simp at hr; omega
  rcases hr' with rfl | rfl | rfl
  · exact ⟨10, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨7, by decide⟩

theorem periodicPrefix_TT_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [true, true] k) + 1 :=
  periodicPrefix_residue_dvd [true, true] 1 (by decide) (by decide) (by decide)
    periodicPrefixData_TT k

theorem periodicPrefix_TTF_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [true, true, false] k) + 5 :=
  periodicPrefix_residue_dvd [true, true, false] 5 (by decide) (by decide) (by decide)
    periodicPrefixData_TTF k

theorem periodicPrefix_TFT_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [true, false, true] k) + 7 :=
  periodicPrefix_residue_dvd [true, false, true] 7 (by decide) (by decide) (by decide)
    periodicPrefixData_TFT k

theorem periodicPrefix_FTT_residue_dvd (k : ℕ) :
    2 ^ k ∣ gaussCanonicalResidue (periodicPrefix [false, true, true] k) + 10 :=
  periodicPrefix_residue_dvd [false, true, true] 10 (by decide) (by decide) (by decide)
    periodicPrefixData_FTT k

theorem periodicPrefix_TT_add_one (k : ℕ) :
    gaussCanonicalResidue (periodicPrefix [true, true] k) + 1 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [true, true] 1 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TT
  have h : 0 < 2 ^ k := by positivity
  omega

theorem periodicPrefix_TTF_add_five {k : ℕ} (hk : 3 ≤ k) :
    gaussCanonicalResidue (periodicPrefix [true, true, false] k) + 5 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [true, true, false] 5 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TTF
  exact (by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TFT_add_seven {k : ℕ} (hk : 3 ≤ k) :
    gaussCanonicalResidue (periodicPrefix [true, false, true] k) + 7 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [true, false, true] 7 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TFT
  exact (by decide : 7 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_FTT_add_ten {k : ℕ} (hk : 4 ≤ k) :
    gaussCanonicalResidue (periodicPrefix [false, true, true] k) + 10 = 2 ^ k := by
  apply periodicPrefix_residue_add_eq [false, true, true] 10 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_FTT
  exact (by decide : 10 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TT_shell_escape {L k : ℕ} (hcut : 2 ^ L + 1 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [true, true] k) :=
  periodicPrefix_shell_escape [true, true] 1 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TT hcut

theorem periodicPrefix_TTF_shell_escape {L k : ℕ} (hcut : 2 ^ L + 5 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [true, true, false] k) :=
  periodicPrefix_shell_escape [true, true, false] 5 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TTF hcut

theorem periodicPrefix_TFT_shell_escape {L k : ℕ} (hcut : 2 ^ L + 7 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [true, false, true] k) :=
  periodicPrefix_shell_escape [true, false, true] 7 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TFT hcut

theorem periodicPrefix_FTT_shell_escape {L k : ℕ} (hcut : 2 ^ L + 10 ≤ 2 ^ k) :
    2 ^ L ≤ gaussCanonicalResidue (periodicPrefix [false, true, true] k) :=
  periodicPrefix_shell_escape [false, true, true] 10 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_FTT hcut

theorem periodicPrefix_TT_size {k : ℕ} (hk : 1 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, true] k)) = k := by
  apply periodicPrefix_size [true, true] 1 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TT hk
  exact (by decide : 2 * 1 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TTF_size {k : ℕ} (hk : 4 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, true, false] k)) = k := by
  apply periodicPrefix_size [true, true, false] 5 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TTF (by omega)
  exact (by decide : 2 * 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_TFT_size {k : ℕ} (hk : 4 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, false, true] k)) = k := by
  apply periodicPrefix_size [true, false, true] 7 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_TFT (by omega)
  exact (by decide : 2 * 7 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicPrefix_FTT_size {k : ℕ} (hk : 5 ≤ k) :
    Nat.size (gaussCanonicalResidue (periodicPrefix [false, true, true] k)) = k := by
  apply periodicPrefix_size [false, true, true] 10 (by decide) (by decide)
    (by decide) (by decide) periodicPrefixData_FTT (by omega)
  exact (by decide : 2 * 10 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by decide) hk)

theorem periodicBlockRepeat_TT_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [true, true] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

theorem periodicBlockRepeat_TTF_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [true, true, false] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

theorem periodicBlockRepeat_TFT_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [true, false, true] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

theorem periodicBlockRepeat_FTT_isRebel (t : ℕ) :
    IsRebelWord (periodicBlockRepeat [false, true, true] t) :=
  periodicBlockRepeat_isRebel _ (by decide) (by decide) t

-- Separate small-horizon certificates; these are not used above.
theorem periodic_residue_eq_of_add_eq {R N d M : ℕ}
    (hR : R + d = M) (hN : N + d = M) : R = N := by
  omega

theorem audit_periodic_TTF_k0 :
    gaussCanonicalResidue (periodicPrefix [true, true, false] 0) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, true, false] 0) (n := 0)
  · decide
  · decide

theorem audit_periodic_TTF_k1 :
    gaussCanonicalResidue (periodicPrefix [true, true, false] 1) = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, true, false] 1) (n := 1)
  · decide
  · decide

theorem audit_periodic_TTF_k2 :
    gaussCanonicalResidue (periodicPrefix [true, true, false] 2) = 3 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, true, false] 2) (n := 3)
  · decide
  · decide

theorem audit_periodic_TFT_k0 :
    gaussCanonicalResidue (periodicPrefix [true, false, true] 0) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, false, true] 0) (n := 0)
  · decide
  · decide

theorem audit_periodic_TFT_k1 :
    gaussCanonicalResidue (periodicPrefix [true, false, true] 1) = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, false, true] 1) (n := 1)
  · decide
  · decide

theorem audit_periodic_TFT_k2 :
    gaussCanonicalResidue (periodicPrefix [true, false, true] 2) = 1 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [true, false, true] 2) (n := 1)
  · decide
  · decide

theorem audit_periodic_FTT_k0 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 0) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 0) (n := 0)
  · decide
  · decide

theorem audit_periodic_FTT_k1 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 1) = 0 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 1) (n := 0)
  · decide
  · decide

theorem audit_periodic_FTT_k2 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 2) = 2 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 2) (n := 2)
  · decide
  · decide

theorem audit_periodic_FTT_k3 :
    gaussCanonicalResidue (periodicPrefix [false, true, true] 3) = 6 := by
  symm
  apply eq_gaussCanonicalResidue_of_modEq
    (w := periodicPrefix [false, true, true] 3) (n := 6)
  · decide
  · decide

theorem audit_periodic_TT_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [true, true] k)) =
      [0, 1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047, 4095] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [true, true] 0) = 0 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 0) (by decide)
  have h1 : gaussCanonicalResidue (periodicPrefix [true, true] 1) = 1 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 1) (by decide)
  have h2 : gaussCanonicalResidue (periodicPrefix [true, true] 2) = 3 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 2) (by decide)
  have h3 : gaussCanonicalResidue (periodicPrefix [true, true] 3) = 7 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 3) (by decide)
  have h4 : gaussCanonicalResidue (periodicPrefix [true, true] 4) = 15 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 4) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [true, true] 5) = 31 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 5) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [true, true] 6) = 63 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 6) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [true, true] 7) = 127 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 7) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [true, true] 8) = 255 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 8) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [true, true] 9) = 511 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 9) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [true, true] 10) = 1023 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 10) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [true, true] 11) = 2047 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 11) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [true, true] 12) = 4095 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TT_add_one 12) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_TTF_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [true, true, false] k)) =
      [0, 1, 3, 3, 11, 27, 59, 123, 251, 507, 1019, 2043, 4091] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [true, true, false] 0) = 0 := by
    exact audit_periodic_TTF_k0
  have h1 : gaussCanonicalResidue (periodicPrefix [true, true, false] 1) = 1 := by
    exact audit_periodic_TTF_k1
  have h2 : gaussCanonicalResidue (periodicPrefix [true, true, false] 2) = 3 := by
    exact audit_periodic_TTF_k2
  have h3 : gaussCanonicalResidue (periodicPrefix [true, true, false] 3) = 3 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 3) (by decide)) (by decide)
  have h4 : gaussCanonicalResidue (periodicPrefix [true, true, false] 4) = 11 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 4) (by decide)) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [true, true, false] 5) = 27 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 5) (by decide)) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [true, true, false] 6) = 59 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 6) (by decide)) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [true, true, false] 7) = 123 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 7) (by decide)) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [true, true, false] 8) = 251 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 8) (by decide)) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [true, true, false] 9) = 507 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 9) (by decide)) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [true, true, false] 10) = 1019 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 10) (by decide)) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [true, true, false] 11) = 2043 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 11) (by decide)) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [true, true, false] 12) = 4091 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 12) (by decide)) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_TFT_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [true, false, true] k)) =
      [0, 1, 1, 1, 9, 25, 57, 121, 249, 505, 1017, 2041, 4089] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [true, false, true] 0) = 0 := by
    exact audit_periodic_TFT_k0
  have h1 : gaussCanonicalResidue (periodicPrefix [true, false, true] 1) = 1 := by
    exact audit_periodic_TFT_k1
  have h2 : gaussCanonicalResidue (periodicPrefix [true, false, true] 2) = 1 := by
    exact audit_periodic_TFT_k2
  have h3 : gaussCanonicalResidue (periodicPrefix [true, false, true] 3) = 1 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 3) (by decide)) (by decide)
  have h4 : gaussCanonicalResidue (periodicPrefix [true, false, true] 4) = 9 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 4) (by decide)) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [true, false, true] 5) = 25 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 5) (by decide)) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [true, false, true] 6) = 57 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 6) (by decide)) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [true, false, true] 7) = 121 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 7) (by decide)) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [true, false, true] 8) = 249 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 8) (by decide)) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [true, false, true] 9) = 505 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 9) (by decide)) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [true, false, true] 10) = 1017 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 10) (by decide)) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [true, false, true] 11) = 2041 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 11) (by decide)) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [true, false, true] 12) = 4089 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 12) (by decide)) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_FTT_residues_through_12 :
    (List.range 13).map (fun k =>
      gaussCanonicalResidue (periodicPrefix [false, true, true] k)) =
      [0, 0, 2, 6, 6, 22, 54, 118, 246, 502, 1014, 2038, 4086] := by
  have h0 : gaussCanonicalResidue (periodicPrefix [false, true, true] 0) = 0 := by
    exact audit_periodic_FTT_k0
  have h1 : gaussCanonicalResidue (periodicPrefix [false, true, true] 1) = 0 := by
    exact audit_periodic_FTT_k1
  have h2 : gaussCanonicalResidue (periodicPrefix [false, true, true] 2) = 2 := by
    exact audit_periodic_FTT_k2
  have h3 : gaussCanonicalResidue (periodicPrefix [false, true, true] 3) = 6 := by
    exact audit_periodic_FTT_k3
  have h4 : gaussCanonicalResidue (periodicPrefix [false, true, true] 4) = 6 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 4) (by decide)) (by decide)
  have h5 : gaussCanonicalResidue (periodicPrefix [false, true, true] 5) = 22 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 5) (by decide)) (by decide)
  have h6 : gaussCanonicalResidue (periodicPrefix [false, true, true] 6) = 54 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 6) (by decide)) (by decide)
  have h7 : gaussCanonicalResidue (periodicPrefix [false, true, true] 7) = 118 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 7) (by decide)) (by decide)
  have h8 : gaussCanonicalResidue (periodicPrefix [false, true, true] 8) = 246 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 8) (by decide)) (by decide)
  have h9 : gaussCanonicalResidue (periodicPrefix [false, true, true] 9) = 502 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 9) (by decide)) (by decide)
  have h10 : gaussCanonicalResidue (periodicPrefix [false, true, true] 10) = 1014 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 10) (by decide)) (by decide)
  have h11 : gaussCanonicalResidue (periodicPrefix [false, true, true] 11) = 2038 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 11) (by decide)) (by decide)
  have h12 : gaussCanonicalResidue (periodicPrefix [false, true, true] 12) = 4086 := by
    exact periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 12) (by decide)) (by decide)
  have hrange : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
  rw [hrange]
  simp only [List.map_cons, List.map_nil]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

theorem audit_periodic_TTF_exact_formula_k2_false :
    ¬ (gaussCanonicalResidue (periodicPrefix [true, true, false] 2) + 5 = 2 ^ 2) := by
  rw [audit_periodic_TTF_k2]
  decide

theorem audit_periodic_TFT_exact_formula_k2_false :
    ¬ (gaussCanonicalResidue (periodicPrefix [true, false, true] 2) + 7 = 2 ^ 2) := by
  rw [audit_periodic_TFT_k2]
  decide

theorem audit_periodic_FTT_exact_formula_k3_false :
    ¬ (gaussCanonicalResidue (periodicPrefix [false, true, true] 3) + 10 = 2 ^ 3) := by
  rw [audit_periodic_FTT_k3]
  decide

theorem audit_periodic_TTF_size_k3_is_two :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, true, false] 3)) = 2 := by
  have hR : gaussCanonicalResidue (periodicPrefix [true, true, false] 3) = 3 :=
    periodic_residue_eq_of_add_eq
      (periodicPrefix_TTF_add_five (k := 3) (by decide)) (by decide)
  rw [hR]
  decide

theorem audit_periodic_TFT_size_k3_is_one :
    Nat.size (gaussCanonicalResidue (periodicPrefix [true, false, true] 3)) = 1 := by
  have hR : gaussCanonicalResidue (periodicPrefix [true, false, true] 3) = 1 :=
    periodic_residue_eq_of_add_eq
      (periodicPrefix_TFT_add_seven (k := 3) (by decide)) (by decide)
  rw [hR]
  decide

theorem audit_periodic_FTT_size_k4_is_three :
    Nat.size (gaussCanonicalResidue (periodicPrefix [false, true, true] 4)) = 3 := by
  have hR : gaussCanonicalResidue (periodicPrefix [false, true, true] 4) = 6 :=
    periodic_residue_eq_of_add_eq
      (periodicPrefix_FTT_add_ten (k := 4) (by decide)) (by decide)
  rw [hR]
  decide

theorem audit_periodic_TT_shell_at_length_eq_L :
    2 ^ (2 - 1) ≤ gaussCanonicalResidue (periodicPrefix [true, true] 2) ∧
      gaussCanonicalResidue (periodicPrefix [true, true] 2) < 2 ^ 2 := by
  have hR : gaussCanonicalResidue (periodicPrefix [true, true] 2) = 3 :=
    periodic_residue_eq_of_add_eq (periodicPrefix_TT_add_one 2) (by decide)
  rw [hR]
  decide

theorem audit_periodic_TFT_prefix_k2_not_rebel :
    ¬ IsRebelWord (periodicPrefix [true, false, true] 2) := by decide

theorem audit_periodic_FTT_prefix_k1_not_rebel :
    ¬ IsRebelWord (periodicPrefix [false, true, true] 1) := by decide

theorem audit_periodic_FTT_prefix_k2_not_rebel :
    ¬ IsRebelWord (periodicPrefix [false, true, true] 2) := by decide

end CollatzGaussClosure


-- Optional audit certificates. Append after the renamed Level24 base.
-- The surrounding file owns `import Mathlib` and its options.

namespace CollatzGaussClosure

/-- Dropping the prefix condition from arbitrary-`N` prefix coherence is
unsound: the tail condition is vacuous here, but the residue is not zero. -/
theorem audit_general_prefix_coherence_counterexample_m8 :
    gaussCanonicalResidue ([true] ++ []) ≠ 0 ∧
      parityWord (acceleratedOrbit 0 1) 0 = [] := by
  have hR : gaussCanonicalResidue ([true] : List Bool) = 1 := by
    simpa using gaussCanonicalResidue_replicate_true 1
  simp [hR]

/-- Even with empty prefix, an arbitrary noncanonical `N` cannot be recovered
from its length-one parity word. -/
theorem audit_uncano_nical_N_counterexample_m8 :
    gaussCanonicalResidue ([false] : List Bool) ≠ 2 ∧
      parityWord 2 1 = [false] := by decide

/-- The original suffix argument cannot infer prefix stationarity merely from
the identity of the final residue with `N`. -/
theorem audit_suffix_route_prefix_not_stationary_m8 :
    gaussCanonicalResidue (([] : List Bool) ++ List.replicate 2 true) = 3 ∧
      gaussCanonicalResidue ([] : List Bool) = 0 := by
  constructor
  · rw [List.nil_append, gaussCanonicalResidue_replicate_true]
    norm_num
  · exact gaussCanonicalResidue_nil

/-- The sharp suffix cutoff cannot be relaxed to `m ≥ k0 + L`: take the empty
prefix and `m = L`. This is a uniform certificate, not a finite test. -/
theorem audit_suffix_sharp_cutoff_m8 (L : ℕ) (hL : 2 ≤ L) :
    2 ^ (L - 1) ≤
        gaussCanonicalResidue (([] : List Bool) ++ List.replicate L true) ∧
      gaussCanonicalResidue (([] : List Bool) ++ List.replicate L true) < 2 ^ L ∧
        L = ([] : List Bool).length + L := by
  rw [List.nil_append, gaussCanonicalResidue_replicate_true]
  have hlt : 2 ^ (L - 1) < 2 ^ L :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hp : 0 < 2 ^ L := by positivity
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    calc
      2 ^ L = 2 ^ ((L - 1) + 1) := by congr 1; omega
      _ = 2 ^ (L - 1) * 2 := by rw [pow_succ]
      _ = 2 * 2 ^ (L - 1) := by ring
  have hge : 2 ^ (L - 1) ≤ 2 ^ L - 1 := by
    rw [hpow]
    have hpos' : 0 < 2 ^ (L - 1) := by positivity
    omega
  have hlt' : 2 ^ L - 1 < 2 ^ L := Nat.sub_lt hp (by decide)
  simp only [List.length_nil, Nat.zero_add]
  exact ⟨hge, hlt', True.intro⟩

/-- Repetition of `[true,false,true]` has a non-rebel proper prefix. -/
theorem audit_periodic_TFT_prefix_not_rebel_m8 :
    ¬ IsRebelWord ([true, false] : List Bool) := by decide

/-- Repetition of `[false,true,true]` already has non-rebel prefixes of lengths
one and two. -/
theorem audit_periodic_FTT_prefixes_not_rebel_m8 :
    ¬ IsRebelWord ([false] : List Bool) ∧
      ¬ IsRebelWord ([false, true] : List Bool) := by decide

/-- Full-block residues for `[true,true,false]` through depth twelve. -/
theorem audit_periodic_TTF_blocks_through_twelve_m8 :
    gaussCanonicalResidue ([true, true, false] : List Bool) = 3 ∧
    gaussCanonicalResidue
      ([true, true, false, true, true, false] : List Bool) = 59 ∧
    gaussCanonicalResidue
      ([true, true, false, true, true, false,
        true, true, false] : List Bool) = 507 ∧
    gaussCanonicalResidue
      ([true, true, false, true, true, false,
        true, true, false, true, true, false] : List Bool) = 4091 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨4, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨76, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨724, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨6556, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num

/-- Full-block residues for `[true,false,true]` through depth twelve. -/
theorem audit_periodic_TFT_blocks_through_twelve_m8 :
    gaussCanonicalResidue ([true, false, true] : List Bool) = 1 ∧
    gaussCanonicalResidue
      ([true, false, true, true, false, true] : List Bool) = 57 ∧
    gaussCanonicalResidue
      ([true, false, true, true, false, true,
        true, false, true] : List Bool) = 505 ∧
    gaussCanonicalResidue
      ([true, false, true, true, false, true,
        true, false, true, true, false, true] : List Bool) = 4089 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨2, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨74, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨722, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨6554, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num

/-- Full-block residues for `[false,true,true]` through depth twelve. -/
theorem audit_periodic_FTT_blocks_through_twelve_m8 :
    gaussCanonicalResidue ([false, true, true] : List Bool) = 6 ∧
    gaussCanonicalResidue
      ([false, true, true, false, true, true] : List Bool) = 54 ∧
    gaussCanonicalResidue
      ([false, true, true, false, true, true,
        false, true, true] : List Bool) = 502 ∧
    gaussCanonicalResidue
      ([false, true, true, false, true, true,
        false, true, true, false, true, true] : List Bool) = 4086 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨8, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨71, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨719, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num
  · symm
    apply eq_gaussCanonicalResidue_of_modEq
    · apply Nat.modEq_zero_iff_dvd.mpr
      exact ⟨6551, by norm_num [wordCorrection, wordData, wordNext, List.count]⟩
    · norm_num

end CollatzGaussClosure



namespace CollatzGaussClosure

-- Append after the renamed, autonomous Level24 base, inside its namespace.
-- No declaration below asserts either asymptotic frontier.

theorem cycleOdds_add (n j k : ℕ) :
    cycleOdds n (j + k) = cycleOdds n j + cycleOdds (acceleratedOrbit n j) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show j + (k + 1) = (j + k) + 1 by omega, cycleOdds, ih,
        cycleOdds, acceleratedOrbit_add]
      omega

theorem acceleratedOrbit_one_two_mul (q : ℕ) : acceleratedOrbit 1 (2 * q) = 1 := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega,
        acceleratedOrbit_succ, acceleratedOrbit_succ, ih]
      simp

theorem acceleratedOrbit_one_two_mul_add_one (q : ℕ) :
    acceleratedOrbit 1 (2 * q + 1) = 2 := by
  rw [acceleratedOrbit_succ, acceleratedOrbit_one_two_mul, acceleratedStep_one]

theorem cycleOdds_one_two_mul (q : ℕ) : cycleOdds 1 (2 * q) = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
      rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega]
      simp only [cycleOdds]
      rw [acceleratedOrbit_one_two_mul_add_one, acceleratedOrbit_one_two_mul, ih]
      norm_num [Nat.even_iff]

theorem cycleOdds_one_two_mul_add_one (q : ℕ) : cycleOdds 1 (2 * q + 1) = q + 1 := by
  rw [cycleOdds, acceleratedOrbit_one_two_mul, cycleOdds_one_two_mul]
  norm_num [Nat.even_iff]

theorem cycleOdds_one_le_div_add_one (s : ℕ) : cycleOdds 1 s ≤ s / 2 + 1 := by
  have hdiv := Nat.div_add_mod s 2
  rcases Nat.mod_two_eq_zero_or_one s with hmod | hmod
  · have heq : s = 2 * (s / 2) := by omega
    calc
      cycleOdds 1 s = cycleOdds 1 (2 * (s / 2)) := congrArg (cycleOdds 1) heq
      _ = s / 2 := cycleOdds_one_two_mul (s / 2)
      _ ≤ s / 2 + 1 := by omega
  · have heq : s = 2 * (s / 2) + 1 := by omega
    calc
      cycleOdds 1 s = cycleOdds 1 (2 * (s / 2) + 1) := congrArg (cycleOdds 1) heq
      _ ≤ s / 2 + 1 := Nat.le_of_eq (cycleOdds_one_two_mul_add_one (s / 2))

/-- The extra one in the exponent absorbs an odd tail step.  At `q = 755 + r`,
this is `729^151 * 3^r < 1024^151 * 4^r`. -/
theorem three_pow_151_add_lt_two_pow_two_mul {q : ℕ} (hq : 755 ≤ q) :
    3 ^ (151 + q) < 2 ^ (2 * q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hbase : (729 : ℕ) ^ 151 < 1024 ^ 151 :=
    Nat.pow_lt_pow_left (by norm_num) (by norm_num)
  have hfactor : (3 : ℕ) ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
  have hmul : (729 : ℕ) ^ 151 * 3 ^ r < 1024 ^ 151 * 4 ^ r :=
    Nat.mul_lt_mul_of_lt_of_le hbase hfactor (by positivity)
  calc
    3 ^ (151 + (755 + r)) = 3 ^ (906 + r) := by congr 1 ; omega
    _ = 3 ^ 906 * 3 ^ r := by rw [pow_add]
    _ = (3 ^ 6) ^ 151 * 3 ^ r := by rw [show 906 = 6 * 151 by norm_num, pow_mul]
    _ = 729 ^ 151 * 3 ^ r := by norm_num
    _ < 1024 ^ 151 * 4 ^ r := hmul
    _ = (2 ^ 10) ^ 151 * (2 ^ 2) ^ r := by norm_num
    _ = 2 ^ (10 * 151 + 2 * r) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ = 2 ^ (2 * (755 + r)) := by congr 1 ; omega

/-- Once a hitting time of at most 150 is known, time 1660 is a uniform
non-rebel cutoff.  The proof uses no finite computation beyond the sealed hit. -/
theorem nonrebel_growth_of_reachesOneWithin_150 {n k : ℕ}
    (hn : ReachesOneWithin24 n 150) (hk : 1660 ≤ k) :
    3 ^ cycleOdds n k < 2 ^ k := by
  obtain ⟨k0, hk0, hhit⟩ := hn
  have hk0k : k0 ≤ k := by omega
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk0k
  have hq : 755 ≤ s / 2 :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 (by omega)
  have hcount : cycleOdds n (k0 + s) ≤ 151 + s / 2 := by
    rw [cycleOdds_add, hhit]
    have h0 := cycleOdds_le n k0
    have h1 := cycleOdds_one_le_div_add_one s
    omega
  have hpow : 3 ^ cycleOdds n (k0 + s) ≤ 3 ^ (151 + s / 2) :=
    Nat.pow_le_pow_right (by norm_num) hcount
  have hstrong := three_pow_151_add_lt_two_pow_two_mul hq
  have hdiv := Nat.div_add_mod s 2
  have hden : 2 ^ (2 * (s / 2)) ≤ 2 ^ (k0 + s) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hpow.trans_lt (hstrong.trans_le hden)

/-- A strict growth inequality for the canonical residue contradicts rebellion
of the original word; no size or reconstruction hypothesis is needed. -/
theorem rebel_growth_contradiction {n k : ℕ} {ω : List Bool}
    (hword : parityWord n k = ω) (hgrowth : 3 ^ cycleOdds n k < 2 ^ k) :
    ¬ IsRebelWord ω := by
  intro hrebel
  have hcount : cycleOdds n k = List.count true ω := by
    rw [cycleOdds_eq_count_true, hword]
  have hlength : ω.length = k := by rw [← hword, parityWord_length]
  change 2 ^ ω.length ≤ 3 ^ (List.count true ω) at hrebel
  rw [hlength, ← hcount] at hrebel
  exact (Nat.not_le_of_lt hgrowth) hrebel

/-- The exact dynamic shell-tail form proposed for Level25.  This remains an
explicit open premise of the final conditional theorems. -/
abbrev FiniteSupportNonTrappingDynamic : Prop :=
  ∀ L : ℕ, 13 ≤ L → ∃ K1 : ℕ, L ≤ K1 ∧
    ∀ n : ℕ, 2 ^ (L - 1) ≤ n → n < 2 ^ L →
      ∀ k : ℕ, K1 ≤ k → 3 ^ cycleOdds n k < 2 ^ k

/-- Sealed FSNT implies the dynamic form, with the same cutoff at every shell. -/
theorem finiteSupportNonTrappingDynamic_of_nonTrapping
    (hnontrapping : FiniteSupportNonTrapping) : FiniteSupportNonTrappingDynamic := by
  intro L hL
  obtain ⟨K1, hLK1, hout⟩ := hnontrapping L (by omega)
  refine ⟨K1, hLK1, ?_⟩
  intro n hlo hhi k hk
  by_contra hnot
  have hrebel : IsRebelWord (parityWord n k) := by
    change 2 ^ (parityWord n k).length ≤ 3 ^ ((parityWord n k).count true)
    rw [parityWord_length, ← cycleOdds_eq_count_true]
    omega
  have hsizeL : Nat.size n ≤ L := Nat.size_le.mpr hhi
  have hsizek : Nat.size n ≤ k := hsizeL.trans (hLK1.trans hk)
  have hR : gaussCanonicalResidue (parityWord n k) = n :=
    gaussCanonicalResidue_parityWord hsizek
  exact (hout k hk (parityWord n k) (parityWord_length n k) hrebel)
    (by rw [hR]; exact ⟨hlo, hhi⟩)

/-- Conversely, high shells are immediate and the eleven low shells use the
sealed reachability certificate through 4096 with the uniform cutoff 1660. -/
theorem finiteSupportNonTrapping_of_dynamic
    (hdynamic : FiniteSupportNonTrappingDynamic) : FiniteSupportNonTrapping := by
  intro L hL
  by_cases h13 : 13 ≤ L
  · obtain ⟨K1, hLK1, hout⟩ := hdynamic L h13
    refine ⟨K1, hLK1, ?_⟩
    intro k hk ω hlength hrebel hshell
    have hword : parityWord (gaussCanonicalResidue ω) k = ω := by
      rw [← hlength]
      exact parityWord_gaussCanonicalResidue ω
    exact (rebel_growth_contradiction hword
      (hout (gaussCanonicalResidue ω) hshell.1 hshell.2 k hk)) hrebel
  · refine ⟨1660, by omega, ?_⟩
    intro k hk ω hlength hrebel hshell
    have hnpos : 1 ≤ gaussCanonicalResidue ω := by
      have hpow : 2 ^ 1 ≤ 2 ^ (L - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hpow
      omega
    have hnmax : gaussCanonicalResidue ω ≤ 4096 := by
      have hpow : 2 ^ L ≤ 2 ^ 12 :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hpow
      omega
    have hreach := reachesOneWithin24_150_of_pos_of_le_4096 hnpos hnmax
    have hgrowth := nonrebel_growth_of_reachesOneWithin_150 hreach hk
    have hword : parityWord (gaussCanonicalResidue ω) k = ω := by
      rw [← hlength]
      exact parityWord_gaussCanonicalResidue ω
    exact (rebel_growth_contradiction hword hgrowth) hrebel

/-- Literal equivalence of the sealed frontier and its dynamic shell-tail form. -/
theorem finiteSupportNonTrapping_iff_dynamic :
    FiniteSupportNonTrapping ↔ FiniteSupportNonTrappingDynamic := by
  exact ⟨finiteSupportNonTrappingDynamic_of_nonTrapping,
    finiteSupportNonTrapping_of_dynamic⟩

/-- Dynamic-premise form of the conditional Level25 master theorem.  The
canonical `collatz_master_theorem_25` alias can retain the original FSNT premise;
this suffix avoids a duplicate declaration during fragment integration. -/
theorem collatz_master_theorem_25_of_dynamic
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n := by
  exact collatz_master_theorem_24
    (finiteSupportNonTrapping_of_dynamic hdynamic) hwindow

/-- Dynamic-premise minimal-counterexample closure under the same assumptions. -/
theorem no_minimalCounterexample_25_of_dynamic
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n := by
  exact no_minimalCounterexample_24
    (finiteSupportNonTrapping_of_dynamic hdynamic) hwindow

end CollatzGaussClosure


namespace CollatzGaussClosure

/-- Requested public all-true suffix escape, at the exact Level25 cutoff. -/
theorem uniform_suffix_all_true_escape {w0 : List Bool} {k0 m L : ℕ}
    (hw0 : w0.length = k0) (hL : 2 ≤ L) (hm : 3 * k0 + L + 2 ≤ m) :
    Nat.size (gaussCanonicalResidue (w0 ++ List.replicate m true)) ≠ L :=
  gaussCanonicalResidue_append_replicate_true_size_ne_25 hw0 hL hm

/-- Uniform shell escape for every prefix of each requested periodic block.
The stronger divisibility argument needs no rebellion hypothesis on partial
prefixes. -/
theorem periodic_rebel_word_escape_p2_p3 (u : List Bool) (d : ℕ)
    (hu : (u = [true, true] ∧ d = 1) ∨
      (u = [true, true, false] ∧ d = 5) ∨
      (u = [true, false, true] ∧ d = 7) ∨
      (u = [false, true, true] ∧ d = 10))
    {L k : ℕ} (hcut : 2 ^ L + d ≤ 2 ^ k) :
    ¬ (2 ^ (L - 1) ≤ gaussCanonicalResidue (periodicPrefix u k) ∧
      gaussCanonicalResidue (periodicPrefix u k) < 2 ^ L) := by
  have hge : 2 ^ L ≤ gaussCanonicalResidue (periodicPrefix u k) := by
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact periodicPrefix_TT_shell_escape hcut
    · exact periodicPrefix_TTF_shell_escape hcut
    · exact periodicPrefix_TFT_shell_escape hcut
    · exact periodicPrefix_FTT_shell_escape hcut
  exact fun h => (not_lt_of_ge hge) h.2

/-- Exact elementary shell-tail equivalent of the open NonTrapping frontier. -/
theorem finiteSupportNonTrapping_iff_no_rebel_orbit :
    FiniteSupportNonTrapping ↔
      ∀ L : ℕ, 13 ≤ L → ∃ K1 : ℕ, L ≤ K1 ∧
        ∀ n : ℕ, 2 ^ (L - 1) ≤ n → n < 2 ^ L →
          ∀ k : ℕ, K1 ≤ k → 3 ^ cycleOdds n k < 2 ^ k :=
  finiteSupportNonTrapping_iff_dynamic

end CollatzGaussClosure




namespace CollatzGaussClosure

/-- Conditional Level25 master interface, directly from the elementary dynamic
frontier and the explicit no-window premise. -/
theorem collatz_master_theorem_25
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ∀ n : ℕ, 1 ≤ n → ReachesOne n :=
  collatz_master_theorem_25_of_dynamic hdynamic hwindow

/-- Conditional Level25 minimal-counterexample exclusion; no frontier is proved. -/
theorem no_minimalCounterexample_25
    (hdynamic : FiniteSupportNonTrappingDynamic)
    (hwindow : NoCompensatedDropWindow) :
    ¬ ∃ n : ℕ, IsMinimalCounterexample n :=
  no_minimalCounterexample_25_of_dynamic hdynamic hwindow

end CollatzGaussClosure


/- Exact-source audit generated by work/make_axiom_audit.py. -/
#print axioms CollatzGaussClosure.acceleratedStep
#print axioms CollatzGaussClosure.acceleratedOrbit
#print axioms CollatzGaussClosure.parityBit
#print axioms CollatzGaussClosure.parityVector
#print axioms CollatzGaussClosure.parityWord
#print axioms CollatzGaussClosure.cycleOdds
#print axioms CollatzGaussClosure.cycleCorrection
#print axioms CollatzGaussClosure.acceleratedOrbit_zero
#print axioms CollatzGaussClosure.cycleOdds_zero
#print axioms CollatzGaussClosure.cycleCorrection_zero
#print axioms CollatzGaussClosure.parityWord_zero
#print axioms CollatzGaussClosure.parityWord_length
#print axioms CollatzGaussClosure.acceleratedOrbit_succ
#print axioms CollatzGaussClosure.parityWord_succ
#print axioms CollatzGaussClosure.parityBit_of_odd
#print axioms CollatzGaussClosure.parityBit_of_even
#print axioms CollatzGaussClosure.cycleOdds_eq_count_true
#print axioms CollatzGaussClosure.wordNext
#print axioms CollatzGaussClosure.wordData
#print axioms CollatzGaussClosure.wordOdds
#print axioms CollatzGaussClosure.wordCorrection
#print axioms CollatzGaussClosure.wordData_nil
#print axioms CollatzGaussClosure.wordOdds_nil
#print axioms CollatzGaussClosure.wordCorrection_nil
#print axioms CollatzGaussClosure.wordData_snoc
#print axioms CollatzGaussClosure.foldl_wordNext_fst
#print axioms CollatzGaussClosure.wordData_time
#print axioms CollatzGaussClosure.wordOdds_snoc
#print axioms CollatzGaussClosure.wordCorrection_snoc
#print axioms CollatzGaussClosure.cycleCorrection_eq_wordCorrection
#print axioms CollatzGaussClosure.two_mul_acceleratedStep_of_even
#print axioms CollatzGaussClosure.two_mul_acceleratedStep_of_odd
#print axioms CollatzGaussClosure.affine_identity
#print axioms CollatzGaussClosure.IsMinimalCounterexample
#print axioms CollatzGaussClosure.two_le_size_of_three_le
#print axioms CollatzGaussClosure.size_bounds
#print axioms CollatzGaussClosure.size_lt_two_pow
#print axioms CollatzGaussClosure.gaussClass
#print axioms CollatzGaussClosure.gaussCanonicalResidue
#print axioms CollatzGaussClosure.three_pow_coprime_two_pow
#print axioms CollatzGaussClosure.three_pow_mul_gcdA
#print axioms CollatzGaussClosure.gaussCanonicalResidue_lt
#print axioms CollatzGaussClosure.gaussCanonicalResidue_eq_emod
#print axioms CollatzGaussClosure.gaussCanonicalResidue_modEq
#print axioms CollatzGaussClosure.gaussCanonicalResidue_nil
#print axioms CollatzGaussClosure.eq_gaussCanonicalResidue_of_modEq
#print axioms CollatzGaussClosure.eq_gaussCanonicalResidue_of_affine
#print axioms CollatzGaussClosure.gaussCanonicalResidue_parityWord
#print axioms CollatzGaussClosure.gaussCanonicalResidue_mem_size_shell
#print axioms CollatzGaussClosure.gaussCanonicalResidue_high_bits
#print axioms CollatzGaussClosure.minimalCounterexample_gauss_shell_and_high_bits
#print axioms CollatzGaussClosure.cycleOdds_le
#print axioms CollatzGaussClosure.cycleOdds_monotone
#print axioms CollatzGaussClosure.two_mul_acceleratedStep
#print axioms CollatzGaussClosure.two_pow_mul_orbit_eq_three_pow_mul_add_correction
#print axioms CollatzGaussClosure.correctionCap_odd
#print axioms CollatzGaussClosure.cycleCorrection_le
#print axioms CollatzGaussClosure.cycleCorrection_bound
#print axioms CollatzGaussClosure.affine_tsub_mul_le
#print axioms CollatzGaussClosure.affine_endpoint_lt_iff_add
#print axioms CollatzGaussClosure.orbit_lt_iff_correction_add_three_pow_mul_lt
#print axioms CollatzGaussClosure.affine_endpoint_lt_iff_tsub
#print axioms CollatzGaussClosure.orbit_lt_iff_correction_lt_of_three_pow_lt
#print axioms CollatzGaussClosure.orbit_lt_iff_correction_lt
#print axioms CollatzGaussClosure.minimal_counterexample_correction_lower_bound
#print axioms CollatzGaussClosure.size_eq_lower_bound
#print axioms CollatzGaussClosure.minimal_counterexample_shell_gap_le_cap
#print axioms CollatzGaussClosure.minimal_counterexample_not_cap_lt_shell_gap
#print axioms CollatzGaussClosure.minimal_counterexample_not_cap_lt_own_shell_gap
#print axioms CollatzGaussClosure.cycleOdds_eventually_constant_of_bounded
#print axioms CollatzGaussClosure.cycleCorrection_eventually_constant_of_bounded
#print axioms CollatzGaussClosure.affine_numerator_eventually_constant_of_bounded
#print axioms CollatzGaussClosure.bounded_odds_forces_descent
#print axioms CollatzGaussClosure.minimal_counterexample_no_bounded_odds_descent
#print axioms CollatzGaussClosure.minimal_counterexample_not_exists_bounded_odds_descent
#print axioms CollatzGaussClosure.exists_descent_of_bounded_cycleOdds
#print axioms CollatzGaussClosure.tendsto_cycleOdds_of_no_descent
#print axioms CollatzGaussClosure.tendsto_cycleOdds_minimalCounterexample
#print axioms CollatzGaussClosure.IsRebelWord
#print axioms CollatzGaussClosure.realizedParityWords
#print axioms CollatzGaussClosure.gaussRebelWordSet
#print axioms CollatzGaussClosure.gaussRebelWordCount
#print axioms CollatzGaussClosure.rebelShellResidues
#print axioms CollatzGaussClosure.gaussRebelWordNatCount
#print axioms CollatzGaussClosure.mem_rebelShellResidues
#print axioms CollatzGaussClosure.rebelShellResidues_card_eq_natCount
#print axioms CollatzGaussClosure.two_pow_shell_eq
#print axioms CollatzGaussClosure.mem_rebelShellResidues_lt_two_pow
#print axioms CollatzGaussClosure.gaussRebelWordSet_zero_left
#print axioms CollatzGaussClosure.gaussRebelWordSet_card_eq_rebelShellResidues_of_gauss
#print axioms CollatzGaussClosure.gaussRebelWordCount_eq_natCount_of_gauss
#print axioms CollatzGaussClosure.gaussRebelWordCount_eq_natCount
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_1
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_2
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_2
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_3
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_3
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_3
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_4
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_4
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_4
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_4_4
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_5
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_5
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_5
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_4_5
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_5_5
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_6
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_6
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_6
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_4_6
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_5_6
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_6_6
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_7
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_7
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_7
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_4_7
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_5_7
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_6_7
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_7_7
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_8
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_8
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_8
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_4_8
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_5_8
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_6_8
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_7_8
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_8_8
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_9
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_9
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_9
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_4_9
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_5_9
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_6_9
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_7_9
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_8_9
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_9_9
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_4_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_5_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_6_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_7_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_8_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_9_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_10_10
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_4_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_5_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_6_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_7_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_8_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_9_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_10_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_11_11
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_1_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_2_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_3_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_4_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_5_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_6_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_7_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_8_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_9_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_10_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_11_12
#print axioms CollatzGaussClosure.gaussRebelWordNatCount_12_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_1
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_2
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_2
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_3
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_3
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_3
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_4
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_4
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_4
#print axioms CollatzGaussClosure.gaussRebelWordCount_4_4
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_5
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_5
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_5
#print axioms CollatzGaussClosure.gaussRebelWordCount_4_5
#print axioms CollatzGaussClosure.gaussRebelWordCount_5_5
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_6
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_6
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_6
#print axioms CollatzGaussClosure.gaussRebelWordCount_4_6
#print axioms CollatzGaussClosure.gaussRebelWordCount_5_6
#print axioms CollatzGaussClosure.gaussRebelWordCount_6_6
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_7
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_7
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_7
#print axioms CollatzGaussClosure.gaussRebelWordCount_4_7
#print axioms CollatzGaussClosure.gaussRebelWordCount_5_7
#print axioms CollatzGaussClosure.gaussRebelWordCount_6_7
#print axioms CollatzGaussClosure.gaussRebelWordCount_7_7
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_8
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_8
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_8
#print axioms CollatzGaussClosure.gaussRebelWordCount_4_8
#print axioms CollatzGaussClosure.gaussRebelWordCount_5_8
#print axioms CollatzGaussClosure.gaussRebelWordCount_6_8
#print axioms CollatzGaussClosure.gaussRebelWordCount_7_8
#print axioms CollatzGaussClosure.gaussRebelWordCount_8_8
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_9
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_9
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_9
#print axioms CollatzGaussClosure.gaussRebelWordCount_4_9
#print axioms CollatzGaussClosure.gaussRebelWordCount_5_9
#print axioms CollatzGaussClosure.gaussRebelWordCount_6_9
#print axioms CollatzGaussClosure.gaussRebelWordCount_7_9
#print axioms CollatzGaussClosure.gaussRebelWordCount_8_9
#print axioms CollatzGaussClosure.gaussRebelWordCount_9_9
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_4_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_5_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_6_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_7_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_8_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_9_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_10_10
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_4_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_5_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_6_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_7_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_8_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_9_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_10_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_11_11
#print axioms CollatzGaussClosure.gaussRebelWordCount_1_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_2_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_3_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_4_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_5_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_6_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_7_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_8_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_9_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_10_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_11_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_12_12
#print axioms CollatzGaussClosure.gaussRebelWordCount_edge_L0_k0
#print axioms CollatzGaussClosure.gaussRebelWordSet_one_zero
#print axioms CollatzGaussClosure.gaussRebelWordCount_edge_L1_k0
#print axioms CollatzGaussClosure.parityVectorResidue
#print axioms CollatzGaussClosure.parityVectorResidue_injective
#print axioms CollatzGaussClosure.parityVectorResidue_surjective
#print axioms CollatzGaussClosure.exists_parityWord_eq_of_length
#print axioms CollatzGaussClosure.parityWord_gaussCanonicalResidue
#print axioms CollatzGaussClosure.mem_realizedParityWords_iff
#print axioms CollatzGaussClosure.mem_gaussRebelWordSet_iff
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_2
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_4
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_2_4
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_5
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_2_5
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_6
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_2_6
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_7
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_2_7
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_3_7
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_8
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_2_8
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_3_8
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_4_8
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_9
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_2_9
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_3_9
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_4_9
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_10
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_2_10
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_3_10
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_4_10
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_11
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_2_11
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_3_11
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_4_11
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_1_12
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_2_12
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_3_12
#print axioms CollatzGaussClosure.gaussRebelWordSet_empty_4_12
#print axioms CollatzGaussClosure.FiniteSupportNonTrapping
#print axioms CollatzGaussClosure.not_isRebelWord_parityWord_iff
#print axioms CollatzGaussClosure.eventually_not_isRebelWord_parityWord
#print axioms CollatzGaussClosure.eventually_nonrebel_growth_of_nonTrapping
#print axioms CollatzGaussClosure.correction_lower_bound_of_le_orbit
#print axioms CollatzGaussClosure.minimalCounterexample_eventually_nonrebel_correction
#print axioms CollatzGaussClosure.minimalCounterexample_rebelSteps_finite
#print axioms CollatzGaussClosure.minimalCounterexample_rebelSteps_not_infinite
#print axioms CollatzGaussClosure.minimalCounterexample_correctedNonrebelSteps_infinite
#print axioms CollatzGaussClosure.minimalCounterexample_nonrebelSteps_infinite
#print axioms CollatzGaussClosure.acceleratedOrbit_succ_apply
#print axioms CollatzGaussClosure.acceleratedOrbit_one
#print axioms CollatzGaussClosure.acceleratedOrbit_add
#print axioms CollatzGaussClosure.acceleratedStep_of_even
#print axioms CollatzGaussClosure.acceleratedStep_of_odd
#print axioms CollatzGaussClosure.acceleratedStep_pos
#print axioms CollatzGaussClosure.acceleratedOrbit_pos
#print axioms CollatzGaussClosure.acceleratedStep_zero
#print axioms CollatzGaussClosure.acceleratedStep_one
#print axioms CollatzGaussClosure.acceleratedStep_two
#print axioms CollatzGaussClosure.acceleratedOrbit_zero_start
#print axioms CollatzGaussClosure.acceleratedOrbit_two_one
#print axioms CollatzGaussClosure.ReachesOne
#print axioms CollatzGaussClosure.NeverReachesOne
#print axioms CollatzGaussClosure.reachesOneFuel
#print axioms CollatzGaussClosure.reachesOne_of_reachesOneFuel
#print axioms CollatzGaussClosure.reachesOneFuel_all_1_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_257_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_513_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_769_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_1025_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_1281_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_1537_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_1793_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_2049_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_2305_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_2561_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_2817_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_3073_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_3329_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_3585_256
#print axioms CollatzGaussClosure.reachesOneFuel_all_3841_256
#print axioms CollatzGaussClosure.reachesOne_of_mem_fuel_chunk
#print axioms CollatzGaussClosure.reachesOne_of_pos_of_le_4096
#print axioms CollatzGaussClosure.reachesOne_iff_exists
#print axioms CollatzGaussClosure.neverReachesOne_iff_forall_orbit_ne_one
#print axioms CollatzGaussClosure.neverReachesOne_zero
#print axioms CollatzGaussClosure.reachesOne_of_orbit_eq_one
#print axioms CollatzGaussClosure.reachesOne_of_tail
#print axioms CollatzGaussClosure.neverReachesOne_tail
#print axioms CollatzGaussClosure.neverReachesOne_of_orbit_eq
#print axioms CollatzGaussClosure.reachesOne_one
#print axioms CollatzGaussClosure.reachesOne_two
#print axioms CollatzGaussClosure.reachesOne_step
#print axioms CollatzGaussClosure.reachesOne_orbit
#print axioms CollatzGaussClosure.reachesOne_tail_iff
#print axioms CollatzGaussClosure.neverReachesOne_tail_iff
#print axioms CollatzGaussClosure.reachesOne_of_orbit_eq_two
#print axioms CollatzGaussClosure.reachesOne_of_orbit_eq_one_or_two
#print axioms CollatzGaussClosure.reachesOne_of_orbit_lt_three
#print axioms CollatzGaussClosure.exists_pos_orbit_lt_of_reachesOne
#print axioms CollatzGaussClosure.neverReachesOne_of_forall_le_orbit
#print axioms CollatzGaussClosure.minimalCounterexample_4097_le
#print axioms CollatzGaussClosure.minimalCounterexample_thirteen_le_size
#print axioms CollatzGaussClosure.DefinitiveRebelBranch
#print axioms CollatzGaussClosure.CompensatedOscillatingBranch
#print axioms CollatzGaussClosure.minimal_counterexample_dichotomy
#print axioms CollatzGaussClosure.no_definitive_rebel_branch_of_nonTrapping
#print axioms CollatzGaussClosure.NonreachingFromThree
#print axioms CollatzGaussClosure.minimalNonreaching
#print axioms CollatzGaussClosure.minimalNonreaching_spec
#print axioms CollatzGaussClosure.minimalNonreaching_three_le
#print axioms CollatzGaussClosure.minimalNonreaching_neverReachesOne
#print axioms CollatzGaussClosure.not_nonreachingFromThree_of_lt_minimal
#print axioms CollatzGaussClosure.minimalNonreaching_le_of_nonreaching
#print axioms CollatzGaussClosure.minimalNonreaching_le_orbit
#print axioms CollatzGaussClosure.reachesOne_of_lt_minimalNonreaching
#print axioms CollatzGaussClosure.minimalNonreaching_isMinimalCounterexample
#print axioms CollatzGaussClosure.exists_minimalCounterexample_of_nonreaching
#print axioms CollatzGaussClosure.OscillatingNonCompensation
#print axioms CollatzGaussClosure.no_minimal_counterexample_of_bridge
#print axioms CollatzGaussClosure.collatz_reaches_one_of_bridge
#print axioms CollatzGaussClosure.GaussInShell
#print axioms CollatzGaussClosure.not_gaussInShell_of_set_empty
#print axioms CollatzGaussClosure.gaussRebelWordSet_two_empty_of_bounds
#print axioms CollatzGaussClosure.gaussRebelWordSet_three_empty_of_bounds
#print axioms CollatzGaussClosure.gaussRebelWordSet_four_empty_of_bounds
#print axioms CollatzGaussClosure.finiteSupportCutoff
#print axioms CollatzGaussClosure.no_rebel_shell_of_finiteSupportCutoff
#print axioms CollatzGaussClosure.gaussRebelWordSet_nonempty_at_twelve_of_five_le
#print axioms CollatzGaussClosure.FiniteSupportCompatibilityThrough12
#print axioms CollatzGaussClosure.finiteSupportCompatibilityThrough12
#print axioms CollatzGaussClosure.reachesOneFuel_bounded_sound
#print axioms CollatzGaussClosure.reachesOneFuel_bounded_of_mem_fuel_chunk
#print axioms CollatzGaussClosure.reachesOneFuel_sharp_3711
#print axioms CollatzGaussClosure.exists_hit_time_le_150_of_pos_of_le_4096
#print axioms CollatzGaussClosure.NoCompensatedDropWindow
#print axioms CollatzGaussClosure.noCompensatedDropWindow_implies_oscillatingNonCompensation
#print axioms CollatzGaussClosure.oscillatingNonCompensation_of_noCompensatedDropWindow
#print axioms CollatzGaussClosure.collatz_of_single_nonTrapping_and_noCompWindow
#print axioms CollatzGaussClosure.exists_nonCompensatedDropWindow_of_three_le_le_4096
#print axioms CollatzGaussClosure.weightedOddTerm
#print axioms CollatzGaussClosure.weightedOddSum
#print axioms CollatzGaussClosure.cycleOdds_lt_of_odd_of_lt
#print axioms CollatzGaussClosure.weightedOddTerm_succ_of_even
#print axioms CollatzGaussClosure.weightedOddTerm_succ_of_odd
#print axioms CollatzGaussClosure.weightedOddTerm_succ_self_of_odd
#print axioms CollatzGaussClosure.weightedOddTerm_succ_self_of_even
#print axioms CollatzGaussClosure.weightedOddSum_succ_of_even
#print axioms CollatzGaussClosure.weightedOddSum_succ_of_odd
#print axioms CollatzGaussClosure.cycleCorrection_eq_weighted_odd_sum
#print axioms CollatzGaussClosure.cycleCorrection_mul_two_pow_le_geometric
#print axioms CollatzGaussClosure.cycleCorrection_le_truncated_geometric
#print axioms CollatzGaussClosure.two_pow_le_cycleCorrection_succ_of_odd
#print axioms CollatzGaussClosure.two_pow_pred_le_cycleCorrection_of_odd_last
#print axioms CollatzGaussClosure.cycleOdds_add_of_even_tail
#print axioms CollatzGaussClosure.cycleCorrection_add_of_even_tail
#print axioms CollatzGaussClosure.cycleCorrection_add_of_range_even_tail
#print axioms CollatzGaussClosure.cycleCorrection_le_geometric_window
#print axioms CollatzGaussClosure.cycleCorrection_odd_last_step
#print axioms CollatzGaussClosure.cycleCorrection_freeze_on_even_tail
#print axioms CollatzGaussClosure.affine_identity_even_tail
#print axioms CollatzGaussClosure.minimalCounterexample_no_even_tail_drop_window
#print axioms CollatzGaussClosure.odd_pow_modEq_two_pow_succ
#print axioms CollatzGaussClosure.three_sq_modEq_eight
#print axioms CollatzGaussClosure.three_pow_two_pow_sub_two_modEq
#print axioms CollatzGaussClosure.three_pow_two_pow_sub_two_not_modEq_two
#print axioms CollatzGaussClosure.nonCompensationCritical
#print axioms CollatzGaussClosure.gap_pos_of_not_isRebelWord
#print axioms CollatzGaussClosure.wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le
#print axioms CollatzGaussClosure.wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le_of_not_rebel
#print axioms CollatzGaussClosure.boolWords
#print axioms CollatzGaussClosure.mem_boolWords_iff
#print axioms CollatzGaussClosure.natListMax
#print axioms CollatzGaussClosure.le_natListMax
#print axioms CollatzGaussClosure.natListMax_le
#print axioms CollatzGaussClosure.nonRebelCorrection
#print axioms CollatzGaussClosure.nonRebelCritical
#print axioms CollatzGaussClosure.wordMetrics
#print axioms CollatzGaussClosure.pairMax
#print axioms CollatzGaussClosure.maxWordMetrics
#print axioms CollatzGaussClosure.maxWordCorrection
#print axioms CollatzGaussClosure.maxNonCompensationCritical
#print axioms CollatzGaussClosure.le_pairFoldMax_left
#print axioms CollatzGaussClosure.le_pairFoldMax_right
#print axioms CollatzGaussClosure.nonRebelCorrection_le_maxWordCorrection
#print axioms CollatzGaussClosure.wordCorrection_le_maxWordCorrection_of_not_rebel
#print axioms CollatzGaussClosure.nonRebelCritical_le_maxNonCompensationCritical
#print axioms CollatzGaussClosure.nonCompensationCritical_le_maxNonCompensationCritical
#print axioms CollatzGaussClosure.maxWordMetrics_0
#print axioms CollatzGaussClosure.maxWordMetrics_1
#print axioms CollatzGaussClosure.maxWordMetrics_2
#print axioms CollatzGaussClosure.maxWordMetrics_3
#print axioms CollatzGaussClosure.maxWordMetrics_4
#print axioms CollatzGaussClosure.maxWordMetrics_5
#print axioms CollatzGaussClosure.maxWordMetrics_6
#print axioms CollatzGaussClosure.maxWordMetrics_7
#print axioms CollatzGaussClosure.maxWordMetrics_8
#print axioms CollatzGaussClosure.maxWordMetrics_9
#print axioms CollatzGaussClosure.maxWordMetrics_10
#print axioms CollatzGaussClosure.maxWordMetrics_11
#print axioms CollatzGaussClosure.maxWordMetrics_12
#print axioms CollatzGaussClosure.uniform_euler_drop_criterion
#print axioms CollatzGaussClosure.minimalCounterexample_euler_contradiction
#print axioms CollatzGaussClosure.uniform_large_n_compensation_band
#print axioms CollatzGaussClosure.uniform_large_n_compensation_band_even_tail
#print axioms CollatzGaussClosure.ReachesOneWithin24
#print axioms CollatzGaussClosure.reachesOneWithin24_of_reachesOneFuel
#print axioms CollatzGaussClosure.reachesOne_of_reachesOneWithin24
#print axioms CollatzGaussClosure.reachesOneWithin24_mono
#print axioms CollatzGaussClosure.reachesOneWithin24_of_mem_fuel_chunk
#print axioms CollatzGaussClosure.reachesOne_of_mem_fuel_chunk_24
#print axioms CollatzGaussClosure.reachesOneWithin24_150_of_pos_of_le_4096
#print axioms CollatzGaussClosure.tower24_reachesOne_of_pos_of_le_4096
#print axioms CollatzGaussClosure.tower24_minimalCounterexample_4097_le
#print axioms CollatzGaussClosure.tower24_minimalCounterexample_thirteen_le_size
#print axioms CollatzGaussClosure.tower24_minimalCounterexample_range_and_size
#print axioms CollatzGaussClosure.collatz_master_theorem_24
#print axioms CollatzGaussClosure.no_minimalCounterexample_24
#print axioms CollatzGaussClosure.odd_three_pow_mul_two_pow_succ_sub_one
#print axioms CollatzGaussClosure.acceleratedOrbit_two_pow_add_sub_one
#print axioms CollatzGaussClosure.uniform_acceleratedOrbit_two_pow_sub_one
#print axioms CollatzGaussClosure.parityWord_two_pow_sub_one
#print axioms CollatzGaussClosure.gaussCanonicalResidue_replicate_true
#print axioms CollatzGaussClosure.uniform_all_true_escape_for_any_L
#print axioms CollatzGaussClosure.gaussCanonicalResidue_replicate_true_ge_two_pow
#print axioms CollatzGaussClosure.odd_pow_critical_modEq_two_pow_succ
#print axioms CollatzGaussClosure.three_pow_critical_modEq
#print axioms CollatzGaussClosure.three_pow_two_pow_sub_three_modEq
#print axioms CollatzGaussClosure.three_pow_critical_not_modEq_three
#print axioms CollatzGaussClosure.three_pow_inj_mod_pow2_modEq
#print axioms CollatzGaussClosure.three_pow_inj_mod_pow2
#print axioms CollatzGaussClosure.three_pow_inj_mod_pow2_mod
#print axioms CollatzGaussClosure.three_pow_not_modEq_one_of_pos_of_lt
#print axioms CollatzGaussClosure.three_pow_maximal_order_mod_pow2
#print axioms CollatzGaussClosure.three_pow_critical_not_modEq_one
#print axioms CollatzGaussClosure.gauss_eq_or_eq_add_of_modEq
#print axioms CollatzGaussClosure.gaussCanonicalResidue_snoc_modEq
#print axioms CollatzGaussClosure.gaussCanonicalResidue_snoc_eq_or_eq_add
#print axioms CollatzGaussClosure.gaussCanonicalResidue_snoc_eq_self_iff
#print axioms CollatzGaussClosure.gaussCanonicalResidue_snoc_update
#print axioms CollatzGaussClosure.gaussCanonicalResidue_snoc_false
#print axioms CollatzGaussClosure.gaussCanonicalResidue_snoc_true_congr
#print axioms CollatzGaussClosure.gaussCanonicalResidue_snoc_true_eq_self_iff
#print axioms CollatzGaussClosure.audit_critical_formula_k3_false
#print axioms CollatzGaussClosure.audit_full_order_factor_same_modulus_k4_false
#print axioms CollatzGaussClosure.audit_shifted_critical_factor_k3
#print axioms CollatzGaussClosure.audit_gauss_true_false_residue
#print axioms CollatzGaussClosure.audit_gauss_true_false_snoc_false
#print axioms CollatzGaussClosure.audit_gauss_true_false_snoc_true
#print axioms CollatzGaussClosure.audit_gauss_true_false_next_orbit
#print axioms CollatzGaussClosure.audit_all_true_residue_k3
#print axioms CollatzGaussClosure.audit_all_true_escape_weakening_k_eq_L
#print axioms CollatzGaussClosure.audit_euler_band_requires_nonDrop
#print axioms CollatzGaussClosure.audit_even_tail_band_requires_nonDrop
#print axioms CollatzGaussClosure.parityVector_add
#print axioms CollatzGaussClosure.gaussCanonicalResidue_append_eq_self_iff
#print axioms CollatzGaussClosure.gaussCanonicalResidue_append_eq_iff
#print axioms CollatzGaussClosure.level25_size_eq_of_shell
#print axioms CollatzGaussClosure.level25_size_eq_iff_shell
#print axioms CollatzGaussClosure.level25_size_ne_iff_not_shell
#print axioms CollatzGaussClosure.level25_le_of_dvd
#print axioms CollatzGaussClosure.level25_not_dvd_of_pos_of_lt
#print axioms CollatzGaussClosure.level25_two_pow_le_of_dvd_add_one
#print axioms CollatzGaussClosure.level25_eq_of_dvd_of_le
#print axioms CollatzGaussClosure.level25_not_two_pow_dvd_add_one_of_lt
#print axioms CollatzGaussClosure.level25_int_not_dvd_of_pos_of_lt
#print axioms CollatzGaussClosure.level25_int_affine_of_nat
#print axioms CollatzGaussClosure.level25_affine_identity_int
#print axioms CollatzGaussClosure.level25_correctionCap_cast
#print axioms CollatzGaussClosure.level25_affineGap_cast
#print axioms CollatzGaussClosure.level25_two_pow_sub_mul
#print axioms CollatzGaussClosure.level25_audit_shell_equivalence_needs_positive_L
#print axioms CollatzGaussClosure.level25_audit_shell_needs_lower_bound
#print axioms CollatzGaussClosure.level25_audit_shell_needs_upper_bound
#print axioms CollatzGaussClosure.level25_audit_divisor_bound_needs_positive_dividend
#print axioms CollatzGaussClosure.level25_audit_power_bound_must_be_strict
#print axioms CollatzGaussClosure.gaussCanonicalResidue_parityWord_mod
#print axioms CollatzGaussClosure.parityWord_eq_parityWord_iff_modEq
#print axioms CollatzGaussClosure.parityWord_injective_of_lt_two_pow
#print axioms CollatzGaussClosure.parityWord_eq_iff_modEq_gaussCanonicalResidue
#print axioms CollatzGaussClosure.parityWord_add
#print axioms CollatzGaussClosure.parityWord_double_iff_modEq_orbit
#print axioms CollatzGaussClosure.acceleratedOrbit_eq_of_parityWord
#print axioms CollatzGaussClosure.parityWord_zero_three
#print axioms CollatzGaussClosure.parityWord_eight_three
#print axioms CollatzGaussClosure.gaussCanonicalResidue_parityWord_eight_three
#print axioms CollatzGaussClosure.parityWord_unbounded_injectivity_counterexample
#print axioms CollatzGaussClosure.not_gaussCanonicalResidue_parityWord_eq_self_unbounded
#print axioms CollatzGaussClosure.parityWord_add_25
#print axioms CollatzGaussClosure.cycleCorrection_add_two_pow_le_three_pow_25
#print axioms CollatzGaussClosure.two_pow_dvd_add_one_of_parityWord_eq_replicate_true_25
#print axioms CollatzGaussClosure.two_pow_mul_orbit_add_one_le_25
#print axioms CollatzGaussClosure.not_lt_two_pow_of_parityWord_append_replicate_true_25
#print axioms CollatzGaussClosure.two_pow_le_gaussCanonicalResidue_append_replicate_true_25
#print axioms CollatzGaussClosure.gaussCanonicalResidue_append_replicate_true_size_ne_strong_25
#print axioms CollatzGaussClosure.gaussCanonicalResidue_append_replicate_true_size_ne_25
#print axioms CollatzGaussClosure.gaussCanonicalResidue_append_replicate_true_not_mem_shell_25
#print axioms CollatzGaussClosure.audit_suffix_escape_weakening_k0_zero_L2_25
#print axioms CollatzGaussClosure.periodicBlockRepeat
#print axioms CollatzGaussClosure.periodicPrefix
#print axioms CollatzGaussClosure.foldl_wordNext_snd_periodic
#print axioms CollatzGaussClosure.wordCorrection_append_periodic
#print axioms CollatzGaussClosure.periodicBlockRepeat_nil
#print axioms CollatzGaussClosure.periodicBlockRepeat_succ
#print axioms CollatzGaussClosure.periodicBlockRepeat_length
#print axioms CollatzGaussClosure.periodicBlockRepeat_count
#print axioms CollatzGaussClosure.periodicBlockRepeat_correction_add
#print axioms CollatzGaussClosure.periodicBlockRepeat_append_residue_dvd
#print axioms CollatzGaussClosure.periodicPrefix_length
#print axioms CollatzGaussClosure.periodicPrefix_residue_dvd
#print axioms CollatzGaussClosure.periodicPrefix_residue_eq_bound
#print axioms CollatzGaussClosure.periodicPrefix_residue_add_eq
#print axioms CollatzGaussClosure.periodicPrefix_residue_eq_inj
#print axioms CollatzGaussClosure.periodicPrefix_shell_escape
#print axioms CollatzGaussClosure.periodicPrefix_mem_own_shell
#print axioms CollatzGaussClosure.periodicPrefix_size
#print axioms CollatzGaussClosure.periodicBlockRepeat_isRebel
#print axioms CollatzGaussClosure.periodicPrefixData_TT
#print axioms CollatzGaussClosure.periodicPrefixData_TTF
#print axioms CollatzGaussClosure.periodicPrefixData_TFT
#print axioms CollatzGaussClosure.periodicPrefixData_FTT
#print axioms CollatzGaussClosure.periodicPrefix_TT_residue_dvd
#print axioms CollatzGaussClosure.periodicPrefix_TTF_residue_dvd
#print axioms CollatzGaussClosure.periodicPrefix_TFT_residue_dvd
#print axioms CollatzGaussClosure.periodicPrefix_FTT_residue_dvd
#print axioms CollatzGaussClosure.periodicPrefix_TT_add_one
#print axioms CollatzGaussClosure.periodicPrefix_TTF_add_five
#print axioms CollatzGaussClosure.periodicPrefix_TFT_add_seven
#print axioms CollatzGaussClosure.periodicPrefix_FTT_add_ten
#print axioms CollatzGaussClosure.periodicPrefix_TT_shell_escape
#print axioms CollatzGaussClosure.periodicPrefix_TTF_shell_escape
#print axioms CollatzGaussClosure.periodicPrefix_TFT_shell_escape
#print axioms CollatzGaussClosure.periodicPrefix_FTT_shell_escape
#print axioms CollatzGaussClosure.periodicPrefix_TT_size
#print axioms CollatzGaussClosure.periodicPrefix_TTF_size
#print axioms CollatzGaussClosure.periodicPrefix_TFT_size
#print axioms CollatzGaussClosure.periodicPrefix_FTT_size
#print axioms CollatzGaussClosure.periodicBlockRepeat_TT_isRebel
#print axioms CollatzGaussClosure.periodicBlockRepeat_TTF_isRebel
#print axioms CollatzGaussClosure.periodicBlockRepeat_TFT_isRebel
#print axioms CollatzGaussClosure.periodicBlockRepeat_FTT_isRebel
#print axioms CollatzGaussClosure.periodic_residue_eq_of_add_eq
#print axioms CollatzGaussClosure.audit_periodic_TTF_k0
#print axioms CollatzGaussClosure.audit_periodic_TTF_k1
#print axioms CollatzGaussClosure.audit_periodic_TTF_k2
#print axioms CollatzGaussClosure.audit_periodic_TFT_k0
#print axioms CollatzGaussClosure.audit_periodic_TFT_k1
#print axioms CollatzGaussClosure.audit_periodic_TFT_k2
#print axioms CollatzGaussClosure.audit_periodic_FTT_k0
#print axioms CollatzGaussClosure.audit_periodic_FTT_k1
#print axioms CollatzGaussClosure.audit_periodic_FTT_k2
#print axioms CollatzGaussClosure.audit_periodic_FTT_k3
#print axioms CollatzGaussClosure.audit_periodic_TT_residues_through_12
#print axioms CollatzGaussClosure.audit_periodic_TTF_residues_through_12
#print axioms CollatzGaussClosure.audit_periodic_TFT_residues_through_12
#print axioms CollatzGaussClosure.audit_periodic_FTT_residues_through_12
#print axioms CollatzGaussClosure.audit_periodic_TTF_exact_formula_k2_false
#print axioms CollatzGaussClosure.audit_periodic_TFT_exact_formula_k2_false
#print axioms CollatzGaussClosure.audit_periodic_FTT_exact_formula_k3_false
#print axioms CollatzGaussClosure.audit_periodic_TTF_size_k3_is_two
#print axioms CollatzGaussClosure.audit_periodic_TFT_size_k3_is_one
#print axioms CollatzGaussClosure.audit_periodic_FTT_size_k4_is_three
#print axioms CollatzGaussClosure.audit_periodic_TT_shell_at_length_eq_L
#print axioms CollatzGaussClosure.audit_periodic_TFT_prefix_k2_not_rebel
#print axioms CollatzGaussClosure.audit_periodic_FTT_prefix_k1_not_rebel
#print axioms CollatzGaussClosure.audit_periodic_FTT_prefix_k2_not_rebel
#print axioms CollatzGaussClosure.audit_general_prefix_coherence_counterexample_m8
#print axioms CollatzGaussClosure.audit_uncano_nical_N_counterexample_m8
#print axioms CollatzGaussClosure.audit_suffix_route_prefix_not_stationary_m8
#print axioms CollatzGaussClosure.audit_suffix_sharp_cutoff_m8
#print axioms CollatzGaussClosure.audit_periodic_TFT_prefix_not_rebel_m8
#print axioms CollatzGaussClosure.audit_periodic_FTT_prefixes_not_rebel_m8
#print axioms CollatzGaussClosure.audit_periodic_TTF_blocks_through_twelve_m8
#print axioms CollatzGaussClosure.audit_periodic_TFT_blocks_through_twelve_m8
#print axioms CollatzGaussClosure.audit_periodic_FTT_blocks_through_twelve_m8
#print axioms CollatzGaussClosure.cycleOdds_add
#print axioms CollatzGaussClosure.acceleratedOrbit_one_two_mul
#print axioms CollatzGaussClosure.acceleratedOrbit_one_two_mul_add_one
#print axioms CollatzGaussClosure.cycleOdds_one_two_mul
#print axioms CollatzGaussClosure.cycleOdds_one_two_mul_add_one
#print axioms CollatzGaussClosure.cycleOdds_one_le_div_add_one
#print axioms CollatzGaussClosure.three_pow_151_add_lt_two_pow_two_mul
#print axioms CollatzGaussClosure.nonrebel_growth_of_reachesOneWithin_150
#print axioms CollatzGaussClosure.rebel_growth_contradiction
#print axioms CollatzGaussClosure.FiniteSupportNonTrappingDynamic
#print axioms CollatzGaussClosure.finiteSupportNonTrappingDynamic_of_nonTrapping
#print axioms CollatzGaussClosure.finiteSupportNonTrapping_of_dynamic
#print axioms CollatzGaussClosure.finiteSupportNonTrapping_iff_dynamic
#print axioms CollatzGaussClosure.collatz_master_theorem_25_of_dynamic
#print axioms CollatzGaussClosure.no_minimalCounterexample_25_of_dynamic
#print axioms CollatzGaussClosure.uniform_suffix_all_true_escape
#print axioms CollatzGaussClosure.periodic_rebel_word_escape_p2_p3
#print axioms CollatzGaussClosure.finiteSupportNonTrapping_iff_no_rebel_orbit
#print axioms CollatzGaussClosure.collatz_master_theorem_25
#print axioms CollatzGaussClosure.no_minimalCounterexample_25
