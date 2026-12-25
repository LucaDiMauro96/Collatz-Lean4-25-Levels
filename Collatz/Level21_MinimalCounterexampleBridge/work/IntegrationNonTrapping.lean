import Mathlib

set_option warningAsError true
set_option autoImplicit false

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


/- Direction E: finite-support non-trapping and its conditional consequences.

Integration prerequisites already in `CollatzMinimalBridge`:
`parityWord`, `parityWord_length`, `cycleOdds_eq_count_true`,
`gaussCanonicalResidue`, `gaussCanonicalResidue_parityWord`,
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `affine_identity`, and
`IsMinimalCounterexample`.  This scope-balanced fragment adds no imports or
options and is concatenated after those prerequisites.
-/

namespace CollatzMinimalBridge

/-- A word is rebel when its odd count wins against its length in the
affine growth comparison.  This is a proposition about the word alone. -/
def IsRebelWord (ω : List Bool) : Prop :=
  2 ^ ω.length ≤ 3 ^ ω.count true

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
