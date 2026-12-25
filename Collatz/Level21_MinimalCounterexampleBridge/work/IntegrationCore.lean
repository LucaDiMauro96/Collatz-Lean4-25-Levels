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
