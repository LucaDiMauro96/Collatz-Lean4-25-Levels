/-!
Word-only odd counts and corrections, plus their orbit bridge.

Integration prerequisites in namespace `CollatzNonDescentRigidity`:
`acceleratedOrbit`, `cycleOdds`, `cycleCorrection`, `parityVector`, `parityWord`,
`cycleOdds_eq_count_true`, `parityWord_succ`, and `parityWord_length`.
The header owns the sole Mathlib import and all options.
-/

namespace CollatzNonDescentRigidity

/-- Update `(elapsed time, correction)` by one chronological Boolean bit. -/
def wordNext (tc : ℕ × ℕ) (b : Bool) : ℕ × ℕ :=
  (tc.1 + 1, if b = true then 3 * tc.2 + 2 ^ tc.1 else tc.2)

/-- Fold an entire chronological word from time zero and correction zero. -/
def wordData (w : List Bool) : ℕ × ℕ := w.foldl wordNext (0, 0)

/-- Odd count determined by a word alone. -/
def wordOdds (w : List Bool) : ℕ := w.count true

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

/-- The orbit odd count factors through its chronological word. -/
theorem cycleOdds_eq_wordOdds (n k : ℕ) :
    cycleOdds n k = wordOdds (parityWord n k) := by
  exact cycleOdds_eq_count_true n k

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

/-- A shared word forces the same odd count. -/
theorem cycleOdds_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) : cycleOdds n k = cycleOdds m k := by
  rw [cycleOdds_eq_wordOdds, cycleOdds_eq_wordOdds, h]

/-- A shared word forces the same natural correction. -/
theorem cycleCorrection_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleCorrection n k = cycleCorrection m k := by
  rw [cycleCorrection_eq_wordCorrection, cycleCorrection_eq_wordCorrection, h]

/-- Both affine parameters are word-only data. -/
theorem cycleOdds_and_cycleCorrection_eq_of_parityWord_eq {n m k : ℕ}
    (h : parityWord n k = parityWord m k) :
    cycleOdds n k = cycleOdds m k ∧ cycleCorrection n k = cycleCorrection m k := by
  exact ⟨cycleOdds_eq_of_parityWord_eq h, cycleCorrection_eq_of_parityWord_eq h⟩

end CollatzNonDescentRigidity
