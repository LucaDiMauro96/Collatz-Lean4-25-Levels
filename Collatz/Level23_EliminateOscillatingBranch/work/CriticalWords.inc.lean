-- Direction E fragment. Append after the locally reused Level22 source.
-- The final module owns the sole `import Mathlib` and the warning options.

namespace CollatzEliminateOscillating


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

end CollatzEliminateOscillating
