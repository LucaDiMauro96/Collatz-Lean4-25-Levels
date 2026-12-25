-- Direction E fragment. Append after the locally reused Level22 source.
-- The final module owns the sole `import Mathlib` and the warning options.

namespace CollatzEliminateOscillating

/-- The least natural threshold for a compensated drop along a word.
For a non-rebel word the denominator is positive; on rebel words this total
function has the irrelevant value `wordCorrection w / 0 + 1`. -/
def nonCompensationCritical (w : List Bool) : ℕ :=
  CollatzEliminateOscillating.wordCorrection w /
    (2 ^ w.length - 3 ^ (List.count true w)) + 1

/-- A non-rebel word has a strictly positive natural-number gap. -/
theorem gap_pos_of_not_isRebelWord {w : List Bool}
    (hw : ¬ CollatzEliminateOscillating.IsRebelWord w) :
    0 < 2 ^ w.length - 3 ^ (List.count true w) := by
  exact Nat.sub_pos_of_lt (Nat.lt_of_not_ge hw)

/-- Exact threshold form of compensated descent, assuming a positive gap. -/
theorem wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le
    (w : List Bool) (n : ℕ)
    (hgap : 0 < 2 ^ w.length - 3 ^ (List.count true w)) :
    CollatzEliminateOscillating.wordCorrection w <
        (2 ^ w.length - 3 ^ (List.count true w)) * n ↔
      nonCompensationCritical w ≤ n := by
  unfold nonCompensationCritical
  rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hgap, Nat.mul_comm n]

/-- Exact threshold form of compensated descent for a non-rebel word. -/
theorem wordCorrection_lt_gap_mul_iff_nonCompensationCritical_le_of_not_rebel
    (w : List Bool) (n : ℕ)
    (hw : ¬ CollatzEliminateOscillating.IsRebelWord w) :
    CollatzEliminateOscillating.wordCorrection w <
        (2 ^ w.length - 3 ^ (List.count true w)) * n ↔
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
        rw [boolWords, List.mem_flatMap] at h
        obtain ⟨v, hv, hw⟩ := h
        have hw' : w = v ++ [false] ∨ w = v ++ [true] := by
          simpa only [List.mem_cons, List.not_mem_nil, or_false] using hw
        have hvlen := (ih v).1 hv
        rcases hw' with rfl | rfl <;> simp [hvlen]
      · intro hlen
        rw [boolWords, List.mem_flatMap]
        obtain rfl | ⟨v, b, rfl⟩ := List.eq_nil_or_concat' w
        · simp at hlen
        · have hv : v.length = k := by simpa using hlen
          refine ⟨v, (ih v).2 hv, ?_⟩
          cases b <;> simp

/-- Corrections of rebel words are discarded by assigning them zero. -/
def nonRebelCorrection (w : List Bool) : ℕ :=
  if CollatzEliminateOscillating.IsRebelWord w then 0
  else CollatzEliminateOscillating.wordCorrection w

/-- Critical scores of rebel words are discarded by assigning them zero. -/
def nonRebelCritical (w : List Bool) : ℕ :=
  if CollatzEliminateOscillating.IsRebelWord w then 0
  else nonCompensationCritical w

/-- Join both non-rebel scores into an accumulator of componentwise maxima. -/
def wordMetricStep (w : List Bool) (best : ℕ × ℕ) : ℕ × ℕ :=
  (max (nonRebelCorrection w) best.1, max (nonRebelCritical w) best.2)

/-- Both exact non-rebel maxima, computed by one joint fold over all words. -/
def maxWordMetrics (k : ℕ) : ℕ × ℕ :=
  (boolWords k).foldr wordMetricStep (0, 0)

/-- The exact correction maximum among non-rebel words of a fixed length. -/
def maxWordCorrection (k : ℕ) : ℕ := (maxWordMetrics k).1

/-- The exact critical maximum among non-rebel words of a fixed length. -/
def maxNonCompensationCritical (k : ℕ) : ℕ := (maxWordMetrics k).2

/-- Both discarded-or-score values are bounded by the joint fold. -/
theorem nonRebelMetrics_le_foldr {ws : List (List Bool)} {w : List Bool}
    (hw : w ∈ ws) :
    nonRebelCorrection w ≤ (ws.foldr wordMetricStep (0, 0)).1 ∧
      nonRebelCritical w ≤ (ws.foldr wordMetricStep (0, 0)).2 := by
  induction ws with
  | nil => simp at hw
  | cons v ws ih =>
      simp only [List.foldr_cons, wordMetricStep]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨le_max_left _ _, le_max_left _ _⟩
      · exact ⟨(ih hw).1.trans (le_max_right _ _),
          (ih hw).2.trans (le_max_right _ _)⟩

/-- The first joint-fold component bounds every discarded-or-correction score. -/
theorem nonRebelCorrection_le_maxWordCorrection {w : List Bool} {k : ℕ}
    (hw : w ∈ boolWords k) : nonRebelCorrection w ≤ maxWordCorrection k := by
  exact (nonRebelMetrics_le_foldr hw).1

/-- The second joint-fold component bounds every discarded-or-critical score. -/
theorem nonRebelCritical_le_maxNonCompensationCritical {w : List Bool} {k : ℕ}
    (hw : w ∈ boolWords k) : nonRebelCritical w ≤ maxNonCompensationCritical k := by
  exact (nonRebelMetrics_le_foldr hw).2

/-- The depth correction maximum bounds every non-rebel word. -/
theorem wordCorrection_le_maxWordCorrection {w : List Bool} {k : ℕ}
    (hw : w ∈ boolWords k)
    (hwrebel : ¬ CollatzEliminateOscillating.IsRebelWord w) :
    CollatzEliminateOscillating.wordCorrection w ≤ maxWordCorrection k := by
  have hle := nonRebelCorrection_le_maxWordCorrection hw
  simpa [nonRebelCorrection, hwrebel] using hle

/-- The depth critical maximum bounds every non-rebel word. -/
theorem nonCompensationCritical_le_maxNonCompensationCritical
    {w : List Bool} {k : ℕ} (hw : w ∈ boolWords k)
    (hwrebel : ¬ CollatzEliminateOscillating.IsRebelWord w) :
    nonCompensationCritical w ≤ maxNonCompensationCritical k := by
  have hle := nonRebelCritical_le_maxNonCompensationCritical hw
  simpa [nonRebelCritical, hwrebel] using hle

end CollatzEliminateOscillating
