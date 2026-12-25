import Mathlib

set_option warningAsError true
set_option maxRecDepth 100000

/-!
# Adversarial Lean checks for `Level10_SurvivorTree16`

This file intentionally keeps the literal `Survives16` predicate separate from
its strengthened survivor-tree version.  The two small finite certificates use
ordinary `decide`; no native evaluator or additional axioms are used.
-/

namespace Collatz.Level10.SurvivorTree16.Audit

/-- One division-accelerated Collatz step. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- Number of odd states at times `0, ..., k-1`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if Even (acceleratedOrbit n k) then 0 else 1

/-- Forward affine correction in `2^k*T^k(n)=3^S*n+C`. -/
def cycleCorrection (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      if Even (acceleratedOrbit n k) then cycleCorrection n k
      else 3 * cycleCorrection n k + 2 ^ k

/-- Literal Level-9 survivor predicate. -/
def Survives8 (r : ℕ) : Prop := 6 ≤ cycleOdds r 8

/-- Literal length-16 high-odd predicate, without a parent-fiber assumption. -/
def Survives16 (x : ℕ) : Prop := 11 ≤ cycleOdds x 16

/-- Corrected predicate whose instances lie in the 37 Level-9 parent fibers. -/
def TreeSurvives16 (x : ℕ) : Prop := Survives8 (x % 256) ∧ Survives16 x

/-- The strengthened tree predicate, unlike the literal one, has the hierarchy. -/
theorem treeSurvives16_implies_survives8 {x : ℕ} (hx : TreeSurvives16 x) :
    Survives8 (x % 256) := hx.1

/-- A kernel-checked counterexample to the requested literal hierarchy. -/
theorem hierarchy_counterexample : Survives16 73 ∧ ¬ Survives8 (73 % 256) := by
  unfold Survives16 Survives8
  decide

/-- Apostrophe-suffixed alias, included in the independent axiom audit. -/
theorem hierarchy_counterexample' : cycleOdds 73 8 = 5 ∧ cycleOdds 73 16 = 11 := by
  decide

/-- Consequently the universally quantified hierarchy statement is false. -/
theorem literal_hierarchy_false :
    ¬ ∀ x : ℕ, Survives16 x → Survives8 (x % 256) := by
  intro h
  exact hierarchy_counterexample.2 (h 73 hierarchy_counterexample.1)

/-- The unrestricted count is the top six binomial coefficients, as an
arithmetic identity; the exhaustive enumeration is in `audit_survivor16.py`. -/
theorem literal_N16_as_binomial_sum :
    (Finset.Icc 11 16).sum (Nat.choose 16) = 6885 := by
  decide

/-- The literal density is greater than nine percent, not smaller. -/
theorem literal_density_not_below_nine_percent : 9 * 65536 < 100 * 6885 := by
  decide

/-- The corrected tree count is below nine percent. -/
theorem tree_density_below_nine_percent : 100 * 4127 < 9 * 65536 := by
  decide

/-- The two densities are related by the 2758 literal-hierarchy counterexamples. -/
theorem counterexample_count_arithmetic : 6885 - 4127 = 2758 := by
  decide

/-- Arithmetic in the exact parent-level survivor table.  Membership and the
per-parent child counts are checked independently by the exhaustive Python audit. -/
theorem survivor_parent_table_arithmetic :
    Nat.choose 8 3 * 1 + Nat.choose 8 4 * 9 + Nat.choose 8 5 * 37 +
        Nat.choose 8 6 * 93 + Nat.choose 8 7 * 163 + Nat.choose 8 8 * 219 = 6885 ∧
      Nat.choose 8 6 * 93 + Nat.choose 8 7 * 163 + Nat.choose 8 8 * 219 = 4127 ∧
      Nat.choose 8 3 * 1 + Nat.choose 8 4 * 9 + Nat.choose 8 5 * 37 = 2758 := by
  decide

/-- Witness attaining the exact uniform correction ratio `3713600/6487`. -/
theorem uniform_ratio_attained :
    acceleratedOrbit 65472 16 = 59048 ∧
      cycleOdds 65472 16 = 10 ∧ cycleCorrection 65472 16 = 3713600 := by
  decide

/-- Arithmetic sharpness of the uniform integer cutoff 573. -/
theorem uniform_cutoff_573_sharp :
    572 * 6487 < 3713600 ∧ 3713600 < 573 * 6487 := by
  decide

/-- The only good-class non-descents below 26 are `0,1,2`.  This deliberately
small certificate avoids the memory-heavy monolithic decision over 573 values;
the separate threshold component certifies the full uniform range in chunks. -/
theorem good16_nondescent_below_26 :
    ∀ n : Fin 26, n.val ≤ acceleratedOrbit n.val 16 → cycleOdds n.val 16 ≤ 10 →
      n.val = 0 ∨ n.val = 1 ∨ n.val = 2 := by
  decide

/-- No input from 3 through 25 is a counterexample to the combined statement.
The separate threshold component handles larger inputs by the uniform bounds. -/
theorem joint_nondescent_below_26 :
    ∀ n : Fin 26, 3 ≤ n.val → n.val ≤ acceleratedOrbit n.val 8 →
      n.val ≤ acceleratedOrbit n.val 16 →
      Survives8 (n.val % 256) ∧ Survives16 n.val := by
  unfold Survives8 Survives16
  decide

/-- The Level-9 good-class exceptions all descend by time 16. -/
theorem level9_exceptions_descend_at_16 :
    acceleratedOrbit 7 16 = 2 ∧ acceleratedOrbit 9 16 = 2 ∧
      acceleratedOrbit 18 16 = 1 ∧ acceleratedOrbit 19 16 = 1 ∧
      acceleratedOrbit 25 16 = 1 := by
  decide

/-- Input 2 shows why the exact global joint cutoff cannot be below 3. -/
theorem joint_cutoff_lower_witness :
    2 ≤ acceleratedOrbit 2 8 ∧ 2 ≤ acceleratedOrbit 2 16 ∧
      ¬ Survives8 (2 % 256) ∧ ¬ Survives16 2 := by
  unfold Survives8 Survives16
  decide

#print axioms treeSurvives16_implies_survives8
#print axioms hierarchy_counterexample
#print axioms hierarchy_counterexample'
#print axioms literal_hierarchy_false
#print axioms literal_N16_as_binomial_sum
#print axioms survivor_parent_table_arithmetic
#print axioms uniform_ratio_attained
#print axioms good16_nondescent_below_26
#print axioms joint_nondescent_below_26
#print axioms level9_exceptions_descend_at_16
#print axioms joint_cutoff_lower_witness

end Collatz.Level10.SurvivorTree16.Audit
