import Mathlib

set_option warningAsError true

/-!
# Level 3: bounded orbits and effective Diophantine exclusion

This module is autonomous.  It separates three inputs which are sometimes
conflated in informal Collatz arguments:

* boundedness of every positive orbit;
* exclusion of positive periodic points other than `1` and `2`;
* a quantitative lower bound for a nonvanishing two-term logarithmic form.

The first two inputs imply convergence to the accelerated trivial cycle.  A
Baker-type lower bound gives a numerical obstruction to a positive cycle
equation, but is not by itself asserted to solve Collatz.  The additional
correction inequality and the extraction of a cycle equation are explicit.
-/

namespace CollatzDiophantineRigidity

open Function

/-- A natural-valued deterministic orbit has one uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- A positive point having some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point belongs to the accelerated trivial cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- This is the actual boundedness hypothesis: every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- Positivity is inherited by every iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- A bounded deterministic orbit has a repeated value with ordered times. -/
theorem exists_lt_iterate_eq_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  obtain ⟨B, hB⟩ := h
  exact Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => T^[k] n) (t := Set.Iic B)
    (fun k => hB k) (Set.finite_Iic B)

/-- A bounded deterministic orbit meets a point of positive period. -/
theorem boundedOrbit_meets_positive_period {T : ℕ → ℕ} {n : ℕ}
    (h : BoundedOrbit T n) :
    ∃ i p : ℕ, 0 < p ∧ T^[p] (T^[i] n) = T^[i] n := by
  obtain ⟨i, j, hij, heq⟩ := exists_lt_iterate_eq_of_boundedOrbit h
  refine ⟨i, j - i, by omega, ?_⟩
  rw [← Function.iterate_add_apply]
  rw [show j - i + i = j by omega, heq]

/-- Boundedness and exclusion of nontrivial cycles force the orbit to reach
`1`.  The statement concerns a deterministic map and does not use compactness,
probability, or an unstated finite-verification hypothesis. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  have htriv := hcycles (T^[i] n) ⟨hi, p, hp, hper⟩
  rcases htriv with hone | htwo'
  · exact ⟨i, hone⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', htwo']
    exact htwo

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Reaching a point already known to have a bounded orbit forces the whole
orbit, including its finite prefix, to be bounded. -/
theorem boundedOrbit_of_reaches_bounded {T : ℕ → ℕ} {n m : ℕ}
    (hreach : ∃ k : ℕ, T^[k] n = m) (hm : BoundedOrbit T m) :
    BoundedOrbit T n := by
  obtain ⟨k, hk⟩ := hreach
  obtain ⟨B, hB⟩ := hm
  refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
  by_cases hj : j < k
  · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
        (Finset.mem_range.mpr hj)
    omega
  · have hdecomp : j = (j - k) + k := by omega
    rw [hdecomp, Function.iterate_add_apply, hk]
    exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- The accelerated Collatz map used in Levels 1 and 2. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Accelerated orbits of positive inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Both points of the accelerated two-cycle are positive periodic points. -/
theorem positivePeriodicPoint_one : PositivePeriodicPoint acceleratedStep 1 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

theorem positivePeriodicPoint_two : PositivePeriodicPoint acceleratedStep 2 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Reaching `1` is sufficient for accelerated-orbit boundedness. -/
theorem boundedOrbit_of_reachesOne {n : ℕ}
    (h : ReachesOne acceleratedStep n) : BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_reaches_bounded h accelerated_one_bounded

/-- The Level 3 no-divergence hypothesis, with no hidden assertion about
cycles and no restriction to almost every input. -/
def NoDivergentOrbitHypothesis : Prop :=
  EveryPositiveOrbitBounded acceleratedStep

/-- Conditional global convergence from boundedness and the trivial-cycle
classification. -/
theorem reachesOne_of_noDivergentOrbitHypothesis
    (hb : NoDivergentOrbitHypothesis)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycles acceleratedStep_two

/-- Under the trivial-cycle classification, global boundedness and global
convergence to `1` are equivalent. -/
theorem noDivergent_iff_reachesOne
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    NoDivergentOrbitHypothesis ↔
      ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  constructor
  · exact fun hb => reachesOne_of_noDivergentOrbitHypothesis hb hcycles
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)

/-- The exact integer cycle-equation interface.  It is deliberately an
addition on `ℕ`, not an equation involving truncated natural subtraction.
This is a purely algebraic predicate: by itself it carries no orbit, periodicity,
odd-count, or correction provenance, and `cycleEquation_scaled` exhibits
spurious solutions.  Only `canonicalCycleEquationExtraction` below ties these
data to an actual accelerated-Collatz orbit. -/
def CycleEquation (n k S c : ℕ) : Prop :=
  2 ^ k * n = 3 ^ S * n + c

/-- Both representatives of the `S = 1` trivial-cycle equation occur. -/
theorem cycleEquation_one : CycleEquation 1 2 1 1 := by
  norm_num [CycleEquation]

theorem cycleEquation_two : CycleEquation 2 2 1 2 := by
  norm_num [CycleEquation]

/-- A positive correction forces the power of two to exceed the power of
three, without assuming `S ≤ k`. -/
theorem pow_two_lt_of_cycleEquation {n k S c : ℕ}
    (_hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    3 ^ S < 2 ^ k := by
  unfold CycleEquation at h
  nlinarith

/-- In particular, `k = 0` is impossible for a positive equation of this
form, including the case `S = 0`. -/
theorem cycleEquation_k_pos {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) : 0 < k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst k
  have hlt := pow_two_lt_of_cycleEquation hn hc h
  simp only [pow_zero] at hlt
  have hge : 1 ≤ 3 ^ S := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- The two-term real logarithmic form attached to a cycle equation. -/
noncomputable def logGap (k S : ℕ) : ℝ :=
  (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3

theorem log_two_pow (k : ℕ) :
    Real.log (((2 ^ k : ℕ) : ℝ)) = (k : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow, Real.log_pow]
  norm_num

theorem log_three_pow (S : ℕ) :
    Real.log (((3 ^ S : ℕ) : ℝ)) = (S : ℝ) * Real.log 3 := by
  rw [Nat.cast_pow, Real.log_pow]
  norm_num

theorem logGap_eq_log_div (k S : ℕ) :
    logGap k S = Real.log (((2 ^ k : ℕ) : ℝ) / ((3 ^ S : ℕ) : ℝ)) := by
  rw [Real.log_div (by positivity) (by positivity), log_two_pow, log_three_pow,
    logGap]

/-- The logarithmic form is positive for every positive cycle equation. -/
theorem logGap_pos_of_cycleEquation {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    0 < logGap k S := by
  have hpow : ((3 ^ S : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast pow_two_lt_of_cycleEquation hn hc h
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < ((3 ^ S : ℕ) : ℝ)) hpow
  rw [log_two_pow, log_three_pow] at hlog
  exact sub_pos.mpr hlog

/-- The exact strict upper bound for the logarithmic gap.  No comparison
`S ≤ k`, small-`Λ` case split, or natural subtraction is used. -/
theorem logGap_lt_of_cycleEquation {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    logGap k S < (c : ℝ) / ((n : ℝ) * ((3 ^ S : ℕ) : ℝ)) := by
  have hA : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hB : (0 : ℝ) < ((3 ^ S : ℕ) : ℝ) := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have heqR : ((2 ^ k : ℕ) : ℝ) * (n : ℝ) =
      ((3 ^ S : ℕ) : ℝ) * (n : ℝ) + (c : ℝ) := by
    exact_mod_cast h
  have hne : ((2 ^ k : ℕ) : ℝ) / ((3 ^ S : ℕ) : ℝ) ≠ 1 := by
    intro hdiv
    have hab := (div_eq_one_iff_eq hB.ne').mp hdiv
    rw [hab] at heqR
    nlinarith
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hA hB) hne
  rw [Real.log_div hA.ne' hB.ne', log_two_pow, log_three_pow] at hlog
  change (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 < _
  calc
    (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3 <
        ((2 ^ k : ℕ) : ℝ) / ((3 ^ S : ℕ) : ℝ) - 1 := hlog
    _ = (c : ℝ) / ((n : ℝ) * ((3 ^ S : ℕ) : ℝ)) := by
      field_simp
      nlinarith

/-- A polynomially effective Baker-type lower bound.  The constants `C` and
`D` are data to the hypothesis; the definition does not claim that any
particular numerical constants have been proved here. -/
def BakerEffectiveGapHypothesis (C : ℝ) (D : ℕ) : Prop :=
  0 < C ∧ ∀ k S : ℕ, 0 < k → 2 ^ k ≠ 3 ^ S →
    C / (((max k S + 1 : ℕ) : ℝ) ^ D) ≤ |logGap k S|

/-- The explicit numerical obstruction imposed by an effective gap on any
positive solution of the exact cycle equation. -/
theorem baker_rigidity_of_cycleEquation {C : ℝ} {D : ℕ}
    (hB : BakerEffectiveGapHypothesis C D) {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    C * (n : ℝ) * ((3 ^ S : ℕ) : ℝ) <
      (c : ℝ) * (((max k S + 1 : ℕ) : ℝ) ^ D) := by
  have hk : 0 < k := cycleEquation_k_pos hn hc h
  have hpow : 3 ^ S < 2 ^ k := pow_two_lt_of_cycleEquation hn hc h
  have hne : 2 ^ k ≠ 3 ^ S := by omega
  have hlow := hB.2 k S hk hne
  rw [abs_of_pos (logGap_pos_of_cycleEquation hn hc h)] at hlow
  have hupper := logGap_lt_of_cycleEquation hn hc h
  have hlt := hlow.trans_lt hupper
  have hM : (0 : ℝ) < (((max k S + 1 : ℕ) : ℝ) ^ D) := by positivity
  have hden : (0 : ℝ) < (n : ℝ) * ((3 ^ S : ℕ) : ℝ) := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hcross := (div_lt_div_iff₀ hM hden).mp hlt
  nlinarith

/-- Equivalently, the effective gap gives an explicit upper bound on the
starting value of a positive cycle equation. -/
theorem baker_upper_bound_of_cycleEquation {C : ℝ} {D : ℕ}
    (hB : BakerEffectiveGapHypothesis C D) {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (h : CycleEquation n k S c) :
    (n : ℝ) < (c : ℝ) * (((max k S + 1 : ℕ) : ℝ) ^ D) /
      (C * ((3 ^ S : ℕ) : ℝ)) := by
  have hthree : (0 : ℝ) < ((3 ^ S : ℕ) : ℝ) := by positivity
  apply (lt_div_iff₀ (mul_pos hB.1 hthree)).2
  have hstrict := baker_rigidity_of_cycleEquation hB hn hc h
  nlinarith

/-- A chosen exact cycle-equation witness based at `n`.  Packaging the
indices and correction lets later hypotheses refer to this particular witness,
rather than to every integer solution of the same display equation. -/
structure CycleEquationWitness (n : ℕ) where
  k : ℕ
  S : ℕ
  c : ℕ
  correction_pos : 0 < c
  equation : CycleEquation n k S c

/-- A purely equational extraction interface: every positive periodic point
outside `{1, 2}` yields a chosen positive exact cycle equation.  The interface
itself does not require the returned data to come from the orbit of `T`, so it
is not, by itself, a dynamics-to-arithmetic bridge.  Only
`canonicalCycleEquationExtraction` below selects an actual positive period and
uses its `cycleOdds` and `cycleCorrection`, thereby incorporating the dynamical
provenance.  Such dynamical provenance is not automatic for an arbitrary
extraction or map. -/
def NontrivialCycleEquationExtraction (T : ℕ → ℕ) : Type :=
  ∀ x : ℕ, PositivePeriodicPoint T x → 2 < x → CycleEquationWitness x

/-- A quantitative correction inequality for the canonical witness selected
by `hextract`.  This dependency is essential: quantifying over arbitrary
integer solutions would include spurious dilations of the trivial equation. -/
def NontrivialCycleExclusionBound {T : ℕ → ℕ} (C : ℝ) (D : ℕ)
    (hextract : NontrivialCycleEquationExtraction T) : Prop :=
  ∀ x : ℕ, ∀ hx : PositivePeriodicPoint T x, ∀ hx2 : 2 < x,
    let w := hextract x hx hx2
    (w.c : ℝ) * (((max w.k w.S + 1 : ℕ) : ℝ) ^ D) ≤
      C * (x : ℝ) * ((3 ^ w.S : ℕ) : ℝ)

/-- A single positive cycle equation is incompatible with its reverse
explicit correction bound and the effective gap. -/
theorem no_cycleEquation_of_baker_of_exclusion {C : ℝ} {D : ℕ}
    (hB : BakerEffectiveGapHypothesis C D) {n k S c : ℕ}
    (hn : 0 < n) (hc : 0 < c) (heq : CycleEquation n k S c)
    (hbound : (c : ℝ) * (((max k S + 1 : ℕ) : ℝ) ^ D) ≤
      C * (n : ℝ) * ((3 ^ S : ℕ) : ℝ)) : False := by
  have hstrict := baker_rigidity_of_cycleEquation hB hn hc heq
  nlinarith

/-- Conditional no-nontrivial-cycle theorem, using the same extracted
witness in the equation and in the correction bound. -/
theorem onlyTrivialPositiveCycles_of_baker {C : ℝ} {D : ℕ}
    (hB : BakerEffectiveGapHypothesis C D)
    (hextract : NontrivialCycleEquationExtraction acceleratedStep)
    (hexclude : NontrivialCycleExclusionBound C D hextract) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  by_cases hx2 : x ≤ 2
  · have hxpos := hx.1
    omega
  · have hxgt : 2 < x := by omega
    let w := hextract x hx hxgt
    have hstrict := baker_rigidity_of_cycleEquation hB hx.1 w.correction_pos w.equation
    have hbound : (w.c : ℝ) * (((max w.k w.S + 1 : ℕ) : ℝ) ^ D) ≤
        C * (x : ℝ) * ((3 ^ w.S : ℕ) : ℝ) := hexclude x hx hxgt
    nlinarith

/-- Conditional global convergence: bounded positive orbits, the effective
gap, the exact cycle-equation extraction, and its explicit correction
exclusion imply that every positive input reaches `1`. -/
theorem reachesOne_of_noDivergent_and_baker {C : ℝ} {D : ℕ}
    (hb : NoDivergentOrbitHypothesis)
    (hB : BakerEffectiveGapHypothesis C D)
    (hextract : NontrivialCycleEquationExtraction acceleratedStep)
    (hexclude : NontrivialCycleExclusionBound C D hextract) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_noDivergentOrbitHypothesis hb
    (onlyTrivialPositiveCycles_of_baker hB hextract hexclude)

/-- Every `n` is an abstract integer solution with `(k, S, c) = (2, 1, n)`.
Most of these are not accelerated Collatz cycle witnesses. -/
theorem cycleEquation_scaled (n : ℕ) : CycleEquation n 2 1 n := by
  norm_num [CycleEquation]; omega

/-- Restricting a universal exclusion bound to `2 < n` does not repair it:
the scaled abstract solution at `n = 3` already contradicts Baker rigidity.
Thus an exclusion bound must be tied to actual extracted cycle data. -/
theorem baker_incompatible_with_universal_nontrivial_exclusion {C : ℝ} {D : ℕ}
    (hB : BakerEffectiveGapHypothesis C D)
    (hall : ∀ n k S c : ℕ, 0 < n → 0 < c → 2 < n → CycleEquation n k S c →
      (c : ℝ) * (((max k S + 1 : ℕ) : ℝ) ^ D) ≤
        C * (n : ℝ) * ((3 ^ S : ℕ) : ℝ)) : False := by
  exact no_cycleEquation_of_baker_of_exclusion hB
    (by norm_num : 0 < (3 : ℕ)) (by norm_num : 0 < (3 : ℕ))
    (cycleEquation_scaled 3) (hall 3 2 1 3 (by norm_num) (by norm_num) (by norm_num)
      (cycleEquation_scaled 3))

/-- The correction `c` in this module is not a small-period parameter.  In
particular, an assumption `c ≤ 1` cannot be imposed on all trivial-cycle
representatives: the representative based at `2` has correction `2`. -/
theorem cycleEquation_with_correction_two :
    ∃ n k S : ℕ, CycleEquation n k S 2 :=
  ⟨2, 2, 1, cycleEquation_two⟩

end CollatzDiophantineRigidity

#print axioms CollatzDiophantineRigidity.exists_lt_iterate_eq_of_boundedOrbit
#print axioms CollatzDiophantineRigidity.boundedOrbit_meets_positive_period
#print axioms CollatzDiophantineRigidity.reachesOne_of_boundedOrbit
#print axioms CollatzDiophantineRigidity.boundedOrbit_of_period
#print axioms CollatzDiophantineRigidity.boundedOrbit_of_reaches_bounded
#print axioms CollatzDiophantineRigidity.positivePeriodicPoint_one
#print axioms CollatzDiophantineRigidity.positivePeriodicPoint_two
#print axioms CollatzDiophantineRigidity.boundedOrbit_of_reachesOne
#print axioms CollatzDiophantineRigidity.reachesOne_of_noDivergentOrbitHypothesis
#print axioms CollatzDiophantineRigidity.noDivergent_iff_reachesOne
#print axioms CollatzDiophantineRigidity.cycleEquation_k_pos
#print axioms CollatzDiophantineRigidity.logGap_pos_of_cycleEquation
#print axioms CollatzDiophantineRigidity.logGap_lt_of_cycleEquation
#print axioms CollatzDiophantineRigidity.baker_rigidity_of_cycleEquation
#print axioms CollatzDiophantineRigidity.baker_upper_bound_of_cycleEquation
#print axioms CollatzDiophantineRigidity.onlyTrivialPositiveCycles_of_baker
#print axioms CollatzDiophantineRigidity.reachesOne_of_noDivergent_and_baker
#print axioms CollatzDiophantineRigidity.cycleEquation_scaled
#print axioms CollatzDiophantineRigidity.baker_incompatible_with_universal_nontrivial_exclusion
