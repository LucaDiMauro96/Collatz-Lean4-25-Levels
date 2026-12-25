import Mathlib

/-!
# An honest Level 6 / Level 7 / Level 8 architecture

This file is autonomous and uses only `Mathlib`. It proves a conditional
closure, not the Collatz conjecture. The new Level 6 input contains only
finite-prefix rigidity. The penultimate Level 7 package contains explicit
small-height, large-height convergent, and large-height nonconvergent cycle
exclusions, together with the two complementary Lyapunov inputs.

In particular, convergent-only cycle exclusion is not presented as full cycle
exclusion. Small height means that some forward orbit value is below the given
bound, not that a period is small. It is a separate case even when the cycle
also has a convergent-period ratio. Large-height cycles whose every closed-
period ratio is nonconvergent form the remaining explicit residual.

Likewise, the Lyapunov input has a nonoverflow branch and an overflow fallback.
It would be incorrect to assume that every accelerated orbit is nonoverflow:
the theorem `three_not_noOddOverflowOrbit` below refutes that assertion at 3.
-/

namespace CollatzLevel78Architecture

set_option autoImplicit false
set_option warningAsError true

open Filter Function

/-- The Terras--Lagarias accelerated map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the starting point. -/
def acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ := acceleratedStep^[m] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n m : ℕ) :
    acceleratedOrbit n (m + 1) = acceleratedStep (acceleratedOrbit n m) := by
  exact Function.iterate_succ_apply' acceleratedStep m n

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (acceleratedOrbit n k) = true then 1 else 0

/-- The finite Cesàro mean of accelerated-orbit parity. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic critical frequency. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The upper accelerated odd-parity Cesàro frequency is below `thetaCrit`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < thetaCrit

/-- [H] Finite-prefix rigidity; no inhabitant is constructed here. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n

/-- A natural-valued deterministic orbit has one uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- A positive point having some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point belongs to the trivial two-cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Actual strict descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- Exact absence of overflow at every odd step of one orbit. -/
def NoOddOverflowOrbit (n : ℕ) : Prop :=
  ∀ j : ℕ, acceleratedOrbit n j % 2 = 1 →
    3 * acceleratedOrbit n j + 1 < 2 ^ (Nat.size (acceleratedOrbit n j) + 1)

/-- [H] Complementary Lyapunov obligations. The first field covers orbits
with no odd overflow; the second explicitly covers every other orbit. -/
structure NonoverflowLyapunovInput : Prop where
  nonoverflow_descent : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
    NoOddOverflowOrbit n →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n
  overflow_descent : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
    ¬ NoOddOverflowOrbit n →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

/-- A ratio arising from an actual closed accelerated-orbit period. -/
def ClosedPeriodRatio (n k S : ℕ) : Prop :=
  0 < k ∧ acceleratedOrbit n k = n ∧ S = oddCount n k

/-- Membership of a natural ratio with positive denominator among the
convergents of `log 2 / log 3`. The guard excludes the total-division collapse
`S / 0 = 0` in `ℚ`. -/
def IsLogTwoDivLogThreeConvergent (S k : ℕ) : Prop :=
  0 < k ∧ ∃ j : ℕ, (GenContFract.of thetaCrit).convs j =
    (((S : ℚ) / (k : ℚ) : ℚ) : ℝ)

/-- The point has some actual closed period whose odd-count ratio is a
convergent. Using some (not necessarily minimal) period is intentional. -/
def ConvergentPeriodicPoint (n : ℕ) : Prop :=
  ∃ k S : ℕ, ClosedPeriodRatio n k S ∧ IsLogTwoDivLogThreeConvergent S k

/-- A positive periodic point has height at most `H` when some forward value
is at most `H`. This is cycle height, not a bound on any period. -/
def SmallHeightPeriodicPoint (H n : ℕ) : Prop :=
  PositivePeriodicPoint acceleratedStep n ∧ ∃ j : ℕ, acceleratedOrbit n j ≤ H

/-- [H] Separate small-height residual exclusion, irrespective of whether a
closed-period ratio is convergent. The positive cutoff prevents the degenerate
case `H = 0`, which would hold only because positive orbits never reach zero. -/
def SmallHeightResidualCycleExclusion (H : ℕ) : Prop :=
  0 < H ∧ ∀ n : ℕ, SmallHeightPeriodicPoint H n → n = 1 ∨ n = 2

/-- [H] Exclusion for large-height actual positive cycles with a convergent
period. The large-height premise is explicit so small-height cases cannot be
smuggled into a continued-fraction threshold argument. -/
def ConvergentCycleExclusion (H : ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint acceleratedStep n →
    ¬ SmallHeightPeriodicPoint H n → ConvergentPeriodicPoint n → n = 1 ∨ n = 2

/-- [H] The remaining large-height residual: actual positive cycles none of
whose closed periods has a convergent odd-count ratio. -/
def NonconvergentResidualCycleExclusion (H : ℕ) : Prop :=
  ∀ n : ℕ, PositivePeriodicPoint acceleratedStep n →
    ¬ SmallHeightPeriodicPoint H n → ¬ ConvergentPeriodicPoint n → n = 1 ∨ n = 2

/-- [H] New Level 6 input. Unlike the old Level 5 package, this structure does
not contain full positive-cycle exclusion or Lyapunov descent. -/
structure Level6_DiophantineContinuedFractionInput : Prop where
  finitePrefixRigidity : DiophantineFinitePrefixRigidity

/-- [H] Penultimate bridge at an explicit small-height cutoff. The three
cycle fields cover small height, large-height convergent, and large-height
nonconvergent cases. Any proposed subcritical residual follows this same case
split; subcriticality is not silently identified with small period. The
overflow field prevents the nonoverflow Lyapunov branch from being used
outside its domain. -/
structure Level7_PenultimateBakerConvergentBridge (H : ℕ) : Prop where
  smallHeightResidualCycleExclusion : SmallHeightResidualCycleExclusion H
  convergentCycleExclusion : ConvergentCycleExclusion H
  nonconvergentResidualCycleExclusion : NonconvergentResidualCycleExclusion H
  nonoverflowLyapunov : NonoverflowLyapunovInput

/-- The final positive Collatz statement. It is not asserted unconditionally. -/
def Level8_CompleteCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Boundedness gives an ordered repetition in a deterministic orbit. -/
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

/-- Boundedness and full positive-cycle exclusion force an initially positive
orbit to reach `1`. -/
theorem reachesOne_of_boundedOrbit {T : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ m : ℕ, 0 < m → 0 < T m)
    (hn : 0 < n) (hb : BoundedOrbit T n)
    (hcycles : OnlyTrivialPositiveCycles T) (htwo : T 2 = 1) :
    ReachesOne T n := by
  obtain ⟨i, p, hp, hper⟩ := boundedOrbit_meets_positive_period hb
  have hi : 0 < T^[i] n := iterate_pos hpos hn i
  rcases hcycles (T^[i] n) ⟨hi, p, hp, hper⟩ with hone | htwo'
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

/-- Reaching a point with bounded orbit bounds the whole orbit, including its
finite prefix. -/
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

/-- Positive accelerated inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

@[simp] theorem acceleratedStep_zero : acceleratedStep 0 = 0 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- Every accelerated iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    0 < acceleratedOrbit n m := by
  exact iterate_pos (fun _ h => acceleratedStep_pos h) hn m

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- Reaching `1` is sufficient for accelerated-orbit boundedness. -/
theorem boundedOrbit_of_reachesOne {n : ℕ}
    (h : ReachesOne acceleratedStep n) : BoundedOrbit acceleratedStep n :=
  boundedOrbit_of_reaches_bounded h accelerated_one_bounded

/-- Well-founded positive-time descent gives boundedness. -/
theorem boundedOrbit_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1) (hdesc : StrictDescent T) :
    EveryPositiveOrbitBounded T := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        rw [hdecomp, Function.iterate_add_apply]
        exact (hB (j - k)).trans (Nat.le_add_left B _)

/-- Conditional boundedness for the accelerated map from strict descent. -/
theorem collatz_bounded_of_strictDescent (hdesc : StrictDescent acceleratedStep) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded hdesc

/-- The complementary Lyapunov fields combine without any global nonoverflow
assumption. -/
theorem strictDescent_of_level6_and_level7 {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) : StrictDescent acceleratedStep := by
  intro n hn
  have hfreq := h6.finitePrefixRigidity.below_threshold n hn
  by_cases hno : NoOddOverflowOrbit n
  · obtain ⟨N, hN, hdesc⟩ :=
      h7.nonoverflowLyapunov.nonoverflow_descent n hn hfreq hno
    exact ⟨N, by omega, hdesc⟩
  · obtain ⟨N, hN, hdesc⟩ :=
      h7.nonoverflowLyapunov.overflow_descent n hn hfreq hno
    exact ⟨N, by omega, hdesc⟩

/-- Small height, large-height convergent, and large-height nonconvergent
exclusions give full positive-cycle exclusion by an explicit three-way split. -/
theorem onlyTrivialPositiveCycles_of_level7 {H : ℕ}
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro n hn
  by_cases hsmall : SmallHeightPeriodicPoint H n
  · exact h7.smallHeightResidualCycleExclusion.2 n hsmall
  by_cases hconv : ConvergentPeriodicPoint n
  · exact h7.convergentCycleExclusion n hn hsmall hconv
  · exact h7.nonconvergentResidualCycleExclusion n hn hsmall hconv

/-- Boundedness supplied by the new Level 6/7 interface. -/
theorem level6_and_level7_bounded {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    EveryPositiveOrbitBounded acceleratedStep :=
  collatz_bounded_of_strictDescent (strictDescent_of_level6_and_level7 h6 h7)

/-- **Conditional Level 6 and Level 7 imply Level 8.** The proof uses
finite-prefix rigidity, both Lyapunov branches, deterministic finite-orbit
repetition, and all three complementary cycle exclusions. -/
theorem level6_and_level7_implies_level8 {H : ℕ}
    (h6 : Level6_DiophantineContinuedFractionInput)
    (h7 : Level7_PenultimateBakerConvergentBridge H) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) (by omega)
    (level6_and_level7_bounded h6 h7 n (by omega))
    (onlyTrivialPositiveCycles_of_level7 h7) acceleratedStep_two

/-- The usual single Lyapunov implication is enough to construct the split
input; this is a convenience theorem, not an assertion that it holds. -/
theorem nonoverflowLyapunovInput_of_full
    (h : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n →
      ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n) : NonoverflowLyapunovInput := by
  exact ⟨fun n hn hfreq _ => h n hn hfreq,
    fun n hn hfreq _ => h n hn hfreq⟩

/-- Reaching `1` is immediate from `1`, at time zero. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- Reaching `1` from `2` takes one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- The zero orbit is fixed. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

/-- Zero never reaches `1`, so Level 8 must remain positive-only. -/
theorem zero_never_reachesOne : ¬ ReachesOne acceleratedStep 0 := by
  rintro ⟨k, hk⟩
  change acceleratedOrbit 0 k = 1 at hk
  rw [acceleratedOrbit_zero_start] at hk
  norm_num at hk

/-- A global no-odd-overflow premise would be false: the odd step at `3`
already has `3 * 3 + 1 = 10 ≥ 2 ^ (size 3 + 1) = 8`. -/
theorem three_not_noOddOverflowOrbit : ¬ NoOddOverflowOrbit 3 := by
  intro h
  have hodd : acceleratedOrbit 3 0 % 2 = 1 := by decide
  have hbound := h 0 hodd
  have hsize : Nat.size (acceleratedOrbit 3 0) = 2 := by decide
  rw [hsize] at hbound
  norm_num [acceleratedOrbit] at hbound

#print axioms CollatzLevel78Architecture.boundedOrbit_meets_positive_period
#print axioms CollatzLevel78Architecture.reachesOne_of_boundedOrbit
#print axioms CollatzLevel78Architecture.boundedOrbit_of_strictDescent
#print axioms CollatzLevel78Architecture.strictDescent_of_level6_and_level7
#print axioms CollatzLevel78Architecture.onlyTrivialPositiveCycles_of_level7
#print axioms CollatzLevel78Architecture.level6_and_level7_bounded
#print axioms CollatzLevel78Architecture.level6_and_level7_implies_level8
#print axioms CollatzLevel78Architecture.nonoverflowLyapunovInput_of_full
#print axioms CollatzLevel78Architecture.zero_never_reachesOne
#print axioms CollatzLevel78Architecture.three_not_noOddOverflowOrbit

end CollatzLevel78Architecture
