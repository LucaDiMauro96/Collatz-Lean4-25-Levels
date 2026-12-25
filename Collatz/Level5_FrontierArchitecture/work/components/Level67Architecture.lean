import Mathlib

/-!
# Level 6 / Level 7 frontier-reduction architecture

This autonomous component defines the open Level 6 inputs and the positive
Level 7 conclusion. It proves only conditional reductions. In particular,
finite-prefix rigidity, Lyapunov descent, and exclusion of nontrivial positive
cycles remain fields of `Level6`; none is asserted unconditionally.

The finite repetition interface is the small deterministic argument already
verified in `Collatz/Level4_2AdicFinitaryBridge/work/components/
ConditionalClosure.lean`. The new work here is the explicit positive-time
`StrictDescent` interface, its well-founded boundedness consequence, and the
Level 6 / Level 7 packaging. Ordinary binary digits play no role: the
frequency below is the accelerated-orbit odd-parity Cesàro frequency.
-/

namespace CollatzFrontierReduction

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

/-- The finite Cesàro mean of the accelerated parity observable. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic threshold used by the preceding levels. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The upper accelerated odd-parity Cesàro frequency is below `θ`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < θ

/-- [H] Finite-prefix rigidity interface; this is not a proved assertion. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- [H] The separate open implication from low upper frequency to actual
positive-time strict descent. -/
def LyapunovDescentHypothesis : Prop :=
  ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit →
    ∃ N : ℕ, 1 ≤ N ∧ acceleratedOrbit n N < n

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

/-- [H] Every positive periodic point belongs to the trivial two-cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Actual strict descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

/-- Small copied finite-orbit interface: boundedness gives ordered repetition. -/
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

/-- Boundedness and exclusion of nontrivial positive cycles force a positive
orbit to reach `1`. Positivity of the whole forward orbit is essential. -/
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

/-- Reaching a point with bounded orbit bounds the whole orbit, including
its finite prefix. -/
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

/-- The zero orbit is fixed; it is deliberately outside `Level7`. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

/-- The trivial cycle based at `1` has period two. -/
theorem positivePeriodicPoint_one : PositivePeriodicPoint acceleratedStep 1 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The other representative of the trivial two-cycle. -/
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

/-- Well-founded descent gives boundedness. The descent time is explicitly
positive; no frequency inequality is converted into descent here. -/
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

/-- Rigidity and the separate Lyapunov interface yield positive-time strict
 descent. The second input is indispensable and remains explicit. -/
theorem strictDescent_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) : StrictDescent acceleratedStep := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hR.below_threshold n hn)
  exact ⟨N, by omega, hdesc⟩

/-- Conditional boundedness with both open interfaces visible. -/
theorem collatz_bounded_of_diophantine_rigidity_and_descent
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact collatz_bounded_of_strictDescent
    (strictDescent_of_rigidity_and_lyapunov hR hD)

/-- Deterministic closure from boundedness and positive-cycle exclusion. -/
theorem reachesOne_of_bounded_positive_orbits
    (hb : EveryPositiveOrbitBounded acceleratedStep)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycles acceleratedStep_two

/-- [H] Level 6 package. Every field is an open hypothesis, not a theorem.
Rigidity and Lyapunov descent already give positive-time strict descent and
hence `Level7` by well-founded induction, without using the cycle field.
Conversely, `Level7` supplies Lyapunov descent and trivial-cycle exclusion.
Thus the whole package is logically equivalent to
`DiophantineFinitePrefixRigidity ∧ Level7`; it is not an independently weaker
penultimate assumption. -/
structure Level6 : Prop where
  finitePrefixRigidity : DiophantineFinitePrefixRigidity
  positiveCycleExclusion : OnlyTrivialPositiveCycles acceleratedStep
  lyapunovDescent : LyapunovDescentHypothesis

/-- Level 7 is exactly positive finite-time arrival at `1`: no rigidity,
carry, cycle-exclusion or Baker hypothesis is included in the conclusion.
Under fixed finite-prefix rigidity, `LyapunovDescentHypothesis` is equivalent
to this statement; `Level6` is correspondingly equivalent to rigidity plus
`Level7`. -/
def Level7 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Level 6 supplies boundedness of every positive accelerated orbit. -/
theorem level6_bounded (h : Level6) : EveryPositiveOrbitBounded acceleratedStep :=
  collatz_bounded_of_diophantine_rigidity_and_descent
    h.finitePrefixRigidity h.lyapunovDescent

/-- Under positive-cycle exclusion, global boundedness and Level 7 are
actually equivalent. The reverse implication uses boundedness of `1 ↔ 2`. -/
theorem everyPositiveBounded_iff_level7
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    EveryPositiveOrbitBounded acceleratedStep ↔ Level7 := by
  constructor
  · intro hb n hn
    exact reachesOne_of_bounded_positive_orbits hb hcycles n (by omega)
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)

/-- **Conditional Level 6 implies Level 7.** No open Level 6 field is proved. -/
theorem level6_implies_level7 (h : Level6) : Level7 := by
  exact (everyPositiveBounded_iff_level7 h.positiveCycleExclusion).mp
    (level6_bounded h)

/-- Unpackaged form convenient for integration with earlier components. -/
theorem level7_of_rigidity_and_lyapunov_and_cycles
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) : Level7 := by
  exact level6_implies_level7 ⟨hR, hcycles, hD⟩

/-- Reaching `1` is immediate from `1`, at time zero. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- Reaching `1` from `2` takes one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- The fixed zero orbit never reaches `1`, showing why Level 7 is positive-only. -/
theorem zero_never_reachesOne : ¬ ReachesOne acceleratedStep 0 := by
  rintro ⟨k, hk⟩
  change acceleratedOrbit 0 k = 1 at hk
  rw [acceleratedOrbit_zero_start] at hk
  norm_num at hk

end CollatzFrontierReduction

#print axioms CollatzFrontierReduction.boundedOrbit_meets_positive_period
#print axioms CollatzFrontierReduction.reachesOne_of_boundedOrbit
#print axioms CollatzFrontierReduction.boundedOrbit_of_strictDescent
#print axioms CollatzFrontierReduction.strictDescent_of_rigidity_and_lyapunov
#print axioms CollatzFrontierReduction.collatz_bounded_of_diophantine_rigidity_and_descent
#print axioms CollatzFrontierReduction.everyPositiveBounded_iff_level7
#print axioms CollatzFrontierReduction.level6_bounded
#print axioms CollatzFrontierReduction.level6_implies_level7
#print axioms CollatzFrontierReduction.level7_of_rigidity_and_lyapunov_and_cycles
#print axioms CollatzFrontierReduction.zero_never_reachesOne
