import Mathlib

set_option warningAsError true

/-!
# Level 4 → Level 5: the conditional deterministic closure

This autonomous component keeps the three inputs to the closure separate:

* finite-prefix rigidity supplies a low upper Cesàro frequency;
* `LyapunovDescentHypothesis` converts that frequency statement into an actual
  strict descent of an iterate;
* bounded deterministic orbits and exclusion of nontrivial positive cycles
  force convergence to the accelerated trivial cycle.

No assertion here derives the second input from finitary carry information.
The final theorem has the second input as an explicit argument.  The last
section also gives a concrete counterexample showing why positivity of the
forward orbit cannot be omitted from the deterministic cycle argument.
-/

namespace CollatzLevel4Closure

open Filter Function

/-- The Terras--Lagarias accelerated map: an odd step is immediately halved. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the initial value. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

/-- The parity observable, with `true` meaning odd. -/
def oddBit (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Number of odd terms among the first `N` accelerated iterates. -/
def oddCount (n : ℕ) (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, if oddBit (acceleratedOrbit n k) = true then 1 else 0

/-- The finite Cesàro mean of the accelerated parity observable. -/
noncomputable def cesaroMean (n : ℕ) (N : ℕ) : ℝ :=
  (oddCount n N : ℝ) / (N : ℝ)

/-- The logarithmic threshold used in the preceding levels. -/
noncomputable def thetaCrit : ℝ := Real.log 2 / Real.log 3

/-- The upper Cesàro frequency of odd accelerated steps is below `θ`. -/
def HasOddFrequencyLimSupBelow (n : ℕ) (θ : ℝ) : Prop :=
  limsup (fun N => cesaroMean n N) atTop < θ

/-- The finite-prefix rigidity interface, not a proved Collatz assertion. -/
structure DiophantineFinitePrefixRigidity : Prop where
  below_threshold : ∀ n : ℕ, 1 < n → HasOddFrequencyLimSupBelow n thetaCrit

/-- The separate open implication from low upper frequency to real descent.
The positive time is part of the interface, so time zero cannot satisfy it. -/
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

/-- Every positive periodic point belongs to the accelerated trivial cycle. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Positivity is inherited by every forward iterate. -/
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

/-- Boundedness and exclusion of nontrivial positive cycles force a positive
orbit to reach `1`.  No probability or compactness argument is involved. -/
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

/-- Reaching `1` needs no hypothesis when the initial value is already `1`. -/
theorem reachesOne_one (T : ℕ → ℕ) : ReachesOne T 1 := ⟨0, rfl⟩

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Reaching a point with bounded orbit bounds the whole orbit, including the
finite prefix before that point. -/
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

@[simp] theorem acceleratedStep_one : acceleratedStep 1 = 2 := by
  norm_num [acceleratedStep]

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- The two points of the accelerated trivial cycle have positive period. -/
theorem positivePeriodicPoint_one : PositivePeriodicPoint acceleratedStep 1 := by
  refine ⟨by norm_num, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply', acceleratedStep]

/-- The other representative of the accelerated trivial cycle. -/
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

/-- Well-founded descent gives boundedness.  This theorem takes actual strict
iterate descent as an input; it does not infer it from a Cesàro inequality. -/
theorem boundedOrbit_of_descent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n)
    (hone : BoundedOrbit T 1)
    (hdesc : ∀ n : ℕ, 1 < n → ∃ k : ℕ, T^[k] n < n) :
    ∀ n : ℕ, 0 < n → BoundedOrbit T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · simpa [hn1] using hone
      have hnlt : 1 < n := by omega
      obtain ⟨k, hk⟩ := hdesc n hnlt
      have hkpos : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        subst k
        simp at hk
      have hpos_iter : ∀ j : ℕ, 0 < T^[j] n := by
        intro j
        induction j with
        | zero => simpa using hn
        | succ j ihj =>
            rw [Function.iterate_succ_apply']
            exact hpos _ ihj
      obtain ⟨B, hB⟩ := ih (T^[k] n) hk (hpos_iter k)
      refine ⟨(∑ j ∈ Finset.range k, T^[j] n) + B, fun j => ?_⟩
      by_cases hj : j < k
      · have hpref : T^[j] n ≤ ∑ i ∈ Finset.range k, T^[i] n :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
            (Finset.mem_range.mpr hj)
        omega
      · have hdecomp : j = (j - k) + k := by omega
        have hb := hB (j - k)
        rw [hdecomp, Function.iterate_add_apply]
        omega

/-- Conditional boundedness for the accelerated map from strict descent. -/
theorem collatz_bounded_of_descent
    (hdesc : ∀ n : ℕ, 1 < n → ∃ k : ℕ, acceleratedStep^[k] n < n) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_descent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded hdesc

/-- Rigidity and the separate Lyapunov interface yield positive-time strict
 descent.  The second argument is indispensable to this implication. -/
theorem strictDescent_of_rigidity_and_lyapunov
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    ∀ n : ℕ, 1 < n → ∃ N : ℕ, 0 < N ∧ acceleratedStep^[N] n < n := by
  intro n hn
  obtain ⟨N, hN, hdesc⟩ := hD n hn (hR.below_threshold n hn)
  exact ⟨N, hN, hdesc⟩

/-- Conditional boundedness with both open Level 1/Level 4 interfaces visible. -/
theorem collatz_bounded_of_diophantine_rigidity_and_descent
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis) :
    EveryPositiveOrbitBounded acceleratedStep := by
  apply collatz_bounded_of_descent
  intro n hn
  obtain ⟨N, _hN, hdesc⟩ := strictDescent_of_rigidity_and_lyapunov hR hD n hn
  exact ⟨N, hdesc⟩

/-- The Level 3 boundedness hypothesis for the accelerated map. -/
def NoDivergentOrbitHypothesis : Prop := EveryPositiveOrbitBounded acceleratedStep

/-- Deterministic Level 5 closure from boundedness and cycle exclusion. -/
theorem reachesOne_of_noDivergentOrbitHypothesis
    (hb : NoDivergentOrbitHypothesis)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) hn (hb n hn) hcycles acceleratedStep_two

/-- Under the trivial-cycle classification, global boundedness and reaching
`1` are equivalent. -/
theorem noDivergent_iff_reachesOne
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    NoDivergentOrbitHypothesis ↔
      ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  constructor
  · exact fun hb => reachesOne_of_noDivergentOrbitHypothesis hb hcycles
  · intro h n hn
    exact boundedOrbit_of_reachesOne (h n hn)

/-- **Conditional Level 4 → Level 5 closure.**  Finite-prefix rigidity alone
is not the premise: actual Lyapunov descent is supplied separately, and cycle
exclusion is used only after boundedness has been established. -/
theorem reachesOne_of_rigidity_and_lyapunov_and_cycles
    (hR : DiophantineFinitePrefixRigidity)
    (hD : LyapunovDescentHypothesis)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n := by
  exact reachesOne_of_noDivergentOrbitHypothesis
    (collatz_bounded_of_diophantine_rigidity_and_descent hR hD) hcycles

/-- A packaged interface for integration.  The three fields deliberately do
not include a proof that carry control implies `lyapunovDescent`. -/
structure Level4ToLevel5Hypotheses : Prop where
  rigidity : DiophantineFinitePrefixRigidity
  lyapunovDescent : LyapunovDescentHypothesis
  onlyTrivialCycles : OnlyTrivialPositiveCycles acceleratedStep

/-- Packaged form of the conditional closure, with no hidden custom axioms. -/
theorem reachesOne_of_level4ToLevel5Hypotheses
    (h : Level4ToLevel5Hypotheses) :
    ∀ n : ℕ, 0 < n → ReachesOne acceleratedStep n :=
  reachesOne_of_rigidity_and_lyapunov_and_cycles
    h.rigidity h.lyapunovDescent h.onlyTrivialCycles

/-!
## A degenerate-orbit counterexample

The following map preserves the `1 ↔ 2` cycle but sends every other input to
zero.  Its orbit from `3` is bounded and its positive periodic points are
precisely the permitted trivial-cycle points.  Nevertheless it never reaches
`1` from `3`.  Thus `iterate_pos`/positivity is not decorative in
`reachesOne_of_boundedOrbit`.
-/

/-- A map with the permitted `1 ↔ 2` cycle and a zero-collapse orbit. -/
def zeroCollapseStep (n : ℕ) : ℕ :=
  if n = 1 then 2 else if n = 2 then 1 else 0

@[simp] theorem zeroCollapseStep_zero : zeroCollapseStep 0 = 0 := by
  norm_num [zeroCollapseStep]

@[simp] theorem zeroCollapseStep_two : zeroCollapseStep 2 = 1 := by
  norm_num [zeroCollapseStep]

@[simp] theorem zeroCollapseStep_three : zeroCollapseStep 3 = 0 := by
  norm_num [zeroCollapseStep]

/-- Once this map reaches zero it remains there. -/
theorem zeroCollapseStep_iterate_zero (k : ℕ) :
    zeroCollapseStep^[k] 0 = 0 := by
  have hfix : Function.IsFixedPt zeroCollapseStep 0 := zeroCollapseStep_zero
  exact hfix.iterate k

/-- A positive iterate after a zero-collapse step is zero. -/
theorem zeroCollapseStep_iterate_of_step_eq_zero {x p : ℕ}
    (hx : zeroCollapseStep x = 0) (hp : 0 < p) :
    zeroCollapseStep^[p] x = 0 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [Function.iterate_succ_apply, hx, zeroCollapseStep_iterate_zero]

/-- The only positive periodic points of `zeroCollapseStep` are `1` and `2`. -/
theorem zeroCollapseStep_onlyTrivialPositiveCycles :
    OnlyTrivialPositiveCycles zeroCollapseStep := by
  intro x hx
  by_cases hx1 : x = 1
  · exact Or.inl hx1
  by_cases hx2 : x = 2
  · exact Or.inr hx2
  exfalso
  obtain ⟨hxpos, p, hp, hper⟩ := hx
  have hstep : zeroCollapseStep x = 0 := by simp [zeroCollapseStep, hx1, hx2]
  have hzero := zeroCollapseStep_iterate_of_step_eq_zero hstep hp
  rw [hper] at hzero
  omega

/-- The orbit from `3` is bounded by `3`. -/
theorem zeroCollapseStep_bounded_three : BoundedOrbit zeroCollapseStep 3 := by
  refine ⟨3, fun k => ?_⟩
  cases k with
  | zero => simp
  | succ k =>
      rw [Function.iterate_succ_apply, zeroCollapseStep_three,
        zeroCollapseStep_iterate_zero]
      omega

/-- The zero-collapse orbit from `3` never reaches `1`. -/
theorem zeroCollapseStep_not_reachesOne_three :
    ¬ ReachesOne zeroCollapseStep 3 := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => norm_num at hk
  | succ k =>
      rw [Function.iterate_succ_apply, zeroCollapseStep_three,
        zeroCollapseStep_iterate_zero] at hk
      norm_num at hk

/-- Boundedness, trivial positive cycles, and `T 2 = 1` without positivity do
not imply reaching one. -/
theorem bounded_cycles_without_positivity_do_not_imply_reachesOne :
    BoundedOrbit zeroCollapseStep 3 ∧
      OnlyTrivialPositiveCycles zeroCollapseStep ∧
      zeroCollapseStep 2 = 1 ∧
      ¬ ReachesOne zeroCollapseStep 3 :=
  ⟨zeroCollapseStep_bounded_three, zeroCollapseStep_onlyTrivialPositiveCycles,
    zeroCollapseStep_two, zeroCollapseStep_not_reachesOne_three⟩

end CollatzLevel4Closure

#print axioms CollatzLevel4Closure.exists_lt_iterate_eq_of_boundedOrbit
#print axioms CollatzLevel4Closure.boundedOrbit_meets_positive_period
#print axioms CollatzLevel4Closure.reachesOne_of_boundedOrbit
#print axioms CollatzLevel4Closure.boundedOrbit_of_period
#print axioms CollatzLevel4Closure.boundedOrbit_of_reaches_bounded
#print axioms CollatzLevel4Closure.accelerated_one_bounded
#print axioms CollatzLevel4Closure.boundedOrbit_of_reachesOne
#print axioms CollatzLevel4Closure.boundedOrbit_of_descent
#print axioms CollatzLevel4Closure.collatz_bounded_of_descent
#print axioms CollatzLevel4Closure.strictDescent_of_rigidity_and_lyapunov
#print axioms CollatzLevel4Closure.collatz_bounded_of_diophantine_rigidity_and_descent
#print axioms CollatzLevel4Closure.reachesOne_of_noDivergentOrbitHypothesis
#print axioms CollatzLevel4Closure.noDivergent_iff_reachesOne
#print axioms CollatzLevel4Closure.reachesOne_of_rigidity_and_lyapunov_and_cycles
#print axioms CollatzLevel4Closure.reachesOne_of_level4ToLevel5Hypotheses
#print axioms CollatzLevel4Closure.zeroCollapseStep_onlyTrivialPositiveCycles
#print axioms CollatzLevel4Closure.zeroCollapseStep_bounded_three
#print axioms CollatzLevel4Closure.zeroCollapseStep_not_reachesOne_three
#print axioms CollatzLevel4Closure.bounded_cycles_without_positivity_do_not_imply_reachesOne
