import Mathlib

/-!
# An audited two-principle penultimate Collatz bridge

This autonomous component uses only `Mathlib`. It proves reductions, not the
Collatz conjecture. The two open principles are fields of
`PenultimateCollatzBridge`; no inhabitant of either principle is constructed.

The carry principle gives strict descent. Strong induction on the current
natural value then proves Level 8 directly, by concatenating the descent
prefix with the induction witness. It also gives boundedness by the existing
finite-prefix argument. Consequently the Baker field is logically redundant
for the requested conditional Level 8 theorem. Moreover, `carry_iff_level8`
proves that the second open field is itself equivalent to Level 8.

The numerical Baker inequality and its finite actual-orbit exclusions still
do not by themselves prove positive-cycle exclusion: a large-period exclusion
(or a valid comparison implying it) is exposed separately below. No such extra
premise is used in `level7_penultimate_implies_level8`.
-/

set_option warningAsError true

namespace CollatzPenultimateBridge

open Function

/-- The Terras--Lagarias accelerated Collatz map. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, with time zero equal to the input. -/
def acceleratedOrbit (n : ℕ) (m : ℕ) : ℕ := acceleratedStep^[m] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n m : ℕ) :
    acceleratedOrbit n (m + 1) = acceleratedStep (acceleratedOrbit n m) := by
  exact Function.iterate_succ_apply' acceleratedStep m n

/-- One natural-valued deterministic orbit has a uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- The orbit reaches `1` at some finite time. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- A positive point with some positive, not necessarily minimal, period. -/
def PositivePeriodicPoint (T : ℕ → ℕ) (x : ℕ) : Prop :=
  0 < x ∧ ∃ p : ℕ, 0 < p ∧ T^[p] x = x

/-- Every positive periodic point is one of the two trivial-cycle values. -/
def OnlyTrivialPositiveCycles (T : ℕ → ℕ) : Prop :=
  ∀ x : ℕ, PositivePeriodicPoint T x → x = 1 ∨ x = 2

/-- Actual numerical descent at a strictly positive time. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- The requested final positive Collatz statement. -/
def Level8_CompleteCollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, acceleratedOrbit n m = 1

/-- Actual-orbit exclusion for all positive periods at most `K0`.
This is deliberately not an affine/divisibility-only statement. -/
def FinitePositiveCycleExclusion (K0 : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → k ≤ K0 →
    acceleratedOrbit n k = n → n = 1 ∨ n = 2

/-- The complementary large-period obligation left after finite exclusion. -/
def LargePositiveCycleExclusion (K0 : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → K0 < k →
    acceleratedOrbit n k = n → n = 1 ∨ n = 2

/-- [H] The numerical polynomial Baker lower bound and finite exclusions.
The parameters are explicit so no open numerical constants are asserted.
The power in the denominator is real `rpow`, as indicated by the real exponent. -/
structure EffectiveBakerLogLinearBound (K0 : ℕ) (c kappa : ℝ) : Prop where
  K0_ge_twelve : 12 ≤ K0
  c_pos : 0 < c
  kappa_pos : 0 < kappa
  log_linear_lower : ∀ k S : ℕ, K0 < k → 1 ≤ S → S ≤ k →
    3 ^ S < 2 ^ k →
      c / (k : ℝ) ^ kappa ≤
        (k : ℝ) * Real.log 2 - (S : ℝ) * Real.log 3
  finite_cycle_exclusion : FinitePositiveCycleExclusion K0

/-- [H] Non-persistence of carry overflow. The first alternative concerns bit
length; the second is actual strict numerical descent. Either alternative gives
positive-time strict descent, hence arrival at `1` by well-founded induction.
Conversely, `Level8_CompleteCollatzConjecture` supplies such a descent. Even the
restriction to the `Nat.size` alternative alone is therefore an equivalent
formulation of `Level8_CompleteCollatzConjecture`, not an independently weaker
asymptotic carry statement. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
      acceleratedOrbit n k < n)

/-- [H] The requested package has exactly these two fields. The closure via
`carry_descent` uses only an assumption equivalent to
`Level8_CompleteCollatzConjecture`, including its `Nat.size`-only form.
`baker_cycle_exclusion` and `smallPeriod19_fin_certificate` belong instead to
the separate finite/diophantine branch for excluding nontrivial cycles; they do
not make Carry a weaker penultimate assumption. -/
structure PenultimateCollatzBridge (K0 : ℕ) (c kappa : ℝ) : Prop where
  baker_cycle_exclusion : EffectiveBakerLogLinearBound K0 c kappa
  carry_descent : CarryOverflowNonPersistence

/-- A smaller bit length forces a smaller natural number. -/
theorem lt_of_size_lt {x n : ℕ} (h : Nat.size x < Nat.size n) : x < n := by
  by_contra hnot
  have hnx : n ≤ x := by omega
  have hs := Nat.size_le_size hnx
  omega

/-- The size alternative in carry non-persistence can be strengthened to
actual numerical descent. -/
theorem strictDescent_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) : StrictDescent acceleratedStep := by
  intro n hn
  by_cases hn2 : n = 2
  · subst n
    refine ⟨1, by norm_num, ?_⟩
    norm_num [acceleratedOrbit, acceleratedStep]
  have hn3 : 3 ≤ n := by omega
  obtain ⟨k, hk, hsize | hvalue⟩ := hcarry n hn3
  · exact ⟨k, by omega, lt_of_size_lt hsize⟩
  · exact ⟨k, by omega, hvalue⟩

/-- Positivity is inherited by every forward iterate. -/
theorem iterate_pos {T : ℕ → ℕ} (hT : ∀ n : ℕ, 0 < n → 0 < T n)
    {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hT _ ih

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

/-- Positive-time strict descent gives arrival at `1` directly. If a
positive iterate is smaller, strong induction applies to that iterate; the
hitting times concatenate by `Function.iterate_add_apply`. -/
theorem reachesOne_of_strictDescent (T : ℕ → ℕ)
    (hpos : ∀ n : ℕ, 0 < n → 0 < T n) (hdesc : StrictDescent T) :
    ∀ n : ℕ, 0 < n → ReachesOne T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst n
        exact ⟨0, rfl⟩
      have hnlt : 1 < n := by omega
      obtain ⟨k, _hk, hk⟩ := hdesc n hnlt
      have hkpos : 0 < T^[k] n := iterate_pos hpos hn k
      obtain ⟨l, hl⟩ := ih (T^[k] n) hk hkpos
      refine ⟨l + k, ?_⟩
      rw [Function.iterate_add_apply, hl]

/-- Carry non-persistence alone therefore implies the requested Level 8
statement. The cases `n = 1` and `n = 2` are handled respectively by the
induction base and `strictDescent_of_carryOverflowNonPersistence`. -/
theorem level8_of_carry (hcarry : CarryOverflowNonPersistence) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_strictDescent acceleratedStep
    (fun _ hm => acceleratedStep_pos hm)
    (strictDescent_of_carryOverflowNonPersistence hcarry) n (by omega)

/-- Conversely, Level 8 supplies carry non-persistence: for `n ≥ 3`, the
hitting time of `1` is positive and is a strict-descent witness. -/
theorem carry_of_level8 (hconv : Level8_CompleteCollatzConjecture) :
    CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨k, hk⟩ := hconv n (by omega)
  have hkpos : 1 ≤ k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp only [acceleratedOrbit_zero] at hk
    omega
  exact ⟨k, hkpos, Or.inr (by rw [hk]; omega)⟩

/-- Thus the second open field is exactly as strong as the complete positive
Collatz conclusion, not a proved asymptotic or density weakening of it. -/
theorem carry_iff_level8 :
    CarryOverflowNonPersistence ↔ Level8_CompleteCollatzConjecture :=
  ⟨level8_of_carry, carry_of_level8⟩

/-- **The exact requested two-field conditional closure.** The proof uses only
`carry_descent`; the numerical Baker field need not be strengthened for this
implication. -/
theorem level7_penultimate_implies_level8 {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa) :
    Level8_CompleteCollatzConjecture :=
  level8_of_carry h.carry_descent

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

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- The trivial-cycle tail is bounded by an explicit finite construction. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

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

/-- Carry non-persistence gives boundedness of every positive orbit. -/
theorem everyPositiveOrbitBounded_of_carry
    (hcarry : CarryOverflowNonPersistence) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded
    (strictDescent_of_carryOverflowNonPersistence hcarry)

/-- The same carry field of the requested package supplies the intended
boundedness consequence as well. -/
theorem penultimate_bounded {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa) :
    EveryPositiveOrbitBounded acceleratedStep :=
  everyPositiveOrbitBounded_of_carry h.carry_descent

/-- Boundedness and positive-cycle exclusion force a positive orbit to reach
`1`. -/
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

/-- With carry and full positive-cycle exclusion, Level 8 follows. -/
theorem level8_of_carry_and_cycles (hcarry : CarryOverflowNonPersistence)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_boundedOrbit
    (fun _ hm => acceleratedStep_pos hm) (by omega)
    (everyPositiveOrbitBounded_of_carry hcarry n (by omega))
    hcycles acceleratedStep_two

/-- Every forward value in the accelerated orbit of `1` is `1` or `2`. -/
theorem accelerated_orbit_one_eq_one_or_two (k : ℕ) :
    acceleratedStep^[k] 1 = 1 ∨ acceleratedStep^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hone | htwo
      · rw [hone, acceleratedStep_one]
        exact Or.inr rfl
      · rw [htwo, acceleratedStep_two]
        exact Or.inl rfl

/-- Conversely, Level 8 itself implies full positive-cycle exclusion. -/
theorem onlyTrivialPositiveCycles_of_level8
    (hconv : Level8_CompleteCollatzConjecture) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨k, hk⟩ := hconv x hx.1
  obtain ⟨p, hp, hper⟩ := hx.2
  have hkp : k ≤ (k + 1) * p := by
    calc
      k = k * 1 := by simp
      _ ≤ k * p := Nat.mul_le_mul_left k hp
      _ ≤ (k + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hmul : acceleratedStep^[(k + 1) * p] x = x := by
    have hmod := Function.IsPeriodicPt.iterate_mod_apply
      (show Function.IsPeriodicPt acceleratedStep p x from hper) ((k + 1) * p)
    simpa using hmod.symm
  have hxiter : acceleratedStep^[(k + 1) * p - k] 1 = x := by
    calc
      acceleratedStep^[(k + 1) * p - k] 1 =
          acceleratedStep^[(k + 1) * p - k] (acceleratedStep^[k] x) :=
        congrArg (acceleratedStep^[(k + 1) * p - k]) hk.symm
      _ = acceleratedStep^[((k + 1) * p - k) + k] x :=
        (Function.iterate_add_apply acceleratedStep ((k + 1) * p - k) k x).symm
      _ = acceleratedStep^[(k + 1) * p] x := by
        rw [show ((k + 1) * p - k) + k = (k + 1) * p by omega]
      _ = x := hmul
  have hmem := accelerated_orbit_one_eq_one_or_two ((k + 1) * p - k)
  rw [hxiter] at hmem
  exact hmem

/-- Level 8 always implies positive-cycle exclusion. Together with the direct
converse from carry, this gives the following (redundant) equivalence. -/
theorem level8_iff_cycles_of_carry (hcarry : CarryOverflowNonPersistence) :
    Level8_CompleteCollatzConjecture ↔ OnlyTrivialPositiveCycles acceleratedStep := by
  constructor
  · exact onlyTrivialPositiveCycles_of_level8
  · exact level8_of_carry_and_cycles hcarry

/-- Finite and large actual-period exclusions combine by a two-way split. -/
theorem onlyTrivialPositiveCycles_of_finite_and_large {K0 : ℕ}
    (hfinite : FinitePositiveCycleExclusion K0)
    (hlarge : LargePositiveCycleExclusion K0) :
    OnlyTrivialPositiveCycles acceleratedStep := by
  intro x hx
  obtain ⟨p, hp, hper⟩ := hx.2
  by_cases hsmall : p ≤ K0
  · exact hfinite x p hx.1 hp hsmall hper
  · exact hlarge x p hx.1 (by omega) hper

/-- A valid proof of the large-period comparison would supply precisely the
missing premise here. The numerical Baker field itself is not unfolded into
an unjustified cycle-exclusion proof. -/
theorem onlyTrivialPositiveCycles_of_baker_and_large {K0 : ℕ} {c kappa : ℝ}
    (hB : EffectiveBakerLogLinearBound K0 c kappa)
    (hlarge : LargePositiveCycleExclusion K0) :
    OnlyTrivialPositiveCycles acceleratedStep :=
  onlyTrivialPositiveCycles_of_finite_and_large hB.finite_cycle_exclusion hlarge

/-- Checked conditional Level 8 closure using only the two-field package and
its separately named remaining cycle obligation. -/
theorem level8_of_penultimate_and_cycles {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa)
    (hcycles : OnlyTrivialPositiveCycles acceleratedStep) :
    Level8_CompleteCollatzConjecture :=
  level8_of_carry_and_cycles h.carry_descent hcycles

/-- Adding large-period exclusion to the Baker input makes the full reduction
checkable. -/
theorem level8_of_penultimate_and_large {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa)
    (hlarge : LargePositiveCycleExclusion K0) :
    Level8_CompleteCollatzConjecture :=
  level8_of_penultimate_and_cycles h
    (onlyTrivialPositiveCycles_of_baker_and_large h.baker_cycle_exclusion hlarge)

/-- A redundant interface equivalence: both sides are already available from
an inhabitant of the two-field package via `level7_penultimate_implies_level8`. -/
theorem level8_iff_cycles_of_penultimate {K0 : ℕ} {c kappa : ℝ}
    (h : PenultimateCollatzBridge K0 c kappa) :
    Level8_CompleteCollatzConjecture ↔ OnlyTrivialPositiveCycles acceleratedStep :=
  level8_iff_cycles_of_carry h.carry_descent

/-- `n = 1` reaches one at time zero; no carry principle is needed. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- `n = 2` reaches one after one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- Zero is fixed and never reaches one, so the positivity restriction is
necessary. -/
theorem acceleratedOrbit_zero_start (m : ℕ) : acceleratedOrbit 0 m = 0 := by
  exact (show Function.IsFixedPt acceleratedStep 0 from acceleratedStep_zero).iterate m

theorem zero_never_reachesOne : ¬ ReachesOne acceleratedStep 0 := by
  rintro ⟨k, hk⟩
  change acceleratedOrbit 0 k = 1 at hk
  rw [acceleratedOrbit_zero_start] at hk
  norm_num at hk

end CollatzPenultimateBridge

#print axioms CollatzPenultimateBridge.strictDescent_of_carryOverflowNonPersistence
#print axioms CollatzPenultimateBridge.reachesOne_of_strictDescent
#print axioms CollatzPenultimateBridge.level8_of_carry
#print axioms CollatzPenultimateBridge.carry_of_level8
#print axioms CollatzPenultimateBridge.carry_iff_level8
#print axioms CollatzPenultimateBridge.level7_penultimate_implies_level8
#print axioms CollatzPenultimateBridge.everyPositiveOrbitBounded_of_carry
#print axioms CollatzPenultimateBridge.penultimate_bounded
#print axioms CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_finite_and_large
#print axioms CollatzPenultimateBridge.onlyTrivialPositiveCycles_of_level8
#print axioms CollatzPenultimateBridge.zero_never_reachesOne
