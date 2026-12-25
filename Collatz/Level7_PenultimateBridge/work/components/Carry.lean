import Mathlib

/-!
# Level 7 carry/bit-balance reductions

This module is autonomous and imports only `Mathlib`. It proves arithmetic
consequences of the Level 6 bit bound, and conditional dynamical consequences
of `CarryOverflowNonPersistence`. It does not construct either open input and
does not assert Collatz unconditionally.

The exact Level 6 balance, with `N` odd nonoverflows and `S` odd steps, is

  `size (orbit n k) + k + N = size n + 2 * S`.

Thus absence of a terminal size drop gives `k + N ≤ 2 * S`. Writing
`k = E + S` and `S = O + N`, where `E` counts even steps and `O` odd
overflows, this says precisely `E ≤ O`. It is a necessary prefix condition,
not by itself an eventual-descent theorem.
-/

namespace CollatzLevel7Carry

open Function

/-- The Terras accelerated map, identical to the Level 3/5/6 definition. -/
def acceleratedStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The accelerated orbit, based at time zero. -/
def acceleratedOrbit (n : ℕ) (k : ℕ) : ℕ := acceleratedStep^[k] n

@[simp] theorem acceleratedOrbit_zero (n : ℕ) : acceleratedOrbit n 0 = n := rfl

theorem acceleratedOrbit_succ (n : ℕ) (k : ℕ) :
    acceleratedOrbit n (k + 1) = acceleratedStep (acceleratedOrbit n k) := by
  exact Function.iterate_succ_apply' acceleratedStep k n

/-- Number of odd steps before time `k`. -/
def cycleOdds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cycleOdds n k + if acceleratedOrbit n k % 2 = 0 then 0 else 1

@[simp] theorem cycleOdds_zero (n : ℕ) : cycleOdds n 0 = 0 := rfl

/-- The non-truncated Level 6 block upper bound for one starting value. -/
def BlockBitBound (n : ℕ) : Prop :=
  ∀ k : ℕ, Nat.size (acceleratedOrbit n k) + k ≤
    Nat.size n + 2 * cycleOdds n k

/-- No nonempty prefix ends at a strictly smaller binary size. -/
def NoPositiveTimeSizeDecrease (n : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ¬ Nat.size (acceleratedOrbit n k) < Nat.size n

/-- Pure cancellation form of the requested bit-length deduction. -/
theorem size_lt_of_add_le_of_two_mul_lt {a b k S : ℕ}
    (hbound : a + k ≤ b + 2 * S) (hsparse : 2 * S < k) : a < b := by
  omega

/-- If `2*S < k`, the Level 6 block bound forces a strict size decrease.
No natural subtraction is used. -/
theorem size_orbit_lt_of_two_mul_odds_lt {n k : ℕ}
    (hbound : BlockBitBound n) (hsparse : 2 * cycleOdds n k < k) :
    Nat.size (acceleratedOrbit n k) < Nat.size n := by
  exact size_lt_of_add_le_of_two_mul_lt (hbound k) hsparse

/-- Contrapositive prefix consequence: if no positive-time prefix decreases
size, then `k ≤ 2*S_k` for every nonempty prefix. -/
theorem prefix_odds_lower_bound {n : ℕ}
    (hbound : BlockBitBound n) (hno : NoPositiveTimeSizeDecrease n)
    {k : ℕ} (hk : 0 < k) : k ≤ 2 * cycleOdds n k := by
  have hsize : Nat.size n ≤ Nat.size (acceleratedOrbit n k) :=
    Nat.le_of_not_gt (hno k hk)
  have h := hbound k
  omega

/-- The sharper consequence of the exact Level 6 balance retains the
nonoverflow count `N`. -/
theorem prefix_nonoverflow_balance {n k N : ℕ}
    (hbalance : Nat.size (acceleratedOrbit n k) + k + N =
      Nat.size n + 2 * cycleOdds n k)
    (hno : ¬ Nat.size (acceleratedOrbit n k) < Nat.size n) :
    k + N ≤ 2 * cycleOdds n k := by
  have hsize : Nat.size n ≤ Nat.size (acceleratedOrbit n k) :=
    Nat.le_of_not_gt hno
  omega

/-- Exact overflow-density wording. If `E` is the even-step count, `O` the
odd-overflow count, and `N` the odd-nonoverflow count, then no terminal size
drop implies `E ≤ O`. This is only a condition on the audited prefix. -/
theorem even_steps_le_odd_overflows_of_balance {n k E O N : ℕ}
    (hbalance : Nat.size (acceleratedOrbit n k) + k + N =
      Nat.size n + 2 * cycleOdds n k)
    (hk : k = E + cycleOdds n k) (hS : cycleOdds n k = O + N)
    (hno : ¬ Nat.size (acceleratedOrbit n k) < Nat.size n) : E ≤ O := by
  have hsize : Nat.size n ≤ Nat.size (acceleratedOrbit n k) :=
    Nat.le_of_not_gt hno
  omega

/-- A strictly smaller binary size implies a strictly smaller natural value. -/
theorem lt_of_size_lt_size {a b : ℕ} (h : Nat.size a < Nat.size b) : a < b := by
  by_contra hab
  have hba : b ≤ a := by omega
  exact (Nat.not_le_of_gt h) (Nat.size_le_size hba)

/-- [H] Requested carry/overflow non-persistence input. No inhabitant is
constructed in this module. Either alternative yields positive-time strict
descent, hence arrival at `1` by well-founded induction; conversely Level 8
supplies such a descent. Restricting the definition to the `Nat.size`
alternative alone still gives an equivalent formulation of
`Level8_CompleteCollatzConjecture`, not an independently weaker carry theorem. -/
def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
      acceleratedOrbit n k < n)

/-- A natural-valued deterministic orbit has one uniform finite bound. -/
def BoundedOrbit (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, T^[k] n ≤ B

/-- Every positive orbit is bounded. -/
def EveryPositiveOrbitBounded (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → BoundedOrbit T n

/-- Strict descent at a positive time, for every value greater than one. -/
def StrictDescent (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ T^[k] n < n

/-- The forward orbit reaches one. -/
def ReachesOne (T : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- The requested positive Level 8 conclusion. -/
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

/-- Positive accelerated inputs remain positive. -/
theorem acceleratedStep_pos {n : ℕ} (hn : 0 < n) : 0 < acceleratedStep n := by
  unfold acceleratedStep
  split_ifs with h
  · exact Nat.div_pos (by omega) (by norm_num)
  · exact Nat.div_pos (by omega) (by norm_num)

/-- Every accelerated iterate of a positive input is positive. -/
theorem acceleratedOrbit_pos {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 < acceleratedOrbit n k := by
  exact iterate_pos (fun _ h => acceleratedStep_pos h) hn k

@[simp] theorem acceleratedStep_two : acceleratedStep 2 = 1 := by
  norm_num [acceleratedStep]

/-- The value two reaches one in one accelerated step. -/
theorem reachesOne_two : ReachesOne acceleratedStep 2 := by
  exact ⟨1, acceleratedStep_two⟩

/-- The value one reaches one at time zero. -/
theorem reachesOne_one : ReachesOne acceleratedStep 1 := ⟨0, rfl⟩

/-- The carry principle supplies large-value strict descent. Its size-drop
alternative is redundant after `lt_of_size_lt_size`. -/
theorem large_descent_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) :
    ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 0 < k ∧ acceleratedOrbit n k < n := by
  intro n hn
  obtain ⟨k, hk, hdrop⟩ := hcarry n hn
  refine ⟨k, by omega, ?_⟩
  rcases hdrop with hsize | hvalue
  · exact lt_of_size_lt_size hsize
  · exact hvalue

/-- Carry non-persistence implies full positive-time strict descent. The
missing `n = 2` case is discharged by the actual map; `n = 1` is outside the
strict-descent domain. -/
theorem strictDescent_of_carryOverflowNonPersistence
    (hcarry : CarryOverflowNonPersistence) : StrictDescent acceleratedStep := by
  intro n hn
  by_cases hn2 : n = 2
  · subst n
    exact ⟨1, by norm_num, by norm_num [Function.iterate_succ_apply', acceleratedStep]⟩
  · have hn3 : 3 ≤ n := by omega
    exact large_descent_of_carryOverflowNonPersistence hcarry n hn3

/-- A point with a positive period has a bounded forward orbit. -/
theorem boundedOrbit_of_period {T : ℕ → ℕ} {n p : ℕ}
    (hp : 0 < p) (hper : T^[p] n = n) : BoundedOrbit T n := by
  refine ⟨∑ j ∈ Finset.range p, T^[j] n, fun k => ?_⟩
  have hmod := Function.IsPeriodicPt.iterate_mod_apply
    (show Function.IsPeriodicPt T p n from hper) k
  rw [← hmod]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (T^[i] n))
    (Finset.mem_range.mpr (Nat.mod_lt k hp))

/-- Reaching a bounded point bounds the whole orbit, including its prefix. -/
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

/-- The trivial-cycle tail based at one is bounded. -/
theorem accelerated_one_bounded : BoundedOrbit acceleratedStep 1 := by
  apply boundedOrbit_of_period (p := 2) (by norm_num)
  norm_num [Function.iterate_succ_apply', acceleratedStep]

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

/-- Conditional boundedness from carry non-persistence, for every positive
starting value. -/
theorem carryOverflowNonPersistence_bounded
    (hcarry : CarryOverflowNonPersistence) :
    EveryPositiveOrbitBounded acceleratedStep := by
  exact boundedOrbit_of_strictDescent acceleratedStep
    (fun _ hn => acceleratedStep_pos hn) accelerated_one_bounded
    (strictDescent_of_carryOverflowNonPersistence hcarry)

/-- In fact, positive-time descent proves reaching one directly by strong
induction; boundedness and a separate cycle-exclusion input are unnecessary
for this implication. -/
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
      obtain ⟨k, hkpos, hk⟩ := hdesc n hnlt
      obtain ⟨m, hm⟩ := ih (T^[k] n) hk (iterate_pos hpos hn k)
      refine ⟨m + k, ?_⟩
      rw [Function.iterate_add_apply]
      exact hm

/-- Conditional strengthening: the requested carry principle alone implies
the positive Level 8 conclusion. This theorem assumes `hcarry`; it is not an
unconditional Collatz proof. -/
theorem carryOverflowNonPersistence_implies_level8
    (hcarry : CarryOverflowNonPersistence) :
    Level8_CompleteCollatzConjecture := by
  intro n hn
  exact reachesOne_of_strictDescent acceleratedStep
    (fun _ h => acceleratedStep_pos h)
    (strictDescent_of_carryOverflowNonPersistence hcarry) n (by omega)

/-- Conversely, reaching one supplies the value-drop alternative at every
starting value at least three. The hitting time is positive because time zero
would force `n = 1`. -/
theorem carryOverflowNonPersistence_of_level8
    (h8 : Level8_CompleteCollatzConjecture) :
    CarryOverflowNonPersistence := by
  intro n hn
  obtain ⟨m, hm⟩ := h8 n (by omega)
  have hmpos : 0 < m := by
    by_contra hmpos
    have hm0 : m = 0 := by omega
    subst m
    have hn1 : n = 1 := by simpa using hm
    omega
  refine ⟨m, by omega, Or.inr ?_⟩
  rw [hm]
  omega

/-- Exact interface audit: with the stated disjunction, the carry principle
is literally equivalent to the complete positive accelerated-Collatz goal.
It is therefore not an independently weaker descent or overflow theorem. -/
theorem carryOverflowNonPersistence_iff_level8 :
    CarryOverflowNonPersistence ↔ Level8_CompleteCollatzConjecture :=
  ⟨carryOverflowNonPersistence_implies_level8, carryOverflowNonPersistence_of_level8⟩

/-! ## Abstract countermodel to reading prefix density as descent

The following sequence is only an arithmetic/size model, not a Collatz orbit.
It has the all-overflow balance (`N = 0`, `S = k`) and satisfies every prefix
density inequality, but its value and size never decrease. Hence the balance
and density consequences above cannot, as standalone arithmetic statements,
imply `CarryOverflowNonPersistence`.
-/

/-- A growing abstract sequence starting at `4`. -/
def abstractOverflowValue (k : ℕ) : ℕ := 2 ^ (k + 2)

/-- All abstract steps are labelled odd for this countermodel. -/
def abstractOverflowOdds (k : ℕ) : ℕ := k

@[simp] theorem abstractOverflowValue_zero : abstractOverflowValue 0 = 4 := by
  norm_num [abstractOverflowValue]

/-- The abstract all-overflow balance holds exactly, with `N = 0`. -/
theorem abstractOverflow_balance (k : ℕ) :
    Nat.size (abstractOverflowValue k) + k + 0 =
      Nat.size (abstractOverflowValue 0) + 2 * abstractOverflowOdds k := by
  rw [abstractOverflowValue_zero, show Nat.size 4 = 3 by decide]
  simp only [abstractOverflowValue, abstractOverflowOdds, Nat.size_pow, Nat.add_zero]
  omega

/-- Every nonempty abstract prefix satisfies the density consequence. -/
theorem abstractOverflow_prefix_density {k : ℕ} (_hk : 0 < k) :
    k ≤ 2 * abstractOverflowOdds k := by
  unfold abstractOverflowOdds
  omega

/-- Nevertheless the abstract sequence has neither a size drop nor a value
drop at any positive time. -/
theorem abstractOverflow_no_descent :
    ¬ ∃ k : ℕ, 0 < k ∧
      (Nat.size (abstractOverflowValue k) < Nat.size (abstractOverflowValue 0) ∨
        abstractOverflowValue k < abstractOverflowValue 0) := by
  rintro ⟨k, _hk, hdrop⟩
  have hvalue : abstractOverflowValue 0 ≤ abstractOverflowValue k := by
    unfold abstractOverflowValue
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsize := Nat.size_le_size hvalue
  rcases hdrop with hs | hv
  · exact (Nat.not_lt_of_ge hsize) hs
  · exact (Nat.not_lt_of_ge hvalue) hv

/-- Combined abstract countermodel: exact balance and all prefix density
inequalities coexist with no descent. -/
theorem abstractOverflow_balance_density_not_descent :
    (∀ k : ℕ, Nat.size (abstractOverflowValue k) + k + 0 =
      Nat.size (abstractOverflowValue 0) + 2 * abstractOverflowOdds k) ∧
    (∀ k : ℕ, 0 < k → k ≤ 2 * abstractOverflowOdds k) ∧
    ¬ ∃ k : ℕ, 0 < k ∧
      (Nat.size (abstractOverflowValue k) < Nat.size (abstractOverflowValue 0) ∨
        abstractOverflowValue k < abstractOverflowValue 0) :=
  ⟨abstractOverflow_balance, fun _ hk => abstractOverflow_prefix_density hk,
    abstractOverflow_no_descent⟩

#print axioms size_orbit_lt_of_two_mul_odds_lt
#print axioms prefix_odds_lower_bound
#print axioms even_steps_le_odd_overflows_of_balance
#print axioms strictDescent_of_carryOverflowNonPersistence
#print axioms carryOverflowNonPersistence_bounded
#print axioms carryOverflowNonPersistence_implies_level8
#print axioms carryOverflowNonPersistence_iff_level8
#print axioms abstractOverflow_balance_density_not_descent

end CollatzLevel7Carry
