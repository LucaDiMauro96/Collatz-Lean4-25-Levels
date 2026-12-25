import Collatz.Level8_CompleteCollatzConjecture.work.components.StandardEquivalence

/-!
# Master structural equivalences for the accelerated Collatz statement

The proofs are autonomous.  Carry is equivalent to reaching one by strong
induction.  Boundedness and trivial positive cycles are equivalent by finite
repetition in one direction and by the trivial tail in the other.
`BoxPointwise` is the explicit positive-pointwise predicate used in Level 3/4.
-/

namespace CollatzMaster

open Function

set_option warningAsError true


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

/-- Alias of the canonical accelerated statement. -/
abbrev Level8_CompleteCollatzConjecture : Prop := AcceleratedCollatzConjecture

def CarryOverflowNonPersistence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (Nat.size (acceleratedOrbit n k) < Nat.size n ∨
      acceleratedOrbit n k < n)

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

/-- Every positive accelerated orbit is bounded. -/
abbrev GlobalOrbitBounded : Prop := EveryPositiveOrbitBounded acceleratedStep

/-- Positive-pointwise predicate used in the preceding hierarchy. -/
def BoxPointwise (P : ℕ → Prop) : Prop := ∀ n : ℕ, 0 < n → P n

/-- The four canonical formulations are all equivalent in ZFC. -/
theorem collatz_master_equivalences :
    (AcceleratedCollatzConjecture ↔ CarryOverflowNonPersistence) ∧
      (AcceleratedCollatzConjecture ↔
        GlobalOrbitBounded ∧ OnlyTrivialPositiveCycles acceleratedStep) ∧
      (AcceleratedCollatzConjecture ↔
        BoxPointwise (fun n => ∃ m, acceleratedOrbit n m = 1)) := by
  refine ⟨carry_iff_level8.symm, ?_, ?_⟩
  · constructor
    · intro h
      exact ⟨fun n hn => boundedOrbit_of_reachesOne (h n (by omega)),
        onlyTrivialPositiveCycles_of_level8 h⟩
    · rintro ⟨hbounded, hcycles⟩ n hn
      exact reachesOne_of_boundedOrbit
        (fun _ hm => acceleratedStep_pos hm) (by omega)
        (hbounded n (by omega)) hcycles acceleratedStep_two
  · constructor
    · intro h n hn
      exact h n (by omega)
    · intro h n hn
      exact h n (by omega)

end CollatzMaster

#print axioms CollatzMaster.collatz_master_equivalences
