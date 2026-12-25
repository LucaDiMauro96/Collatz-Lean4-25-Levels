import Mathlib

/-!
# Independent Level 3 counterexample audit

This autonomous module records kernel-checked countermodels for proposed Level 3
implications. It deliberately proves no Collatz conjecture and introduces no
axioms. The modal definitions use the same dyadic blocks as Level 2.
-/

namespace CollatzLevel3Audit

attribute [local instance] Classical.propDecidable

/-- The length-`k` dyadic block used in Level 2. -/
def dyadicBlock (k : ℕ) : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))

/-- Quantitative dyadic-box semantics from Level 2. -/
def BoxQuantDyadic (k : ℕ) (p : ℝ) (P : ℕ → Prop) : Prop := by
  classical
  exact p ≤ ((dyadicBlock k).filter P).card / (2 ^ k : ℝ)

/-- Asymptotic dyadic-box semantics from Level 2. -/
def BoxAsDyadic (P : ℕ → Prop) : Prop :=
  ∀ p < 1, ∃ k₀ : ℕ, ∀ k ≥ k₀, BoxQuantDyadic k p P

/-- Pointwise truth at every positive integer. -/
def BoxPointwise (P : ℕ → Prop) : Prop := ∀ n : ℕ, 0 < n → P n

/-- Boundedness of one deterministic orbit. -/
def OrbitBounded (f : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ k : ℕ, f^[k] n ≤ B

/-- Every positive deterministic orbit is bounded. -/
def NoDivergentOrbit (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → OrbitBounded f n

/-- The dyadic block is a translate of `range (2 ^ k)`. -/
lemma dyadicBlock_eq_image (k : ℕ) :
    dyadicBlock k = (Finset.range (2 ^ k)).image (fun r => 2 ^ k + r) := by
  ext n
  simp only [dyadicBlock, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hlo, hhi⟩
    exact ⟨n - 2 ^ k, by omega, by omega⟩
  · rintro ⟨r, hr, rfl⟩
    rw [Nat.pow_succ]
    omega

/-- The cardinality of the length-`k` dyadic block is `2 ^ k`. -/
@[simp] theorem card_dyadicBlock (k : ℕ) : (dyadicBlock k).card = 2 ^ k := by
  rw [dyadicBlock_eq_image, Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b h
    change 2 ^ k + a = 2 ^ k + b at h
    omega

/-- For `k ≥ 1`, every member of the dyadic block differs from `1`. -/
lemma ne_one_of_mem_dyadicBlock {k n : ℕ} (hk : 1 ≤ k)
    (hn : n ∈ dyadicBlock k) : n ≠ 1 := by
  have hpow : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hlo : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
  norm_num at hpow
  omega

/-- The predicate `n ≠ 1` holds on every dyadic block with `k ≥ 1`. -/
lemma filter_ne_one_dyadicBlock {k : ℕ} (hk : 1 ≤ k) :
    @Finset.filter ℕ (fun n => n ≠ 1)
      (fun a => Classical.propDecidable (a ≠ 1)) (dyadicBlock k) = dyadicBlock k := by
  exact @Finset.filter_true_of_mem ℕ (fun n => n ≠ 1)
    (fun a => Classical.propDecidable (a ≠ 1)) (dyadicBlock k)
    (fun n hn => ne_one_of_mem_dyadicBlock hk hn)

/-- Full quantitative density for `n ≠ 1`, for every `p ≤ 1` and `k ≥ 1`. -/
theorem boxQuantDyadic_ne_one {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp : p ≤ 1) :
    BoxQuantDyadic k p (fun n => n ≠ 1) := by
  rw [BoxQuantDyadic, filter_ne_one_dyadicBlock hk, card_dyadicBlock]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rw [div_self hpow.ne']
  exact hp

/-- `n ≠ 1` is asymptotically necessary in every dyadic box. -/
theorem boxAsDyadic_ne_one : BoxAsDyadic (fun n => n ≠ 1) := by
  intro p hp
  exact ⟨1, fun _ hk => boxQuantDyadic_ne_one hk hp.le⟩

/-- The same predicate is not pointwise true at the positive integer `1`. -/
theorem not_boxPointwise_ne_one : ¬ BoxPointwise (fun n => n ≠ 1) := by
  intro h
  exact h 1 (by omega) rfl

/-- Every orbit of the identity map is bounded by its initial value. -/
theorem noDivergentOrbit_id : NoDivergentOrbit id := by
  intro n _hn
  exact ⟨n, fun k => by simp⟩

/-- Dyadic asymptotics plus boundedness of every positive orbit does not imply
arbitrary pointwise predicates. The countermodel is the identity dynamics. -/
theorem not_modal_transfer_with_noDivergence :
    ¬ (∀ P : ℕ → Prop,
      (NoDivergentOrbit id ∧ BoxAsDyadic P) → BoxPointwise P) := by
  intro h
  exact not_boxPointwise_ne_one
    (h (fun n => n ≠ 1) ⟨noDivergentOrbit_id, boxAsDyadic_ne_one⟩)

/-- The one-odd-step cycle equation over the integers, before any Nat
subtraction is introduced. -/
def OneOddCycleEquation (n : ℤ) (k i : ℕ) : Prop :=
  n * (2 ^ k - 3) = 2 ^ i

/-- The first trivial-cycle representative in the `S = 1` equation. -/
theorem oneOddCycleEquation_one : OneOddCycleEquation 1 2 0 := by
  norm_num [OneOddCycleEquation]

/-- The second trivial-cycle representative: `S = 1` does not force `n = 1`. -/
theorem oneOddCycleEquation_two : OneOddCycleEquation 2 2 1 := by
  norm_num [OneOddCycleEquation]

/-- A direct counterexample to the invalid `S = 1 ⇒ n = 1` classification. -/
theorem not_oneOddCycleEquation_forces_n_eq_one :
    ¬ (∀ n : ℤ, ∀ k i : ℕ, OneOddCycleEquation n k i → n = 1) := by
  intro h
  have htwo := h 2 2 1 oneOddCycleEquation_two
  norm_num at htwo

/-- At zero length and zero odd count, the strict logarithmic gap is `0 < 0`. -/
theorem zero_length_log_gap_not_positive :
    ¬ (0 < (0 : ℕ) * Real.log 2 - (0 : ℕ) * Real.log 3) := by
  norm_num

/-- At `k = 0`, the integer cycle equation carries no information about `n`. -/
theorem zero_length_cycleEquation_is_tautology (n : ℤ) :
    n * ((2 : ℤ) ^ 0 - 3 ^ 0) = 0 := by
  ring

/-- The naive estimate `log x < x / 3` fails at `x = 2`. -/
theorem not_log_two_lt_two_div_three : ¬ Real.log 2 < (2 : ℝ) / 3 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

/-- The naive estimate `log x < x / 3` fails at `x = 3`. -/
theorem not_log_three_lt_one : ¬ Real.log 3 < (3 : ℝ) / 3 := by
  have h := Real.log_three_gt_d9
  norm_num at h ⊢
  linarith

/-- The naive estimate `log x < x / 3` also fails at `x = 4`. -/
theorem not_log_four_lt_four_div_three : ¬ Real.log 4 < (4 : ℝ) / 3 := by
  have h := Real.log_two_gt_d9
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hlog]
  norm_num at h ⊢
  linarith

/-- A test dynamics with no positive fixed point and a nontrivial three-cycle. -/
def smallPeriodCountermap (n : ℕ) : ℕ :=
  if n = 1 then 2 else if n = 2 then 1 else if n = 3 then 4 else
    if n = 4 then 5 else if n = 5 then 3 else if n = 0 then 0 else 1

@[simp] theorem smallPeriodCountermap_zero : smallPeriodCountermap 0 = 0 := by
  norm_num [smallPeriodCountermap]
@[simp] theorem smallPeriodCountermap_one : smallPeriodCountermap 1 = 2 := by
  norm_num [smallPeriodCountermap]
@[simp] theorem smallPeriodCountermap_two : smallPeriodCountermap 2 = 1 := by
  norm_num [smallPeriodCountermap]
@[simp] theorem smallPeriodCountermap_three : smallPeriodCountermap 3 = 4 := by
  norm_num [smallPeriodCountermap]
@[simp] theorem smallPeriodCountermap_four : smallPeriodCountermap 4 = 5 := by
  norm_num [smallPeriodCountermap]
@[simp] theorem smallPeriodCountermap_five : smallPeriodCountermap 5 = 3 := by
  norm_num [smallPeriodCountermap]

/-- The countermap has no positive fixed point at all. -/
theorem smallPeriodCountermap_no_positive_fixed_point :
    ∀ n : ℕ, 0 < n → smallPeriodCountermap n ≠ n := by
  intro n hn
  by_cases h0 : n = 0
  · omega
  by_cases h1 : n = 1
  · subst n; norm_num
  by_cases h2 : n = 2
  · subst n; norm_num
  by_cases h3 : n = 3
  · subst n; norm_num
  by_cases h4 : n = 4
  · subst n; norm_num
  by_cases h5 : n = 5
  · subst n; norm_num
  · simp [smallPeriodCountermap, h0, h1, h2, h3, h4, h5]
    omega

/-- Nevertheless, `3` has period three under the countermap. -/
theorem smallPeriodCountermap_three_period_three :
    smallPeriodCountermap^[3] 3 = 3 := by
  norm_num [Function.iterate_succ_apply']

/-- Hence excluding periods at most one does not exclude every positive cycle. -/
theorem smallPeriodOne_exclusion_not_global_noCycle :
    (∀ n : ℕ, 0 < n → smallPeriodCountermap n ≠ n) ∧
      0 < (3 : ℕ) ∧ smallPeriodCountermap^[3] 3 = 3 ∧ 3 ≠ 1 ∧ 3 ≠ 2 := by
  exact ⟨smallPeriodCountermap_no_positive_fixed_point, by norm_num,
    smallPeriodCountermap_three_period_three, by norm_num, by norm_num⟩

end CollatzLevel3Audit

#print axioms CollatzLevel3Audit.boxAsDyadic_ne_one
#print axioms CollatzLevel3Audit.not_modal_transfer_with_noDivergence
#print axioms CollatzLevel3Audit.not_oneOddCycleEquation_forces_n_eq_one
#print axioms CollatzLevel3Audit.not_log_two_lt_two_div_three
#print axioms CollatzLevel3Audit.not_log_three_lt_one
#print axioms CollatzLevel3Audit.not_log_four_lt_four_div_three
#print axioms CollatzLevel3Audit.smallPeriodOne_exclusion_not_global_noCycle

namespace CollatzLevel3Audit

/-- Exclusion of nontrivial positive cycles whose chosen period is at most `c`. -/
def OnlyTrivialCyclesUpTo (T : ℕ → ℕ) (c : ℕ) : Prop :=
  ∀ x p : ℕ, 0 < x → 0 < p → p ≤ c → T^[p] x = x → x = 1 ∨ x = 2

/-- Existence of a positive cycle outside `{1, 2}`. -/
def HasNontrivialPositiveCycle (T : ℕ → ℕ) : Prop :=
  ∃ x p : ℕ, 0 < x ∧ 0 < p ∧ T^[p] x = x ∧ x ≠ 1 ∧ x ≠ 2

/-- The countermap satisfies the strongest `c ≤ 1` exclusion: it has no positive
fixed points. -/
theorem onlyTrivialCyclesUpTo_one_countermap :
    OnlyTrivialCyclesUpTo smallPeriodCountermap 1 := by
  intro x p hx hp hp1 hper
  have hp_eq : p = 1 := by omega
  subst p
  have hfix : smallPeriodCountermap x = x := by simpa using hper
  exact False.elim (smallPeriodCountermap_no_positive_fixed_point x hx hfix)

/-- The same countermap nevertheless has a positive three-cycle outside `{1,2}`. -/
theorem hasNontrivialPositiveCycle_countermap :
    HasNontrivialPositiveCycle smallPeriodCountermap := by
  exact ⟨3, 3, by norm_num, by norm_num, smallPeriodCountermap_three_period_three,
    by norm_num, by norm_num⟩

/-- Precise packaged refutation of a global no-cycle inference from `c ≤ 1`. -/
theorem cyclesUpTo_one_do_not_imply_global_noCycle :
    OnlyTrivialCyclesUpTo smallPeriodCountermap 1 ∧
      HasNontrivialPositiveCycle smallPeriodCountermap :=
  ⟨onlyTrivialCyclesUpTo_one_countermap, hasNontrivialPositiveCycle_countermap⟩

end CollatzLevel3Audit

#print axioms CollatzLevel3Audit.cyclesUpTo_one_do_not_imply_global_noCycle

namespace CollatzLevel3Audit

/-- Legacy arithmetic-only cycle equation, with addition on Nat. -/
def LegacyCycleEquation (n k S c : ℕ) : Prop :=
  2 ^ k * n = 3 ^ S * n + c

/-- Every integer is an arithmetic solution with `(k,S,c) = (2,1,n)`. -/
theorem legacyCycleEquation_scaled (n : ℕ) : LegacyCycleEquation n 2 1 n := by
  norm_num [LegacyCycleEquation]
  omega

/-- The invalid arithmetic-only exclusion formulation audited in integration.
It quantifies over all integer equations, not just realized orbit cycles. -/
def LegacyNontrivialCycleExclusionBound (C : ℝ) (D : ℕ) : Prop :=
  ∀ n k S c : ℕ, 0 < n → 0 < c → 2 < n → LegacyCycleEquation n k S c →
    (c : ℝ) * (((max k S + 1 : ℕ) : ℝ) ^ D) ≤
      C * (n : ℝ) * ((3 ^ S : ℕ) : ℝ)

/-- This legacy exclusion bound is uninhabited, independently of any Baker
hypothesis.  For arbitrary `C`, choose `N > max C 0` and use
`(n,k,S,c) = (3,N,0,3*(2^N-1))`. -/
theorem legacyNontrivialCycleExclusionBound_uninhabited (C : ℝ) (D : ℕ) :
    ¬ LegacyNontrivialCycleExclusionBound C D := by
  intro hexclude
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  have hNpos : 0 < N := by
    have h0 : (0 : ℝ) < (N : ℝ) := (le_max_right C 0).trans_lt hN
    exact_mod_cast h0
  have hpow : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by norm_num)
  let c : ℕ := 3 * (2 ^ N - 1)
  have hc : 0 < c := by
    have htwo : 1 < 2 ^ N := by
      have := Nat.lt_two_pow_self (n := N)
      omega
    dsimp [c]
    omega
  have heq : LegacyCycleEquation 3 N 0 c := by
    dsimp [c]
    unfold LegacyCycleEquation
    simp only [pow_zero, one_mul]
    omega
  have hbound := hexclude 3 N 0 c (by norm_num) hc (by norm_num) heq
  have hcCast : (c : ℝ) = 3 * ((2 : ℝ) ^ N - 1) := by
    dsimp [c]
    rw [Nat.cast_mul, Nat.cast_sub hpow, Nat.cast_pow]
    norm_num
  simp only [pow_zero, Nat.cast_one, Nat.cast_ofNat, mul_one,
    max_eq_left (Nat.zero_le N)] at hbound
  rw [hcCast] at hbound
  have hbase : (1 : ℝ) ≤ (((N + 1 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le N)
  have hM : (1 : ℝ) ≤ (((N + 1 : ℕ) : ℝ)) ^ D := one_le_pow₀ hbase
  have ha : (0 : ℝ) ≤ 3 * ((2 : ℝ) ^ N - 1) := by
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hpow
    positivity
  have hlow := le_mul_of_one_le_right ha hM
  have hCN : C < (N : ℝ) := (le_max_left C 0).trans_lt hN
  have hNpow : (N : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
    have h := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := N))
    exact_mod_cast h
  nlinarith

end CollatzLevel3Audit

#print axioms CollatzLevel3Audit.legacyCycleEquation_scaled
#print axioms CollatzLevel3Audit.legacyNontrivialCycleExclusionBound_uninhabited
